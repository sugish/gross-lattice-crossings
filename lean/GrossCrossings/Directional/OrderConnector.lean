import GrossCrossings.Directional.OrderPurePair
import GrossCrossings.Directional.OrderRational
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A common module for two Hamilton orders

Inside S we take all x with xT contained in S. This lattice contains a
positive rational integer, obtained by clearing the denominators of the
four generators of T. Dividing the doubled norms by their positive gcd
produces a primitive integer-valued quadratic form.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring

def connectingGroup (S T : Subring H) : AddSubgroup H where
  carrier := {x | x ∈ S ∧ ∀ t ∈ T, x*t ∈ S}
  zero_mem' := ⟨S.zero_mem,fun _ _ => by rw [zero_mul]; exact S.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨S.add_mem hx hy,fun t ht => by rw [add_mul]; exact S.add_mem (hx' t ht) (hy' t ht)⟩
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    exact ⟨S.neg_mem hx,fun t ht =>
      Eq.mpr (congrArg (fun z : H => z ∈ S) (_root_.neg_mul x t)) (S.neg_mem (hx' t ht))⟩

variable {p : ℕ} {S T : Subring H}

private theorem group_finite (O : TraceBasis p S) (T : Subring H) :
    Module.Finite ℤ (connectingGroup S T) := by
  let : Module.Finite ℤ S := Module.Finite.of_basis O.basis
  have h : connectingGroup S T ≤ S.toAddSubgroup := fun _ hx => hx.1
  exact Module.Finite.of_injective (AddSubgroup.inclusion h).toIntLinearMap
    (AddSubgroup.inclusion_injective h)

theorem connectingGroup_integer (b : Module.Basis Four ℤ T)
    (ht : (T : Set H) ⊆ Algebra.adjoin ℚ (S : Set H)) :
    ∃ n : ℕ, 0 < n ∧ (n:H) ∈ connectingGroup S T := by
  choose d hd hb using fun i => rational_mem_iff.mp (ht (b i).property)
  let n := ∏ i, d i
  have hn : 0 < n := Finset.prod_pos fun i _ => hd i
  have hb' (i : Four) : n • (b i : H) ∈ S := by
    obtain ⟨k,hk⟩ : d i ∣ n := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [hk,mul_comm,mul_smul]
    exact S.nsmul_mem (hb i) k
  refine ⟨n,hn,by simp,?_⟩
  intro t ht'
  have he : (∑ i, b.repr ⟨t,ht'⟩ i • (b i : H)) = t := by
    simpa using congrArg (fun x : T => (x:H)) (b.sum_repr ⟨t,ht'⟩)
  rw [← nsmul_eq_mul,← he,Finset.smul_sum]
  apply S.sum_mem
  intro i _
  rw [smul_comm]
  exact S.zsmul_mem (hb' i) _

private theorem positive_gcd {ι : Type} (g : ι → ℤ) (h : ∃ x, g x ≠ 0) :
    ∃ n : ℤ, 0 < n ∧ ∀ d : ℤ, d ∣ n ↔ ∀ x, d ∣ g x := by
  let J : Ideal ℤ := Ideal.span (Set.range g)
  let a := Submodule.IsPrincipal.generator J
  have ha (d : ℤ) : d ∣ a ↔ ∀ x, d ∣ g x := by
    rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_le_iff_mem,
      show Ideal.span ({a} : Set ℤ) = J from Ideal.span_singleton_generator J]
    simp [J,Ideal.span_le,Set.range_subset_iff,Ideal.mem_span_singleton]
  obtain ⟨x,hx⟩ := h
  have hne : a ≠ 0 := by
    intro he
    have h0 := (ha 0).mp (by simp [he]) x
    exact hx (zero_dvd_iff.mp h0)
  exact ⟨|a|,abs_pos.mpr hne,fun d => by simpa using ha d⟩

private theorem normalize_group (O : TraceBasis p S)
    (hn : ∃ n : ℕ, 0 < n ∧ (n:H) ∈ connectingGroup S T) :
    ∃ (r : ℚ) (m : connectingGroup S T → ℤ), 0 < r ∧
      (∀ x, (m x:ℝ) = (r:ℝ)*Quaternion.normSq x.val) ∧
      (∀ d : ℤ, (∀ x, d ∣ m x) → d ∣ 1) := by
  choose q hq using fun x : connectingGroup S T => order_normSq_integer O
    (show x.val ∈ S from x.property.1)
  let g (x : connectingGroup S T) := 2*q x
  have he (x) : (g x : ℝ) = 2*Quaternion.normSq x.val := by simp [g,hq]
  obtain ⟨v,hv,hv'⟩ := hn
  have hnv : g ⟨v,hv'⟩ ≠ 0 := by
    have hh := he ⟨v,hv'⟩
    intro hz
    rw [hz,Int.cast_zero] at hh
    have hvr : (0:ℝ) < v := by exact_mod_cast hv
    simp only [Quaternion.normSq_natCast] at hh
    exact (show 0 < 2*(v:ℝ)^2 by positivity).ne hh
  obtain ⟨n,hn,hd⟩ := positive_gcd g ⟨_,hnv⟩
  choose m hm using (hd n).mp dvd_rfl
  refine ⟨2/n,m,by positivity,?_,?_⟩
  · intro x
    have h := he x
    rw [hm,Int.cast_mul] at h
    push_cast
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity : (n:ℝ) ≠ 0),mul_comm]
    exact h
  · intro d h
    have hdiv : n*d ∣ n := (hd _).mpr fun x => by
      rw [hm]
      exact mul_dvd_mul_left _ (h x)
    obtain ⟨t,ht⟩ := hdiv
    exact ⟨t,mul_left_cancel₀ hn.ne' (by rw [mul_one,← mul_assoc,← ht])⟩

/-- A finitely generated connecting group with a primitive norm scaling. -/
theorem connector (_hp : 0 < p) (O : TraceBasis p S) (b : Module.Basis Four ℤ T)
    (ht : (T : Set H) ⊆ Algebra.adjoin ℚ (S : Set H)) :
    ∃ (I : AddSubgroup H) (r : ℚ) (m : I → ℤ), Module.Finite ℤ I ∧
      (∀ x : I, x.val ∈ S) ∧ (∀ s ∈ S, ∀ x : I, s*x.val ∈ I) ∧
      (∀ t ∈ T, ∀ x : I, x.val*t ∈ I) ∧
      (∀ x : I, (m x:ℝ) = (r:ℝ) * Quaternion.normSq x.val) ∧
      (∀ d : ℤ, (∀ x : I, d ∣ m x) → d ∣ 1) := by
  obtain ⟨r,m,_,hm,hd⟩ := normalize_group O (connectingGroup_integer b ht)
  refine ⟨connectingGroup S T,r,m,group_finite O T,fun x => x.property.1,?_,?_,hm,hd⟩
  · intro s hs x
    refine ⟨S.mul_mem hs x.property.1,?_⟩
    intro t ht'
    rw [mul_assoc]
    exact S.mul_mem hs (x.property.2 t ht')
  · intro t ht' x
    refine ⟨x.property.2 t ht',?_⟩
    intro z hz
    rw [mul_assoc]
    exact x.property.2 (t*z) (T.mul_mem ht' hz)

end GrossCrossings.Directional.GrossBridge
