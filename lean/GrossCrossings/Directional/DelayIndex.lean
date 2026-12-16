import GrossCrossings.Directional.EarlySaturation
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/-!
# A defect at the order of a vector in the quotient

Let the saturated plane A on the left map isometrically into B on the
right. For any primitive z in B outside the image, let m be its order
modulo the image. Every preimage of m z is primitive in the ambient
left lattice. At a norm below p, uniqueness up to sign precludes a
primitive right representative. The resulting cutoff depends on m,
which can be strictly smaller than the index. No primality or cyclicity
assumption is made on the quotient.
-/

namespace GrossCrossings.Directional.WitnessBridge

variable {A B : AddSubgroup Point} {M N : Mat} {P : ℕ} {h : ℤ}

/-- Closure of a sublattice under division by positive integers in
the ambient lattice. -/
def divisionClosed (A : AddSubgroup Point) : Prop :=
  ∀ (d : ℕ) (x : Point), 0 < d → d • x ∈ A → x ∈ A

/-- The order of the image of z in B / f(A). -/
noncomputable def planeOrder (f : A →+ B) (z : B) : ℕ :=
  addOrderOf (QuotientAddGroup.mk' f.range z)

theorem planeOrder_dvd_iff (f : A →+ B) (z : B) (n : ℕ) :
    planeOrder f z ∣ n ↔ n • z ∈ f.range := by
  rw [planeOrder, addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

theorem planeOrder_dvd (f : A →+ B) (z : B) :
    planeOrder f z ∣ f.range.index := by
  rw [AddSubgroup.index_eq_card]
  exact addOrderOf_dvd_natCard _

theorem planeOrder_bounds {f : A →+ B} {z : B}
    (hf : 0 < f.range.index) (hz : z ∉ f.range) :
    2 ≤ planeOrder f z ∧ planeOrder f z ≤ f.range.index := by
  have hd := planeOrder_dvd f z
  refine ⟨?_, Nat.le_of_dvd hf hd⟩
  have hp : 0 < planeOrder f z := Nat.pos_of_dvd_of_pos hd hf
  by_contra! h
  have he : planeOrder f z = 1 := by omega
  have hm := (planeOrder_dvd_iff f z 1).mp (by rw [he])
  exact hz (by simpa using hm)

private def content (v : Point) : ℕ :=
  Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs)

private theorem content_mul (d : ℕ) (v : Point) :
    content (d • v) = d * content v := by
  simp only [content, Prod.smul_fst, Prod.smul_snd, nsmul_eq_mul (α := ℤ),
    Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

private theorem factor_in_plane (hs : divisionClosed A) (x : A)
    (hx : ¬ sixPrimitive x) : ∃ (d : ℕ) (y : A), 2 ≤ d ∧ x = d • y := by
  let g := content x
  have hg : g ≠ 1 := hx
  obtain ⟨d,hd,hdg⟩ : ∃ d : ℕ, 2 ≤ d ∧ d ∣ g := by
    by_cases hz : g = 0
    · exact ⟨2, le_rfl, by rw [hz]; exact dvd_zero _⟩
    exact ⟨g, by omega, dvd_refl _⟩
  have ht := hdg.trans (Nat.gcd_dvd_right (x : Point).1.natAbs
    (Nat.gcd (x : Point).2.1.natAbs (x : Point).2.2.natAbs))
  obtain ⟨a,ha⟩ := Int.natCast_dvd.mpr
    (show d ∣ (x : Point).1.natAbs from hdg.trans (Nat.gcd_dvd_left ..))
  obtain ⟨b,hb⟩ := Int.natCast_dvd.mpr
    (show d ∣ (x : Point).2.1.natAbs from ht.trans (Nat.gcd_dvd_left ..))
  obtain ⟨c,hc⟩ := Int.natCast_dvd.mpr
    (show d ∣ (x : Point).2.2.natAbs from ht.trans (Nat.gcd_dvd_right ..))
  have he : (x : Point) = d • (a,b,c) := by
    apply Prod.ext
    · simpa only [Prod.smul_fst,nsmul_eq_mul (α := ℤ)] using ha
    apply Prod.ext
    · simpa only [Prod.smul_snd,Prod.smul_fst,nsmul_eq_mul (α := ℤ)] using hb
    simpa only [Prod.smul_snd,nsmul_eq_mul (α := ℤ)] using hc
  have hm := hs d (a,b,c) (by omega) (by rw [← he]; exact x.property)
  exact ⟨d,⟨(a,b,c),hm⟩,hd,Subtype.ext he⟩

private theorem plane_cancel {d : ℕ} (hd : 0 < d) {y z : B}
    (h : d • y = d • z) : y = z := by
  have hd' : (d : ℤ) ≠ 0 := by omega
  have he := congrArg (fun v : B => (v : Point)) h
  simp only [AddSubgroup.coe_nsmul, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd,
    nsmul_eq_mul (α := ℤ)] at he
  exact Subtype.ext (Prod.ext (mul_left_cancel₀ hd' he.1)
    (Prod.ext (mul_left_cancel₀ hd' he.2.1) (mul_left_cancel₀ hd' he.2.2)))

/-- A proper factor in the preimage would divide the order m and
give a smaller positive multiple of z in the image. -/
theorem primitive_at_order {f : A →+ B} {z : B} {x : A}
    (hs : divisionClosed A) (hz : sixPrimitive z)
    (hm : 0 < planeOrder f z) (hx : f x = planeOrder f z • z) :
    sixPrimitive x := by
  by_contra hn
  obtain ⟨d,y,hd,hxy⟩ := factor_in_plane hs x hn
  rw [hxy, map_nsmul] at hx
  have he := congrArg (fun v : B => content v) hx
  simp only [AddSubgroup.coe_nsmul, content_mul,
    show content z = 1 from hz, mul_one] at he
  let c := content (f y)
  have heq : d*c = planeOrder f z := he
  have hc : 0 < c := Nat.pos_of_ne_zero fun hc => by rw [hc,mul_zero] at heq; omega
  rw [← heq, mul_smul] at hx
  have hcy : f y = c • z := plane_cancel (by omega) hx
  have hdiv := (planeOrder_dvd_iff f z c).mpr (AddMonoidHom.mem_range.mpr ⟨y,hcy⟩)
  have hle := Nat.le_of_dvd hc hdiv
  nlinarith only [hd,hc,heq,hle]

private theorem norm_mul (N : Mat) (m : ℕ) (z : Point) :
    norm N ((m:ℤ) • z) = (m:ℤ)^2 * norm N z := by
  simp only [norm, Glue.value, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The missing primitive shell gives a one-sided bound, even if
the order is not known in advance. The minimum with p records the
exact range in which uniqueness up to sign is invoked. -/
theorem delay_by_order {f : A →+ B} {z : B}
    (hp : P.Prime) (hm : Admissible P M) (hn : Admissible P N)
    (hb : Before M N h) (hs : divisionClosed A)
    (iso : ∀ x : A, norm M x = norm N (f x))
    (hf : 0 < f.range.index) (hz : sixPrimitive z) (ho : z ∉ f.range) :
    min h (P:ℤ) ≤ (planeOrder f z : ℤ)^2 * norm N z ∧
      (planeOrder f z : ℤ)^2 * norm N z ≤ (f.range.index : ℤ)^2 * norm N z := by
  obtain ⟨h₂,hr⟩ := planeOrder_bounds hf ho
  have hN := right_of_admissible hp.pos hn
  have hnz : 0 < norm N z := by
    refine lt_of_le_of_ne (hN.nonneg _) (Ne.symm ?_)
    intro he
    have hez : z = 0 := Subtype.ext (hN.definite _ he)
    exact ho (hez.symm ▸ f.range.zero_mem)
  refine ⟨?_,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) 2) hnz.le⟩
  have hmx := (planeOrder_dvd_iff f z (planeOrder f z)).mp (dvd_refl _)
  obtain ⟨x,hx⟩ := AddMonoidHom.mem_range.mp hmx
  have hx' := primitive_at_order hs hz (by omega) hx
  have he : norm M x = (planeOrder f z : ℤ)^2 * norm N z := by
    rw [iso,hx,AddSubgroup.coe_nsmul,← Nat.cast_smul_eq_nsmul ℤ, norm_mul]
  by_cases ht : (planeOrder f z : ℤ)^2 * norm N z < (P:ℤ)
  · have miss := missing_of_multiple (Nat.prime_iff_prime_int.mp hp)
      (by exact_mod_cast hp.pos) hN (by omega : 2 ≤ (planeOrder f z : ℤ))
      z (norm_mul N _ _) ht
    have hpos : 0 < (planeOrder f z : ℤ) := by omega
    exact min_le_of_left_le (hb.by_missing (fun n _ => shell_finite hp.pos hm n)
      (by positivity) hx' he miss)
  exact min_le_of_right_le (le_of_not_gt ht)

/-- A shortest nonzero vector in the ambient lattice is primitive. -/
theorem primitive_of_shortest (hp : 0 < P) (hn : Admissible P N)
    {w : Point} (hw : w ≠ 0)
    (hmin : ∀ v : Point, v ≠ 0 → norm N w ≤ norm N v) :
    sixPrimitive w := by
  have hf := right_of_admissible hp hn
  have hpos : 0 < norm N w :=
    lt_of_le_of_ne (hf.nonneg _) (Ne.symm (fun h => hw (hf.definite _ h)))
  by_contra h
  have hs : divisionClosed (⊤ : AddSubgroup Point) := fun _ _ _ _ => trivial
  obtain ⟨d,y,hd,he⟩ := factor_in_plane hs ⟨w, trivial⟩ h
  have hy : w = d • (y : Point) := by
    simpa only [AddSubgroup.coe_nsmul] using
      congrArg (fun v : (⊤ : AddSubgroup Point) => (v : Point)) he
  have hne : (y : Point) ≠ 0 := by
    intro hz
    exact hw (by rw [hy,hz,smul_zero])
  have hle := hmin y hne
  have hq : (d:ℤ)^2 * norm N y = norm N w := by
    rw [hy, ← Nat.cast_smul_eq_nsmul ℤ, norm_mul]
  have hsq : 4 ≤ (d:ℤ)^2 := by nlinarith only [show 2 ≤ (d:ℤ) by omega]
  linarith only [hpos,hle,hq,mul_le_mul_of_nonneg_right hsq (hpos.le.trans hle)]

/-- In the unequal-minimum case, take any shortest nonzero z on the
right lying in B. Strictly larger minimum on the left implies that z
is outside the transferred plane. -/
theorem delay_of_unequal_minima {f : A →+ B} {z : B}
    (hp : P.Prime) (hm : Admissible P M) (hn : Admissible P N)
    (hb : Before M N h) (hh : h ≤ (P:ℤ)) (hs : divisionClosed A)
    (iso : ∀ x : A, norm M x = norm N (f x))
    (hf : 0 < f.range.index) (hz : (z : Point) ≠ 0)
    (hmin : ∀ v : Point, v ≠ 0 → norm N z ≤ norm N v)
    (hgap : ∀ v : Point, v ≠ 0 → norm N z < norm M v) :
    2 ≤ planeOrder f z ∧ planeOrder f z ∣ f.range.index ∧
      h ≤ (planeOrder f z : ℤ)^2 * norm N z ∧
      (planeOrder f z : ℤ)^2 * norm N z ≤ (f.range.index : ℤ)^2 * norm N z := by
  have ho : z ∉ f.range := by
    intro hin
    obtain ⟨x,hx⟩ := AddMonoidHom.mem_range.mp hin
    have hx₀ : (x : Point) ≠ 0 := by
      intro he
      have hx' : x = 0 := Subtype.ext he
      exact hz (by rw [← hx,hx',map_zero]; rfl)
    have hlt := hgap x hx₀
    rw [iso,hx] at hlt
    exact lt_irrefl _ hlt
  have hprim := primitive_of_shortest hp.pos hn hz hmin
  refine ⟨(planeOrder_bounds hf ho).1,planeOrder_dvd f z,?_⟩
  simpa only [min_eq_left hh] using delay_by_order hp hm hn hb hs iso hf hprim ho

end GrossCrossings.Directional.WitnessBridge
