import GrossCrossings.OrderSubring

/-!
# Comparing trace determinants by scaled conjugation

The two maps associated to a connector have an integral matrix in the
chosen order bases and each scales the trace Gram matrix by m(x)².
The determinant therefore acquires the factor m(x)^8 in rank four.
The gcd of these factors is one, so the two determinants agree.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderSubring
noncomputable section

/-- Elements with gcd one generate the full additive group of integers. -/
theorem one_of_gcd {ι : Type*} {m : ι → ℤ}
    (hg : ∀ d : ℤ, (∀ x : ι, d ∣ m x) → d ∣ 1)
    (D : AddSubgroup ℤ) (hd : ∀ x : ι, m x ∈ D) : (1 : ℤ) ∈ D := by
  obtain ⟨d,h⟩ := IsAddCyclic.exists_generator (α := D)
  have hh : (d:ℤ) ∣ 1 := by
    apply hg
    intro x
    obtain ⟨n,hn⟩ := h ⟨m x,hd x⟩
    have he := congrArg (fun z : D => (z:ℤ)) hn
    exact Int.mem_zmultiples_iff.mp ⟨n,he⟩
  obtain ⟨n,hn⟩ := Int.mem_zmultiples_iff.mpr hh
  exact hn ▸ D.zsmul_mem d.property n

private theorem pow_gcd {ι : Type*} {m : ι → ℤ}
    (hg : ∀ d : ℤ, (∀ x : ι, d ∣ m x) → d ∣ 1)
    (d : ℤ) (h : ∀ x : ι, d ∣ m x ^ 8) : d ∣ 1 := by
  by_contra hh
  have h₁ : d.natAbs ≠ 1 := by
    intro hd
    exact hh (Int.natAbs_dvd_natAbs.mp (by rw [hd]; exact one_dvd _))
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h₁
  have hd' : (q:ℤ) ∣ d := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have hq' := Nat.prime_iff_prime_int.mp hq
  exact hq'.not_isUnit (isUnit_of_dvd_one (hg q fun x =>
    hq'.dvd_of_dvd_pow (hd'.trans (h x))))

private theorem strip_powers {ι : Type*} {m : ι → ℤ} {a b : ℤ}
    (hg : ∀ d : ℤ, (∀ x : ι, d ∣ m x) → d ∣ 1)
    (h : ∀ x : ι, a ∣ m x ^ 8 * b) : a ∣ b := by
  let D : AddSubgroup ℤ := {
    carrier := { k | a ∣ k*b }
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change a ∣ (x+y)*b
      rw [add_mul]
      exact dvd_add hx hy
    neg_mem' := by
      intro x hx
      change a ∣ -x*b
      rw [neg_mul]
      exact dvd_neg.mpr hx }
  have hd : a ∣ 1*b := one_of_gcd (m := fun x => m x ^ 8) (pow_gcd hg) D h
  rwa [one_mul] at hd

private theorem trace_pair (x y : H) :
    2 * (x * star y).re =
      Quaternion.normSq (x+y) - Quaternion.normSq x - Quaternion.normSq y := by
  simp [Quaternion.normSq_def',Quaternion.re_mul]
  ring

/-- A similarity with an integral image gives a divisibility of
trace determinants. The multiplier m can be zero. -/
theorem scaled_gram_dvd {S T : Subring H} (a : Module.Basis Four ℤ S)
    (b : Module.Basis Four ℤ T) (A B : Matrix Four Four ℤ)
    (hA : A.map (fun z => (z : ℝ)) = traceGram (basisMatrix a))
    (hB : B.map (fun z => (z : ℝ)) = traceGram (basisMatrix b))
    (m : ℤ) (f : H → H) (ha : ∀ x y, f (x+y) = f x + f y)
    (hn : ∀ x, Quaternion.normSq (f x) = (m:ℝ)^2 * Quaternion.normSq x)
    (ht : ∀ s ∈ S, f s ∈ T) :
    B.det ∣ m^8 * A.det := by
  obtain ⟨N,hN⟩ := columns_factor (basisMatrix b) (fun i => f (a i))
    (fun i => (inSpan_basisMatrix_iff b _).mpr (ht _ (a i).property))
  have he : traceGram (columns (fun i => f (a i))) =
      (m:ℝ)^2 • traceGram (basisMatrix a) := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,basisMatrix,traceGram_columns,
      traceGram_columns,trace_pair,trace_pair,← ha,hn,hn,hn]
    ring
  have hd := congrArg Matrix.det he
  rw [hN, traceGram_det, Matrix.det_mul, ← Int.cast_det, Matrix.det_smul] at hd
  refine ⟨N.det^2,?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_det A,hA, Int.cast_mul,
    Int.cast_pow,Int.cast_det B,hB,traceGram_det (basisMatrix b)]
  have hh : Fintype.card Four = 4 := Fintype.card_fin _
  rw [hh] at hd
  linear_combination -hd

theorem scaled_discriminant {p : ℕ} {S T : Subring H}
    (hp : 0 < p) (O : TraceBasis p S) (b : Module.Basis Four ℤ T)
    (D : Matrix Four Four ℤ) (hD : D.map (fun z => (z : ℝ)) = traceGram (basisMatrix b))
    (hd : 0 < D.det) (I : AddSubgroup H) (r : ℚ) (m : I → ℤ)
    (hm : ∀ x : I, (m x : ℝ) = (r : ℝ)*Quaternion.normSq x.val)
    (hg : ∀ d : ℤ, (∀ x : I, d ∣ m x) → d ∣ 1)
    (hST : ∀ x : I, ∀ s ∈ S, ((r : ℝ) : H) * star x.val * (s*x.val) ∈ T)
    (hTS : ∀ x : I, ∀ t ∈ T, ((r : ℝ) : H) * (x.val*t) * star x.val ∈ S) :
    D.det = (p : ℤ)^2 := by
  rw [← O.discriminant]
  have ha : 0 < O.T.det := by rw [O.discriminant]; positivity
  apply le_antisymm
  · apply Int.le_of_dvd ha
    apply strip_powers hg
    intro x
    apply scaled_gram_dvd O.basis b O.T D O.trace_eq hD (m x)
      (fun s => ((r : ℝ) : H) * star x.val * (s*x.val)) _ _ (hST x)
    · intro u v
      rw [add_mul,mul_add]
    intro u
    rw [map_mul,map_mul,map_mul,Quaternion.normSq_coe,Quaternion.normSq_star,hm]
    ring
  apply Int.le_of_dvd hd
  apply strip_powers hg
  intro x
  apply scaled_gram_dvd b O.basis D O.T hD O.trace_eq (m x)
    (fun t => ((r : ℝ) : H) * (x.val*t) * star x.val) _ _ (hTS x)
  · intro u v
    rw [mul_add,mul_add,add_mul]
  intro u
  rw [map_mul,map_mul,map_mul,Quaternion.normSq_coe,Quaternion.normSq_star,hm]
  ring

end
end GrossCrossings.Directional.GrossBridge
