import GrossCrossings.Directional.LensDualSymmetry52Levels

/-! # The exact determinant criterion

For every positive ambient degree, a matrix singular modulo p
kills a detected point vector. In degree zero every matrix acts
as the identity. All statements concern the finite presentation.
-/

noncomputable section

namespace GrossCrossings.Directional.LensDualSymmetry52.Change

open Polynomial Finset LensDirect46 LensDual46

variable {p d : ℕ}

/-- Evaluation of homogeneous monomials at an integral pair. -/
def point (d : ℕ) (r s : ℤ) : Vec d := fun i => r^(d-i.val) * s^i.val

private theorem pairing_point (r s : ℤ) (P : ℤ[X]) (hP : P.natDegree ≤ d) :
    pairing (point d r s) P =
      MvPolynomial.eval₂Hom (RingHom.id ℤ) ![r,s] (P.homogenize d) := by
  rw [P.as_sum_range_C_mul_X_pow, map_sum, homogenize_finsetSum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_range_succ_iff.mp hi).trans hP
  rw [homogenize_C_mul, C_mul', map_smul, smul_eq_mul, pairing_X _ hi',
    homogenize_X_pow hi', map_mul, map_mul, map_pow, map_pow,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  simp only [point,show d-(d-i)=i by omega]
  rfl

private theorem eval_linear (a b r s : ℤ) :
    MvPolynomial.eval₂Hom (RingHom.id ℤ) ![r,s] ((C a * X + C b).homogenize 1) =
      a*r + b*s := by
  rw [homogenize_add, homogenize_C_mul, homogenize_X one_ne_zero,
    homogenize_C, Nat.sub_self, pow_zero, mul_one, pow_one, map_add, map_mul, map_mul,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_C]
  rfl

private theorem homogenize_pow {P : ℤ[X]} (hP : P.natDegree ≤ 1) (n : ℕ) :
    (P^n).homogenize n = (P.homogenize 1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hn : (P^n).natDegree ≤ n := by simpa only [one_mul] using degree_pow hP n
      rw [pow_succ, homogenize_mul _ _ hn hP, ih, pow_succ]

theorem act_point (g : Change) (d : ℕ) (r s : ℤ) :
    g.act (point d r s) = point d (g.a*r + g.b*s) (g.c*r + g.e*s) := by
  funext i
  change pairing (point d r s) (g.A^(d-i.val) * g.B^i.val) = _
  have ha : (g.A^(d-i.val)).natDegree ≤ d-i.val := by
    simpa only [one_mul] using degree_pow g.A_le (d-i.val)
  have hb : (g.B^i.val).natDegree ≤ i.val := by
    simpa only [one_mul] using degree_pow g.B_le i.val
  have hd : d-i.val+i.val = d := by omega
  have he := homogenize_mul _ _ ha hb
  rw [hd] at he
  rw [pairing_point _ _ _ (natDegree_mul_le.trans ((Nat.add_le_add ha hb).trans hd.le)),
    he, homogenize_pow g.A_le, homogenize_pow g.B_le, map_mul, map_pow, map_pow,
    A, B, eval_linear, eval_linear]
  rfl

private theorem detected_iff_not_levels (hp : p.Prime) (f : Vec d) :
    detected hp f ↔ ¬ levels p f := by
  rw [detected,local_iff_integral hp,span_iff_levels hp.one_lt]

private theorem point_detected (hp : p.Prime) (d : ℕ) {r s : ℤ}
    (h : ¬ (p:ℤ) ∣ r ∨ ¬ (p:ℤ) ∣ s) : detected hp (point d r s) := by
  rw [detected_iff_not_levels]
  intro ht
  have hm (i : ℕ) (hi : i ≤ d) : (p:ℤ) ∣ r^i * s^(d-i) := by
    have hh := ht 0 i (by omega)
    rw [zero_add,pow_one,Nat.mul_zero,pow_zero,one_mul,pairing_X _ hi] at hh
    simpa only [point,show d-(d-i)=i by omega] using hh
  rcases h with hr | hs
  · apply hr
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := d)
    simpa using hm d le_rfl
  · apply hs
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := d)
    simpa using hm 0 (Nat.zero_le _)

private theorem point_killed (hp : p.Prime) (hd : 0 < d) {r s : ℤ}
    (hr : (p:ℤ) ∣ r) (hs : (p:ℤ) ∣ s) : ¬ detected hp (point d r s) := by
  rw [detected_iff_not_levels,not_not]
  intro k j hk
  have h2 : 2 ≤ p^2-1 := by
    have h4 : 2^2 ≤ p^2 := Nat.pow_le_pow_left hp.two_le 2
    omega
  have he : k+1 ≤ d := by
    have := Nat.mul_le_mul_right k h2
    omega
  apply dvd_trans (pow_dvd_pow (p:ℤ) he)
  rw [pairing_apply]
  apply dvd_sum
  intro i _
  apply dvd_mul_of_dvd_left
  have hx := mul_dvd_mul (pow_dvd_pow_of_dvd hr (d-i.val)) (pow_dvd_pow_of_dvd hs i.val)
  rw [← pow_add, show d-i.val+i.val = d by omega] at hx
  exact hx

private theorem kernel_vector (g : Change) (hp : p.Prime) (hs : (p:ℤ) ∣ g.det) :
    ∃ r s : ℤ, (¬ (p:ℤ) ∣ r ∨ ¬ (p:ℤ) ∣ s) ∧
      (p:ℤ) ∣ g.a*r+g.b*s ∧ (p:ℤ) ∣ g.c*r+g.e*s := by
  by_cases ha : (p:ℤ) ∣ g.a
  · by_cases hc : (p:ℤ) ∣ g.c
    · exact ⟨1,0,Or.inl (Nat.prime_iff_prime_int.mp hp).not_dvd_one,
        by simpa using ha,by simpa using hc⟩
    · refine ⟨g.e,-g.c,Or.inr (by simpa using hc),?_,?_⟩
      · rwa [show g.a*g.e+g.b*(-g.c) = g.det by unfold det; ring]
      · rw [show g.c*g.e+g.e*(-g.c)=0 by ring]
        exact dvd_zero _
  · refine ⟨-g.b,g.a,Or.inr ha,?_,?_⟩
    · rw [show g.a*(-g.b)+g.b*g.a=0 by ring]
      exact dvd_zero _
    · rwa [show g.c*(-g.b)+g.e*g.a = g.det by unfold det; ring]

/-- A witness of failure is already an evaluation at an integral point. -/
theorem singular_witness (g : Change) (hp : p.Prime) (hd : 0 < d) (hs : (p:ℤ) ∣ g.det) :
    ∃ r s : ℤ, detected hp (point d r s) ∧ ¬ detected hp (g.act (point d r s)) := by
  obtain ⟨r,s,hn,ha,hb⟩ := g.kernel_vector hp hs
  refine ⟨r,s,point_detected hp d hn,?_⟩
  rw [act_point]
  exact point_killed hp hd ha hb

/-- In degree zero the induced action is always the identity. -/
theorem act_zero (g : Change) (f : Vec 0) : g.act f = f := by
  funext i
  have hi : i.val = 0 := by omega
  have he := pairing_X f (show 0 ≤ 0 from le_rfl)
  rw [show (⟨0-0,by omega⟩ : Fin (0+1)) = i by apply Fin.ext; simp only; omega] at he
  simpa only [act,hi,Nat.sub_zero,pow_zero,one_mul] using he

/-- This criterion quantifies over all integral vectors in the fixed degree. -/
theorem exact_criterion (g : Change) (hp : p.Prime) (d : ℕ) :
    (∀ f : Vec d, detected hp (g.act f) ↔ detected hp f) ↔
    d = 0 ∨ ¬ (p:ℤ) ∣ g.det := by
  constructor
  · intro h
    by_cases hd : d = 0
    · exact Or.inl hd
    · right
      intro hs
      obtain ⟨r,s,hf,hg⟩ := g.singular_witness hp (Nat.pos_of_ne_zero hd) hs
      exact hg ((h _).mpr hf)
  · rintro (rfl|hu) f
    · rw [act_zero]
    · exact g.detected_act_iff hp hu f

#print axioms act_point
#print axioms singular_witness
#print axioms act_zero
#print axioms exact_criterion

end GrossCrossings.Directional.LensDualSymmetry52.Change
