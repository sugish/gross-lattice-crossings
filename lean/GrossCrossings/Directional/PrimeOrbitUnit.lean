import GrossCrossings.Directional.PrimeOrbitDyadic
import GrossCrossings.Directional.BlockUnit

/-! # The odd-first cover may impose the primitive-block and unit tests -/

namespace GrossCrossings.Directional.PrimeOrbit

open CubicBox ReturnArithmetic BlockUnit Arrival

noncomputable section

variable {M : ZMat} {p n : ℕ} {h t : ℝ}

theorem Window.det3_eq (w : Window h p M) :
    det3 (M 0 0) (M 1 1) (M 0 1) (M 0 2) (M 1 2) (M 2 2) = 2*(p:ℤ) := by
  rw [← w.det,Matrix.det_fin_three,w.sym.apply 0 1,w.sym.apply 0 2,w.sym.apply 1 2]
  unfold det3
  ring

theorem Window.gram_small (w : Window h p M) (hp : 64 ≤ p)
    (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) (i j : Fin 3) : |M.adjugate i j| < (p:ℤ) := by
  have hi (k) : M.adjugate k k < (p:ℤ) := by
    exact_mod_cast (w.upper k).trans_lt (radiusSq_lt hp h0 h1)
  by_cases he : i = j
  · subst j
    rw [abs_of_pos (w.pos i)]
    exact hi i
  have hp' : 0 < (p:ℤ) := by omega
  by_contra! hh
  have he' := mul_le_mul hh hh hp'.le (abs_nonneg _)
  rw [← sq,← sq,sq_abs] at he'
  have ht : M.adjugate i i * M.adjugate j j < (p:ℤ) * p :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hi i).le (w.pos j).le)
      (mul_lt_mul_of_pos_left (hi j) hp')
  linarith only [he',w.minor i j he,ht]

theorem Window.mixed_small (w : Window h p M) (hp : 64 ≤ p)
    (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) : (M 0 1).natAbs < p := by
  have hp' : 0 < (p:ℤ) := by omega
  have he : M.adjugate.adjugate = (2*(p:ℤ)) • M := by
    simpa only [Fintype.card_fin, Nat.reduceSub, pow_one,w.det] using M.adjugate_adjugate'
  have h01 := congrArg (fun B : ZMat => B 0 1) he
  rw [Matrix.adjugate_fin_three] at h01
  change -(M.adjugate 0 1 * M.adjugate 2 2) + M.adjugate 0 2 * M.adjugate 2 1 =
    2*(p:ℤ) * M 0 1 at h01
  have hb (i j k l) : |M.adjugate i j * M.adjugate k l| < (p:ℤ)*p := by
    rw [abs_mul]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (w.gram_small hp h0 h1 i j).le (abs_nonneg _))
      (mul_lt_mul_of_pos_left (w.gram_small hp h0 h1 k l) hp')
  have hu : 2*(p:ℤ)*|M 0 1| < 2*(p:ℤ)*p := by
    calc
      _ = |2*(p:ℤ)*M 0 1| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2*(p:ℤ))]
      _ ≤ |-(M.adjugate 0 1 * M.adjugate 2 2)| + |M.adjugate 0 2 * M.adjugate 2 1| := by
        rw [← h01]
        exact abs_add_le _ _
      _ < _ := by rw [abs_neg]; linarith only [hb 0 1 2 2,hb 0 2 2 1]
  have hlt := lt_of_mul_lt_mul_left hu (by positivity : 0 ≤ 2*(p:ℤ))
  rw [abs_lt] at hlt
  omega

/-- The tests are on entries of M. The unit linear coordinate works for
all divisors and for all possible completions of the same binary block. -/
def ValidBlock (p : ℕ) (M : ZMat) : Prop :=
  let a := M 0 0
  let b := M 1 1
  let u := M 0 1
  let x := M 0 2
  let y := M 1 2
  ∃ D : ℕ, (D:ℤ) = minor a b u ∧ 0 < D ∧ D < p ∧ Odd D ∧
    Primitive a b u ∧ IsCoprime (D:ℤ) (form a b u x y) ∧
    (∀ l, det3 a b u x y l = 2*(p:ℤ) → l = M 2 2) ∧
    ∃ i j : ℤ, IsCoprime (D:ℤ) (form a b u i j) ∧
      (∀ d : ℤ, d ∣ (D:ℤ) → LinearTest a b u i j d) ∧
      IsCoprime (D:ℤ) (pairing a b u i j x y) ∧
      ∀ X Y k : ℤ, (∃ l : ℤ, 2 ∣ l ∧ det3 a b u X Y l = 2*k) ↔
        (D:ℤ) ∣ 2*k*form a b u i j + pairing a b u i j X Y ^ 2

theorem Window.valid (w : Window h p M) (hp : p.Prime) (hp' : 64 ≤ p)
    (h0 : 0 ≤ h) (h1 : 4*h ≤ 1) (hu : bit M 0 1 = true) : ValidBlock p M := by
  have hu' : M 0 1 % 2 = 1 := of_decide_eq_true hu
  have ha : 2 ∣ M 0 0 := even_iff_two_dvd.mp (w.even 0)
  have hb : 2 ∣ M 1 1 := even_iff_two_dvd.mp (w.even 1)
  obtain ⟨hd,hlt⟩ := w.modulus hp' h0 h1
  let D := (minorD M).toNat
  have he : (D:ℤ) = ReturnArithmetic.minor (M 0 0) (M 1 1) (M 0 1) := Int.toNat_of_nonneg hd.le
  have hdp : D < p := by unfold D; omega
  have hc := primitive_of_completion hp hu' (w.mixed_small hp' h0 h1) w.det3_eq
  have hf := completed_unit hp he hdp ha hu' w.det3_eq
  obtain ⟨i,j,hij,ht,hall⟩ := primitive_reduction hc he ha hb hu'
  refine ⟨D,he,by unfold D; omega,hdp,odd_minor he ha hu',hc,hf,?_,
    i,j,hij,ht,((ht D (dvd_refl _)).2 _ _).mp hf,hall⟩
  intro l hl
  have eq := hl.trans w.det3_eq.symm
  rw [expansion,expansion] at eq
  exact mul_left_cancel₀ hd.ne' (sub_left_inj.mp eq)

/-- Only valid blocks in a finite outer cover need to be counted. -/
theorem dyadic_valid (hn : 64 ≤ n) (ht : 0 ≤ t) (h1 : 4 * threshold t n ≤ 1)
    (T : Finset ZMat)
    (hc : ∀ p ∈ population n, ∀ A, Window (threshold t p) p A →
      bit A 0 1 = true → ValidBlock p A → A ∈ T)
    {B : ℝ} (hb : ∀ x y, ((parityClass T x y).card : ℝ) ≤ B) :
    ((hits n t).card : ℝ) ≤ 7*B/24 := by
  apply dyadic hn ht h1 T _ hb
  intro p h A w hu _ _
  obtain ⟨hp,hnp,_⟩ := mem_population.mp h
  have h0 : 0 ≤ threshold t p := by unfold threshold; positivity
  have hs := (mul_le_mul_of_nonneg_left
    (threshold_le hn hnp ht) (by norm_num : (0:ℝ) ≤ 4)).trans h1
  exact hc p h A w hu (w.valid hp (by omega) h0 hs hu)

end
end GrossCrossings.Directional.PrimeOrbit
