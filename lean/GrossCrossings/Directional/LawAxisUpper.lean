import GrossCrossings.Directional.MatrixSpectrum

/-!
# A necessary congruence for the observed maximum above the lower tail

Retaining the actual polar matrix gives a congruence which would be
lost by passing to a set of candidate slopes. The bound applies to
each sufficiently large prime with no restriction on its progression.
-/

open Matrix Filter
namespace GrossCrossings.Directional.LongAxis

/-- A centered pair whose left block is in the finite range. The
inequalities refer to the actual first primitive excess. -/
def ShortMaximum (p : ℕ) : Prop :=
  ∃ (N : Mat) (c k W b v u : ℤ),
    Admissible p N ∧ (polar c k W b v u).det = 2*(p:ℤ) ∧
    0 < k ∧ k ≤ b ∧ W^2 ≤ k^2 ∧
    3 ≤ 4*k*b-W^2 ∧ 4*k*b-W^2 < 300 ∧
    0 ≤ W*v-2*k*u ∧ 2*(W*v-2*k*u) ≤ 4*k*b-W^2 ∧
    4*(W*u-2*b*v)^2 ≤ (4*k*b-W^2)^2 ∧ 4*k*b-W^2 ≤ 4*k*c-v^2 ∧
    WitnessBridge.Before (polar c k W b v u) N (matrixMaximum p) ∧
    count N (matrixMaximum p) < count (polar c k W b v u) (matrixMaximum p)

/-- Strict obstruction to the closed lower-tail event. -/
def LongCondition (p : ℕ) (x : ℝ) : Prop :=
  ∃ d w b u v : ℤ, 300 ≤ d ∧ d = 24*b-w^2 ∧ (1 ≤ w ∧ w ≤ 6) ∧
    (d:ℝ) < (w:ℝ)^2*x ∧ d ∣ (p:ℤ)+6*u^2-w*u*v+b*v^2

private theorem multiplier {d c p H x δ : ℝ} (hd : 0 < d) (hp : 0 < p)
    (hx : 0 < x) (he : d ≤ δ*p)
    (hb : 6*d*(H-d) ≤ (d+c)*p)
    (hh : 1/6+1/(6*x)+δ < H/p) : d < c*x := by
  have h : (1/6+1/(6*x))*p < H-d := by
    linarith only [(lt_div_iff₀ hp).mp hh, he]
  have h' : 1/6+1/(6*x) < (d+c)/(6*d) := by
    rw [lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [mul_lt_mul_of_pos_left h (show 0 < 6*d by positivity), hb]
  field_simp at h'
  linarith only [h']

/-- The volume bound gives d/p ≤ 1/M. Above this error, the actual
centered direction can only come from index six and a nonzero W. -/
theorem necessary {p H M : ℕ} {d k b W g l t a : ℤ} {x δ : ℝ}
    (hp : 0 < p) (hm : 0 < M) (hsize : 10*M^3 ≤ p)
    (hx : 0 < x) (hδ : 1 ≤ (M:ℝ)*δ)
    (he : EntranceData p H d k b W g l t a) (hd : 300 ≤ d)
    (hh : 1/6+1/(6*x)+δ < (H:ℝ)/p) :
    k = 6 ∧ W ≠ 0 ∧ W^2 ≤ 36 ∧ (d:ℝ) < (W:ℝ)^2*x := by
  have A : AxisData p d k b W g l t a :=
    ⟨by exact_mod_cast hp,hd,he.pos,he.red,he.cross,he.det,he.first,he.second,
      he.t_nonneg,he.t_le,he.u_le⟩
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hM : (0:ℝ) < M := by exact_mod_cast hm
  have hdM : (M:ℝ)*d ≤ p := by
    exact_mod_cast A.dilution he.minimum (D:=(M:ℤ)) (by exact_mod_cast hm)
      (by exact_mod_cast hsize)
  have hdδ : (d:ℝ) ≤ δ*p := by
    apply le_of_mul_le_mul_left _ hM
    linarith only [hdM, mul_le_mul_of_nonneg_right hδ hp'.le]
  have test : ∀ c : ℤ, 0 ≤ c → (k = 6 → W^2 ≤ c) → (d:ℝ) < c*x := by
    intro c hc hW
    have h := axis_bound A (D:=d) (by omega) hc (fun hk => by
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hW hk) (by omega)) he.witness
    exact multiplier hd' hp' hx hdδ (by exact_mod_cast h) hh
  have hk : k = 6 := by
    by_contra h
    have bad := test 0 le_rfl (fun h' => (h h').elim)
    norm_num at bad
    omega
  have cut : (d:ℝ) < (W:ℝ)^2*x := by
    simpa only [Int.cast_pow] using test (W^2) (sq_nonneg _) (fun _ => le_rfl)
  refine ⟨hk,?_,by linarith only [show W^2 ≤ 6^2 by rw [← hk]; exact he.cross],cut⟩
  rintro rfl
  norm_num at cut
  omega

private theorem extract {p : ℕ} {c d W b u v : ℤ} {x : ℝ}
    (hm : (polar c 6 W b v u).det = 2*(p:ℤ))
    (hd : 300 ≤ d) (hd' : d = 4*6*b-W^2)
    (hn : W ≠ 0) (hw : W^2 ≤ 36) (hcut : (d:ℝ) < (W:ℝ)^2*x) :
    LongCondition p x := by
  have h : d*c = (p:ℤ)+6*u^2-W*u*v+b*v^2 := by
    simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at hm
    rw [hd']
    linarith only [hm]
  rcases lt_or_gt_of_ne hn with hn | hn
  · refine ⟨d,-W,b,-u,v,hd,by linarith only [hd'],⟨by omega, by nlinarith⟩,?_,c,?_⟩
    · simpa only [Int.cast_neg, neg_sq] using hcut
    · linarith only [h]
  · exact ⟨d,W,b,u,v,hd,by linarith only [hd'],⟨by omega, by nlinarith⟩,hcut,c,h.symm⟩

/-- An explicit size threshold for the reduction. The alternative for
the short axes retains a pair attaining the actual maximum at p. -/
theorem matrix_upper_explicit {p M : ℕ} {x δ : ℝ}
    (hp : p.Prime) (hlarge : 138240 ≤ p) (hm : 0 < M) (hsize : 10*M^3 ≤ p)
    (hx : 0 < x) (hδ : 1 ≤ (M:ℝ)*δ)
    (hh : 1/6+1/(6*x)+δ < primeRatio matrixMaximum p) :
    ShortMaximum p ∨ LongCondition p x := by
  have hδ' : 0 < δ := pos_of_mul_pos_right (by linarith only [hδ] : 0 < (M:ℝ)*δ)
    (Nat.cast_nonneg _)
  have hB : 0 < matrixMaximum p := by
    have hr : 0 < primeRatio matrixMaximum p :=
      lt_trans (by positivity) hh
    by_contra! h
    rw [primeRatio, show matrixMaximum p = 0 by omega, Nat.cast_zero, zero_div] at hr
    exact lt_irrefl _ hr
  obtain ⟨N,c,k,W,b,v,u,hn,hdm,hk,hb,hw,ht₀,ht',ha,hmin,before,hgt⟩ :=
    matrix_centered hp hlarge hB
  by_cases hlong : 300 ≤ 4*k*b-W^2
  · right
    have hh' : 2*(matrixMaximum p:ℤ) ≤ p := by exact_mod_cast matrix_half hp hlarge
    have he := Centered.entrance hp (by omega) (saturatedExtension p)
      (short_basis_rigidity hp) hn hdm hk hb hw rfl rfl rfl rfl ht₀ ht' ha hmin hh'
      before hgt
    obtain ⟨rfl,hw',hw'',hcut⟩ := necessary hp.pos hm hsize hx hδ he hlong hh
    exact extract hdm hlong rfl hw' hw'' hcut
  · have h3 : 3 ≤ 4*k*b-W^2 := by
      have hk' : 1 ≤ k := by omega
      nlinarith only [hw,mul_le_mul_of_nonneg_left hb hk.le, hk']
    exact Or.inl ⟨N,c,k,W,b,v,u,hn,hdm,hk,hb,hw,h3,by omega,ht₀,ht',ha,hmin,before,hgt⟩

/-- A fixed positive excess over t_x eventually forces an actual short
axis or a strictly obstructing long axis. The endpoint is open. -/
theorem matrix_upper {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      1/6 + 1/(6*x) + δ < primeRatio matrixMaximum p →
      ShortMaximum p ∨ LongCondition p x := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/δ)
  have hm : 0 < M := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ)<1/δ) hM)
  filter_upwards [eventually_ge_atTop (max 138240 (10*M^3))] with p hp
  intro hpr hh
  exact matrix_upper_explicit hpr (by omega) hm (by omega) hx
    ((div_lt_iff₀ hδ).mp hM).le hh

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.matrix_upper_explicit
#print axioms GrossCrossings.Directional.LongAxis.matrix_upper
