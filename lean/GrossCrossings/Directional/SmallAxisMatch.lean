import GrossCrossings.Directional.IsometricCounts

/-!
# Matching the five reduced binary blocks on a short axis

The vector of cross terms lies in a coset of the binary block. For
odd discriminant its class is a single residue. At discriminant 15,
only the block with equal diagonal entries is included. Exchanging
these entries supplies the second independent choice of local signs.
-/

open Matrix
namespace GrossCrossings.Directional

variable {k b W c C v u V U : ℤ}

/-- Reversing the first basis vector makes the binary cross term
nonnegative without changing the primitive counts. -/
theorem small_axis_flip (c k W b v u : ℤ) :
    (polar c k (-W) b (-v) u).det = (polar c k W b v u).det ∧
    count (polar c k (-W) b (-v) u) = count (polar c k W b v u) := by
  let Q : Mat := !![-1,0,0;0,1,0;0,0,1]
  constructor
  · simp [polar, det_fin_three]
  · symm
    apply count_eq_of_isometry (Q := Q)
    · simp [Q, det_fin_three]
    · ext i j
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;>
        rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;>
        simp only [polar,Q,adjugate_fin_three,Matrix.mul_apply,Matrix.transpose_apply,
          Fin.sum_univ_three,Matrix.cons_val,Matrix.of_apply] <;> ring

namespace SmallAxis

private def Match (M N : Mat) : Prop :=
  ∃ Q : Mat, N = Qᵀ * M * Q

private theorem trans {M N P : Mat} (h₁ : Match M N) (h₂ : Match N P) :
    Match M P := by
  obtain ⟨Q,hQ⟩ := h₁
  obtain ⟨R,hR⟩ := h₂
  exact ⟨Q*R, by rw [hR,hQ,Matrix.transpose_mul]; simp only [Matrix.mul_assoc]⟩

private theorem neg (c k W b v u : ℤ) :
    Match (polar c k W b v u) (polar c k W b (-v) (-u)) := by
  refine ⟨!![1,0,0;0,1,0;0,0,-1], ?_⟩
  ext i j
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;>
    simp only [polar,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,
      Matrix.cons_val,Matrix.of_apply] <;> ring

private theorem swap (c k W v u : ℤ) :
    Match (polar c k W k v u) (polar c k W k u v) := by
  refine ⟨!![0,1,0;1,0,0;0,0,1], ?_⟩
  ext i j
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;>
    simp only [polar,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,
      Matrix.cons_val,Matrix.of_apply] <;> ring

private theorem translate (s t : ℤ)
    (hd : 0 < 4*k*b-W^2)
    (he : (polar c k W b v u).det = (polar C k W b V U).det)
    (hv : V = v+2*k*s+W*t) (hu : U = u+W*s+2*b*t) :
    Match (polar c k W b v u) (polar C k W b V U) := by
  subst V U
  have hc : C = c+v*s+u*t+k*s^2+W*s*t+b*t^2 := by
    apply mul_left_cancel₀ hd.ne'
    simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at he
    linarith only [he]
  rw [hc]
  refine ⟨!![1,0,s;0,1,t;0,0,1], ?_⟩
  ext i j
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;>
    simp only [polar,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,
      Matrix.cons_val,Matrix.of_apply] <;> ring

private theorem det_neg (c k W b v u : ℤ) :
    (polar c k W b (-v) (-u)).det = (polar c k W b v u).det := by
  simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply]
  ring

private theorem det_swap (c k W v u : ℤ) :
    (polar c k W k u v).det = (polar c k W k v u).det := by
  simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply]
  ring

private theorem odd_translate (hd : 0 < 4*k*b-1)
    (he : (polar c k 1 b v u).det = (polar C k 1 b V U).det)
    (h : 4*k*b-1 ∣ (V-2*k*U) - (v-2*k*u)) :
    Match (polar c k 1 b v u) (polar C k 1 b V U) := by
  obtain ⟨m,hm⟩ := h
  apply translate (U-u+2*b*m) (-m) (by simpa using hd) he
  · linarith only [hm]
  · ring

private theorem odd_signed (hd : 0 < 4*k*b-1)
    (he : (polar c k 1 b v u).det = (polar C k 1 b V U).det)
    (h : 4*k*b-1 ∣ (V-2*k*U)-(v-2*k*u) ∨ 4*k*b-1 ∣ (V-2*k*U)+(v-2*k*u)) :
    Match (polar c k 1 b v u) (polar C k 1 b V U) := by
  rcases h with h | h
  · exact odd_translate hd he h
  · apply trans (neg c k 1 b v u)
    apply odd_translate hd ((det_neg ..).trans he)
    rwa [show (V-2*k*U)-(-v-2*k*(-u)) = (V-2*k*U)+(v-2*k*u) by ring]

private theorem odd_squares
    (he : (polar c k 1 b v u).det = (polar C k 1 b V U).det) :
    4*k*b-1 ∣ (V-2*k*U)^2-(v-2*k*u)^2 := by
  refine ⟨(4*k*C-V^2)-(4*k*c-v^2), ?_⟩
  simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at he
  linarith only [congrArg (fun a : ℤ => 2*k*a) he]

private theorem prime_sign {x y d : ℤ} (hd : Prime d) (h : d ∣ x^2-y^2) :
    d ∣ x-y ∨ d ∣ x+y := by
  rw [show x^2-y^2 = (x-y)*(x+y) by ring] at h
  exact hd.dvd_or_dvd h

private theorem fifteen
    (he : (polar c 2 1 2 v u).det = (polar C 2 1 2 V U).det) :
    Match (polar c 2 1 2 v u) (polar C 2 1 2 V U) := by
  have hs := odd_squares he
  have h₃ := prime_sign (d:=3) (x:=V-2*2*U) (y:=v-2*2*u)
    (by norm_num; decide) (by omega)
  have h₅ := prime_sign (d:=5) (x:=V-2*2*U) (y:=v-2*2*u)
    (by norm_num; decide) (by omega)
  by_cases h : 15 ∣ (V-2*2*U)-(v-2*2*u) ∨ 15 ∣ (V-2*2*U)+(v-2*2*u)
  · exact odd_signed (by decide) he h
  · apply trans (swap c 2 1 v u)
    apply odd_signed (by decide) ((det_swap ..).trans he)
    omega

private theorem sq4 (x : ℤ) : x^2 % 4 = x % 2 := by
  have h : 4 ∣ x^2 - x%2 := by
    have he : x = 2*(x/2) + x%2 := by omega
    have hh : (x%2)^2 = x%2 := by
      rcases (show x%2=0 ∨ x%2=1 by omega) with h | h <;> rw [h] <;> decide
    refine ⟨(x/2)^2+(x/2)*(x%2), ?_⟩
    linarith only [congrArg (fun a : ℤ => a^2) he, hh]
  omega

private theorem sq8 (x : ℤ) :
    (x%4=0 ∧ x^2%8=0) ∨ (x%4=2 ∧ x^2%8=4) ∨
    ((x%4=1 ∨ x%4=3) ∧ x^2%8=1) := by
  have he : x = 4*(x/4) + x%4 := by omega
  have h : 8 ∣ x^2 - (x%4)^2 := by
    refine ⟨2*(x/4)^2+(x/4)*(x%4), ?_⟩
    linarith only [congrArg (fun a : ℤ => a^2) he]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with e | e | e | e <;>
    rw [e] at h <;> omega

private theorem even_translate (hb : 0 < b)
    (he : (polar c 1 0 b v u).det = (polar C 1 0 b V U).det)
    (hv : 2 ∣ V-v) (hu : 2*b ∣ U-u) :
    Match (polar c 1 0 b v u) (polar C 1 0 b V U) := by
  obtain ⟨s,hs⟩ := hv
  obtain ⟨t,ht⟩ := hu
  apply translate s t (by omega) he
  · linarith only [hs]
  · linarith only [ht]

private theorem four
    (he : (polar c 1 0 1 v u).det = (polar C 1 0 1 V U).det) :
    Match (polar c 1 0 1 v u) (polar C 1 0 1 V U) := by
  have h : 4 ∣ (V^2+U^2)-(v^2+u^2) := by
    refine ⟨C-c, ?_⟩
    simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at he
    linarith only [he]
  have h₁ := sq4 v
  have h₂ := sq4 u
  have h₃ := sq4 V
  have h₄ := sq4 U
  by_cases h' : 2 ∣ V-v
  · exact even_translate (by decide) he h' (by omega)
  · apply trans (swap c 1 0 v u)
    exact even_translate (by decide) ((det_swap ..).trans he) (by omega) (by omega)

private theorem eight
    (he : (polar c 1 0 2 v u).det = (polar C 1 0 2 V U).det) :
    Match (polar c 1 0 2 v u) (polar C 1 0 2 V U) := by
  have h : 8 ∣ (2*V^2+U^2)-(2*v^2+u^2) := by
    refine ⟨C-c, ?_⟩
    simp only [polar,det_fin_three,Matrix.cons_val,Matrix.of_apply] at he
    linarith only [he]
  have h₁ := sq4 v
  have h₂ := sq8 u
  have h₃ := sq4 V
  have h₄ := sq8 U
  have hh : 2 ∣ V-v ∧ (4 ∣ U-u ∨ 4 ∣ U+u) := by omega
  rcases hh with ⟨hv,hu|hu⟩
  · exact even_translate (by decide) he hv hu
  · apply trans (neg c 1 0 2 v u)
    exact even_translate (by decide) ((det_neg ..).trans he) (by omega) (by omega)

private theorem matches_blocks
    (hcase : (k=1 ∧ b=1 ∧ W=1) ∨ (k=1 ∧ b=1 ∧ W=0) ∨
      (k=1 ∧ b=2 ∧ W=1) ∨ (k=1 ∧ b=2 ∧ W=0) ∨ (k=2 ∧ b=2 ∧ W=1))
    (he : (polar c k W b v u).det = (polar C k W b V U).det) :
    Match (polar c k W b v u) (polar C k W b V U) := by
  rcases hcase with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact odd_signed (by decide) he (prime_sign (by norm_num; decide) (odd_squares he))
  · exact four he
  · exact odd_signed (by decide) he (prime_sign (by norm_num; decide) (odd_squares he))
  · exact eight he
  · exact fifteen he

end SmallAxis

/-- Equal determinants suffice for these five reduced blocks. No
primality assumption or auxiliary choice of representatives is needed. -/
theorem small_axis_match
    (hcase : (k=1 ∧ b=1 ∧ W=1) ∨ (k=1 ∧ b=1 ∧ W=0) ∨
      (k=1 ∧ b=2 ∧ W=1) ∨ (k=1 ∧ b=2 ∧ W=0) ∨ (k=2 ∧ b=2 ∧ W=1))
    (hdet : (polar c k W b v u).det = (polar C k W b V U).det) :
    ∃ R : Mat, (polar C k W b V U).adjugate =
      Rᵀ * (polar c k W b v u).adjugate * R := by
  obtain ⟨P,he⟩ := SmallAxis.matches_blocks hcase hdet
  refine ⟨P.adjugateᵀ, ?_⟩
  rw [he, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    ← Matrix.adjugate_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

end GrossCrossings.Directional
