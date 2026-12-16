import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two reduced primitive blocks at determinant 39

Only the determinant equations and the centered inner products are treated
here. The conditions at 23 and the comparison with other axes belong to the
global argument. All variables are integral.
-/

namespace GrossCrossings.Directional.Axis39

def Main (p u v c : ℤ) : Prop := 39*c = p + 3*u^2 - 3*u*v + 4*v^2
def Other (p u v c : ℤ) : Prop := 39*c = p + u^2 - u*v + 10*v^2
def Admissible (p : ℤ) : Prop := p % 3 = 2 ∧ ∃ r : ℤ, 13 ∣ r^2 - p

/-- Every square is either zero or one modulo 3. -/
private theorem mod_three {p x : ℤ} (hp : ¬ 3 ∣ p) (h : 3 ∣ p + x^2) :
    p % 3 = 2 := by
  have hx : x ≡ (x % 3) [ZMOD 3] := by
    show x % 3 = (x % 3) % 3
    rw [Int.emod_emod]
  have hr : x^2 % 3 = (x%3)^2 % 3 := hx.pow 2
  rcases show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega with hs|hs|hs <;>
    rw [hs] at hr <;> norm_num at hr <;> omega

/-- Explicit choice for (a,b,w)=(3,4,3). -/
theorem main_lift {p r : ℤ} (hp : p % 3 = 2) (hr : 13 ∣ r^2 - p) :
    ∃ c : ℤ, Main p (7+2*r) 1 c := by
  obtain ⟨s,hs⟩ := show 3 ∣ p+1 by omega
  obtain ⟨t,ht⟩ := hr
  exact ⟨s+3+2*r+4*t, by unfold Main; linarith only [hs,ht]⟩

/-- Explicit choice for (a,b,w)=(1,10,1). Negating r gives a second lift. -/
theorem other_lift {p r : ℤ} (hp : p % 3 = 2) (hr : 13 ∣ r^2 - p) :
    ∃ c : ℤ, Other p (13+18*r) 0 c := by
  obtain ⟨s,hs⟩ := show 3 ∣ p+1 by omega
  obtain ⟨t,ht⟩ := hr
  exact ⟨25*s-4+12*r+108*t, by unfold Other; linarith only [hs,ht]⟩

theorem main_iff {p : ℤ} (hp : ¬ 3 ∣ p) :
    (∃ u v c : ℤ, Main p u v c) ↔ Admissible p := by
  constructor
  · rintro ⟨u,v,c,h⟩
    unfold Main at h
    exact ⟨mod_three (x := v) hp ⟨13*c-u^2+u*v-v^2, by linarith only [h]⟩,
      3*(2*u-v), 3*u^2-3*u*v+v^2-3*c, by linarith only [h]⟩
  · rintro ⟨hm,r,hr⟩
    exact ⟨_, _, main_lift hm hr⟩

theorem other_iff {p : ℤ} (hp : ¬ 3 ∣ p) :
    (∃ u v c : ℤ, Other p u v c) ↔ Admissible p := by
  constructor
  · rintro ⟨u,v,c,h⟩
    unfold Other at h
    exact ⟨mod_three (x := u+v) hp ⟨13*c+u*v-3*v^2, by linarith only [h]⟩,
      4*(2*u-v), 5*u^2-5*u*v+2*v^2-3*c, by linarith only [h]⟩
  · rintro ⟨hm,r,hr⟩
    exact ⟨_, _, other_lift hm hr⟩

def centered (x : ℤ) : ℤ := |(x+19)%39 - 19|
def Root (p t : ℤ) : Prop := 1 ≤ t ∧ t ≤ 19 ∧ 3 ∣ t ∧ 39 ∣ t^2 + 12*p

private theorem center_sign (x : ℤ) :
    (39 ∣ centered x - x) ∨ (39 ∣ centered x + x) := by
  unfold centered
  rcases le_total 0 ((x+19)%39 - 19) with h|h
  · rw [abs_of_nonneg h]
    left
    omega
  · rw [abs_of_nonpos h]
    right
    omega

theorem main_root {p u v c : ℤ} (hp : ¬ 13 ∣ p) (h : Main p u v c) :
    Root p (centered (3*v - 6*u)) := by
  let x := 3*v-6*u
  have hsq : 39 ∣ x^2 + 12*p := by
    unfold Main at h
    exact ⟨12*c-v^2, by unfold x; linarith only [h]⟩
  have he : 39 ∣ (centered x)^2 - x^2 := by
    rw [sq_sub_sq]
    exact (center_sign x).elim (fun ht => dvd_mul_of_dvd_right ht _)
      (fun ht => dvd_mul_of_dvd_left ht _)
  have hm : 39 ∣ (centered x)^2 + 12*p := by omega
  have hpos : 0 < centered x := by
    have hn : 0 ≤ centered x := abs_nonneg _
    by_contra! hb
    rw [show centered x = 0 by omega] at hm
    norm_num at hm
    omega
  have hle : centered x ≤ 19 := by unfold centered; rw [abs_le]; omega
  have ht : 3 ∣ centered x := by
    have hx : 3 ∣ x := by unfold x; omega
    rcases center_sign x with h' | h' <;> omega
  exact ⟨hpos, hle, ht, hm⟩

private theorem root_table : ∀ i j : Fin 20,
    3 ∣ (i.val : ℤ) → 3 ∣ (j.val : ℤ) →
    39 ∣ (i.val : ℤ)^2 - (j.val : ℤ)^2 → i = j := by
  decide +kernel

theorem root_unique {p t s : ℤ} (ht : Root p t) (hs : Root p s) : t = s := by
  obtain ⟨ht₀,ht₁,ht₃,ht₄⟩ := ht
  obtain ⟨hs₀,hs₁,hs₃,hs₄⟩ := hs
  let T : Fin 20 := ⟨t.toNat, by omega⟩
  let S : Fin 20 := ⟨s.toNat, by omega⟩
  have hT : (T.val : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have hS : (S.val : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have he := root_table T S (by rw [hT]; exact ht₃) (by rw [hS]; exact hs₃)
    (by rw [hT,hS]; omega)
  rw [← hT, ← hS, he]

theorem root_exists_unique {p : ℤ} (hp : ¬ 13 ∣ p) (h : Admissible p) :
    ∃! t, Root p t := by
  obtain ⟨h3,r,hr⟩ := h
  obtain ⟨c,hc⟩ := main_lift h3 hr
  have hi := main_root hp hc
  exact ⟨_, hi, fun _ h' => root_unique h' hi⟩

/-- The second block has at least two distinct centered values of v-2u. -/
theorem two_other_lifts {p : ℤ} (hp : ¬ 13 ∣ p) (h : Admissible p) :
    ∃ u₁ u₂ c₁ c₂ : ℤ, Other p u₁ 0 c₁ ∧ Other p u₂ 0 c₂ ∧
      centered (-2*u₁) ≠ centered (-2*u₂) := by
  obtain ⟨h3,r,hr⟩ := h
  obtain ⟨c₁,h₁⟩ := other_lift h3 hr
  obtain ⟨c₂,h₂⟩ := other_lift (r := -r) h3 (by rw [neg_sq]; exact hr)
  refine ⟨_,_,_,_,h₁,h₂,?_⟩
  have hr0 : ¬ 13 ∣ r := by
    intro hd
    have : 13 ∣ r^2 := dvd_pow hd (by decide)
    omega
  intro he
  rcases center_sign (-2*(13+18*r)) with h₃|h₃ <;>
    rcases center_sign (-2*(13+18*(-r))) with h₄|h₄ <;> omega

end GrossCrossings.Directional.Axis39
