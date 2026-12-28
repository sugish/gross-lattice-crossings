import GrossCrossings.Directional.FullEnergyLevel
import GrossCrossings.Directional.FullEnergyGramWide
import GrossCrossings.Directional.FourNormWeighted
import Mathlib.Data.Nat.Log

/-!
# Full-denominator energy of a primitive positive definite binary form

This is the full square (k = 1) case of the integral count in
dual-energy-v21, with no unspecified constants. The arbitrary subset W
may have holes and may contain zero. The fourth moment has complex
weights and is summed over the actual unit residues.
-/

namespace GrossCrossings.Directional.FullEnergy
open Finset EnergySelect

def bound (V N l : ℕ) :=
  ((2*V+1)^2 * (4+peak N*2))^2 + 304 * V^2 * (perLevel V N l * 8)

def budget (V : ℕ) :=
  bound V (64*V^4) (Nat.log 2 (8*V^2)+1)

theorem sum_levels {V N l : ℕ} {a b u : ℤ}
    (hv : 0 < V) (ha : (V:ℤ)^2 ≤ a) (hb : 0 < b) (hd : 0 < a*b-u^2)
    (hprim : ∃ i j k : ℤ, i*a+j*b+k*u=1)
    (hN : 8*V^2 ≤ N) (hN' : 64*V^4 ≤ N) (hl : 8*V^2 < 2^l) (S : Finset Quad)
    (hS : ∀ q ∈ S, q ∈ quads V ∧ inPlane a b u (gram q)) :
    S.card ≤ bound V N l := by
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  unfold bound
  refine split_count _ (fun q => gram q = 0) ?_ ?_
  · intro L hL
    exact zero_gram (by omega) _ fun q hq => ⟨(hS q (hL q hq).1).1,(hL q hq).2⟩
  · intro L hL
    have hi : (L.image gram).card ≤ 304*V^2 := by
      refine gram_count_mixed _ hv ha hprim ?_
      intro t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
      obtain ⟨hq,hp⟩ := hS _ (hL _ hq).1
      exact ⟨(gram_bounds hq).1,(gram_bounds hq).2.1,hp⟩
    refine le_trans ?_ (Nat.mul_le_mul_right _ hi)
    refine count_by _ _ gram (fun _ h => mem_image_of_mem _ h) ?_
    intro s hs J hJ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨hx,hne⟩ := hL _ hx
    obtain ⟨hx,hp⟩ := hS _ hx
    refine reduce (V := V) ha' hb hd hp hne J ?_ ?_
    · exact fun q hq => ⟨(hS _ (hL _ (hJ _ hq).1).1).1,(hJ _ hq).2⟩
    · exact fun K hk => level hN hN' hl hne (gram_bounds hx) K hk

/-- Integral energy on any subset of the square. -/
theorem energy {V : ℕ} {a b u : ℤ}
    (hv : 0 < V) (ha : (V:ℤ)^2 ≤ a) (hb : 0 < b) (hd : 0 < a*b-u^2)
    (hprim : ∃ i j k : ℤ, i*a+j*b+k*u=1)
    (W : Finset Pt) (hW : ∀ x ∈ W, inBox V x) :
    (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun p =>
      normForm a b u p.1.1 + normForm a b u p.1.2 =
      normForm a b u p.2.1 + normForm a b u p.2.2).card ≤ budget V := by
  have hN : 8*V^2 ≤ 64*V^4 := by
    have hx : V^2 ≤ V^4 := Nat.pow_le_pow_right hv (by decide)
    omega
  unfold budget
  refine sum_levels hv ha hb hd hprim hN le_rfl
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) _ ?_
  intro q hq
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  simp only [mem_product] at hm
  exact ⟨mem_quads.mpr ⟨⟨hW _ hm.1.1,hW _ hm.1.2⟩,hW _ hm.2.1,hW _ hm.2.2⟩,
    (plane_iff _ _ _ _ _ _ _).mp he⟩

open ReturnArithmetic

/-- A sufficient no-wrap condition expressed using the input coefficients. -/
theorem no_wrap {V : ℕ} {a b u D : ℤ} {x : Pt} (hx : inBox V x)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < a*b-u^2)
    (hr : 2*(a+b+2*|u|)*(V:ℤ)^2 < D) :
    0 ≤ form a b u x.1 x.2 ∧ 2*form a b u x.1 x.2 < D := by
  constructor
  · apply nonneg_of_mul_nonneg_right _ ha
    unfold form
    have h := mul_nonneg hd.le (sq_nonneg x.1)
    linarith only [h,sq_nonneg (a*x.2-u*x.1)]
  · have h₁ := mul_le_mul_of_nonneg_left (prod_bound hx.1 hx.1) hb.le
    have h₂ := mul_le_mul_of_nonneg_left (prod_bound hx.2 hx.2) ha.le
    rw [← sq, abs_of_nonneg (sq_nonneg _)] at h₁ h₂
    have h₃ : -(u*x.1*x.2) ≤ |u| * (V:ℤ)^2 := by
      rw [mul_assoc]
      exact (neg_le_abs _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (prod_bound hx.1 hx.2) (abs_nonneg _)))
    unfold form
    linarith only [h₁,h₂,h₃,hr]

variable {D : ℕ} [NeZero D]

/-- Fourth moment at the full denominator. The congruence and the
unit Gauss normalization are the precise arithmetic inputs. -/
theorem fourth {V : ℕ} {a b u i j : ℤ}
    (hv : 0 < V) (ha : (V:ℤ)^2 ≤ a) (hb : 0 < b)
    (hprim : ∃ i j k : ℤ, i*a+j*b+k*u=1)
    (hD : minor a b u = (D:ℤ))
    (hunit : IsCoprime (D:ℤ) (form a b u i j))
    (W : Finset Pt) (hW : ∀ x ∈ W, inBox V x)
    (r : Pt → ℤ) (w : Pt → ℂ) {B : ℝ}
    (hw : ∀ x ∈ W, ‖w x‖ ≤ B)
    (hs : ∀ x ∈ W, 0 ≤ form a b u x.1 x.2 ∧ 2 * form a b u x.1 x.2 < (D:ℤ))
    (hp : ∀ x ∈ W, pairing a b u i j x.1 x.2 ≡ 2*r x*form a b u i j [ZMOD (D:ℤ)])
    (c : (ZMod D)ˣ) (G : (ZMod D)ˣ → ℂ) (hG : ∀ n, ‖G n‖^2 = (D:ℝ)⁻¹) :
    (∑ n : (ZMod D)ˣ, ‖G n * ∑ x ∈ W, w x * ZMod.stdAddChar
      ((↑(c * n⁻¹) : ZMod D) * (↑(form a b u i j * (r x)^2) : ZMod D))‖^4) ≤
      B^4 * (budget V:ℝ) / (D:ℝ) := by
  have hd : 0 < a*b-u^2 := by
    change 0 < minor a b u
    rw [hD]
    exact_mod_cast NeZero.pos D
  refine (FourNormWeighted.adjugate_units (a := a) (b := b) (u := u) (i := i) (j := j)
    (k := 1) W r w hw (by simpa using hD) (by simpa using hunit)
    (by simpa using hs) (by simpa using hp) c G hG).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (energy hv ha hb hd hprim W hW))
      (by positivity)) (by positivity)

end GrossCrossings.Directional.FullEnergy
