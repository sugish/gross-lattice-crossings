import GrossCrossings.Directional.PartnerSieveUniform

/-!
# The actual three-coordinate partner box

The count retains each primitive block. In particular, it neither
identifies u with -u nor divides out the exchange of diagonal entries.
-/

open Finset Filter
open scoped Topology

namespace GrossCrossings.Directional.PartnerSieve
open BlockUnit PartnerScale CriticalDensity

noncomputable section

/-- Scaled endpoints. Only the three side lengths have to be positive. -/
structure Rect where
  a₀ : ℝ
  a₁ : ℝ
  b₀ : ℝ
  b₁ : ℝ
  u₀ : ℝ
  u₁ : ℝ
  ha : a₀ < a₁
  hb : b₀ < b₁
  hu : u₀ < u₁

def side (R : ℝ) := R^(1/7:ℝ)
def width (R : ℝ) := R^(4/7:ℝ)

def diag (x y R : ℝ) : Finset ℤ :=
  progression (R+x*side R) (R+y*side R) 2 0

namespace Rect

variable (Ω : Rect)

def pairs (R : ℝ) := diag Ω.a₀ Ω.a₁ R ×ˢ diag Ω.b₀ Ω.b₁ R

def blocks (R : ℝ) : Finset Block :=
  ((Ω.pairs R) ×ˢ progression (Ω.u₀*width R) (Ω.u₁*width R) 2 1).filter
    fun C => (C.1.1.natAbs.gcd C.1.2.natAbs).Coprime C.2.natAbs

def support (R : ℝ) : Finset ℕ := (Ω.blocks R).image detAbs

def mult (R : ℝ) (E : ℕ) : ℕ :=
  ((Ω.blocks R).filter (fun C => detAbs C = E)).card

theorem mass_card (D : ℕ) (R : ℝ) :
    coprimeMass (Ω.support R) (Ω.mult R) D =
      ((Ω.blocks R).filter (fun C => D.Coprime (detAbs C))).card := by
  let s := (Ω.support R).filter (Nat.Coprime D)
  have he : ((Ω.blocks R).filter fun C => detAbs C ∈ s) =
      (Ω.blocks R).filter (fun C => D.Coprime (detAbs C)) := by
    ext C
    simp only [s,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_image_of_mem _ h.1,h.2⟩⟩
  have h := sum_card_fiberwise_eq_card_filter (Ω.blocks R) s detAbs
  rw [he] at h
  rw [coprimeMass,← Nat.cast_sum,← h]
  rfl

theorem mass_rows (D : ℕ) (R : ℝ) :
    coprimeMass (Ω.support R) (Ω.mult R) D =
      ∑ P ∈ Ω.pairs R, (#(row P.1 P.2 D (Ω.u₀*width R) (Ω.u₁*width R)) : ℝ) := by
  let S := (Ω.blocks R).filter (fun C => D.Coprime (detAbs C))
  have hm : ∀ C ∈ S, C.1 ∈ Ω.pairs R := by
    intro C hC
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hC).1).1).1
  have he : S.card = ∑ P ∈ Ω.pairs R, (S.filter (fun C => C.1 = P)).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) hm
  rw [mass_card,he,Nat.cast_sum]
  refine sum_congr rfl ?_
  intro P hP
  congr 1
  symm
  refine card_bij (fun u _ => (P,u)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨ht,hg,hc⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hP,ht⟩,hg⟩,hc⟩,rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨Q,u⟩ h
    obtain ⟨hs,hq⟩ := mem_filter.mp h
    change Q = P at hq
    subst Q
    obtain ⟨hh,hc⟩ := mem_filter.mp hs
    obtain ⟨ht,hg⟩ := mem_filter.mp hh
    exact ⟨u,mem_filter.mpr ⟨(mem_product.mp ht).2,hg,hc⟩,rfl⟩

theorem support_odd {R : ℝ} {D : ℕ} (hd : D ∈ Ω.support R) : ¬ 2 ∣ D := by
  obtain ⟨⟨⟨a,b⟩,u⟩,hc,rfl⟩ := mem_image.mp hd
  obtain ⟨hp,hu⟩ := mem_product.mp (mem_filter.mp hc).1
  have ha := (mem_progression.mp (mem_product.mp hp).1).2
  have hu' := (mem_progression.mp hu).2
  change a ≡ 0 [ZMOD 2] at ha
  change u ≡ 1 [ZMOD 2] at hu'
  have h : a*b-u^2 ≡ 0*b-1^2 [ZMOD 2] := (ha.mul_right b).sub (hu'.pow 2)
  intro hd
  have h' : (2:ℤ) ∣ a*b-u^2 := Int.dvd_natAbs.mp (by
    change 2 ∣ (a*b-u^2).natAbs at hd
    exact_mod_cast hd)
  have := h.dvd_iff.mp h'
  norm_num at this

end Rect

theorem diag_lower {x y : ℝ} (h : x < y) :
    ∀ᶠ R : ℝ in atTop, (y-x)/4 * side R ≤ (#(diag x y R) : ℝ) := by
  have hp := sub_pos.mpr h
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/7 by norm_num)).eventually
      (eventually_ge_atTop (4/(y-x)))] with R hr hs
  have hs' : 4 ≤ side R * (y-x) := (div_le_iff₀ hp).mp hs
  have hl : 0 ≤ side R := by unfold side; positivity
  have h₀ : R+x*side R ≤ R+y*side R := by gcongr
  have he := (abs_le.mp (progression_error h₀ (by decide : (0:ℤ)<2) 0)).1
  norm_num at he
  unfold diag
  linarith only [hs',he]

theorem diag_bounds (x y : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ a ∈ diag x y R, a ≠ 0 ∧ (a.natAbs:ℝ) ≤ 2*R := by
  have he (t : ℝ) : Tendsto (fun R : ℝ => t * R^(-(6/7):ℝ)) atTop (𝓝 0) :=
    (Subpower.const t).decay (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (he x).eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)),
    (he y).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with R hr hx hy
  intro a ha
  obtain ⟨hl,hu⟩ := (mem_progression.mp ha).1
  have hi : side R = R^(-(6/7):ℝ)*R := by
    rw [side,show (1/7:ℝ) = -(6/7)+1 by norm_num,Real.rpow_add hr,Real.rpow_one]
  rw [hi,← mul_assoc] at hl hu
  have hp : 0 < (a:ℝ) := by linarith only [hl,mul_lt_mul_of_pos_right hx hr]
  have hq : (a:ℝ) ≤ 2*R := by linarith only [hu,mul_lt_mul_of_pos_right hy hr]
  refine ⟨fun h => hp.ne' (by rw [h,Int.cast_zero]),?_⟩
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, abs_of_pos hp]
  exact hq

end
end GrossCrossings.Directional.PartnerSieve
