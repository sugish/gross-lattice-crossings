import GrossCrossings.Directional.EndpointLimitFamily

/-!
# Reducing the dyadic sample proportion to the usual fixed-modulus PNT

The input `PNTThree` is the specialization at modulus three of
`Nat.tendsto_card_prime_modEq_mul_log_div_atTop` in upstream Mathlib's
`NumberTheory.LSeries.WeakPNT`. The pinned version does not include that
module. No asymptotic for the total prime-counting function is needed.
-/

namespace GrossCrossings.Directional.EndpointLimit

open Filter Finset Arrival Real
open scoped Topology
noncomputable section

/-- The one external analytic statement used here. -/
def PNTThree : Prop :=
  ∀ {a : ℕ}, a.Coprime 3 → Tendsto (fun x : ℝ =>
    (((Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD 3])).card : ℝ) * log x / x)
      atTop (𝓝 ((Nat.totient 3 : ℝ)⁻¹))

private def prefixCount (a : ℕ) (x : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter fun p => p.Prime ∧ p ≡ a [MOD 3]

private def classCount (a : ℕ) (P : ℝ) :=
  (Ioc ⌊P⌋₊ ⌊2*P⌋₊).filter fun p => p.Prime ∧ p ≡ a [MOD 3]

private theorem difference (a : ℕ) {P : ℝ} (hP : 0 < P) :
    ((classCount a P).card : ℝ) =
    ((prefixCount a (2*P)).card : ℝ) - ((prefixCount a P).card : ℝ) := by
  have h : ⌊P⌋₊ ≤ ⌊2*P⌋₊ := Nat.floor_mono (by linarith : P ≤ 2*P)
  have hd : Disjoint (classCount a P) (prefixCount a P) := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hp').1).2
      (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hu : classCount a P ∪ prefixCount a P = prefixCount a (2*P) := by
    ext p
    simp only [mem_union, classCount, prefixCount, mem_filter, mem_Ioc]
    constructor
    · rintro (⟨⟨_,_⟩,he⟩ | ⟨⟨_,_⟩,he⟩) <;> exact ⟨by omega, he⟩
    rintro ⟨⟨_,_⟩,he⟩
    rcases le_or_gt p ⌊P⌋₊ with hlo | hhi
    · exact Or.inr ⟨by omega, he⟩
    · exact Or.inl ⟨by omega, he⟩
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, ← card_union_of_disjoint hd, hu]

private theorem class_limit (h : PNTThree) {a : ℕ} (ha : a.Coprime 3) :
    Tendsto (fun P => ((classCount a P).card : ℝ)*log P/P) atTop (𝓝 (1/2:ℝ)) := by
  have hp : Tendsto (fun P => ((prefixCount a P).card : ℝ)*log P/P)
      atTop (𝓝 (1/2:ℝ)) := by
    simpa only [prefixCount, show Nat.totient 3 = 2 by decide, Nat.cast_two, one_div]
      using h ha
  have ht : Tendsto (fun P : ℝ => 2*P) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hl : Tendsto (fun P : ℝ => log P / log (2*P)) atTop (𝓝 1) := by
    have h₀ : Tendsto (fun P : ℝ => log 2 / log (2*P)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp ht)
    have h₁ : Tendsto (fun P : ℝ => 1 - log 2 / log (2*P)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h₀
    refine h₁.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with P hP
    have hlog := log_pos (show 1 < 2*P by linarith)
    field_simp
    linarith only [log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : P ≠ 0)]
  have hlim := (((hp.comp ht).mul hl).mul_const 2).sub hp
  rw [show (1/2:ℝ)*1*2-1/2 = 1/2 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with P hP
  simp only [Function.comp_apply]
  have hlog := log_pos (show 1 < 2*P by linarith)
  have hP₀ : 0 < P := by linarith
  rw [difference a hP₀]
  field_simp

private theorem active_eq (P : ℝ) : active P = classCount 2 P := by
  ext p
  simp only [active, classCount, dyadic, mem_filter, and_assoc,
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_two]

private theorem both_classes {P : ℝ} (hP : 3 < P) :
    (dyadic P).card = (classCount 1 P).card + (classCount 2 P).card := by
  have hd : Disjoint (classCount 1 P) (classCount 2 P) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (by decide : ¬ (1:ℕ) ≡ 2 [MOD 3])
      ((mem_filter.mp hp).2.2.symm.trans (mem_filter.mp hq).2.2)
  rw [← card_union_of_disjoint hd]
  congr 1
  ext p
  simp only [classCount, dyadic, mem_filter, mem_union, mem_Ioc]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hp⟩
    have h3 : 3 < p := by exact_mod_cast hP.trans ((Nat.floor_lt (by linarith : 0 ≤ P)).mp hlo)
    have hn : ¬ 3 ∣ p := by
      intro hh
      rcases (Nat.dvd_prime hp).mp hh with h'|h' <;> omega
    rcases (show p ≡ 1 [MOD 3] ∨ p ≡ 2 [MOD 3] by unfold Nat.ModEq; omega) with h1|h2
    · exact Or.inl ⟨⟨hlo,hhi⟩,hp,h1⟩
    · exact Or.inr ⟨⟨hlo,hhi⟩,hp,h2⟩
  rintro (⟨hh,hp,_⟩ | ⟨hh,hp,_⟩) <;> exact ⟨hh,hp⟩

/-- The dyadic ratio from the two fixed nonzero residue classes. -/
theorem share_from_pnt (h : PNTThree) : Tendsto share atTop (𝓝 (1/2 : ℝ)) := by
  have h1 := class_limit h (by decide : Nat.Coprime 1 3)
  have h2 := class_limit h (by decide : Nat.Coprime 2 3)
  have hh := h2.div (h1.add h2) (by norm_num)
  rw [show (1/2:ℝ)/(1/2+1/2) = 1/2 by norm_num] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (3:ℝ)] with P hP
  have hlog := log_pos (show 1 < P by linarith)
  have hp : 0 < P := by linarith
  rw [Pi.div_apply, share, active_eq, both_classes hP, Nat.cast_add, ← add_div, ← add_mul]
  field_simp

end
end GrossCrossings.Directional.EndpointLimit
