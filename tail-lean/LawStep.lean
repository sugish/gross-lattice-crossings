import LawApprox

/-!
# From periodic decisions near thresholds to a finite approximation

One right offset suffices at each member of a finite open cover.
The chosen offsets and their prime cutoffs can depend on the member.
The tests need not decide the empirical event at the threshold itself.
-/

noncomputable section
namespace LowerLaw
open Filter Topology Set
open scoped Classical

/-- A common modulus giving small oscillation on every sufficiently late
prime class yields a table of approximating values on the units. -/
theorem table_of_small_diameter {z : ℕ → ℝ} {η : ℝ} {m : ℕ} [NeZero m] {K : ℕ}
    (hd : ∀ p q : ℕ, K ≤ p → p.Prime → K ≤ q → q.Prime →
      p ≡ q [MOD m] → z p - z q ≤ η) :
    ∃ F : (ZMod m)ˣ → ℝ, ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ u : (ZMod m)ˣ, (p : ZMod m) = u.val ∧ |z p - F u| ≤ η := by
  have hval (u : (ZMod m)ˣ) : ∃ y : ℝ, ∀ p : ℕ, K ≤ p → p.Prime →
      (p : ZMod m) = u.val → |z p - y| ≤ η := by
    by_cases hs : ∃ q : ℕ, K ≤ q ∧ q.Prime ∧ (q : ZMod m) = u.val
    · obtain ⟨q,hq,hq',hqu⟩ := hs
      refine ⟨z q, fun p hp hp' hpu => ?_⟩
      have hmod := (ZMod.natCast_eq_natCast_iff p q m).mp (hpu.trans hqu.symm)
      have hrev := hd q p hq hq' hp hp' hmod.symm
      exact abs_le.mpr ⟨by linarith, hd p q hp hp' hq hq' hmod⟩
    · exact ⟨0, fun p hp hp' hpu => False.elim (hs ⟨p,hp,hp',hpu⟩)⟩
  choose F hF using hval
  refine ⟨F, ?_⟩
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop m] with p hp hm
  intro hprime
  have hunit : IsUnit (p : ZMod m) :=
    ZMod.isUnit_prime_of_not_dvd hprime (Nat.not_dvd_of_pos_of_lt (NeZero.pos m) hm)
  exact ⟨hunit.unit, hunit.unit_spec.symm, hF _ p hp hprime hunit.unit_spec.symm⟩

/-- Approximate even if the lower bound `a` only holds up to an arbitrarily
small eventual loss. -/
theorem unitApprox_of_steps_of_lower {z : ℕ → ℝ} {a b : ℝ}
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → a-ε ≤ z p)
    (hhi : ∀ᶠ p : ℕ in atTop, p.Prime → z p ≤ b)
    (h : ∀ t : ℝ, a < t → ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Prop,
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ p : ℕ in atTop, p.Prime → (z p ≤ t+δ ↔ P (p%m)))
    (hAP : ∀ (m : ℕ) [NeZero m], APUniform m) :
    UnitApprox z := by
  intro η hη
  let I := Icc (a - η/6) b
  let U (y : I) := Ioo (y.val - η/3) (y.val + η/3)
  have hcover : I ⊆ ⋃ y : I, U y := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, show x ∈ Ioo (x-η/3) (x+η/3) from
      ⟨by linarith, by linarith⟩⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hcover
  have tests (y : I) : ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Prop,
      ∀ᶠ p : ℕ in atTop, p.Prime →
        (z p ≤ y.val + η/3 → P (p%m)) ∧ (P (p%m) → z p ≤ y.val + 2*η/3) := by
    have hy : a-η/6 ≤ y.val := y.property.1
    obtain ⟨m,hm,P,hP⟩ := h (y.val + η/3) (by linarith)
    have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < η/3 :=
      (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < η/3)))
    obtain ⟨δ,hprime,hpos,hlt⟩ := (hP.and hδ).exists
    refine ⟨m,hm,P,?_⟩
    filter_upwards [hprime] with p hp
    intro hp'
    exact ⟨fun hu => (hp hp').mp (by linarith), fun htest =>
      ((hp hp').mpr htest).trans (by linarith)⟩
  choose m hm using tests
  choose P hP using fun y => (hm y).2
  let M := ∏ y ∈ s, m y
  have hM : 0 < M := Finset.prod_pos fun y _ => (hm y).1
  let _ : NeZero M := ⟨hM.ne'⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (((hlo (η/6) (by positivity)).and hhi).and
      ((eventually_all_finset s).mpr (fun y _ => hP y)))
  have hd : ∀ p q : ℕ, K ≤ p → p.Prime → K ≤ q → q.Prime →
      p ≡ q [MOD M] → z p - z q ≤ η := by
    intro p q hp hp' hq hq' hmod
    have hqI : z q ∈ I := ⟨(hK q hq).1.1 hq', (hK q hq).1.2 hq'⟩
    obtain ⟨y,hy,hqy⟩ := mem_iUnion₂.mp (hs hqI)
    have he : p % m y = q % m y := hmod.of_dvd (Finset.dvd_prod_of_mem m hy)
    have hqt := ((hK q hq).2 y hy hq').1 hqy.2.le
    have hpt := ((hK p hp).2 y hy hp').2 (he.symm ▸ hqt)
    have hqlo : y.val - η/3 < z q := hqy.1
    linarith
  obtain ⟨F,hF⟩ := table_of_small_diameter hd
  exact ⟨M,inferInstance,F,hAP M,hF⟩

/-- Common exact bounds are a convenient special case. -/
theorem unitApprox_of_steps {z : ℕ → ℝ} {a b : ℝ}
    (hz : ∀ᶠ p : ℕ in atTop, p.Prime → z p ∈ Icc a b)
    (h : ∀ t : ℝ, a < t → ∃ m : ℕ, 0 < m ∧ ∃ P : ℕ → Prop,
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ p : ℕ in atTop, p.Prime → (z p ≤ t+δ ↔ P (p%m)))
    (hAP : ∀ (m : ℕ) [NeZero m], APUniform m) : UnitApprox z :=
  unitApprox_of_steps_of_lower (a := a) (b := b)
    (fun _ hε => hz.mono fun _ hp hq => (sub_le_self _ hε.le).trans (hp hq).1)
    (hz.mono fun _ hp hq => (hp hq).2) h hAP

end LowerLaw
end

#print axioms LowerLaw.table_of_small_diameter
#print axioms LowerLaw.unitApprox_of_steps_of_lower
#print axioms LowerLaw.unitApprox_of_steps
