import GrossCrossings.Directional.PartnerCoprimeGrid

/-!
# A finite critical-scale partner bound

Write S = δT and P = ⌈S⌉. In the critical regime B/(Dδ) ≤ A/S
the actual normalized variance is at most K A^5 S. The constant K
depends only on the fixed smooth test and its support and height bounds.
The arithmetic inputs are one divisor maximum, a harmonic sum and the
second moment of the nonnegative integer multiplicities.
-/

namespace GrossCrossings.Directional.PartnerPoisson

open PartnerDecay PartnerScale Finset MeasureTheory
open scoped ContDiff

private theorem critical_sum {P : ℕ} {A S d : ℝ}
    (hs : 1 ≤ S) (hp : P = ⌈S⌉₊) (ha : 1 ≤ A) (hd : 0 ≤ d) (hb : d ≤ A/S)
    (hh : (∑ b ∈ Icc 1 P, 1/(b:ℝ)) ≤ A) :
    (∑ b ∈ Icc 1 P, (1/(b:ℝ) + d)) ≤ 3*A := by
  have hs' := zero_lt_one.trans_le hs
  have hp' : (P:ℝ) ≤ 2*S := by
    rw [hp]
    linarith only [Nat.ceil_lt_add_one hs'.le,hs]
  have hm : (P:ℝ) * d ≤ 2 * S * (A/S) := mul_le_mul hp' hb hd (by positivity)
  have he : 2 * S * (A/S) = 2*A := by field_simp
  rw [sum_add_distrib, sum_const, nsmul_eq_mul,
    show (Icc 1 P).card = P by rw [Nat.card_Icc]; omega]
  linarith only [hh,hm,he,ha]

private theorem critical_counts (s : Finset ℕ) (m : ℕ → ℕ) {A T : ℝ} {Z D B : ℕ}
    (hpos : ∀ E ∈ s, 0 < E) (he : ∀ E ∈ s, ((E:ℤ)-D).natAbs ≤ B)
    (hz : D+B ≤ Z) (hpeak : (peak Z:ℝ) ≤ A)
    (hm : (∑ E ∈ s, (m E : ℝ)^2) ≤ A*T) :
    (tauPeak s:ℝ) ≤ A ∧ (∑ E ∈ partners s D 1, (m E:ℝ)) ≤ A*T ∧
    (∑ E ∈ s, (E.divisors.card : ℝ) * m E) ≤ A^2*T ∧
    (∑ E ∈ s, (E.divisors.card : ℝ) * (m E : ℝ)^2) ≤ A^2*T := by
  have hm' (E : ℕ) : (m E:ℝ) ≤ (m E:ℝ)^2 := by
    exact_mod_cast (show m E ≤ m E ^ 2 by nlinarith)
  have hτ : tauPeak s ≤ peak Z := by
    refine Finset.sup_le fun E h => ?_
    have h₁ := hpos E h
    have h₂ := he E h
    exact le_sup (f := fun r : ℕ => r.divisors.card)
      (show E ∈ Icc 1 Z from mem_Icc.mpr ⟨h₁,by omega⟩)
  have hτm : (∑ E ∈ s, (E.divisors.card : ℝ) * (m E : ℝ)^2) ≤ A^2*T := by
    apply (peak_weighted_sum s m hpos he hz).trans
    rw [sq A,mul_assoc]
    exact mul_le_mul hpeak hm (by positivity) ((Nat.cast_nonneg _).trans hpeak)
  refine ⟨(Nat.cast_le.mpr hτ).trans hpeak,?_,?_,hτm⟩
  · refine le_trans ?_ hm
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ s)
      (fun E _ _ => Nat.cast_nonneg (m E))).trans
    exact sum_le_sum fun E _ => hm' E
  · exact le_trans (sum_le_sum fun E _ =>
      mul_le_mul_of_nonneg_left (hm' E) (Nat.cast_nonneg _)) hτm


private theorem critical_product {C Y W X δ R F H : ℝ}
    (hc : 0 ≤ C) (hy : 0 ≤ Y) (hδ : 0 ≤ δ) (hw : 0 ≤ W) (hx : 0 ≤ X)
    (h₁ : Y ≤ R) (h₂ : W ≤ F) (h₃ : X ≤ H) :
    C*Y*δ*W*X ≤ C*R*δ*F*H :=
  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ hc) hδ) h₂ hw
    (mul_nonneg (mul_nonneg hc (hy.trans h₁)) hδ)) h₃ hx
    (mul_nonneg (mul_nonneg (mul_nonneg hc (hy.trans h₁)) hδ) (hw.trans h₂))

private theorem critical_combine {S A C₁ C₂ I G U V a C tail : ℝ}
    (hS : 1 ≤ S) (hA : 1 ≤ A) (h₁ : 0 < C₁)
    (hi : 0 ≤ I) (hg : 0 ≤ G) (ha : 0 ≤ a) (ha' : a ≤ A)
    (hc₀ : 0 ≤ C) (hc' : C ≤ I*A*S) (ht₀ : 0 ≤ tail) (htail : tail ≤ G*A^2)
    (hU : U ≤ 3*C₁*A^4*S) (hV₀ : 0 ≤ V) (hV : V ≤ 2*C₂*A^3*S) :
    2*(U + (2*a*C*tail + a^2*V + tail^2)) ≤
      2*(3*C₁+(2*I*G+2*C₂+G^2)) * A^5*S := by
  have hs' : 0 < S := zero_lt_one.trans_le hS
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have h45 : A^4 ≤ A^5 := pow_le_pow_right₀ hA (by decide)
  have hU' : U ≤ 3*C₁*A^5*S := hU.trans (by gcongr)
  have hCT : 2*a*C*tail ≤ 2*I*G*A^5*S := by
    calc
      _ ≤ 2*A*(I*A*S)*(G*A^2) := by gcongr
      _ = 2*I*G*A^4*S := by ring
      _ ≤ _ := by gcongr
  have hVT : a^2*V ≤ 2*C₂*A^5*S := by
    calc
      _ ≤ A^2*(2*C₂*A^3*S) := by gcongr
      _ = _ := by ring
  have hTT : tail^2 ≤ G^2*A^5*S := by
    calc
      _ ≤ (G*A^2)^2 := by gcongr
      _ = G^2*A^4 * 1 := by ring
      _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_left (add_le_add hU'
    (add_le_add (add_le_add hCT hVT) hTT)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

/-- At the critical scale it suffices to supply arithmetic bounds.
There are no hypotheses on sampled values or variances. -/
theorem critical_grid {ψ : ℝ → ℝ} {L M : ℝ}
    (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ) (hL : 0 ≤ L)
    (hn : ∀ t, 0 ≤ ψ t) (ht : ∀ t, ψ t ≠ 0 → 0 < t ∧ t ≤ L) (hm : ∀ t, ψ t ≤ M) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {D : ℕ} [NeZero D] (s : Finset ℕ) (m : ℕ → ℕ) (B Z : ℕ) (x R T A : ℝ),
      1 < D → 0 < x → 0 < R → x / R ^ 2 ≤ 1 →
      (∀ E ∈ s, 0 < E) → (∀ E ∈ s, ((E : ℤ)-D).natAbs ≤ B) →
      let δ := x / R ^ 2
      let S := δ*T
      let P := ⌈S⌉₊
      1 ≤ S → 1 ≤ A → B/((D:ℝ)*δ) ≤ A/S →
      ⌈(P:ℝ)/δ⌉₊ * B ≤ Z → D+B ≤ Z → (peak Z : ℝ) ≤ A →
      (∑ b ∈ Icc 1 P, 1/(b:ℝ)) ≤ A → (∑ E ∈ s, (m E:ℝ)^2) ≤ A*T →
      (∑ j : ZMod D, (PartnerIncidence.smooth s m x R ψ D j.val -
        smoothMean s m x R (∫ z, ψ z) D)^2) / (D:ℝ) ≤ K * A^5 * S := by
  obtain ⟨C₁,C₂,h₁,h₂,H⟩ := coprime_grid hc hψ
  let I := ∫ t, ψ t
  let G := M*L+I
  have hi : 0 ≤ I := integral_nonneg hn
  have hm' := (hn 0).trans (hm 0)
  have hg : 0 ≤ G := add_nonneg (mul_nonneg hm' hL) hi
  refine ⟨2*(3*C₁+(2*I*G+2*C₂+G^2)),by positivity,?_⟩
  intro D _ s m B Z x R T A hD hx hR hs hpos he δ S P hS hA hb hz hu hpeak hh hmass
  have hδ : 0 < δ := by unfold δ; positivity
  have hs' : 0 < S := zero_lt_one.trans_le hS
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hT : 0 < T := pos_of_mul_pos_right hs' hδ.le
  have hp : S ≤ (P:ℝ) := Nat.le_ceil S
  have hP : 0 < P := Nat.cast_pos.mp (hs'.trans_le hp)
  have h₀ : 0 ≤ B/((D:ℝ)*δ) := by positivity
  have hsum := critical_sum hS (show P = ⌈S⌉₊ from rfl) hA h₀ hb hh
  have hscale : 1 + B/((D:ℝ)*δ) ≤ 2*A := by
    have he' : A/S ≤ A := div_le_self ha.le hS
    linarith only [hb,he',hA]
  have hpeak' : (peak (⌈(1:ℝ)/δ⌉₊ * B) : ℝ) ≤ A := by
    simpa only [Nat.cast_one] using (peak_cutoff hδ (show 1 ≤ P from hP) hz).trans hpeak
  obtain ⟨hτ,hcount,hfirst,hsecond⟩ := critical_counts s m hpos he hu hpeak hmass
  let C := mainTerm s D 1 δ ψ m
  let tail := G * δ / P * ∑ E ∈ s, (E.divisors.card : ℝ) * m E
  let U := C₁ * (peak Z : ℝ) * δ * (∑ b ∈ Icc 1 P, (1/(b:ℝ) + B/((D:ℝ)*δ))) *
    ∑ E ∈ s, (E.divisors.card : ℝ) * (m E : ℝ)^2
  let V := C₂ * (peak (⌈(1:ℝ)/δ⌉₊ * B) : ℝ) * δ * (1 + B/((D:ℝ)*δ)) *
    ∑ E ∈ s, (m E : ℝ)^2
  have hc₀ : 0 ≤ C := by
    change 0 ≤ δ / (↑(1:ℕ):ℝ) * I * ∑ E ∈ partners s D 1, (m E:ℝ)
    positivity
  have hc' : C ≤ I*A*S := by
    change δ / (↑(1:ℕ):ℝ) * I * (∑ E ∈ partners s D 1, (m E:ℝ)) ≤ _
    apply (mul_le_mul_of_nonneg_left hcount (by positivity)).trans_eq
    unfold S
    push_cast
    ring
  have ht₀ : 0 ≤ tail := mul_nonneg (div_nonneg (mul_nonneg hg hδ.le) (Nat.cast_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have htail : tail ≤ G*A^2 := by
    apply (mul_le_mul_of_nonneg_left hfirst
      (show 0 ≤ G * δ / P by positivity)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hP)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (show 0 ≤ G*A^2 by positivity))
    unfold S
    exact le_of_eq (by ring)
  have hU : U ≤ 3*C₁*A^4*S := by
    calc
      _ ≤ C₁ * A * δ * (3*A) * (A^2*T) := critical_product h₁.le (Nat.cast_nonneg _)
        hδ.le (sum_nonneg fun _ _ => add_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) h₀)
        (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hpeak hsum hsecond
      _ = _ := by unfold S; ring
  have hV₀ : 0 ≤ V :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h₂.le (Nat.cast_nonneg _)) hδ.le)
      (add_nonneg zero_le_one h₀)) (sum_nonneg fun _ _ => sq_nonneg _)
  have hV : V ≤ 2*C₂*A^3*S := by
    calc
      _ ≤ C₂ * A * δ * (2*A) * (A*T) := critical_product h₂.le (Nat.cast_nonneg _)
        hδ.le (add_nonneg zero_le_one h₀) (sum_nonneg fun _ _ => sq_nonneg _) hpeak' hscale hmass
      _ = _ := by unfold S; ring
  apply (H s m P B Z x R L M hD hP hx hR hs hpos he hz hL hn ht hm).trans
  exact critical_combine hS hA h₁ hi hg (Nat.cast_nonneg _) hτ hc₀ hc' ht₀ htail hU hV₀ hV

end GrossCrossings.Directional.PartnerPoisson
