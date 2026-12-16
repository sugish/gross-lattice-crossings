import GrossCrossings.Directional.EdgeVolume

/-!
# The two markings, the two mechanisms and the normalized gap

In the linear simplex with unit threshold let T = E - As - Bt - Ll.
The normalized gap is 1 - min(Mv,D(T-v)). Requiring a gap at most x
translates the v interval and replaces the height E by E x. Its two
parts still have relative lengths 5/13 and 8/13.

The two markings are separated by t = 3s. On either side, translating
one inner integral reduces the problem to the unmarked slab with one
weight changed. This gives the four joint volume ratios directly.
All results refer to the linearized region. Passage from lattice pairs
to this region is a separate argument.
-/

namespace GrossCrossings.Directional.Edge
noncomputable section

/-- The sectors for the second and the third distinct norms, with
their common boundary included on both sides. -/
theorem mark_lines (a b : ℝ) :
    (b ≤ a/2 ↔ (1/3)*t a b ≤ s a b) ∧
    (a/2 ≤ b ↔ 3*s a b ≤ t a b) := by
  unfold t s
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- The intervals for the two mechanisms with normalized gap at most
x. For 0 ≤ x ≤ 1 their union lies in the original interval [0,T]. -/
theorem gap_split (V T x : ℝ) :
    let v₀ := (1-x)/M
    let J := T - E*(1-x)
    (1 - min (M*V) (D*(T-V)) ≤ x ∧ M*V ≤ D*(T-V) ↔
      v₀ ≤ V ∧ V ≤ v₀ + (5/13)*J) ∧
    (1 - min (M*V) (D*(T-V)) ≤ x ∧ D*(T-V) ≤ M*V ↔
      v₀ + (5/13)*J ≤ V ∧ V ≤ v₀ + J) := by
  have h : (1-x)/M + (5/13)*(T - E*(1-x)) = (5/13)*T := by
    rw [E_eq]
    ring
  have h' : (1-x)/M + (T - E*(1-x)) = T - (1-x)/D := by
    rw [E]
    ring
  have hi : 1 - min (M*V) (D*(T-V)) ≤ x ↔
      (1-x)/M ≤ V ∧ V ≤ (1-x)/M + (T - E*(1-x)) := by
    rw [sub_le_comm, le_min_iff, mul_comm M, mul_comm D,
      ← div_le_iff₀ M_pos, ← div_le_iff₀ D_pos, h', le_sub_comm]
  have hr : D*(T-V) ≤ M*V ↔ (5/13)*T ≤ V := by
    have hw := width_split (-V) (-T)
    constructor
    · intro hv
      have := hw.mp (by linarith only [hv])
      linarith
    intro hv
    have := hw.mpr (by linarith only [hv])
    linarith
  dsimp only
  rw [hi, width_split, hr]
  constructor
  · constructor
    · rintro ⟨⟨hl,_⟩,hu⟩
      exact ⟨hl,h.symm ▸ hu⟩
    rintro ⟨hl,hu⟩
    exact ⟨⟨hl,by linarith only [hl,hu]⟩,hu.trans_eq h⟩
  constructor
  · rintro ⟨⟨_,hu⟩,hl⟩
    exact ⟨h.trans_le hl,hu⟩
  rintro ⟨hl,hu⟩
  exact ⟨⟨by linarith only [hl,hu],hu⟩,h.symm.trans_le hl⟩

/-- The fiber is nonempty precisely up to height E x. This also
identifies the residual width in the sector integrals. -/
theorem gap_fiber (a b c S T l x : ℝ) :
    let W := E-a*S-b*T-c*l
    W-E*(1-x) = E*x-a*S-b*T-c*l ∧
    ((∃ V, 1 - min (M*V) (D*(W-V)) ≤ x) ↔ a*S+b*T+c*l ≤ E*x) := by
  dsimp only
  refine ⟨by ring,?_⟩
  constructor
  · rintro ⟨V,hV⟩
    obtain ⟨h₁,h₂⟩ := gap_split V (E-a*S-b*T-c*l) x
    rcases le_total (M*V) (D*(E-a*S-b*T-c*l-V)) with h|h
    · obtain ⟨hl,hu⟩ := h₁.mp ⟨hV,h⟩
      linarith only [hl,hu]
    obtain ⟨hl,hu⟩ := h₂.mp ⟨hV,h⟩
    linarith only [hl,hu]
  intro h
  refine ⟨(1-x)/M,?_⟩
  exact ((gap_split _ _ _).1.mpr ⟨le_rfl,by linarith only [h]⟩).1

/-- The outer variable is S and the other shape coordinate lies
above the line of slope m. The innermost integral covers a prescribed
fraction [u,w] of the translated v interval. -/
def sector (a b c m H v₀ u w : ℝ) : ℝ :=
  ∫ S in (0:ℝ)..H/(a+b*m),
    ∫ T in m*S..(H-a*S)/b,
      ∫ l in (0:ℝ)..(H-a*S-b*T)/c,
        ∫ _ in v₀ + u*(H-a*S-b*T-c*l)..v₀ + w*(H-a*S-b*T-c*l), (1:ℝ)

/-- Translate T by m S and v by the shift v₀. -/
theorem sector_slab {b : ℝ} (hb : 0 < b) (a c m H v₀ u w : ℝ) :
    sector a b c m H v₀ u w = slab (a+b*m) b c H u w := by
  unfold sector slab
  have hv (Y : ℝ) :
      (∫ _ in v₀ + u*Y..v₀ + w*Y, (1:ℝ)) = ∫ _ in u*Y..w*Y, (1:ℝ) := by
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
    congr 1
    ring
  simp_rw [hv]
  apply intervalIntegral.integral_congr
  intro S _
  let F (Y : ℝ) := ∫ l in (0:ℝ)..Y/c, ∫ _ in u*(Y-c*l)..w*(Y-c*l), (1:ℝ)
  change (∫ T in m*S..(H-a*S)/b, F (H-a*S-b*T)) =
    ∫ T in (0:ℝ)..(H-(a+b*m)*S)/b, F (H-(a+b*m)*S-b*T)
  have h := intervalIntegral.integral_comp_add_left
    (a:=0) (b:=(H-(a+b*m)*S)/b) (fun T => F (H-a*S-b*T)) (m*S)
  rw [add_zero, show m*S + (H-(a+b*m)*S)/b = (H-a*S)/b by
    field_simp
    ring] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro T _
  show F (H-a*S-b*(m*S+T)) = F (H-(a+b*m)*S-b*T)
  congr 1
  ring

/-- Mark n=0, the second norm. Integrate t first as the outer
coordinate and then s starting at t/3. -/
def second (z x u w : ℝ) : ℝ :=
  sector (B z) (A z) (L z) (1/3) (E*x) ((1-x)/M) u w

/-- Mark n=-1, the third norm. Integrate s as the outer coordinate
and then t starting at 3s. -/
def third (z x u w : ℝ) : ℝ :=
  sector (A z) (B z) (L z) 3 (E*x) ((1-x)/M) u w

def total (z : ℝ) : ℝ := slab (A z) (B z) (L z) E 0 1

theorem total_pos {z : ℝ} (hz : 0 < z) : 0 < total z := by
  obtain ⟨he,ha,hb,hc⟩ := weights_pos hz
  rw [total,slab_eval ha hb hc,sub_zero]
  positivity

/-- For 0 ≤ x ≤ 1 and 0 ≤ u ≤ w ≤ 1 these are the joint
fractions of the full volume. Oriented integration gives the same
algebraic identities without the bounds on x,u,w. -/
theorem mark_fractions {z : ℝ} (hz : 0 < z) (x u w : ℝ) :
    second z x u w / total z = (16/23)*(w-u)*x^4 ∧
    third z x u w / total z = (7/23)*(w-u)*x^4 := by
  obtain ⟨_,ha,hb,hc⟩ := weights_pos hz
  have h₀ : 0 < B z + A z * (1/3) := by positivity
  have h₁ : 0 < A z + B z * 3 := by positivity
  have e₀ : B z / (B z + A z * (1/3)) = 16/23 := by
    rw [div_eq_iff h₀.ne', A, B]
    ring
  have e₁ : A z / (A z + B z * 3) = 7/23 := by
    rw [div_eq_iff h₁.ne', A, B]
    ring
  constructor
  · rw [div_eq_iff (total_pos hz).ne',second,sector_slab ha,slab_eval h₀ ha hc,
      total,slab_eval ha hb hc,← e₀]
    field_simp
    ring
  rw [div_eq_iff (total_pos hz).ne',third,sector_slab hb,slab_eval h₁ hb hc,
    total,slab_eval ha hb hc,← e₁]
  field_simp
  ring

theorem marking_marginals {z : ℝ} (hz : 0 < z) :
    second z 1 0 1 / total z = 16/23 ∧ third z 1 0 1 / total z = 7/23 := by
  simpa using mark_fractions hz 1 0 1

/-- Rows are second and third norm. Within each row the first entry
corresponds to Mv ≤ D(T-v) and the second to the reverse inequality. -/
theorem joint_table {z : ℝ} (hz : 0 < z) (x : ℝ) :
    second z x 0 (5/13) / total z = 80/299*x^4 ∧
    second z x (5/13) 1 / total z = 128/299*x^4 ∧
    third z x 0 (5/13) / total z = 35/299*x^4 ∧
    third z x (5/13) 1 / total z = 56/299*x^4 := by
  obtain ⟨h₀,h₂⟩ := mark_fractions hz x 0 (5/13)
  obtain ⟨h₁,h₃⟩ := mark_fractions hz x (5/13) 1
  rw [h₀,h₁,h₂,h₃]
  norm_num

end
end GrossCrossings.Directional.Edge
