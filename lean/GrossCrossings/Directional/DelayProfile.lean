import GrossCrossings.Directional.DelayOpt

/-!
# The two slopes of the optimized profile

At fixed positive z on the j = 1 branch, the balanced value y obeys
z y² = y + z³. Factoring the difference of two such identities gives
the right slope at the switch. Its absolute value is 7/19 times the
left slope. The arithmetic existence of suitable planes near either
neighboring prime is a separate question.
-/

open Filter Topology Real
namespace GrossCrossings.Directional.DelayOpt
noncomputable section

def pivot : ℝ := C/M
def curve (z : ℝ) : ℝ := (1 + √(1+4*z^4))/(2*z)
def profile (z : ℝ) : ℝ := min (z*M) (curve z)

variable {z a b : ℝ}

private theorem m_facts : 3*M^2 = 16 ∧ 2 < M ∧ M < 5/2 := by
  have hp : 0 < M := by unfold M; positivity
  have hm : 3*M^2 = 16 := by
    unfold M
    rw [div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  exact ⟨hm,by nlinarith only [hm,hp],by nlinarith only [hm,hp]⟩

private theorem c_sq : 13*C^2 = 16*M := by
  unfold C M
  rw [sq_sqrt (by positivity)]
  ring

private theorem c_pos : 0 < C := by unfold C; positivity
private theorem m_pos : 0 < M := by unfold M; positivity
private theorem pivot_pos : 0 < pivot := div_pos c_pos m_pos

private theorem pivot_mul : pivot*M = C := div_mul_cancel₀ _ m_pos.ne'

private theorem pivot_sq : 13*pivot^2 = 3*M := by
  have h : C^2 = pivot^2*M^2 := by rw [← mul_pow,pivot_mul]
  linarith only [h,c_sq,congrArg (fun x : ℝ => pivot^2*x) m_facts.1]

private theorem curve_pos (hz : 0 < z) : 0 < curve z := by unfold curve; positivity

private theorem curve_eq (hz : 0 < z) : z*curve z^2 = curve z + z^3 := by
  unfold curve
  field_simp
  linarith only [sq_sqrt (by positivity : 0 ≤ 1+z^4*4)]

private theorem curve_gt (hz : 0 < z) : 1 < z*curve z := by
  apply lt_of_mul_lt_mul_right _ (curve_pos hz).le
  linarith only [curve_eq hz, pow_pos hz 3]

private theorem balance (hz : 0 < z) : curve z = 1/z + z/(curve z/z) := by
  have hc := curve_pos hz
  field_simp
  linarith only [curve_eq hz]

private theorem comparison (hz : 0 < z) (ha : 0 < a) :
    z*a ≤ curve z ↔ z^2*(a^2-1) ≤ a := by
  have ht : 0 < z*(z*a+curve z)-1 := by
    linarith only [curve_gt hz,mul_pos hz (mul_pos hz ha)]
  have he : (z*a-curve z)*(z*(z*a+curve z)-1) = z*(z^2*(a^2-1)-a) := by
    linarith only [curve_eq hz]
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hz
    linarith only [he,mul_le_mul_of_nonneg_right h ht.le]
  · intro h
    apply le_of_mul_le_mul_right _ ht
    linarith only [he,mul_le_mul_of_nonneg_left h hz.le]

private theorem reverse_comparison (hz : 0 < z) (ha : 0 < a)
    (he : a ≤ z^2*(a^2-1)) : curve z ≤ z*a := by
  have ht : 0 < z*(z*a+curve z)-1 := by
    linarith only [curve_gt hz,mul_pos hz (mul_pos hz ha)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [curve_eq hz,mul_le_mul_of_nonneg_left he hz.le]

/-- On this branch the largest possible height at a fixed scale cannot
exceed the profile. -/
theorem profile_upper (hf : Feasible a b 1 z) : envelope a b 1 z ≤ profile z := by
  have hz := hf.scale
  have ha := hf.pos
  have hb := lt_of_lt_of_le ha hf.ordered
  unfold envelope profile
  rw [sqrt_one,div_one,mul_one]
  apply le_min
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hf.hermite hz.le)
  rcases le_total (z*a) (curve z) with h | h
  · exact (min_le_left _ _).trans h
  have hc : curve z/z ≤ b :=
    ((div_le_iff₀ hz).mpr (by rw [mul_comm];exact h : curve z ≤ a*z)).trans hf.ordered
  have hpos := div_pos (curve_pos hz) hz
  exact (min_le_right _ _).trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_left hz.le hpos hc)).trans (balance hz).ge)

/-- The continuous model attains this value on an interval containing
the switch. Both shape variables are set to the same optimum. -/
theorem profile_attained (hz : 0 < z) (hs : 3*z^2 ≤ 2) :
    ∃ a, Feasible a a 1 z ∧ envelope a a 1 z = profile z := by
  let a := min M (curve z/z)
  have h₂ : 2 ≤ a := by
    apply le_min m_facts.2.1.le _
    rw [le_div_iff₀ hz,mul_comm]
    exact (comparison hz (by norm_num : (0:ℝ) < 2)).mpr (by linarith only [hs])
  have ha : 0 < a := by linarith only [h₂]
  have hf : Feasible a a 1 z := by
    refine ⟨ha,le_rfl,?_,min_le_left _ _,le_rfl,hz,?_⟩
    · nlinarith only [h₂]
    · rw [sqrt_one,mul_one]
      exact hs.trans h₂
  refine ⟨a,hf,le_antisymm (profile_upper hf) ?_⟩
  unfold envelope
  rw [sqrt_one,div_one,mul_one]
  apply le_min
  · dsimp only [a,profile]
    rw [mul_min_of_nonneg _ _ hz.le,mul_div_cancel₀ _ hz.ne']
  · exact (min_le_right _ _).trans ((balance hz).le.trans
      (add_le_add le_rfl (div_le_div_of_nonneg_left hz.le ha (min_le_right _ _))))

theorem profile_left (hz : 0 < z) (h : z ≤ pivot) : profile z = z*M := by
  apply min_eq_left
  apply (comparison hz m_pos).mpr
  linarith only [pow_le_pow_left₀ hz.le h 2,pivot_sq,congrArg (fun x : ℝ => z^2*x) m_facts.1]

theorem profile_right (h : pivot ≤ z) : profile z = curve z := by
  apply min_eq_right
  apply reverse_comparison (pivot_pos.trans_le h) m_pos
  linarith only [pow_le_pow_left₀ pivot_pos.le h 2,pivot_sq,
    congrArg (fun x : ℝ => z^2*x) m_facts.1]

theorem profile_center : profile pivot = C :=
  (profile_left pivot_pos le_rfl).trans pivot_mul


private theorem curve_center : curve pivot = C :=
  (profile_right le_rfl).symm.trans profile_center

private theorem secant (hz : 0 < z) :
    (C-curve z)*(z*(curve z+C)-1) =
    (z-pivot)*(C^2-(z^2+z*pivot+pivot^2)) := by
  have h := curve_eq pivot_pos
  rw [curve_center] at h
  linarith only [curve_eq hz,h]

private theorem slope_den : pivot*(curve pivot+C)-1 = 19/13 := by
  rw [curve_center]
  apply mul_right_cancel₀ m_pos.ne'
  linarith only [c_sq,congrArg (fun x : ℝ => x*C) pivot_mul]

/-- Loss per unit distance from the left. -/
theorem left_slope :
    Tendsto (fun z : ℝ => (C-profile z)/(pivot-z)) (𝓝[<] pivot) (𝓝 M) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pivot_pos)]
    with z (h : z < pivot) (hz : 0 < z)
  rw [profile_left hz h.le]
  exact (div_eq_of_eq_mul (sub_pos.mpr h).ne' (by linarith only [pivot_mul])).symm

/-- Loss per unit distance from the right. -/
theorem right_slope :
    Tendsto (fun z : ℝ => (C-profile z)/(z-pivot)) (𝓝[>] pivot) (𝓝 (7*M/19)) := by
  let g := fun z : ℝ => (C^2-(z^2+z*pivot+pivot^2))/(z*(curve z+C)-1)
  have hg : ContinuousAt g pivot := by
    apply ContinuousAt.div
    · fun_prop
    · unfold curve
      have hp := pivot_pos
      fun_prop (disch := positivity)
    · rw [slope_den]
      norm_num
  have he : g pivot = 7*M/19 := by
    dsimp only [g]
    rw [slope_den]
    linarith only [pivot_sq,c_sq]
  have hgl : Tendsto g (𝓝[>] pivot) (𝓝 (7*M/19)) := by
    rw [← he]
    exact hg.continuousWithinAt
  apply hgl.congr'
  filter_upwards [self_mem_nhdsWithin] with z (h : pivot < z)
  have hz := pivot_pos.trans h
  have h₁ : 0 < z*(curve z+C)-1 := by
    linarith only [curve_gt hz,mul_pos hz c_pos]
  rw [profile_right h.le]
  exact ((div_eq_div_iff (sub_pos.mpr h).ne' h₁.ne').mpr
    (by linarith only [secant hz])).symm

end
end GrossCrossings.Directional.DelayOpt
