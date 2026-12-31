import GrossCrossings.Directional.LensFlatten40
import GrossCrossings.Directional.LensNormalize39

/-!
# A finite smash map on spheres with a distinguished height

The sum of the deficits from the north pole controls the output height.
Once that sum reaches two, the output is the south pole. There is no
positivity requirement on either the number or the size of the blocks.
-/

noncomputable section

namespace GrossCrossings.Directional.LensSmash40

open LensSphere31 LensFlatten40 LensNormalize39

variable {t n : ℕ}

def loss (x : Fin t → E n × ℝ) : ℝ := ∑ i, (1 - (x i).2)

def height (x : Fin t → E n × ℝ) : ℝ := max (-1) (1 - loss x)

def raw (x : Fin t → E n × ℝ) : E (t*n) × ℝ :=
  (max 0 (1 + height x) • flat (fun i => (x i).1), height x)

def smash (x : Fin t → E n × ℝ) : E (t*n) × ℝ := normalize (raw x)

variable {x : Fin t → E n × ℝ}

theorem le_loss (hx : ∀ i, normSq (x i) = 1) (i : Fin t) :
    1 - (x i).2 ≤ loss x := by
  unfold loss
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  have h := hx j
  unfold normSq at h
  nlinarith [sq_nonneg ‖(x j).1‖]

/-- At height zero the sum of the deficits is one, so all input heights
are nonnegative. If all vector coordinates also vanish, each height must
be one, contradicting that sum. -/
theorem raw_ne_zero (hx : ∀ i, normSq (x i) = 1) : raw x ≠ 0 := by
  intro he
  have hh : height x = 0 := congrArg Prod.snd he
  have hl : loss x = 1 := by
    unfold height at hh
    rcases max_choice (-1 : ℝ) (1 - loss x) with h | h <;> linarith
  have hv : flat (fun i => (x i).1) = 0 := by
    simpa [raw, hh] using congrArg Prod.fst he
  have htop (i : Fin t) : (x i).2 = 1 := by
    have hu := hx i
    rw [normSq, (flat_eq_zero_iff _).mp hv i, norm_zero] at hu
    nlinarith [le_loss hx i]
  have hzero : loss x = 0 := by simp [loss, htop]
  exact zero_ne_one (hzero.symm.trans hl)

theorem sphere (hx : ∀ i, normSq (x i) = 1) : normSq (smash x) = 1 :=
  normSq_normalize (raw_ne_zero hx)

theorem continuous_raw (t n : ℕ) : Continuous (raw (t := t) (n := n)) := by
  have hl : Continuous (loss (t := t) (n := n)) :=
    continuous_finsetSum _ fun i _ => continuous_const.sub (continuous_apply i).snd
  have hh : Continuous (height (t := t) (n := n)) :=
    continuous_const.max (continuous_const.sub hl)
  have hv : Continuous (fun x : Fin t → E n × ℝ => flat (fun i => (x i).1)) :=
    (continuous_flat t n).comp (continuous_pi fun i => (continuous_apply i).fst)
  exact ((continuous_const.max (continuous_const.add hh)).smul hv).prodMk hh

theorem continuous_smash {A : Type*} [TopologicalSpace A] {f : A → Fin t → E n × ℝ}
    (hf : Continuous f) (hu : ∀ a i, normSq (f a i) = 1) :
    Continuous (fun a => smash (f a)) :=
  continuous_normalize ((continuous_raw t n).comp hf) (fun a => raw_ne_zero (hu a))

theorem north (h : ∀ i, x i = (0, 1)) : smash x = (0, 1) := by
  have hh : height x = 1 := by norm_num [height, loss, h]
  have hv : flat (fun i => (x i).1) = 0 := (flat_eq_zero_iff _).mpr fun i => by simp [h]
  rw [smash, raw, hh, hv, smul_zero, normalize_of_unit]
  simp [normSq]

theorem south_of_loss (h : 2 ≤ loss x) : smash x = (0, -1) := by
  have hh : height x = -1 := max_eq_left (by linarith)
  rw [smash, raw, hh, add_neg_cancel, max_self, zero_smul, normalize_of_unit]
  simp [normSq]

theorem south (hx : ∀ i, normSq (x i) = 1) (i : Fin t) (h : x i = (0, -1)) :
    smash x = (0, -1) := by
  have hi := le_loss hx i
  rw [h] at hi
  apply south_of_loss
  norm_num at hi
  exact hi

theorem equiv {p : ℕ} [NeZero p] (c : C p) (x : Fin t → E n × ℝ) :
    smash (fun i => ((c.val : ℂ) • (x i).1, (x i).2)) =
      ((c.val : ℂ) • (smash x).1, (smash x).2) := by
  have he : raw (fun i => ((c.val : ℂ) • (x i).1, (x i).2)) =
      ((c.val : ℂ) • (raw x).1, (raw x).2) := by
    apply Prod.ext
    · simp only [raw, flat_smul]
      exact smul_comm _ _ _
    · rfl
  rw [smash, he, normalize_smul]
  rfl

theorem permute (σ : Equiv.Perm (Fin t)) (x : Fin t → E n × ℝ) :
    smash (x ∘ σ) = (perm n σ (smash x).1, (smash x).2) := by
  have hl : loss (x ∘ σ) = loss x := Equiv.sum_comp σ (fun i => 1 - (x i).2)
  have hh : height (x ∘ σ) = height x := by rw [height, hl, height]
  have hs (r : ℝ) (v : E (t*n)) : perm n σ (r • v) = r • perm n σ v :=
    map_smul ((perm n σ).toLinearEquiv.restrictScalars ℝ) r v
  have he : raw (x ∘ σ) = (perm n σ (raw x).1, (raw x).2) := by
    simp only [raw, hh, hs, perm_flat]
    rfl
  have hu : normSq (raw (x ∘ σ)) = normSq (raw x) := by
    rw [he]
    simp [normSq]
  simp only [smash, LensNormalize39.normalize, hu, Prod.smul_fst, Prod.smul_snd, hs]
  exact congrArg (fun z : E (t*n) × ℝ => (Real.sqrt (normSq (raw x)))⁻¹ • z) he

#print axioms raw_ne_zero
#print axioms sphere
#print axioms continuous_smash
#print axioms north
#print axioms south
#print axioms equiv
#print axioms permute

end GrossCrossings.Directional.LensSmash40
