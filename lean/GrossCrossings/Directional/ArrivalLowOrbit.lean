import GrossCrossings.Directional.ArrivalLowBlock

/-!
# The complete sum over singular primitive residue blocks

Scaling all three entries by a unit permutes the summation domain.
Thus a sum over all such blocks equals its average over unit scalings.
Each of the inner averages vanishes on a nonsquare modulus as soon as
the corresponding binary form represents a unit.
-/

namespace GrossCrossings.Directional.ArrivalLow

open Finset

noncomputable section

variable {d : ℕ}

def primitive (C : Block d) : Prop :=
  ∃ i j k : ZMod d, i*C.1 + j*C.2.1 + k*C.2.2 = 1

def scale (u : ZMod d) (C : Block d) : Block d :=
  (u*C.1,u*C.2.1,u*C.2.2)

private theorem scale_inv (u : (ZMod d)ˣ) (C : Block d) : scale ↑u⁻¹ (scale u C) = C := by
  simp [scale,← mul_assoc]

private theorem Q_scale (u : ZMod d) (C : Block d) (v : Pair d) :
    Q (scale u C) v = u * Q C v := by
  simp only [Q,scale]
  ring

variable [NeZero d]

def blocks (d : ℕ) [NeZero d] : Finset (Block d) := by
  classical
  exact univ.filter (fun C => singular C ∧ primitive C)

theorem mem_blocks (C : Block d) : C ∈ blocks d ↔ singular C ∧ primitive C := by
  simp [blocks]

private theorem scale_mem (u : (ZMod d)ˣ) (C : Block d) (h : C ∈ blocks d) :
    scale u C ∈ blocks d := by
  obtain ⟨hs,i,j,k,hk⟩ := (mem_blocks C).mp h
  apply (mem_blocks _).mpr
  constructor
  · unfold singular at hs
    simp only [singular,scale]
    linear_combination (↑u : ZMod d)^2 * hs
  · refine ⟨↑u⁻¹*i, ↑u⁻¹*j, ↑u⁻¹*k, ?_⟩
    change ↑u⁻¹*i*(↑u*C.1) + ↑u⁻¹*j*(↑u*C.2.1) + ↑u⁻¹*k*(↑u*C.2.2) = 1
    calc
      _ = (↑u⁻¹ * ↑u : ZMod d) * (i*C.1 + j*C.2.1 + k*C.2.2) := by ring
      _ = 1 := by rw [hk,Units.inv_mul,mul_one]

/-- Reindexing is valid without choosing representatives of unit orbits. -/
theorem unit_permutation {u : ZMod d} (hu : IsUnit u) (F : Block d → ℂ) :
    (∑ C ∈ blocks d, F (scale u C)) = ∑ C ∈ blocks d, F C := by
  obtain ⟨u,rfl⟩ := hu
  exact sum_nbij' (scale u) (scale ↑u⁻¹) (scale_mem u) (scale_mem u⁻¹)
    (fun C _ => scale_inv u C) (fun C _ => by simpa using scale_inv u⁻¹ C) (fun _ _ => rfl)

/-- General orbit cancellation, with the local unit-representation input explicit. -/
theorem complete_of_represents (hd : ¬ IsSquare d)
    {ψ : AddChar (ZMod d) ℂ} (hψ : ψ.IsPrimitive)
    (hrep : ∀ C ∈ blocks d, ∃ e : Pair d, IsUnit (Q C e)) :
    (∑ C ∈ blocks d, ∑ v : Pair d, ψ (Q C v)) = 0 := by
  let F (C : Block d) := ∑ v : Pair d, ψ (Q C v)
  let U := univ.filter (fun u : ZMod d => IsUnit u)
  have hU : U.Nonempty := ⟨1,by simp [U]⟩
  have hsum : (∑ u ∈ U, ∑ C ∈ blocks d, F (scale u C)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro C hc
    obtain ⟨e,he⟩ := hrep C hc
    have h := block_average hd hψ C ((mem_blocks C).mp hc).1 e he
    unfold U F
    rw [sum_filter]
    simp_rw [Q_scale]
    exact h
  have h' : (U.card : ℂ) * ∑ C ∈ blocks d, F C = 0 := by
    calc
      _ = ∑ _ ∈ U, ∑ C ∈ blocks d, F C := by rw [sum_const,nsmul_eq_mul]
      _ = 0 := (sum_congr rfl (fun u hu =>
        (unit_permutation (mem_filter.mp hu).2 F).symm)).trans hsum
  exact (mul_eq_zero.mp h').resolve_left (by exact_mod_cast (card_pos.mpr hU).ne')

end

end GrossCrossings.Directional.ArrivalLow
