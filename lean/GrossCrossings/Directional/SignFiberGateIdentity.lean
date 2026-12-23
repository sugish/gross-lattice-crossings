import GrossCrossings.Directional.SignFiberGateSplit
import GrossCrossings.Directional.SignFiberDyadicCut
import GrossCrossings.Directional.SignFiberPrime

/-!
# Identifying the two events in a restricted layer

For odd orders, the free coordinates are exactly the vanishing second
residues. With the first sign pinned, the count on the primitive grid agrees
pointwise with the disk count in the cusp chart. Both tests use the same
primitive input, including at the equality threshold.
-/

namespace GrossCrossings.Directional.SignFiberGateIdentity

open Finset SignFiberGrid SignFiberIndependence SignFiberPrime SignFiberDiskEvent

noncomputable section

/-- At odd order the only vertical coordinate killed by two is zero. -/
theorem free_iff_zero {ι : Type*} (N : ι → ℕ) (i : ι) (ho : Odd (N i))
    (q : Point (N i)) :
    q ∈ freeSigns (vertical N) i ↔ vertical N i q = 0 := by
  have hp : 0 < N i := by obtain ⟨k, hk⟩ := ho; omega
  have hc : (N i).Coprime 2 := (Nat.coprime_two_left.mpr ho).symm
  simp only [freeSigns, mem_filter, mem_univ, true_and]
  unfold vertical
  rw [multiple_zero hp, hc.dvd_mul_left]
  have h := multiple_zero hp q 1
  simpa using h.symm

/-- The free-sign pattern is the set of zero second residues on the grid. -/
theorem pattern_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) (ho : ∀ i, Odd (N i)) (x : ∀ i, Point (N i)) :
    pattern (freeSigns (vertical N)) x = univ.filter fun i => (x i).val.2 = 0 := by
  ext i
  simp only [pattern, mem_filter, mem_univ, true_and, free_iff_zero N i (ho i)]
  have hlt : (x i).val.2 < N i :=
    mem_range.mp (mem_product.mp (mem_filter.mp (x i).property).1).2
  have h : vertical N i (x i) = 0 ↔ N i ∣ (x i).val.2 := by
    simpa [vertical] using (multiple_zero (Nat.zero_le _ |>.trans_lt hlt) (x i) 1)
  rw [h]
  exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd hlt, fun hz => hz.symm ▸ dvd_zero _⟩

/-- The count in the cusp chart with sign zero pinned. -/
theorem count_eq {m : ℕ} (N : Fin (m+1) → ℕ) (x : ∀ i, Point (N i)) (s β u t₁ t₂ : ℝ) :
    SignFiberGateSplit.Y N x 0 s β u t₁ t₂ =
      SignFiberDyadicCut.count (m := m) u (s, β, t₁, t₂,
        (fun i => a (x i)), (fun i => b (x i))) := by
  classical
  unfold SignFiberGateSplit.Y SignFiberDyadicCut.count
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro σ _
  rw [signedHit, signed_ite, signed_ite]
  rfl

/-- The joint event in the first odd prime model, averaged over the
primitive input in the same coordinates as the disk count. -/
theorem layer_eq {m : ℕ} (s β u t₁ t₂ : ℝ) (n k : ℕ) :
    SignFiberGateSplit.layer (O (m+1)) 0 s β u t₁ t₂ n k =
      uniform (fun x : ∀ i, Point (O (m+1) i) =>
        if (univ.filter fun i => (x i).val.2 = 0).card = k ∧
          n ≤ SignFiberDyadicCut.count (m := m) u (s, β, t₁, t₂,
            (fun i => a (x i)), (fun i => b (x i)))
        then 1 else 0) := by
  unfold SignFiberGateSplit.layer
  congr 1
  funext x
  rw [pattern_eq _ O_odd, count_eq]

end
end GrossCrossings.Directional.SignFiberGateIdentity
