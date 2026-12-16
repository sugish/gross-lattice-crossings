import GrossCrossings.Directional.LongGapShift
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite counting of long prime gaps

This formalizes the finite step in Section 1 of `long-gap-centres.md`.
A prime in the input set can be moved a bounded distance to the start
of an interval without primes. Taking the last prime before that interval
produces a gap strictly longer than the interval. Counting the possible
offsets bounds both multiplicities. No estimate on prime density is used.
-/

namespace GrossCrossings.Directional.Gap

/-- The least prime strictly greater than r. -/
noncomputable def nextPrime (r : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (r+1))

theorem nextPrime_spec (r : ℕ) :
    IsLeast {t : ℕ | r < t ∧ t.Prime} (nextPrime r) := by
  refine ⟨Nat.find_spec (Nat.exists_infinite_primes (r+1)),?_⟩
  exact fun _ ht => Nat.find_min' (Nat.exists_infinite_primes (r+1)) ht

/-- When m ≥ 2 the following H integers are all composite. -/
def PrimeFreeAfter (m H : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ H → ¬ (m+i).Prime

/-- Prime left endpoints in a finite region. The gap is strictly longer than H. -/
noncomputable def gapCentres (I : Finset ℕ) (H : ℕ) : Finset ℕ :=
  I.filter fun r => r.Prime ∧ H < nextPrime r - r

/-- Possible starting integers of runs of H consecutive composites. -/
noncomputable def runStarts (I : Finset ℕ) (H : ℕ) : Finset ℕ := by
  classical
  exact I.filter fun m => 2 ≤ m ∧ PrimeFreeAfter m H

/-- The last prime up to m is at least the input prime q, and its
successor exceeds even the right endpoint m+H. -/
theorem last_prime_before_run {q m H : ℕ} (hq : q.Prime) (hqm : q ≤ m)
    (h : PrimeFreeAfter m H) :
    ∃ r : ℕ, q ≤ r ∧ r ≤ m ∧ r.Prime ∧
      (∀ t : ℕ, t.Prime → t ≤ m → t ≤ r) ∧ m+H < nextPrime r := by
  let F := (Finset.Iic m).filter Nat.Prime
  have hin : q ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hqm,hq⟩
  let r := F.max' ⟨q,hin⟩
  have hr : r ∈ F := Finset.max'_mem _ _
  obtain ⟨hrm,hrp⟩ := Finset.mem_filter.mp hr
  have hmax (t : ℕ) (ht : t.Prime) (htm : t ≤ m) : t ≤ r :=
    Finset.le_max' F _ (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr htm,ht⟩)
  refine ⟨r,hmax q hq hqm,Finset.mem_Iic.mp hrm,hrp,hmax,?_⟩
  obtain ⟨hlt,hprime⟩ := (nextPrime_spec r).1
  have hn : m < nextPrime r := lt_of_not_ge fun ht => not_le.mpr hlt (hmax _ hprime ht)
  by_contra! hbad
  exact h (nextPrime r - m) (by omega) (by omega) (by rwa [Nat.add_sub_of_le hn.le])

/-- Each selected endpoint has at most M+1 preimages. -/
theorem nearby_fibre {A : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (h : ∀ q ∈ A, q ≤ f q ∧ f q ≤ q+M) (r : ℕ) :
    (A.filter fun q => f q = r).card ≤ M+1 := by
  calc
    _ ≤ (Finset.Icc (r-M) r).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hA,he⟩ := Finset.mem_filter.mp hq
      have := h q hA
      exact Finset.mem_Icc.mpr (by omega)
    _ ≤ M+1 := by rw [Nat.card_Icc]; omega

/-- Uniform counting without selecting a canonical endpoint for each q.
Every q can be recovered from the pair (endpoint, offset). -/
theorem card_le_nearby {A B : Finset ℕ} {M : ℕ}
    (h : ∀ q ∈ A, ∃ r ∈ B, q ≤ r ∧ r ≤ q+M) :
    A.card ≤ B.card * (M+1) := by
  calc
    A.card ≤ ((B ×ˢ Finset.range (M+1)).image (fun t => t.1 - t.2)).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨r,hr,hlo,hhi⟩ := h q hq
      exact Finset.mem_image.mpr ⟨(r,r-q),
        Finset.mem_product.mpr ⟨hr,Finset.mem_range.mpr (by omega)⟩, by simp; omega⟩
    _ ≤ (B ×ˢ Finset.range (M+1)).card := Finset.card_image_le
    _ = B.card * (M+1) := by rw [Finset.card_product,Finset.card_range]

/-- The finite version of (2), valid for any two nested regions with
room for a forward shift by M. It counts both endpoints and run starts. -/
theorem count_of_runs {A I : Finset ℕ} {H M : ℕ}
    (hp : ∀ q ∈ A, Nat.Prime q)
    (hi : ∀ q ∈ A, ∀ m : ℕ, q ≤ m → m ≤ q+M → m ∈ I)
    (hrun : ∀ q ∈ A, ∃ m : ℕ, q ≤ m ∧ m ≤ q+M ∧ PrimeFreeAfter m H) :
    A.card ≤ (gapCentres I H).card * (M+1) ∧
    A.card ≤ (runStarts I H).card * (M+1) := by
  classical
  constructor
  · apply card_le_nearby
    intro q hq
    obtain ⟨m,hlo,hhi,hm⟩ := hrun q hq
    obtain ⟨r,hqr,hrm,hr,_,hn⟩ := last_prime_before_run (hp q hq) hlo hm
    have hmax := hrm.trans hhi
    exact ⟨r,Finset.mem_filter.mpr ⟨hi q hq r hqr hmax,hr,by omega⟩,hqr,hmax⟩
  · apply card_le_nearby
    intro q hq
    obtain ⟨m,hlo,hhi,hm⟩ := hrun q hq
    have h2 := (hp q hq).two_le.trans hlo
    exact ⟨m,Finset.mem_filter.mpr ⟨hi q hq m hlo hhi,h2,hm⟩,hlo,hhi⟩

/-- A finite residue cover suffices. The translated start is strictly
below q+Q, so the multiplicity bound is Q rather than Q+1. -/
theorem count_of_residue_cover {A I D : Finset ℕ} {H : ℕ} {a : ℕ → ℕ}
    (hp : ∀ q ∈ A, Nat.Prime q) (hd : ∀ l ∈ D, Nat.Prime l)
    (hsmall : ∀ q ∈ A, ∀ l ∈ D, l ≤ q)
    (hi : ∀ q ∈ A, ∀ m : ℕ, q ≤ m → m < q + ∏ l ∈ D, l → m ∈ I)
    (hc : ∀ i : ℕ, 1 ≤ i → i ≤ H → ∃ l ∈ D, i ≡ a l [MOD l]) :
    A.card ≤ (gapCentres I H).card * (∏ l ∈ D, l) ∧
    A.card ≤ (runStarts I H).card * (∏ l ∈ D, l) := by
  let Q := ∏ l ∈ D, l
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun l hl => (hd l hl).ne_zero)
  have hI : ∀ q ∈ A, ∀ m : ℕ, q ≤ m → m ≤ q+(Q-1) → m ∈ I := by
    intro q hq m hm hM
    apply hi q hq m hm
    change m < q + Q
    omega
  have hr : ∀ q ∈ A, ∃ m : ℕ, q ≤ m ∧ m ≤ q+(Q-1) ∧ PrimeFreeAfter m H := by
    intro q hq
    obtain ⟨m,hlo,hhi,hm⟩ := covered_shift hd (hsmall q hq) hc
    change m < q + Q at hhi
    exact ⟨m,hlo,by omega,hm⟩
  have h := count_of_runs hp hI hr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Q)] at h
  exact h

end GrossCrossings.Directional.Gap
