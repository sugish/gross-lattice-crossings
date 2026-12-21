import LawAP
import LawResidues
import LawBranch
import LawWeak
import LawWitness

/-!
# Density of the arithmetic sign test

At each fixed real cutoff only one finite modulus is used. The input
concerns natural density among primes in the invertible residue classes
of that modulus. The signs at 7 select the two distinct strict cutoffs.
-/

noncomputable section
namespace LowerLaw
open Filter Topology
open scoped Classical

def accepted (x : ℝ) (p : ℕ) : Prop :=
  p % 24 = 1 ∧ (∀ q ∈ fixed, q ≠ 7 → positive (p : ℤ) q) ∧
    ¬ ∃ q, small x (positive (p : ℤ)) q

def coordinates (x : ℝ) : Finset ℕ := fixed ∪ cut x true ∪ cut x false

theorem fixed_subset (x : ℝ) : fixed ⊆ coordinates x :=
  fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem cut_subset (x : ℝ) (b : Bool) : cut x b ⊆ coordinates x := by
  cases b
  · exact fun _ h => Finset.mem_union_right _ h
  · exact fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)

theorem coordinates_good {x : ℝ} (hx : 20 < x) :
    ∀ q ∈ coordinates x, Nat.Prime q ∧ 5 ≤ q := by
  have hfix : ∀ q ∈ fixed, Nat.Prime q ∧ 5 ≤ q := by decide +kernel
  have hc (b : Bool) (q : ℕ) (h : q ∈ cut x b) : q.Prime ∧ 5 ≤ q :=
    ⟨((mem_cut hx).mp h).1, (cut_ge hx h).1⟩
  intro q h
  simp only [coordinates, Finset.mem_union] at h
  rcases h with (h|h)|h
  · exact hfix q h
  · exact hc true q h
  · exact hc false q h

/-- Truncating the signs to the relevant finite set cannot change
whether the combination of tests succeeds. -/
theorem survive_iff_accepted {x : ℝ} (hx : 20 < x)
    (p : ℕ) (a : (ZMod 24)ˣ) (ha : a.val = p) (e : ℕ → Bool)
    (he : ∀ q ∈ coordinates x, e q = true ↔ positive (p : ℤ) q) :
    survive x a e ↔ accepted x p := by
  have ha' : a = 1 ↔ p % 24 = 1 := by
    rw [Units.ext_iff, ha, Units.val_one, ← (ZMod.val_injective 24).eq_iff,
      ZMod.val_natCast, ZMod.val_one_eq_one_mod]
  have h7 := he 7 (fixed_subset x (show 7 ∈ fixed by decide))
  have hsmall (q : ℕ) :
      small x (fun r => e r = true) q ↔ small x (positive (p : ℤ)) q := by
    rw [small_iff_cut hx]
    have hcut := mem_cut (b := e 7) (q := q) hx
    rw [h7] at hcut
    constructor
    · rintro ⟨hc,hpos⟩
      obtain ⟨hp,hs⟩ := hcut.mp hc
      exact ⟨hp, (he q (cut_subset x _ hc)).mp hpos, hs⟩
    · rintro ⟨hp,hpos,hs⟩
      have hc := hcut.mpr ⟨hp,hs⟩
      exact ⟨hc, (he q (cut_subset x _ hc)).mpr hpos⟩
  rw [survive, accepted, ha', exists_congr hsmall]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall_congr' fun q => forall_congr' fun hq =>
    forall_congr' fun _ => he q (fixed_subset x hq)

theorem pulled_accepted_iff {x : ℝ} (hx : 20 < x)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q) (hsub : coordinates x ⊆ Q)
    (u : (ZMod (24 * ∏ q ∈ Q, q))ˣ)
    (p : ℕ) (hu : u.val = p) :
    pulled Q hQ (survive x) u ↔ accepted x p := by
  let a := (unitCRT Q hQ u).1
  let e := fun q : ℕ => decide (q ∈ Q ∧ positive (p : ℤ) q)
  have ha : a.val = p := unitCRT_fst Q hQ u p hu
  have he : ∀ q ∈ Q, e q = true ↔ positive (p : ℤ) q := by
    intro q hq
    simp [e, hq]
  have hout : ∀ q, q ∉ Q → e q = false := by
    intro q hq
    simp [e, hq]
  exact (pulled_iff Q hQ (survive x) u p hu a ha e he hout).trans
    (survive_iff_accepted hx p a ha e (fun q hq => he q (hsub hq)))

/-- The single-modulus version at a fixed cutoff. -/
theorem density_of_one (x : ℝ) (hx : 20 < x)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q) (hsub : coordinates x ⊆ Q)
    [NeZero (24 * ∏ q ∈ Q, q)]
    (h : APUniform (24 * ∏ q ∈ Q, q)) :
    Tendsto (primeDensity (accepted x)) atTop
      (𝓝 (GrossCrossings.Directional.Tail.mass x)) := by
  have ht := apDensity_of_uniform h (pulled Q hQ (survive x))
  rw [pull_prob, sample_survive x hx Q ((fixed_subset x).trans hsub)
      (fun b => (cut_subset x b).trans hsub)] at ht
  refine primeDensity_congr (A := onUnits (pulled Q hQ (survive x))) ?_ ht
  filter_upwards [eventually_gt_atTop (24 * ∏ q ∈ Q, q)] with p hp
  intro hprime
  constructor
  · rintro ⟨u,hu,htest⟩
    exact (pulled_accepted_iff hx hQ hsub u p hu.symm).mp htest
  · intro htest
    have hcop := hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (modulus_pos Q hQ) hp)
    let u := ZMod.unitOfCoprime p hcop
    exact ⟨u, rfl, (pulled_accepted_iff hx hQ hsub u p rfl).mpr htest⟩

/-- No uniform error bound in the modulus is required. -/
theorem density_of_uniform (x : ℝ) (hx : 20 < x)
    (h : ∀ m : ℕ, ∀ [NeZero m], APUniform m) :
    Tendsto (primeDensity (accepted x)) atTop
      (𝓝 (GrossCrossings.Directional.Tail.mass x)) := by
  let : NeZero (24 * ∏ q ∈ coordinates x, q) := ⟨(modulus_pos _ (coordinates_good hx)).ne'⟩
  exact density_of_one x hx (coordinates x) (coordinates_good hx) (Finset.Subset.refl _) (h _)

end LowerLaw
end

#print axioms LowerLaw.coordinates_good
#print axioms LowerLaw.survive_iff_accepted
#print axioms LowerLaw.pulled_accepted_iff
#print axioms LowerLaw.density_of_one
#print axioms LowerLaw.density_of_uniform
