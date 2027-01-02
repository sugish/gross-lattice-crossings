import GrossCrossings.Directional.LensDual46Span
import Mathlib.RingTheory.Localization.Defs

/-! # The localized presentation

The generators of the presentation have integer coefficients. For
an integral vector, the span test is unchanged on passage to the
localization of the integers at p. -/

namespace GrossCrossings.Directional.LensDual46

open LensTail46 Submodule

variable {p d : ℕ}

noncomputable section

/-- The denominators in the localization of the integers at p. -/
def denom (hp : p.Prime) : Submonoid ℤ where
  carrier := {a | ¬ (p : ℤ) ∣ a}
  one_mem' := (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  mul_mem' ha hb h := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim ha hb

abbrev Loc (hp : p.Prime) := Localization (denom hp)

def liftVec (R : Type*) [CommRing R] [Algebra ℤ R] (f : Vec d) : Fin (d+1) → R :=
  fun i => algebraMap ℤ R (f i)

private theorem clear_span {ι R : Type*} [CommRing R] [Algebra ℤ R] (M : Submonoid ℤ)
    [IsLocalization M R] (G : ι → Vec d)
    {x : Fin (d+1) → R}
    (h : x ∈ span R (Set.range (fun j => liftVec R (G j)))) :
    ∃ a : M, ∃ f ∈ span ℤ (Set.range G),
      ∀ i, algebraMap ℤ R a.val * x i = algebraMap ℤ R (f i) := by
  induction h using span_induction with
  | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact ⟨1, G j, subset_span ⟨j,rfl⟩, fun i => by simp [liftVec]⟩
  | zero => exact ⟨1, 0, zero_mem _, fun i => by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨a, f, hf, hfx⟩ := hx
      obtain ⟨b, g, hg, hgy⟩ := hy
      refine ⟨a*b, b.val • f + a.val • g,
        add_mem (smul_mem _ _ hf) (smul_mem _ _ hg), ?_⟩
      intro i
      simp only [Submonoid.coe_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
      rw [← hfx, ← hgy]
      ring
  | smul c x _ hx =>
      obtain ⟨a, f, hf, hfx⟩ := hx
      obtain ⟨⟨b,m⟩, hb⟩ := IsLocalization.surj M c
      change c * algebraMap ℤ R m.val = algebraMap ℤ R b at hb
      refine ⟨a*m, b • f, smul_mem _ _ hf, ?_⟩
      intro i
      simp only [Submonoid.coe_mul, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [← hfx, ← hb]
      ring

private theorem lift_span {ι : Type*} (R : Type*) [CommRing R] [Algebra ℤ R] (G : ι → Vec d)
    {f : Vec d} (h : f ∈ span ℤ (Set.range G)) :
    liftVec R f ∈ span R (Set.range (fun j => liftVec R (G j))) := by
  induction h using span_induction with
  | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact subset_span ⟨j,rfl⟩
  | zero =>
      rw [show liftVec R (0 : Vec d) = 0 by ext i; simp [liftVec]]
      exact zero_mem _
  | add f g _ _ hf hg =>
      rw [show liftVec R (f+g) = liftVec R f + liftVec R g by ext i; simp [liftVec]]
      exact add_mem hf hg
  | smul c f _ hf =>
      rw [show liftVec R (c • f) = algebraMap ℤ R c • liftVec R f by
        ext i
        simp only [liftVec, Pi.smul_apply, smul_eq_mul, map_mul]]
      exact smul_mem _ _ hf

/-- Testing a class with integral coordinates in the p-local presentation
is equivalent to using all the original relations over the integers. -/
theorem local_iff_integral (hp : p.Prime) (f : Vec d) :
    liftVec (Loc hp) f ∈
      span (Loc hp) (Set.range (fun j => liftVec (Loc hp) (rel p d (U p) j))) ↔
    f ∈ span ℤ (Set.range (rel p d (U p))) := by
  refine ⟨?_, lift_span (Loc hp) (rel p d (U p))⟩
  intro h
  obtain ⟨a,g,hg,he⟩ := clear_span (denom hp) (rel p d (U p)) h
  have hreg : denom hp ≤ nonZeroDivisors ℤ :=
    le_nonZeroDivisors_of_noZeroDivisors (fun h0 => h0 (dvd_zero _))
  have heq : a.val • f = g := by
    funext i
    apply IsLocalization.injective (Loc hp) hreg
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    exact he i
  apply (saturated hp f a.val a.property).mp
  rw [heq]
  exact hg

theorem local_span_iff (hp : p.Prime) (f : Vec d) :
    liftVec (Loc hp) f ∈
      span (Loc hp) (Set.range (fun j => liftVec (Loc hp) (rel p d (U p) j))) ↔
    ∀ i : Fin (d+1), (p : ℤ)^(min (i.val/(p*(p-1))) ((d-i.val)/(p-1))+1) ∣ phi p i f := by
  rw [local_iff_integral hp f, mem_span_iff hp.one_lt f]

theorem not_local_span_iff (hp : p.Prime) (f : Vec d) :
    liftVec (Loc hp) f ∉
      span (Loc hp) (Set.range (fun j => liftVec (Loc hp) (rel p d (U p) j))) ↔
    ∃ i : Fin (d+1), ¬ (p : ℤ)^(min (i.val/(p*(p-1))) ((d-i.val)/(p-1))+1) ∣ phi p i f := by
  rw [local_iff_integral hp f, not_mem_span_iff hp.one_lt f]

#print axioms local_iff_integral
#print axioms local_span_iff
#print axioms not_local_span_iff

end

end GrossCrossings.Directional.LensDual46
