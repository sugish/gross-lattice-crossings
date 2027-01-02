import GrossCrossings.Directional.LensPolyLift56
import GrossCrossings.Directional.LensPolyPack56
import GrossCrossings.Directional.LensPolyPower56
import GrossCrossings.Directional.LensPolyRange56
import GrossCrossings.Directional.LensPolyTimes56

/-!
# From the two polynomial identities to the entire coefficient system

Each input has a single integral representative for both tests. The
two lists are related only on indices below Q. Power rows with no
surviving outputs impose no conditions.
-/

namespace GrossCrossings.Directional.LensPoly56
open Polynomial LensAdvance54 LensRelative52 LensStop53

variable {p Q k : ℕ} {F : Polynomial ℤ} {f : ℕ → ℤ}

def Equations (p Q k : ℕ) (F : Polynomial ℤ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → Agrees Q (k-1+(p-1)*a) (power p Q k a F)
    (C (k.choose a : ZMod p) * times p a F)

private theorem at_row (h : Rel Q F f) (hp : Odd p) (hk : Q ≤ k)
    (a i : ℕ) (hm : 0 < (p-1)*a) (hi : i+(p-1)*a ≤ width Q k) :
    (power p Q k a F).coeff (Q-1-i) =
        (C (k.choose a : ZMod p) * times p a F).coeff (Q-1-i) ↔
    lhs p Q (Q-1-width Q k) f a i = (k.choose a : ZMod p) * rhs p f a i := by
  have ht : i+(p-1)*a < Q := by unfold width at hi; omega
  have hb : Q-1-width Q k = k-Q := by unfold width at hi ⊢; omega
  rw [hb, power_coeff h hp hk a i ht, coeff_C_mul, times_coeff h p a i ht, mul_left_comm
    (k.choose a : ZMod p)]
  exact (isUnit_one.neg.pow i).mul_right_inj

theorem equations_iff (h : Rel Q F f) (hp : p.Prime) (ho : Odd p)
    (hk : Q ≤ k) : Equations p Q k F ↔ Cartan p Q k f := by
  have hm (a : ℕ) (ha : 1 ≤ a) : 0 < (p-1)*a :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) ha
  constructor
  · intro eqn a i ha hi
    exact (at_row h ho hk a i (hm a ha) hi).mp
      ((range_iff Q k _ hk (hm a ha) _ _).mp (eqn a ha) i hi)
  · intro rows a ha
    refine (range_iff Q k _ hk (hm a ha) _ _).mpr fun i hi => ?_
    exact (at_row h ho hk a i (hm a ha) hi).mpr (rows a i ha hi)

theorem bridge (hp : p.Prime) (ho : Odd p) (hk : Q ≤ k) :
    (∃ F G : Polynomial ℤ, Agrees Q k (C (p:ℤ) * (X*F+G)) ((X+1)^k) ∧
      Equations p Q k F ∧ Equations p Q k G) ↔ System p Q k := by
  constructor
  · rintro ⟨F,G,hl,hf,hg⟩
    exact ⟨_,_, (equations_iff (rel_unpack Q F) hp ho hk).mp hf,
      (equations_iff (rel_unpack Q G) hp ho hk).mp hg,
      (mixed (rel_unpack Q F) (rel_unpack Q G) p hk).mp hl⟩
  · rintro ⟨f,g,hf,hg,hl⟩
    exact ⟨_,_, (mixed (rel_pack Q f) (rel_pack Q g) p hk).mpr hl,
      (equations_iff (rel_pack Q f) hp ho hk).mpr hf,
      (equations_iff (rel_pack Q g) hp ho hk).mpr hg⟩

#print axioms equations_iff
#print axioms bridge

end GrossCrossings.Directional.LensPoly56
