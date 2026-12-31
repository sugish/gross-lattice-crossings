import GrossCrossings.Directional.LensRep33
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # One step of the complex Clifford construction for cyclic characters -/

noncomputable section

namespace GrossCrossings.Directional.LensClifford33

open LensSphere31 LensRep33
open scoped ComplexConjugate

variable {I J : Type}

/-- The second summand acquires one copy of the scalar character. -/
def twist (a : I → ℕ) (b : J → ℕ) : I ⊕ J → ℕ :=
  Sum.elim a (fun j => b j + 1)

/-- Both composites of these equivariant linear maps act by the same scalar.
The scalar may vanish at intermediate steps. -/
def Pair (p : ℕ) [NeZero p] (a : I → ℕ) (b : J → ℕ) (r : S p → ℂ) : Prop :=
  ∃ (U : S p → ((I → ℂ) →ₗ[ℂ] (J → ℂ))) (V : S p → ((J → ℂ) →ₗ[ℂ] (I → ℂ))),
    Continuous (fun t : S p × (I → ℂ) => U t.1 t.2) ∧
    Continuous (fun t : S p × (J → ℂ) => V t.1 t.2) ∧
    (∀ (w : C p) x v, U (w • x) (act a (w.val : ℂ) v) = act b (w.val : ℂ) (U x v)) ∧
    (∀ (w : C p) x v, V (w • x) (act b (w.val : ℂ) v) = act a (w.val : ℂ) (V x v)) ∧
    (∀ x v, V x (U x v) = r x • v) ∧ ∀ x v, U x (V x v) = r x • v

private def block (U : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (V : (J → ℂ) →ₗ[ℂ] (I → ℂ))
    (z : ℂ) : ((I ⊕ J) → ℂ) →ₗ[ℂ] ((J ⊕ I) → ℂ) where
  toFun v := Sum.elim (U (v ∘ Sum.inl) + conj z • (v ∘ Sum.inr))
    (z • (v ∘ Sum.inl) - V (v ∘ Sum.inr))
  map_add' v t := by
    have hl : (v + t) ∘ Sum.inl = v ∘ Sum.inl + t ∘ Sum.inl := rfl
    have hr : (v + t) ∘ Sum.inr = v ∘ Sum.inr + t ∘ Sum.inr := rfl
    funext k
    cases k <;> simp only [hl, hr, map_add, smul_add, Pi.add_apply, Pi.sub_apply,
      Sum.elim_inl, Sum.elim_inr] <;> abel
  map_smul' c v := by
    have hl : (c • v) ∘ Sum.inl = c • (v ∘ Sum.inl) := rfl
    have hr : (c • v) ∘ Sum.inr = c • (v ∘ Sum.inr) := rfl
    funext k
    cases k <;> simp only [RingHom.id_apply, hl, hr, map_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr] <;> ring

private theorem block_comp (U : (I → ℂ) →ₗ[ℂ] (J → ℂ)) (V : (J → ℂ) →ₗ[ℂ] (I → ℂ))
    (r z : ℂ) (hU : ∀ s, V (U s) = r • s) (hV : ∀ t, U (V t) = r • t)
    (v : (I ⊕ J) → ℂ) :
    block V U z (block U V z v) = (r + (‖z‖ : ℂ) ^ 2) • v := by
  let s := v ∘ Sum.inl
  let t := v ∘ Sum.inr
  funext k
  cases k with
  | inl i =>
    change (V (U s + conj z • t) + conj z • (z • s - V t)) i =
      ((r + (‖z‖ : ℂ) ^ 2) • s) i
    rw [map_add, map_smul, hU, smul_sub, ← mul_smul, Complex.conj_mul', add_smul]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  | inr j =>
    change (z • (U s + conj z • t) - U (z • s - V t)) j =
      ((r + (‖z‖ : ℂ) ^ 2) • t) j
    rw [smul_add, map_sub, map_smul, hV, ← mul_smul, Complex.mul_conj', add_smul]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel

variable {p : ℕ} [NeZero p] {a : I → ℕ} {b : J → ℕ} {r : S p → ℂ}
variable {U : S p → ((I → ℂ) →ₗ[ℂ] (J → ℂ))} {V : S p → ((J → ℂ) →ₗ[ℂ] (I → ℂ))}

omit [NeZero p] in
private theorem continuous_block (i : Fin p)
    (hU : Continuous (fun t : S p × (I → ℂ) => U t.1 t.2))
    (hV : Continuous (fun t : S p × (J → ℂ) => V t.1 t.2)) :
    Continuous (fun t : S p × ((I ⊕ J) → ℂ) =>
      block (U t.1) (V t.1) (t.1.val i) t.2) := by
  have hl : Continuous (fun t : S p × ((I ⊕ J) → ℂ) => t.2 ∘ Sum.inl) :=
    continuous_pi fun _ => (continuous_apply _).comp continuous_snd
  have hr : Continuous (fun t : S p × ((I ⊕ J) → ℂ) => t.2 ∘ Sum.inr) :=
    continuous_pi fun _ => (continuous_apply _).comp continuous_snd
  have hz : Continuous (fun t : S p × ((I ⊕ J) → ℂ) => t.1.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin p => ℂ) i).comp
      (continuous_subtype_val.comp continuous_fst)
  have hu := hU.comp (continuous_fst.prodMk hl)
  have hv := hV.comp (continuous_fst.prodMk hr)
  apply continuous_pi
  rintro (j | k)
  · exact (continuous_apply j).comp (hu.add (hz.star.smul hr))
  · exact (continuous_apply k).comp ((hz.smul hl).sub hv)

private theorem equiv_block (i : Fin p)
    (hU : ∀ (w : C p) x v, U (w • x) (act a (w.val : ℂ) v) = act b (w.val : ℂ) (U x v))
    (hV : ∀ (w : C p) x v, V (w • x) (act b (w.val : ℂ) v) = act a (w.val : ℂ) (V x v))
    (w : C p) (x : S p) (v : (I ⊕ J) → ℂ) :
    block (U (w • x)) (V (w • x)) ((w • x).val i) (act (twist a b) (w.val : ℂ) v) =
      act (twist b a) (w.val : ℂ) (block (U x) (V x) (x.val i) v) := by
  let s := v ∘ Sum.inl
  let t := v ∘ Sum.inr
  let z := x.val i
  let d : ℂ := w.val
  have hd : conj d * d = 1 := by
    rw [Complex.conj_mul', show ‖d‖ = 1 from norm_scalar w]
    simp
  have hr : act (twist a b) d v ∘ Sum.inr = d • act b d t := by
    funext j
    change d ^ (b j + 1) * t j = d * (d ^ b j * t j)
    rw [pow_succ]
    ring
  funext k
  cases k with
  | inl j =>
    change U (w • x) (act a (w.val : ℂ) s) j + conj (d * z) * (d ^ (b j + 1) * t j) =
      d ^ b j * (U x s j + conj z * t j)
    rw [hU, map_mul, pow_succ]
    change d ^ b j * U x s j + conj d * conj z * (d ^ b j * d * t j) = _
    rw [show conj d * conj z * (d ^ b j * d * t j) =
      (conj d * d) * (d ^ b j * (conj z * t j)) by ring, hd]
    ring
  | inr l =>
    change d * z * (d ^ a l * s l) - V (w • x) (act (twist a b) d v ∘ Sum.inr) l =
      d ^ (a l + 1) * (z * s l - V x t l)
    rw [hr, map_smul, hV, pow_succ]
    change d * z * (d ^ a l * s l) - d * (d ^ a l * V x t l) = _
    ring

/-- Adjoining the coordinate indexed by `i` adds its squared norm to
both composites, with a shift of one in the weights of the second summands. -/
theorem step (h : Pair p a b r) (i : Fin p) :
    Pair p (twist a b) (twist b a) (fun x => r x + (‖(x : E p) i‖ : ℂ) ^ 2) := by
  obtain ⟨U, V, hU, hV, eU, eV, hVU, hUV⟩ := h
  exact ⟨fun x => block (U x) (V x) (x.val i), fun x => block (V x) (U x) (x.val i),
    continuous_block i hU hV, continuous_block i hV hU,
    equiv_block i eU eV, equiv_block i eV eU,
    fun x => block_comp (U x) (V x) (r x) (x.val i) (hVU x) (hUV x),
    fun x => block_comp (V x) (U x) (r x) (x.val i) (hUV x) (hVU x)⟩

#print axioms step

end GrossCrossings.Directional.LensClifford33
