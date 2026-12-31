import GrossCrossings.Directional.LensLocalSlot40
import GrossCrossings.Directional.LensLocalAdd40
import GrossCrossings.Directional.LensLocalNorth40
import GrossCrossings.Directional.LensLocalSym40
import GrossCrossings.Directional.LensArity40

/-!
# Assembling the face product from local inputs

Representatives are required only on the sublevels of their own slots.
In particular no additive structure in the small rank on all of Z is used.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRecipes40

open LensSphere31 LensPoleClass38 LensDescent39 LensLocalPath40 LensLocalSlot40
open LensSupport38 LensNormalize39

variable {p q r t d w : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}
  {A : Type}

/-- Data about the individual maps, restricted to one diagonal.
The domains are closed sublevels. The codomain of the product is not
part of the input. -/
structure Chart (A : Type) (r t d w : ℕ)
    (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) where
  dims : Z → Fin t → ℕ × ℕ
  small : ∀ z, (∑ i, dim dims i z) ≤ t*d+w
  closed : ∀ i k, IsClosed {z | dim dims i z ≤ k}
  fixed : ∀ a b z i, dim dims i (act hs a b z) = dim dims i z
  rep : Fin t → A → (Z → E r × ℝ) → Prop
  exists_rep : ∀ i a, ∃ f, rep i a f
  cont : ∀ i a f, rep i a f → ContinuousOn f {z | dim dims i z ≤ d+w+1}
  unit : ∀ i a f, rep i a f → ∀ z, dim dims i z ≤ d+w+1 → normSq (f z) = 1
  low : ∀ i a f, rep i a f → ∀ z, dim dims i z < d → f z = (0,-1)
  equiv : ∀ i a f, rep i a f → ∀ u v z, dim dims i z ≤ d+w+1 →
    f (act hs u v z) = (((u⁻¹*v).val : ℂ) • (f z).1, (f z).2)

namespace Chart

variable (C : Chart A r t d w hs)
  {x : Fin t → A} {f : Fin t → Z → E r × ℝ}

/-- A single-slot spelling of the representative conditions. -/
def Valid (x : Fin t → A) (f : Fin t → Z → E r × ℝ) := ∀ i, C.rep i (x i) (f i)

def choose (x : Fin t → A) (i : Fin t) := (C.exists_rep i (x i)).choose

theorem valid (x : Fin t → A) : C.Valid x (C.choose x) :=
  fun i => (C.exists_rep i (x i)).choose_spec

theorem bound (z : Z) :
    (∑ i, dim C.dims i z) + d ≤ d+w+1 + ∑ _i : Fin t, d := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hh := C.small z
  omega

theorem cond (hf : C.Valid x f) :
    Conditions (dim C.dims) (d+w+1) f (fun _ => d) where
  hc := C.closed
  hb z _ := C.bound z
  hf i := C.cont _ _ _ (hf i)
  hu i := C.unit _ _ _ (hf i)
  hl i := C.low _ _ _ (hf i)

def eval (hf : C.Valid x f) : Sections p q (t*r) Z hs :=
  make hs (C.cond hf) C.fixed fun a b z i => C.equiv _ _ _ (hf i) a b z

def value (x : Fin t → A) : Classes p q (t*r) Z hs := LensDescent39.mk (C.eval (C.valid x))

/-- Each matching global extension in the distinguished tuple can be a
different representative of north. -/
theorem north_value (a : A)
    (ext : ∀ i, ∃ s : Sections p q r Z hs, LensDescent39.mk s = north r hs ∧
      ∀ z, dim C.dims i z ≤ d+w+1 → s.val z = C.choose (fun _ => a) i z) :
    C.value (fun _ => a) = north (t*r) hs := by
  choose s hv he using ext
  exact LensLocalNorth40.north_eq (dim C.dims) (by omega : d ≤ d+w+1) C.bound
    (C.choose (fun _ => a)) (C.cond (C.valid (fun _ => a))).hl s he hv _ (fun _ => rfl)

def Independent : Prop :=
  ∀ {x f} (hf : C.Valid x f), LensDescent39.mk (C.eval hf) = C.value x

def Wedges [AddCommGroup A] : Prop :=
  ∀ i u v, ∃ f g h, C.rep i u f ∧ C.rep i v g ∧ C.rep i (u+v) h ∧
    ∀ z, dim C.dims i z ≤ d+w+1 →
      (f z = (0,-1) ∨ g z = (0,-1)) ∧ h z = f z + g z + (0,1)

theorem update (x : Fin t → A) (i : Fin t) {a : A} {u : Z → E r × ℝ}
    (h : C.rep i a u) :
    C.Valid (Function.update x i a) (Function.update (C.choose x) i u) := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using h
  · rw [Function.update_of_ne hj,Function.update_of_ne hj]
    exact C.valid x j

theorem add [AddCommGroup A] (hc : IsClosed Z) (hq : q < t*r) (hi : C.Independent)
    (hw : C.Wedges) (x : Fin t → A) (i : Fin t) (a b : A) :
    letI := LensBorsuk39.addition hc hq hs
    C.value (Function.update x i (a+b)) =
      C.value (Function.update x i a) + C.value (Function.update x i b) := by
  obtain ⟨f,g,h,hf,hg,hh,he⟩ := hw i a b
  have F := C.update x i hf
  have G := C.update x i hg
  have H := C.update x i hh
  rw [← hi H, ← hi F, ← hi G]
  apply LensLocalAdd40.add hc hq _ _ _ (dim C.dims) (d+w+1)
    (Function.update (C.choose x) i f) (Function.update (C.choose x) i g)
    (Function.update (C.choose x) i h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (C.cond F).hu (C.cond G).hu i
  · intro z hz
    simpa only [Function.update_self] using (he z hz).1
  · intro z hz
    simpa only [Function.update_self] using (he z hz).2
  · intro z j hj _
    simp only [Function.update_of_ne hj, and_self]

/-- For each permutation one may select matching representatives on
both sides. The independent choices defining value need not match. -/
def Swaps : Prop :=
  ∀ x (σ : Equiv.Perm (Fin t)), ∃ f g, ∃ hf : C.Valid (x ∘ σ) f, ∃ hg : C.Valid x g,
    LensLocalSym40.Connected (t := t) (n := r) (C.eval hf) (C.eval hg)

theorem symmetric (hi : C.Independent) (h : C.Swaps)
    (x : Fin t → A) (σ : Equiv.Perm (Fin t)) :
    C.value (x ∘ σ) = C.value x := by
  obtain ⟨_,_,hf,hg,hp⟩ := h x σ
  exact (hi hf).symm.trans (hp.eq.trans (hi hg))

theorem presents (hi : C.Independent) (hf : C.Valid x f) :
    Presents C.dims (d+w+1) f (C.value x) :=
  ⟨_, C.cond hf, C.fixed, fun a b z i => C.equiv _ _ _ (hf i) a b z, hi hf⟩

end Chart

#print axioms Chart.north_value
#print axioms Chart.add
#print axioms Chart.symmetric
end GrossCrossings.Directional.LensRecipes40
