import GrossCrossings.Directional.LensPrism30
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
Flag cochain operations for a three-cycle. Labels need only shift on
nonempty lists. Invariance and the cocycle condition are used only in the
degree under consideration. The map on vertices need not be invertible.
-/

namespace GrossCrossings.Directional.LensFlag30

abbrev Cochain (X : Type*) := List X → ZMod 3
variable {X : Type*}

open LensPrism30 (δ)

def Shift (L : Cochain X) (g : X → X) (a : ZMod 3) : Prop :=
  ∀ s : List X, s ≠ [] → L (s.map g) = L s + a

def Inv (b : Cochain X) (g : X → X) (n : ℕ) : Prop :=
  ∀ s : List X, s.length = n → b (s.map g) = b s

def Closed (b : Cochain X) (n : ℕ) : Prop :=
  ∀ s : List X, s.length = n + 1 → δ b s = 0

def b0 : Cochain X := fun _ => 1

def u (L b : Cochain X) : Cochain X := fun s => L s * b s

private def q (x : ZMod 3) : ZMod 3 := x * (x - 1) / 2
private def t (x : ZMod 3) : ZMod 3 := x * (x + 1) / 2

def v (L b : Cochain X) : Cochain X := fun s => q (L s) * b s
def odd (L b : Cochain X) : Cochain X := δ (u L b)
def w (L b : Cochain X) : Cochain X :=
  fun s => L s * δ (v L b) s - t (L s) * odd L b s
def even (L b : Cochain X) : Cochain X := δ (w L b)

def N (g : X → X) (c : Cochain X) (s : List X) : ZMod 3 :=
  c s + c (s.map g) + c ((s.map g).map g)

private theorem q_add (x a : ZMod 3) : q (x + a) = q x + a * x + q a := by
  have h : (2 : ZMod 3) ≠ 0 := by decide
  unfold q
  apply (div_eq_iff h).2
  rw [add_mul _ _ 2, add_mul _ _ 2, div_mul_cancel₀ _ h, div_mul_cancel₀ _ h]
  ring

private theorem t_add (x a : ZMod 3) : t (x + a) = t x + a * (x + a) - q a := by
  have h : (2 : ZMod 3) ≠ 0 := by decide
  unfold t q
  apply (div_eq_iff h).2
  rw [sub_mul _ _ 2, add_mul _ _ 2, div_mul_cancel₀ _ h, div_mul_cancel₀ _ h]
  ring

private theorem δ_twice (f : Cochain X) (s : List X) : δ (δ f) s = 0 :=
  LensPrism30.δ_δ _ _

/-- Local naturality with two correction terms on faces. -/
private theorem δ_map (g : X → X) (s : List X) (f h b c : Cochain X)
    (a d : ZMod 3)
    (hf : ∀ l : List X, l.length + 1 = s.length →
      f (l.map g) = h l + a * b l + d * c l) :
    δ f (s.map g) = δ h s + a * δ b s + d * δ c s := by
  induction s generalizing f h b c with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons, LensPrism30.δ_cons]
    rw [hf s rfl, ih (fun l => f (g x :: l)) (fun l => h (x :: l))
      (fun l => b (x :: l)) (fun l => c (x :: l)) (by
        intro l hl
        exact hf (x :: l) (congrArg Nat.succ hl))]
    ring

theorem b0_inv (g : X → X) (n : ℕ) : Inv b0 g n := by
  intro s _
  rfl

theorem b0_closed : Closed (b0 (X := X)) 1 := by
  rintro (_ | ⟨x, _ | ⟨y, _ | ⟨z, s⟩⟩⟩) hs <;> simp [LensPrism30.δ_cons, b0] at *

theorem odd_closed (L b : Cochain X) (n : ℕ) : Closed (odd L b) n :=
  fun s _ => δ_twice (u L b) s

theorem even_closed (L b : Cochain X) (n : ℕ) : Closed (even L b) n :=
  fun s _ => δ_twice (w L b) s

variable {L b : Cochain X} {g : X → X} {a : ZMod 3} {n : ℕ}

private theorem nonempty_of_length {s : List X} (hn : 0 < n) (hs : s.length = n) :
    s ≠ [] := by
  rintro rfl
  exact (Nat.ne_of_gt hn) hs.symm

private theorem u_map (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (s : List X) (hs : s.length = n) :
    u L b (s.map g) = u L b s + a * b s := by
  unfold u
  rw [hL s (nonempty_of_length hn hs), hb s hs, add_mul]

private theorem v_map (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (s : List X) (hs : s.length = n) :
    v L b (s.map g) = v L b s + a * u L b s + q a * b s := by
  unfold v u
  rw [hL s (nonempty_of_length hn hs), hb s hs, q_add]
  ring

theorem odd_inv (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n) (hc : Closed b n) :
    Inv (odd L b) g (n + 1) := by
  intro s hs
  unfold odd
  rw [δ_map g s (u L b) (u L b) b b a 0 (by
    intro l hl
    rw [u_map hn hL hb l (Nat.succ.inj (hl.trans hs)), zero_mul, add_zero]),
    hc s hs]
  ring

private theorem δv_map (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (hc : Closed b n) (s : List X) (hs : s.length = n + 1) :
    δ (v L b) (s.map g) = δ (v L b) s + a * odd L b s := by
  unfold odd
  rw [δ_map g s (v L b) (v L b) (u L b) b a (q a) (by
    intro l hl
    exact v_map hn hL hb l (Nat.succ.inj (hl.trans hs))), hc s hs, mul_zero, add_zero]

private theorem w_map (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (hc : Closed b n) (s : List X) (hs : s.length = n + 1) :
    w L b (s.map g) = w L b s + a * δ (v L b) s + q a * odd L b s := by
  unfold w
  rw [hL s (nonempty_of_length (Nat.succ_pos n) hs), δv_map hn hL hb hc s hs,
    odd_inv hn hL hb hc s hs, t_add]
  ring

theorem even_inv (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n) (hc : Closed b n) :
    Inv (even L b) g (n + 2) := by
  intro s hs
  unfold even
  rw [δ_map g s (w L b) (w L b) (δ (v L b)) (odd L b) a (q a) (by
    intro l hl
    exact w_map hn hL hb hc l (Nat.succ.inj (hl.trans hs))),
    δ_twice, odd_closed L b (n + 1) s hs]
  ring

theorem u_add (hn : 0 < n) (hL : Shift L g 1) (hb : Inv b g n)
    (s : List X) (hs : s.length = n) : u L b (s.map g) - u L b s = b s := by
  rw [u_map hn hL hb s hs, one_mul, add_sub_cancel_left]

theorem u_sub (hn : 0 < n) (hL : Shift L g (-1)) (hb : Inv b g n)
    (s : List X) (hs : s.length = n) : u L b (s.map g) - u L b s = -b s := by
  rw [u_map hn hL hb s hs, neg_one_mul, add_sub_cancel_left]

theorem N_u (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (s : List X) (hs : s.length = n) : N g (u L b) s = 0 := by
  unfold N
  rw [u_map hn hL hb (s.map g) (by simpa using hs), u_map hn hL hb s hs, hb s hs]
  calc
    _ = 3 * (u L b s + a * b s) := by ring
    _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]

theorem N_w (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (hc : Closed b n) (ha : a * a = 1) (s : List X) (hs : s.length = n + 1) :
    N g (w L b) s = odd L b s := by
  unfold N
  rw [w_map hn hL hb hc (s.map g) (by simpa using hs), w_map hn hL hb hc s hs,
    δv_map hn hL hb hc s hs, odd_inv hn hL hb hc s hs]
  calc
    _ = 3 * (w L b s + a * δ (v L b) s + q a * odd L b s) + a * a * odd L b s := by ring
    _ = _ := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add, ha, one_mul]

end GrossCrossings.Directional.LensFlag30
