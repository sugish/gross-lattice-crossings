import GrossCrossings.Directional.LensCarry32
import GrossCrossings.Directional.LensPrism32
import Mathlib.Tactic.Ring

/-!
Flag cochains with cyclic labels. The shift law only concerns nonempty lists.
Each invariance or cocycle hypothesis is local to the indicated degree.
-/

namespace GrossCrossings.Directional.LensFlag32

open LensPrism32 (δ)

abbrev Cochain (p : ℕ) (X : Type*) := List X → ZMod p

variable {p : ℕ} [NeZero p] {X : Type*}

def Shift (L : Cochain p X) (g : X → X) (a : ZMod p) : Prop :=
  ∀ s : List X, s ≠ [] → L (s.map g) = L s + a

def Inv (b : Cochain p X) (g : X → X) (n : ℕ) : Prop :=
  ∀ s : List X, s.length = n → b (s.map g) = b s

def Closed (b : Cochain p X) (n : ℕ) : Prop :=
  ∀ s : List X, s.length = n + 1 → δ b s = 0

def b0 : Cochain p X := fun _ => 1

def u (L b : Cochain p X) : Cochain p X := fun s => L s * b s

def odd (L b : Cochain p X) : Cochain p X := δ (u L b)

def w (L b : Cochain p X) : Cochain p X :=
  fun s => δ (fun t => LensCarry32.c (L s) (L t) * b t) s

def even (L b : Cochain p X) : Cochain p X := δ (w L b)

def N (g : X → X) (b : Cochain p X) (s : List X) : ZMod p :=
  ∑ r ∈ Finset.range p, b (s.map (g^[r]))

/-- Move the finite sum past the alternating coboundary. Only the values
on lists of the face length enter the right hand side. -/
private theorem δ_map_sum (I : Finset ℕ) (G : ℕ → X → X) (s : List X)
    (F : ℕ → Cochain p X) (h b : Cochain p X) (a : ZMod p)
    (hf : ∀ l : List X, l.length + 1 = s.length →
      (∑ r ∈ I, F r (l.map (G r))) = h l + a * b l) :
    (∑ r ∈ I, δ (F r) (s.map (G r))) = δ h s + a * δ b s := by
  induction s generalizing F h b with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons, LensPrism32.δ_cons, Finset.sum_sub_distrib]
    rw [hf s rfl, ih (fun r l => F r (G r x :: l)) (fun l => h (x :: l))
      (fun l => b (x :: l)) (by
        intro l hl
        exact hf (x :: l) (congrArg Nat.succ hl))]
    ring

private theorem δ_map (g : X → X) (s : List X) (f h b : Cochain p X) (a : ZMod p)
    (hf : ∀ l : List X, l.length + 1 = s.length →
      f (l.map g) = h l + a * b l) :
    δ f (s.map g) = δ h s + a * δ b s := by
  simpa only [Finset.sum_singleton] using
    δ_map_sum {0} (fun _ => g) s (fun _ => f) h b a (by
      simpa only [Finset.sum_singleton] using hf)

omit [NeZero p] in
theorem b0_inv (g : X → X) (n : ℕ) : Inv (b0 (p := p)) g n := by
  intro s _
  rfl

theorem b0_closed : Closed (b0 (p := p) (X := X)) 1 := by
  rintro (_ | ⟨x, _ | ⟨y, _ | ⟨z, s⟩⟩⟩) hs <;> simp [LensPrism32.δ_cons, b0] at *

theorem odd_closed (L b : Cochain p X) (n : ℕ) : Closed (odd L b) n :=
  fun s _ => LensPrism32.δ_δ (u L b) s

theorem even_closed (L b : Cochain p X) (n : ℕ) : Closed (even L b) n :=
  fun s _ => LensPrism32.δ_δ (w L b) s

variable {L b : Cochain p X} {g : X → X} {a : ZMod p} {n : ℕ}

private theorem nonempty_of_length {s : List X} (hn : 0 < n) (hs : s.length = n) :
    s ≠ [] := by
  rintro rfl
  exact (Nat.ne_of_gt hn) hs.symm

omit [NeZero p] in
private theorem u_map (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (s : List X) (hs : s.length = n) :
    u L b (s.map g) = u L b s + a * b s := by
  unfold u
  rw [hL s (nonempty_of_length hn hs), hb s hs, add_mul]

theorem odd_inv (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n) (hc : Closed b n) :
    Inv (odd L b) g (n + 1) := by
  intro s hs
  unfold odd
  rw [δ_map g s (u L b) (u L b) b a (fun l hl =>
    u_map hn hL hb l (Nat.succ.inj (hl.trans hs))), hc s hs, mul_zero, add_zero]

/-- Under translation the carry changes by a difference of vertex values.
The term constant on faces disappears because the input is closed. -/
private theorem w_map (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (hc : Closed b n) (f : ZMod p → ZMod p)
    (hf : ∀ x y, LensCarry32.c (x + a) (y + a) = LensCarry32.c x y + (f x - f y))
    (s : List X) (hs : s.length = n + 1) :
    w L b (s.map g) = w L b s + (-1) * δ (u (f ∘ L) b) s := by
  let h : Cochain p X := fun l => LensCarry32.c (L s) (L l) * b l
  unfold w
  rw [hL s (nonempty_of_length (Nat.succ_pos n) hs),
    δ_map g s (fun t => LensCarry32.c (L s + a) (L t) * b t)
      (h - u (f ∘ L) b) b (f (L s)) (by
        intro l hl
        have hl' := Nat.succ.inj (hl.trans hs)
        rw [hL l (nonempty_of_length hn hl'), hb l hl', hf]
        simp only [Pi.sub_apply, h, u, Function.comp_apply]
        ring),
    LensPrism32.δ_sub, hc s hs, mul_zero, add_zero, neg_one_mul, ← sub_eq_add_neg]

theorem even_inv (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n) (hc : Closed b n) :
    Inv (even L b) g (n + 2) := by
  obtain ⟨f, hf⟩ := LensCarry32.translate a
  intro s hs
  unfold even
  rw [δ_map g s (w L b) (w L b) (δ (u (f ∘ L) b)) (-1) (fun l hl =>
    w_map hn hL hb hc f hf l (Nat.succ.inj (hl.trans hs))),
    LensPrism32.δ_δ, mul_zero, add_zero]

section
omit [NeZero p]

theorem u_add (hn : 0 < n) (hL : Shift L g 1) (hb : Inv b g n)
    (s : List X) (hs : s.length = n) : u L b (s.map g) - u L b s = b s := by
  rw [u_map hn hL hb s hs, one_mul, add_sub_cancel_left]

theorem u_sub (hn : 0 < n) (hL : Shift L g (-1)) (hb : Inv b g n)
    (s : List X) (hs : s.length = n) : u L b (s.map g) - u L b s = -b s := by
  rw [u_map hn hL hb s hs, neg_one_mul, add_sub_cancel_left]

private theorem shift_iterate (hL : Shift L g a) (s : List X) (hs : s ≠ []) (r : ℕ) :
    L (s.map (g^[r])) = L s + (r : ZMod p) * a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ', ← List.map_map, hL _ (by simpa using hs), ih,
      Nat.cast_succ, add_mul, one_mul, add_assoc]

private theorem inv_iterate (hb : Inv b g n) (s : List X) (hs : s.length = n) (r : ℕ) :
    b (s.map (g^[r])) = b s := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ', ← List.map_map, hb _ (by simpa using hs), ih]

end

theorem N_u (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (ho : Odd p) (ha : a = 1 ∨ a = -1)
    (s : List X) (hs : s.length = n) : N g (u L b) s = 0 := by
  unfold N u
  simp_rw [shift_iterate hL s (nonempty_of_length hn hs), inv_iterate hb s hs]
  rw [← Finset.sum_mul, LensCarry32.norm_u _ _ ho ha, zero_mul]

theorem N_w (hn : 0 < n) (hL : Shift L g a) (hb : Inv b g n)
    (hc : Closed b n) (ha : a = 1 ∨ a = -1) (s : List X) (hs : s.length = n + 1) :
    N g (w L b) s = odd L b s := by
  let F : ℕ → Cochain p X := fun r t => LensCarry32.c (L (s.map (g^[r]))) (L t) * b t
  have hnorm := δ_map_sum (Finset.range p) (fun r => g^[r]) s F (u L b) b (-L s) (by
    intro l hl
    have hl' := Nat.succ.inj (hl.trans hs)
    unfold F
    simp_rw [shift_iterate hL s (nonempty_of_length (Nat.succ_pos n) hs),
      shift_iterate hL l (nonempty_of_length hn hl'), inv_iterate hb l hl']
    rw [← Finset.sum_mul, LensCarry32.norm_c _ _ _ ha]
    unfold u
    ring)
  rw [hc s hs, mul_zero, add_zero] at hnorm
  exact hnorm

end GrossCrossings.Directional.LensFlag32
