import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! The alternating coboundary and the cochain prism on ordered lists of vertices. -/

namespace GrossCrossings.Directional.LensPrism32

variable {p : ℕ} {X Y : Type*}

/-- Alternating deletion of one vertex, including the empty list as a face. -/
def δ [NeZero p] (c : List X → ZMod p) (s : List X) : ZMod p :=
  match s with
  | [] => 0
  | x :: l => c l - δ (fun t => c (x :: t)) l

/-- Each summand repeats one vertex, using u up to it and v from it onwards. -/
def P [NeZero p] (u v : X → Y) (c : List Y → ZMod p) (s : List X) : ZMod p :=
  match s with
  | [] => 0
  | x :: l => c (u x :: v x :: l.map v) - P u v (fun t => c (u x :: t)) l

variable [NeZero p]

@[simp] theorem δ_nil (c : List X → ZMod p) : δ c [] = 0 := rfl

theorem δ_cons (c : List X → ZMod p) (x : X) (s : List X) :
    δ c (x :: s) = c s - δ (fun t => c (x :: t)) s := rfl

theorem δ_add (c d : List X → ZMod p) (s : List X) :
    δ (c + d) s = δ c s + δ d s := by
  induction s generalizing c d with
  | nil => simp
  | cons x s ih =>
    change c s + d s - δ ((fun t => c (x :: t)) + (fun t => d (x :: t))) s = _
    rw [ih, δ_cons, δ_cons]
    abel

theorem δ_sub (c d : List X → ZMod p) (s : List X) :
    δ (c - d) s = δ c s - δ d s := by
  induction s generalizing c d with
  | nil => simp
  | cons x s ih =>
    change c s - d s - δ ((fun t => c (x :: t)) - (fun t => d (x :: t))) s = _
    rw [ih, δ_cons, δ_cons]
    abel

@[simp] theorem δ_zero (s : List X) : δ (p := p) 0 s = 0 := by
  simpa using δ_sub (p := p) 0 0 s

theorem δ_neg (c : List X → ZMod p) (s : List X) : δ (-c) s = -δ c s := by
  simpa using δ_sub 0 c s

@[simp] theorem δ_δ (c : List X → ZMod p) (s : List X) : δ (δ c) s = 0 := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih =>
    change δ c s - δ (c - δ (fun t => c (x :: t))) s = 0
    rw [δ_sub, ih, sub_zero, sub_self]

/-- Pullback along a vertex map commutes with the coboundary. -/
theorem δ_map (f : X → Y) (c : List Y → ZMod p) (s : List X) :
    δ (fun t => c (t.map f)) s = δ c (s.map f) := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih =>
    rw [δ_cons, List.map_cons, δ_cons]
    exact congrArg (c (s.map f) - ·) (ih (fun t => c (f x :: t)))

variable (u v : X → Y)

@[simp] theorem P_nil (c : List Y → ZMod p) : P u v c [] = 0 := rfl

theorem P_cons (c : List Y → ZMod p) (x : X) (s : List X) :
    P u v c (x :: s) =
      c (u x :: v x :: s.map v) - P u v (fun t => c (u x :: t)) s := rfl

theorem P_add (c d : List Y → ZMod p) (s : List X) :
    P u v (c + d) s = P u v c s + P u v d s := by
  induction s generalizing c d with
  | nil => simp
  | cons x s ih =>
    change c (u x :: v x :: s.map v) + d (u x :: v x :: s.map v) -
      P u v ((fun t => c (u x :: t)) + (fun t => d (u x :: t))) s = _
    rw [ih, P_cons, P_cons]
    abel

theorem P_sub (c d : List Y → ZMod p) (s : List X) :
    P u v (c - d) s = P u v c s - P u v d s := by
  induction s generalizing c d with
  | nil => simp
  | cons x s ih =>
    change c (u x :: v x :: s.map v) - d (u x :: v x :: s.map v) -
      P u v ((fun t => c (u x :: t)) - (fun t => d (u x :: t))) s = _
    rw [ih, P_cons, P_cons]
    abel

@[simp] theorem P_zero (s : List X) : P (p := p) u v 0 s = 0 := by
  simpa using P_sub (p := p) u v 0 0 s

theorem P_neg (c : List Y → ZMod p) (s : List X) : P u v (-c) s = -P u v c s := by
  simpa using P_sub u v 0 c s

/-- The prism is a cochain homotopy from pullback by u to pullback by v. -/
theorem P_δ_add_δ_P (c : List Y → ZMod p) (s : List X) :
    P u v (δ c) s + δ (P u v c) s = c (s.map v) - c (s.map u) := by
  induction s generalizing c with
  | nil => simp
  | cons x s ih =>
    let d : List Y → ZMod p := fun t => c (u x :: t)
    let e : List Y → ZMod p := fun t => d (v x :: t)
    change c (v x :: s.map v) - (d (s.map v) - δ e (s.map v)) - P u v (c - δ d) s +
        (P u v c s - δ ((fun t : List X => e (t.map v)) - P u v d) s) =
      c (v x :: s.map v) - d (s.map u)
    rw [P_sub, δ_sub, δ_map, eq_sub_iff_add_eq.mpr (ih d)]
    abel

/-- Every prism list has one extra entry and uses only the two images of
the vertices of the original list. Repeated vertices are allowed. -/
theorem P_eq_zero (c : List Y → ZMod p) (s : List X)
    (h : ∀ t : List Y, t.length = s.length + 1 →
      (∀ y ∈ t, ∃ x ∈ s, y = u x ∨ y = v x) → c t = 0) :
    P u v c s = 0 := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih =>
    rw [P_cons]
    have hfirst : c (u x :: v x :: s.map v) = 0 := by
      refine h _ (by simp) ?_
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x, List.mem_cons_self, Or.inl rfl⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x, List.mem_cons_self, Or.inr rfl⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact ⟨z, List.mem_cons_of_mem x hz, Or.inr rfl⟩
    have hrest : P u v (fun t => c (u x :: t)) s = 0 := by
      refine ih _ ?_
      intro t ht hmem
      refine h (u x :: t) (by simp [ht]) ?_
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨x, List.mem_cons_self, Or.inl rfl⟩
      obtain ⟨z, hz, hzy⟩ := hmem y hy
      exact ⟨z, List.mem_cons_of_mem x hz, hzy⟩
    rw [hfirst, hrest, sub_self]

/-- The same local vanishing criterion in list inclusion notation. -/
theorem P_eq_zero_of_subset (c : List Y → ZMod p) (s : List X)
    (h : ∀ t : List Y, t.length = s.length + 1 →
      t ⊆ s.map u ++ s.map v → c t = 0) :
    P u v c s = 0 := by
  refine P_eq_zero u v c s (fun t ht hmem => h t ht ?_)
  intro y hy
  obtain ⟨x, hx, rfl | rfl⟩ := hmem y hy
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))

#print axioms δ_δ
#print axioms P_δ_add_δ_P
#print axioms P_eq_zero

end GrossCrossings.Directional.LensPrism32
