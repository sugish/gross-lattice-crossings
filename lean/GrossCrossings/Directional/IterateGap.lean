import GrossCrossings.Directional.GapParity

/-! Multiplicity parities at every fixed depth of arithmetic differencing.
The shifts in a list need not be distinct. This file uses no exponential sum
bound and does not formalize the surrounding analytic argument. -/
namespace GrossCrossings.Directional.IterateGap

variable {p : ℕ} [Fact p.Prime]

/-- Apply the differences from right to left. -/
def diff : List (ZMod p) → (ZMod p → ZMod 2) → ZMod p → ZMod 2
  | [], f => f
  | a :: l, f => fun x => diff l f (x + a) - diff l f x

/-- All translates in the expanded product, retaining every repetition. -/
def offsets : List (ZMod p) → List (ZMod p)
  | [] => [0]
  | a :: l => (offsets l).map (a + ·) ++ offsets l

theorem offsets_length (l : List (ZMod p)) : (offsets l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [offsets]
  | cons a l ih => simp [offsets, ih, pow_succ, mul_two]

private theorem sub₂ (u v : ZMod 2) : u - v = u + v := by
  have neg : -v = v := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [sub_eq_add_neg, neg]

/-- A sign in the expansion does not affect a multiplicity modulo two. -/
theorem expand (l : List (ZMod p)) (f : ZMod p → ZMod 2) (x : ZMod p) :
    diff l f x = ((offsets l).map (fun s => f (x + s))).sum := by
  induction l generalizing x with
  | nil => simp [diff, offsets]
  | cons a l ih =>
    simp [diff, offsets, sub₂, ih, List.map_map, Function.comp_def, add_assoc]

/-- A nonconstant parity remains nonconstant after any list of nonzero shifts. -/
theorem nonconstant (hp : Odd p) (f : ZMod p → ZMod 2) (h : ∃ x, f x ≠ f 0)
    (l : List (ZMod p)) (hl : ∀ a ∈ l, a ≠ 0) :
    ∃ x, diff l f x ≠ diff l f 0 := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    have ha : a ≠ 0 := hl a List.mem_cons_self
    obtain ⟨x, hx⟩ := GapParity.difference hp (diff l f)
      (ih fun b hb => hl b (List.mem_cons_of_mem a hb)) a a ha ha
    by_contra! hn
    exact hx (sub_eq_zero.mpr ((hn (x + a)).trans (hn x).symm))

/-- For a root z of X² − z² over an extension, sum the multiplicities of
the translated root sets modulo two. For z ≠ 0 each root is simple, so this
is the parity of the multiplicity in the product of the translated quadratics. -/
theorem quadratic {K : Type*} [Field K] [DecidableEq K] (hp : Odd p)
    (ι : ZMod p →+* K) (z : K) (l : List (ZMod p)) (hl : ∀ a ∈ l, a ≠ 0) :
    ∃ x : ZMod p, ((offsets l).map fun s =>
      if (z + ι (x+s))^2 = z^2 then (1 : ZMod 2) else 0).sum ≠ 0 := by
  let f := fun x : ZMod p => if (z + ι x)^2 = z^2 then (1 : ZMod 2) else 0
  have hf : ∃ x, f x ≠ f 0 := by
    obtain ⟨x,hx⟩ := GapParity.quadratic hp ι z 1 1 one_ne_zero one_ne_zero
    change (f (x+1+1) - f (x+1)) - (f (x+1) - f x) ≠ 0 at hx
    by_contra! hn
    exact hx (by rw [hn (x+1+1), hn (x+1), hn x, sub_self])
  obtain ⟨x,hx⟩ := nonconstant hp f hf l hl
  by_cases h : diff l f 0 = 0
  · exact ⟨x, (expand l f x) ▸ (h ▸ hx : diff l f x ≠ 0)⟩
  · exact ⟨0, (expand l f 0) ▸ h⟩

end GrossCrossings.Directional.IterateGap
