import GrossCrossings.Directional.FullEnergyZero

/-!
# Reduction to one of eight signed frames

On a nonzero Gram-difference level, definiteness forces spanning.
The selected factor A is nonsingular and its determinant controls
the skew variable. Each selected frame has at most eight preimages.
-/

namespace GrossCrossings.Directional.FullEnergy
open Finset EnergySelect

def skewOf (q : Quad) : ℤ := skew q.1.1 q.1.2 q.2.1 q.2.2
def plus (q : Quad) : Pair := (q.1.1+q.2.1,q.1.2+q.2.2)
def minus (q : Quad) : Pair := (q.1.1-q.2.1,q.1.2-q.2.2)
def volume (p : Pair) := area p.1 p.2
def discr (s : Sym) (z : ℤ) := s.1*s.2.2-s.2.1^2+z^2

def selected (q : Quad) : Prop :=
  0 < |volume (plus q)| ∧ |skewOf q| ≤ 2*|volume (plus q)|

def inPlane (a b u : ℤ) (s : Sym) : Prop :=
  b*s.1 - 2*u*s.2.1 + a*s.2.2 = 0

theorem factors (q : Quad) :
    volume (plus q) * volume (minus q) = discr (gram q) (skewOf q) :=
  det_factor q.1.1 q.1.2 q.2.1 q.2.2

theorem discr_zero {s : Sym} {a b u : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < a*b-u^2) (hp : inPlane a b u s) (he : discr s 0 = 0) : s = 0 := by
  unfold inPlane at hp
  unfold discr at he
  have h : (a*s.2.2 - u*s.2.1)^2 + (a*b-u^2)*s.2.1^2 = 0 := by
    linear_combination a*s.2.2*hp - a*b*he
  have ht : s.2.1 = 0 := by
    by_contra hne
    have hi := mul_pos hd (sq_pos_of_ne_zero hne)
    linarith only [hi,h,sq_nonneg (a*s.2.2-u*s.2.1)]
  have hr : s.2.2 = 0 := by
    have h₁ : (a*s.2.2)^2 = 0 := by simpa [ht] using h
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h₁)).resolve_left ha.ne'
  have hs : s.1 = 0 := (mul_eq_zero.mp
    (show b*s.1 = 0 by simpa [ht,hr] using hp)).resolve_left hb.ne'
  exact Prod.ext hs (Prod.ext ht hr)

theorem spans_of_ne {q : Quad} {a b u : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < a*b-u^2) (hp : inPlane a b u (gram q)) (hn : gram q ≠ 0) :
    spans q.1.1 q.1.2 q.2.1 q.2.2 := by
  by_contra h
  unfold spans at h
  push Not at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have rev (x y : Pt) : area y x = -area x y := by unfold area; ring
  have hz : skewOf q = 0 := by
    unfold skewOf skew
    rw [rev q.1.1,rev q.1.2,h₂,h₅]
    ring
  have hs : volume (plus q) = 0 := by
    change area (q.1.1+q.2.1) (q.1.2+q.2.2) = _
    unfold area at *
    simp only [Prod.fst_add,Prod.snd_add]
    linarith only [h₁,h₃,h₄,h₆]
  apply hn
  apply discr_zero ha hb hd hp
  have he := factors q
  rw [hz,hs,zero_mul] at he
  exact he.symm

private theorem reverse_frame {c d : Pt} {p : Pair} (h : p ∈ frame c d) :
    (c,d) ∈ frame p.1 p.2 := by
  simp only [frame,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [frame]

private theorem neg_in {V : ℕ} {c : Pt} (h : c ∈ square V) : -c ∈ square V := by
  simpa only [mem_square,inBox,Prod.fst_neg,Prod.snd_neg,abs_neg] using h

private theorem frame_in {V : ℕ} {c d : Pt} {p : Pair} (hc : c ∈ square V)
    (hd : d ∈ square V) (h : p ∈ frame c d) : p ∈ square V ×ˢ square V := by
  have hc' := neg_in hc
  have hd' := neg_in hd
  simp only [frame,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact mem_product.mpr ⟨by assumption,by assumption⟩

theorem gram_stable (p : Pair) {c d : Pt} {r : Pair} (hr : r ∈ frame c d) :
    gram (p,r) = gram (p,(c,d)) := by
  have hx : xx r.1 r.2 = xx c d :=
    preserve c d r hr (fun x => x.1^2) (fun x => by simp)
  have hy : yy r.1 r.2 = yy c d :=
    preserve c d r hr (fun x => x.2^2) (fun x => by simp)
  have hz : xy r.1 r.2 = xy c d :=
    preserve c d r hr (fun x => x.1*x.2) (fun x => by simp)
  simp only [gram,hx,hy,hz]

private theorem frame_card (c d : Pt) : (frame c d).card ≤ 8 := by
  unfold frame
  have bound {x : Pair} {s : Finset Pair} {n : ℕ} (h : s.card ≤ n) :
      (insert x s).card ≤ n+1 := (card_insert_le _ _).trans (Nat.add_le_add_right h _)
  iterate 7 apply bound
  simp

/-- Recovery of the original signed order costs at most eight. -/
theorem reduce {V B : ℕ} {a b u : ℤ} {s : Sym} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < a*b-u^2) (hp : inPlane a b u s) (hn : s ≠ 0)
    (S : Finset Quad) (hS : ∀ q ∈ S, q ∈ quads V ∧ gram q = s)
    (h : ∀ L : Finset Quad, (∀ q ∈ L, q ∈ quads V ∧ gram q = s ∧ selected q) →
      L.card ≤ B) :
    S.card ≤ B*8 := by
  classical
  have he (q : Quad) : ∃ r : Pair, r ∈ frame q.2.1 q.2.2 ∧
      (q ∈ S → selected (q.1,r)) := by
    by_cases hq : q ∈ S
    · have hg := (hS q hq).2
      obtain ⟨p,hp',h₁,h₂⟩ := select q.1.1 q.1.2 q.2.1 q.2.2
        (spans_of_ne ha hb hd (hg.symm ▸ hp) (hg.symm ▸ hn))
      exact ⟨p,hp',fun _ => ⟨h₁,h₂⟩⟩
    exact ⟨q.2,by simp [frame],fun h => (hq h).elim⟩
  choose r hr hs using he
  let f (q : Quad) := (q.1,r q)
  have hi : (S.image f).card ≤ B := by
    apply h
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨hw,hg⟩ := hS q hq
    obtain ⟨h₁,h₂⟩ := mem_product.mp hw
    obtain ⟨hc,hd'⟩ := mem_product.mp h₂
    exact ⟨mem_product.mpr ⟨h₁,frame_in hc hd' (hr q)⟩,
      (gram_stable q.1 (hr q)).trans hg, hs q hq⟩
  refine le_trans ?_ (Nat.mul_le_mul_right 8 hi)
  refine count_by S (S.image f) f (fun q hq => mem_image_of_mem _ hq) ?_
  intro t _ L hL
  apply le_trans _ (frame_card t.2.1 t.2.2)
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro q hq
    rw [← (hL q hq).2]
    exact reverse_frame (hr q)
  · intro p hp q hq he
    have hh := congrArg Prod.fst ((hL p hp).2.trans (hL q hq).2.symm)
    exact Prod.ext hh he

end GrossCrossings.Directional.FullEnergy
