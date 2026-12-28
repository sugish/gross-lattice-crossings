import GrossCrossings.Directional.ThinArcDirection
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal pairs and ordered binary norm collisions

One content band suffices: record the direction of the vector of greater
content, both contents and the signs on the other vector. This handles
rational orthogonal directions with arbitrary denominators.
-/

open Finset

namespace GrossCrossings.Directional.ThinArc

private def dataOf (x y : Vec) : Vec × (ℕ × ℕ) × Bool × Bool :=
  (direction x, (content x,content y), decide (0 ≤ y.1), decide (0 ≤ y.2))

private theorem recover_data {a b c : ℤ} (hd : a*c-b*b ≠ 0) {x y u v : Vec}
    (hp : perp a b c x y) (hp' : perp a b c u v) (hg : content y ≤ content x)
    (he : dataOf x y = dataOf u v) : x = u ∧ y = v := by
  simp only [dataOf, Prod.mk.injEq, decide_eq_decide] at he
  obtain ⟨hx,⟨h1,h2⟩,hs,ht⟩ := he
  have hx' : x = u := by
    refine Prod.ext ?_ ?_
    · rw [(recover x).1, hx, h1, ← (recover u).1]
    · rw [(recover x).2, hx, h1, ← (recover u).2]
  subst u
  refine ⟨rfl, ?_⟩
  by_cases h : x = 0
  · have hy := Nat.eq_zero_of_le_zero (hg.trans_eq (content_zero.mpr h))
    exact (content_zero.mp hy).trans (content_zero.mp (h2.symm.trans hy)).symm
  exact eq_of_parallel h2 (parallel hd h hp hp') hs ht

private def box (M : ℕ) : Finset Vec :=
  Icc (-(M:ℤ)) (M:ℤ) ×ˢ Icc (-(M:ℤ)) (M:ℤ)

private theorem mem_box {x : Vec} {M : ℕ} (h : height x ≤ M) : x ∈ box M := by
  unfold height at h
  simp only [box, mem_product, mem_Icc]
  omega

private theorem card_box (M : ℕ) (hm : 0 < M) : (box M).card ≤ (3*M)^2 := by
  have hi : (Icc (-(M:ℤ)) (M:ℤ)).card ≤ 3*M := by
    rw [Int.card_Icc]
    omega
  rw [box, card_product, sq]
  exact Nat.mul_le_mul hi hi

variable {ι : Type*}

/-- At fixed log-content, count any injectively parametrized family of pairs. -/
theorem graph_band (I : Finset ι) (x y : ι → Vec)
    {a b c : ℤ} (hd : a*c-b*b ≠ 0) {V j : ℕ} (hj : 2^j ≤ V)
    (hinj : ∀ i ∈ I, ∀ i' ∈ I, x i = x i' → y i = y i' → i = i')
    (hp : ∀ i ∈ I, perp a b c (x i) (y i)) (hv : ∀ i ∈ I, height (x i) ≤ V)
    (hg : ∀ i ∈ I, content (y i) ≤ content (x i))
    (hl : ∀ i ∈ I, Nat.log 2 (content (x i)) = j) :
    I.card ≤ 144 * V^2 := by
  let L := 2^j
  let B := box (V/L) ×ˢ (range (2*L) ×ˢ range (2*L)) ×ˢ (univ : Finset (Bool × Bool))
  have hL : 0 < L := by unfold L; positivity
  calc
    _ ≤ B.card := by
      apply card_le_card_of_injOn (fun i => dataOf (x i) (y i))
      · intro i hi
        have hh : content (x i) < 2*L := by
          have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (content (x i))
          rw [hl i hi, pow_succ'] at ht
          exact ht
        exact mem_product.mpr ⟨mem_box (direction_le (hv i hi) (hl i hi)), mem_product.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr hh, mem_range.mpr ((hg i hi).trans_lt hh)⟩,
            mem_univ _⟩⟩
      · intro i hi i' hi' he
        obtain ⟨hx,hy⟩ := recover_data hd (hp i hi) (hp i' hi') (hg i hi) he
        exact hinj i hi i' hi' hx hy
    _ ≤ (3*(V/L))^2 * ((2*L)*(2*L)*(2*2)) := by
      simp only [B, card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_bool]
      exact Nat.mul_le_mul_right _ (card_box _ (Nat.div_pos hj hL))
    _ = 144 * ((V/L)*L)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)

theorem graph_ordered (I : Finset ι) (x y : ι → Vec)
    {a b c : ℤ} (hd : a*c-b*b ≠ 0) {V : ℕ} (hV : 0 < V)
    (hinj : ∀ i ∈ I, ∀ i' ∈ I, x i = x i' → y i = y i' → i = i')
    (hp : ∀ i ∈ I, perp a b c (x i) (y i)) (hv : ∀ i ∈ I, height (x i) ≤ V)
    (hg : ∀ i ∈ I, content (y i) ≤ content (x i)) :
    I.card ≤ (Nat.log 2 V + 1) * (144 * V^2) := by
  let f (i : ι) := Nat.log 2 (content (x i))
  have he : ∀ i ∈ I, f i ∈ range (Nat.log 2 V + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right ((content_le _).trans (hv i hi))))
  calc
    _ = ∑ j ∈ range (Nat.log 2 V + 1), (I.filter fun i => f i = j).card := by
      simpa only [sum_const, smul_eq_mul, mul_one] using
        (sum_fiberwise_of_maps_to he (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _j ∈ range (Nat.log 2 V + 1), 144 * V^2 := by
      refine sum_le_sum fun j hj => ?_
      have hj' : 2^j ≤ V := (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
        (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.pow_log_le_self 2 hV.ne')
      exact graph_band _ x y hd hj'
        (fun i hi r hr => hinj i (mem_filter.mp hi).1 r (mem_filter.mp hr).1)
        (fun i hi => hp i (mem_filter.mp hi).1) (fun i hi => hv i (mem_filter.mp hi).1)
        (fun i hi => hg i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
    _ = _ := by rw [sum_const, smul_eq_mul, card_range]

theorem graph_count (I : Finset ι) (x y : ι → Vec)
    {a b c : ℤ} (hd : a*c-b*b ≠ 0) {V : ℕ} (hV : 0 < V)
    (hinj : ∀ i ∈ I, ∀ i' ∈ I, x i = x i' → y i = y i' → i = i')
    (hp : ∀ i ∈ I, perp a b c (x i) (y i)) (hx : ∀ i ∈ I, height (x i) ≤ V)
    (hy : ∀ i ∈ I, height (y i) ≤ V) :
    I.card ≤ (Nat.log 2 V + 1) * (288 * V^2) := by
  rw [← I.card_filter_add_card_filter_not (fun i => content (y i) ≤ content (x i))]
  have hh : (Nat.log 2 V + 1) * (288 * V^2) =
      (Nat.log 2 V + 1) * (144 * V^2) + (Nat.log 2 V + 1) * (144 * V^2) := by ring
  rw [hh]
  apply Nat.add_le_add
  · exact graph_ordered _ x y hd hV
      (fun i hi r hr => hinj i (mem_filter.mp hi).1 r (mem_filter.mp hr).1)
      (fun i hi => hp i (mem_filter.mp hi).1) (fun i hi => hx i (mem_filter.mp hi).1)
      (fun _ hi => (mem_filter.mp hi).2)
  · exact graph_ordered _ y x hd hV
      (fun i hi r hr h1 h2 => hinj i (mem_filter.mp hi).1 r (mem_filter.mp hr).1 h2 h1)
      (fun i hi => perp_symm (hp i (mem_filter.mp hi).1))
      (fun i hi => hy i (mem_filter.mp hi).1)
      (fun _ hi => le_of_not_ge (mem_filter.mp hi).2)

/-- Uniform ordered collision bound for the integer binary form.
It includes the zero vector and pairs of opposite vectors. -/
theorem form_count (J : Finset Vec) {a b c : ℤ} (hd : a*c-b*b ≠ 0)
    {V : ℕ} (hV : 0 < V) (hv : ∀ x ∈ J, height x ≤ V) :
    ((J ×ˢ J).filter fun p => form a b c p.1 = form a b c p.2).card ≤
      (Nat.log 2 (2*V) + 1) * (288 * (2*V)^2) := by
  let x (p : Vec × Vec) := p.1-p.2
  let y (p : Vec × Vec) := p.1+p.2
  refine graph_count _ x y hd (by positivity : 0 < 2*V) ?_ ?_ ?_ ?_
  · intro u _ v _ h1 h2
    simp only [x,y,Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *
    omega
  · exact fun _ hp => perp_of_equal (mem_filter.mp hp).2
  · intro p hp
    obtain ⟨hu, hw⟩ := mem_product.mp (mem_filter.mp hp).1
    have h1 := hv _ hu
    have h2 := hv _ hw
    simp only [height, x, Prod.fst_sub, Prod.snd_sub] at *
    omega
  · intro p hp
    obtain ⟨hu, hw⟩ := mem_product.mp (mem_filter.mp hp).1
    have h1 := hv _ hu
    have h2 := hv _ hw
    simp only [height, y, Prod.fst_add, Prod.snd_add] at *
    omega

end GrossCrossings.Directional.ThinArc
