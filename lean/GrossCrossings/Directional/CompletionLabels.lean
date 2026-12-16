import GrossCrossings.Directional.ManyCompletions
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi

/-!
# Counting the completions of a marked plane

With `t = 2*r+1`, the congruence modulo `4*k` says that `-r` is an
idempotent modulo `k`.  Every prime-power component has two choices,
including the component at 2.  Complementary idempotents contribute
one label between them.
-/

namespace GrossCrossings.Directional.Many

private theorem two_choices {p e : ℕ} (hp : p.Prime) (x : ZMod (p^e))
    (hx : x*x = x) : x = 0 ∨ x = 1 := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have unit : ∀ y : ZMod (p^e), IsUnit y ∨ IsUnit (y+1) := by
    intro y
    by_cases h : p ∣ y.val
    · have hn : ¬ p ∣ y.val + 1 := by
        intro hh
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hh)
      have hu := (ZMod.isUnit_iff_coprime (y.val + 1) (p^e)).mpr
        ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right e)
      exact Or.inr (by simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using hu)
    · have hu := (ZMod.isUnit_iff_coprime y.val (p^e)).mpr
        ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right e)
      exact Or.inl (by simpa only [ZMod.natCast_zmod_val] using hu)
  have hz : (-x)*(-x+1) = 0 := by rw [mul_add,neg_mul_neg,hx,mul_one,add_neg_cancel]
  rcases unit (-x) with h|h
  · right
    have h' := h.mul_left_cancel (hz.trans (mul_zero (-x)).symm)
    exact (neg_add_eq_zero.mp h')
  · left
    exact neg_eq_zero.mp (h.mul_right_cancel (hz.trans (zero_mul (-x+1)).symm))

/-- The idempotents correspond to independent Boolean choices on prime powers. -/
theorem idempotent_card {n : ℕ} (hn : n ≠ 0) :
    Nat.card {x : ZMod n // x*x = x} = 2 ^ n.primeFactors.card := by
  let E := ZMod.equivPi n hn
  let bits (f : n.primeFactors → Bool) (p : n.primeFactors) :
      ZMod ((p : ℕ)^n.factorization p) := if f p then 1 else 0
  let F (f : n.primeFactors → Bool) : {x : ZMod n // x*x = x} :=
    ⟨E.symm (bits f), by
      apply E.injective
      rw [map_mul,E.apply_symm_apply]
      funext p
      simp only [Pi.mul_apply,bits]
      split <;> simp⟩
  have inj : Function.Injective F := by
    intro f g h
    have e : bits f = bits g := E.symm.injective (congrArg Subtype.val h)
    funext p
    have hp := Nat.prime_of_mem_primeFactors p.property
    have he := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors p.property)
    have : Nontrivial (ZMod ((p : ℕ)^n.factorization p)) :=
      ZMod.nontrivial_iff.mpr (Nat.one_lt_pow he.ne' hp.one_lt).ne'
    have hfg := congrFun e p
    cases ef : f p <;> cases eg : g p <;> first | rfl | simp [bits,ef,eg] at hfg
  have surj : Function.Surjective F := by
    rintro ⟨x,hx⟩
    classical
    refine ⟨fun p => decide (E x p = 1), Subtype.ext ?_⟩
    apply E.injective
    change E (E.symm (bits _)) = E x
    rw [E.apply_symm_apply]
    funext p
    have h : E x p * E x p = E x p := by
      change (E x * E x) p = E x p
      rw [← map_mul,hx]
    rcases two_choices (Nat.prime_of_mem_primeFactors p.property) (E x p) h with h'|h'
    · simp [bits,h']
      exact Eq.symm
    · simp [bits,h']
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩), Nat.card_fun]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_coe]

private abbrev FullRoot (k : ℤ) := {t : ℤ // 1 ≤ t ∧ t < 2*k ∧ 4*k ∣ t^2-1}

private theorem odd_root {k t : ℤ} (h : 4*k ∣ t^2-1) : t = 2*(t/2)+1 := by
  by_contra ht
  have he : t = 2*(t/2) := by omega
  obtain ⟨a,ha⟩ := h
  have hh : (2*(t/2))^2-1 = 4*k*a := by rw [←he,ha]
  have hh' : 4*((t/2)^2-k*a) = 1 := by linarith only [hh]
  omega

private theorem root_iff (n : ℕ) (r : ℤ) :
    (-(r : ZMod n)) * (-(r : ZMod n)) = -(r : ZMod n) ↔
      4*(n:ℤ) ∣ (2*r+1)^2-1 := by
  have e : (-(r : ZMod n)) * (-(r : ZMod n)) - (-(r : ZMod n)) = ↑(r*(r+1)) := by
    push_cast
    ring
  rw [← sub_eq_zero,e,ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (2*r+1)^2-1 = 4*(r*(r+1)) by ring,
    mul_dvd_mul_iff_left (show (4:ℤ) ≠ 0 by decide)]

private theorem full_card {n : ℕ} (hn : n ≠ 0) :
    Nat.card (FullRoot n) = 2 ^ n.primeFactors.card := by
  have : NeZero n := ⟨hn⟩
  let F (t : FullRoot n) : {x : ZMod n // x*x = x} :=
    ⟨-((t.val/2 : ℤ) : ZMod n), (root_iff n _).mpr (by
      rw [← odd_root t.property.2.2]
      exact t.property.2.2)⟩
  have inj : Function.Injective F := by
    rintro ⟨t,ht,ht',ht''⟩ ⟨s,hs,hs',hs''⟩ he
    have e : -((t/2 : ℤ) : ZMod n) = -((s/2 : ℤ) : ZMod n) := congrArg Subtype.val he
    have h := (ZMod.intCast_eq_intCast_iff' (t/2) (s/2) n).mp (neg_inj.mp e)
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
    apply Subtype.ext
    change t = s
    have := odd_root ht''
    have := odd_root hs''
    omega
  have surj : Function.Surjective F := by
    rintro ⟨x,hx⟩
    let r : ℤ := (-x).val
    have hr : 0 ≤ r ∧ r < n := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
    have hx' : -(r : ZMod n) = x := by simp [r]
    have hrt := (root_iff n r).mp (by rw [hx']; exact hx)
    refine ⟨⟨2*r+1, by omega, by omega, hrt⟩, Subtype.ext ?_⟩
    change -(((2*r+1)/2 : ℤ) : ZMod n) = x
    rw [show (2*r+1)/2 = r by omega, hx']
  rw [Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩), idempotent_card hn]

private theorem reflect_root {k t : ℤ} (h : 4*k ∣ t^2-1) :
    4*k ∣ (2*k-t)^2-1 := by
  obtain ⟨a,ha⟩ := h
  exact ⟨k-t+a, by linarith only [ha]⟩

private theorem split_card {k : ℤ} (hk : 1 < k) :
    Nat.card {t : ℤ // Label k t} * 2 = Nat.card (FullRoot k) := by
  let F (z : {t : ℤ // Label k t} × Bool) : FullRoot k :=
    ⟨if z.2 then 2*k-z.1.val else z.1.val, by
      have ht := z.1.property.pos
      have hs := z.1.property.small
      split
      · exact ⟨by omega,by omega,reflect_root z.1.property.root⟩
      · exact ⟨ht,by omega,z.1.property.root⟩⟩
  have inj : Function.Injective F := by
    rintro ⟨⟨t,T⟩,e⟩ ⟨⟨s,S⟩,f⟩ h
    have h' : (if e then 2*k-t else t) = (if f then 2*k-s else s) := congrArg Subtype.val h
    have ht := T.small
    have hs := S.small
    cases e <;> cases f <;> simp at h' ⊢ <;> omega
  have surj : Function.Surjective F := by
    rintro ⟨t,ht,ht',ht''⟩
    have hne : t ≠ k := by
      rintro rfl
      obtain ⟨a,ha⟩ := ht''
      have hm : t ∣ 1 := ⟨t-4*a,by linarith only [ha]⟩
      exact (not_le.mpr hk) (Int.le_of_dvd (by decide) hm)
    by_cases h : t < k
    · exact ⟨(⟨t,ht,h,ht''⟩, false),rfl⟩
    · refine ⟨(⟨2*k-t,by omega,by omega,reflect_root ht''⟩, true),Subtype.ext ?_⟩
      change 2*k-(2*k-t) = t
      omega
  simpa only [Nat.card_prod, show Nat.card Bool = 2 by
    rw [Nat.card_eq_fintype_card,Fintype.card_bool]] using
    Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩)

/-- The exact label count for every integer `k > 1`, without assumptions
on squarefreeness or parity. -/
theorem label_card {k : ℤ} (hk : 1 < k) :
    Nat.card {t : ℤ // Label k t} = 2 ^ (k.toNat.primeFactors.card - 1) := by
  have hn : 1 < k.toNat := by omega
  have hp : 0 < k.toNat.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  have he := full_card (n := k.toNat) (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ k)] at he
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [split_card hk, he, ← pow_succ, Nat.sub_add_cancel hp]

end GrossCrossings.Directional.Many
