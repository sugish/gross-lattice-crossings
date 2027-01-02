import GrossCrossings.Directional.LensCluster46Limits
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq

/-! # Finite coupling with the digit sum of a uniform residue

The sample point `j` ranges from zero through `p^h-1` and denotes the
exponent `A=j+1`. The map `residue` permutes this range. Outside a set
of at most `p^(h-b) * ((p-1)*(h+2))` points the arithmetic correction
differs from the rescaled digit sum by at most `b+1`.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCluster46

open LensData46 LensOpt46 Finset

variable {p h b A : ℕ}

theorem gap_le (hp : p.Prime) (ha : 1 ≤ A) (ha' : A ≤ p^h) :
    A - K p A ≤ h+2 := by
  have := e_lt_pow hp ((K_lt p ha).trans_le ha')
  have := K_add_e_gamma hp A
  have := gamma_le p A
  omega

theorem mass_split (hp : p.Prime) (n b : ℕ) :
    mass p n = mass p (n % p^b) + mass p (n / p^b) := by
  exact ((congrArg (mass p) (Nat.mod_add_div n (p^b))).symm).trans
    (mass_concat hp.one_lt (Nat.mod_lt n (Nat.pow_pos hp.pos)) _)

theorem mass_pos (hp : 1 < p) {n : ℕ} (hn : 0 < n) : 0 < mass p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [mass_step hp]
    by_cases hz : n / p = 0
    · have he := Nat.mod_add_div n p
      rw [hz, Nat.mul_zero] at he
      omega
    · have := ih (n / p) (Nat.div_lt_self hn hp) (Nat.pos_of_ne_zero hz)
      omega

/-- A subtraction confined to the lowest `b` places. -/
theorem e_no_borrow (hp : p.Prime) (ha : 1 ≤ A) (ha' : A ≤ p^h)
    (hr : (p-1)*(h+2) ≤ (p-1)*A % p^b) :
    e p A ≤ e p (K p A)+b ∧ e p (K p A)+1 ≤ e p A+b := by
  let d := (p-1)*(A-K p A)
  let r := (p-1)*A % p^b
  let c := (p-1)*A / p^b
  have hd : d ≤ r := (Nat.mul_le_mul_left _ (gap_le hp ha ha')).trans hr
  have hr' : r < p^b := Nat.mod_lt _ (Nat.pow_pos hp.pos)
  have hr'' := lt_of_le_of_lt (Nat.sub_le r d) hr'
  have hk : (p-1)*K p A = (r-d)+p^b*c := by
    have hz : r+p^b*c = (p-1)*A := Nat.mod_add_div _ _
    have hs : d+(p-1)*K p A = (p-1)*A := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (K_lt p ha).le]
    omega
  have ea : (p-1)*e p A = mass p r + mass p c :=
    (e_mul hp A).trans (mass_split hp _ b)
  have ek : (p-1)*e p (K p A) = mass p (r-d) + mass p c := by
    rw [e_mul hp, hk]
    exact mass_concat hp.one_lt hr'' _
  have hw : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have := mass_le hp.one_lt hr'
  have := mass_le hp.one_lt hr''
  have hrpos : 0 < r := lt_of_lt_of_le (Nat.mul_pos hw (Nat.succ_pos _)) hr
  have := mass_pos hp.one_lt hrpos
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hw
    rw [Nat.mul_add, ea, ek]
    omega
  · apply Nat.succ_le_iff.mpr
    apply Nat.lt_of_mul_lt_mul_left (a := p-1)
    rw [Nat.mul_add, ea, ek]
    omega

/-- The part above the first `h` digits contributes at most one after scaling. -/
theorem e_high (hp : p.Prime) (ha' : A ≤ p^h) :
    mass p ((p-1)*A % p^h) ≤ (p-1)*e p A ∧
    (p-1)*e p A ≤ mass p ((p-1)*A % p^h) + (p-1) := by
  have ht : (p-1)*A / p^h < p^1 := by
    rw [pow_one, Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.pos)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ha')
      (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp.pos Nat.one_pos) (Nat.pow_pos hp.pos))
  have hb := mass_le hp.one_lt ht
  rw [Nat.mul_one] at hb
  have hsplit := (e_mul hp A).trans (mass_split hp _ h)
  rw [hsplit]
  omega

def residue (p h j : ℕ) : ℕ := (p-1)*(j+1) % p^h

def digitValue (p h j : ℕ) : ℝ := (mass p (residue p h j) : ℝ) / ((p-1 : ℕ) : ℝ)

theorem correction_error (hp : p.Prime) (hp3 : 3 ≤ p) {j : ℕ} (hj : j < p^h)
    (hr : (p-1)*(h+2) ≤ residue p b j) :
    |correction p (j+1) - digitValue p h j| ≤ (b:ℝ) + 1 := by
  have hw : 0 < ((p-1 : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  obtain ⟨ha,hb⟩ := e_no_borrow hp (Nat.succ_pos j) (Nat.succ_le_iff.mpr hj) (b := b) hr
  have ha' : (e p (j+1):ℝ) ≤ (e p (K p (j+1)):ℝ) + b := by exact_mod_cast ha
  have hb' : (e p (K p (j+1)):ℝ) + 1 ≤ (e p (j+1):ℝ) + b := by exact_mod_cast hb
  obtain ⟨hc,hd⟩ := e_high hp (Nat.succ_le_iff.mpr hj)
  have hc' : digitValue p h j ≤ (e p (j+1):ℝ) := by
    rw [digitValue, div_le_iff₀ hw, mul_comm]
    exact_mod_cast hc
  have hd' : (e p (j+1):ℝ) - 1 ≤ digitValue p h j := by
    rw [digitValue, le_div_iff₀ hw, sub_mul, one_mul, mul_comm, sub_le_iff_le_add]
    exact_mod_cast hd
  obtain ⟨h₁,h₂⟩ := correction_bounds hp hp3 (j+1)
  rw [abs_le]
  constructor <;> linarith

theorem residue_inj (hp : p.Prime) (h : ℕ) :
    Set.InjOn (residue p h) (range (p^h) : Set ℕ) := by
  intro j hj k hk heq
  have hcop := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos Nat.one_pos))
  have h₁ : j+1 ≡ k+1 [MOD p^h] :=
    Nat.ModEq.cancel_left_of_coprime (hcop.pow_left h).gcd_eq_one heq
  exact (Nat.ModEq.add_right_cancel' 1 h₁).eq_of_lt_of_lt (mem_range.mp hj) (mem_range.mp hk)

theorem residue_image (hp : p.Prime) (h : ℕ) :
    (range (p^h)).image (residue p h) = range (p^h) := by
  apply eq_of_subset_of_card_le
  · intro _ hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos hp.pos))
  · exact (card_image_of_injOn (residue_inj hp h)).ge

def bad (p h b : ℕ) := (range (p^h)).filter fun j => residue p b j < (p-1)*(h+2)

theorem bad_card (hp : p.Prime) (hb : b ≤ h) :
    (bad p h b).card ≤ p^(h-b)*((p-1)*(h+2)) := by
  let f := fun j => (residue p h j / p^b, residue p h j % p^b)
  let t := range (p^(h-b)) ×ˢ range ((p-1)*(h+2))
  have hm : Set.MapsTo f (bad p h b : Set ℕ) (t : Set (ℕ × ℕ)) := by
    intro j hj
    obtain ⟨_,hr⟩ := mem_filter.mp hj
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩
    · change residue p h j / p^b < p^(h-b)
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.pos), ← pow_add, Nat.sub_add_cancel hb]
      exact Nat.mod_lt _ (Nat.pow_pos hp.pos)
    · change residue p h j % p^b < _
      rw [residue, Nat.mod_mod_of_dvd _ (pow_dvd_pow p hb)]
      exact hr
  have hi : Set.InjOn f (bad p h b : Set ℕ) := by
    intro j hj k hk heq
    apply residue_inj hp h (mem_filter.mp hj).1 (mem_filter.mp hk).1
    exact (Nat.ext_div_modEq_iff (p^b) _ _).mpr ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  simpa [t] using card_le_card_of_injOn f hm hi

#print axioms correction_error
#print axioms residue_image
#print axioms bad_card

end GrossCrossings.Directional.LensCluster46
