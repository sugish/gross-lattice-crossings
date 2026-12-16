import GrossCrossings.Directional.SlopeConnection

/-!
# A finite threshold for the supply of planes

For a reduced form [a,2b,c] representing 23 modulo 24, the determinant
condition restricts a and b simultaneously. There are at most 1935 triples
with a < 192, even without imposing primitivity or conventions at ties.
The interpretation of the triples in terms of proper classes is external.
-/

open Filter Topology
namespace GrossCrossings.Directional

/-- The content of the polynomial need not be specified for the counting bound. -/
def Reduced23 (p : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  0 < t.1 ∧ 2*|t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
    t.1*t.2.2 - t.2.1^2 = 24*(p:ℤ) ∧
    ∃ x y : ℤ, binaryNorm t.1 t.2.1 t.2.2 x y % 24 = 23

private def residues (a b : ℤ) : Prop :=
  a%24 = 0 ∧ b%12 = 0 ∨ a%24 = 8 ∧ b%4 = 0 ∨ a%24 = 12 ∧ b%6 = 0 ∨
  a%24 = 15 ∧ b%3 = 0 ∨ a%24 = 20 ∧ b%2 = 0 ∨ a%24 = 23

set_option maxHeartbeats 1500000 in
private theorem residue_table : ∀ i j : Fin 24,
    residues (-((i.val:ℤ)^2)) (-((i.val:ℤ)*j.val)) := by
  unfold residues
  decide +kernel

private theorem reduced_residues {p : ℕ} {a b c : ℤ}
    (h : Reduced23 p (a,b,c)) : residues a b := by
  obtain ⟨_,_,_,hd,x,y,hrep⟩ := h
  dsimp only at hd hrep
  let u := a*x+b*y
  let v := b*x+c*y
  let z := (binaryNorm a b c x y+1)/24
  have hz : binaryNorm a b c x y+1 = 24*z := by unfold z; omega
  unfold binaryNorm at hz
  have ha : a ≡ -(u^2) [ZMOD 24] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨p*y^2-a*z, ?_⟩
    unfold u
    linarith only [congrArg (fun t => a*t) hz, congrArg (fun t => y^2*t) hd]
  have hb : b ≡ -(u*v) [ZMOD 24] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-p*x*y-b*z, ?_⟩
    unfold u v
    linarith only [congrArg (fun t => b*t) hz, congrArg (fun t => x*y*t) hd]
  let idx (m : ℤ) : Fin 24 := ⟨(m%24).toNat, by omega⟩
  have hm (m : ℤ) : m ≡ ((idx m).val:ℤ) [ZMOD 24] := by
    change m%24 = ((m%24).toNat:ℤ)%24
    omega
  have ha' := ha.trans ((hm u).pow 2).neg
  have hb' := hb.trans ((hm u).mul (hm v)).neg
  have tab := residue_table (idx u) (idx v)
  unfold Int.ModEq at ha' hb'
  unfold residues at tab ⊢
  omega

/- Write a = 24k+r. In increasing order of r the six rows have lengths
2k+1, 6k+3, 4k+3, 8k+5, 12k+11 and 24k+23. Slot zero of block zero
would require a = 0. -/
private def slot (a b : ℤ) : ℤ :=
  let k := a/24
  if a%24 = 0 then b/12 + k
  else if a%24 = 8 then b/4 + 5*k+2
  else if a%24 = 12 then b/6 + 10*k+5
  else if a%24 = 15 then b/3 + 16*k+9
  else if a%24 = 20 then b/2 + 26*k+17
  else b + 44*k+34

private def row (k j a b : ℤ) : Prop :=
  (0 ≤ j ∧ j < 2*k+1 ∧ a = 24*k ∧ b = 12*(j-k)) ∨
  (2*k+1 ≤ j ∧ j < 8*k+4 ∧ a = 24*k+8 ∧ b = 4*(j-5*k-2)) ∨
  (8*k+4 ≤ j ∧ j < 12*k+7 ∧ a = 24*k+12 ∧ b = 6*(j-10*k-5)) ∨
  (12*k+7 ≤ j ∧ j < 20*k+12 ∧ a = 24*k+15 ∧ b = 3*(j-16*k-9)) ∨
  (20*k+12 ≤ j ∧ j < 32*k+23 ∧ a = 24*k+20 ∧ b = 2*(j-26*k-17)) ∨
  (32*k+23 ≤ j ∧ j < 56*k+46 ∧ a = 24*k+23 ∧ b = j-44*k-34)

private theorem row_of_reduced {p : ℕ} {a b c : ℤ} (h : Reduced23 p (a,b,c)) :
    row (a/24) (slot a b) a b := by
  have hr : 2*|b| ≤ a := h.2.1
  have hi := le_abs_self b
  have lo := neg_le_abs b
  rcases reduced_residues h with ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | ⟨r,_⟩ | r <;>
    simp only [slot,r,row] <;> norm_num <;> omega

private def start (k : ℤ) := 28*k^2+18*k
private def index (t : ℤ × ℤ × ℤ) := start (t.1/24) + slot t.1 t.2.1

private theorem start_mono {i j : ℤ} (hi : 0 ≤ i) (hij : i ≤ j) : start i ≤ start j := by
  unfold start
  nlinarith

private theorem in_block {p : ℕ} {a b c : ℤ} (h : Reduced23 p (a,b,c)) :
    start (a/24) ≤ index (a,b,c) ∧ index (a,b,c) < start (a/24+1) ∧
      1 ≤ index (a,b,c) := by
  have ha : 0 < a := h.1
  have hr := row_of_reduced h
  unfold row at hr
  have hs : 0 ≤ slot a b ∧ slot a b < 56*(a/24)+46 ∧ 1 ≤ a/24 + slot a b := by omega
  simp only [index,start]
  constructor
  · linarith only [hs.1]
  constructor
  · linarith only [hs.2.1]
  · linarith only [hs.2.2, sq_nonneg (a/24), show 0 ≤ a/24 by omega]

private theorem index_inj {p : ℕ} {a b c d e f : ℤ}
    (h : Reduced23 p (a,b,c)) (g : Reduced23 p (d,e,f))
    (he : index (a,b,c) = index (d,e,f)) : (a,b,c) = (d,e,f) := by
  have ha : 0 < a := h.1
  have hd : 0 < d := g.1
  have hk : a/24 = d/24 := by
    rcases lt_trichotomy (a/24) (d/24) with lt|eq|gt
    · have hm : start (a/24+1) ≤ start (d/24) := start_mono (by omega) (by omega)
      exact (ne_of_lt ((in_block h).2.1.trans_le (hm.trans (in_block g).1)) he).elim
    · exact eq
    · have hm : start (d/24+1) ≤ start (a/24) := start_mono (by omega) (by omega)
      exact (ne_of_lt ((in_block g).2.1.trans_le (hm.trans (in_block h).1)) he.symm).elim
  simp only [index,hk,add_right_inj] at he
  have hr := row_of_reduced h
  have gr := row_of_reduced g
  rw [hk,he] at hr
  have hab : a = d ∧ b = e := by
    unfold row at hr gr
    omega
  obtain ⟨rfl,rfl⟩ := hab
  have hc : a*c-b^2 = 24*(p:ℤ) := h.2.2.2.1
  have hf : a*f-b^2 = 24*(p:ℤ) := g.2.2.2.1
  have : c = f := mul_left_cancel₀ ha.ne' (by linarith only [hc,hf])
  rw [this]

/-- There are at most 1935 reduced triples with small first coefficient.
This is a uniform upper bound and need not be attained for any fixed p. -/
theorem reduced23_small_card {p : ℕ} {T : Finset (ℤ × ℤ × ℤ)}
    (hT : ∀ t ∈ T, Reduced23 p t) (hs : ∀ t ∈ T, t.1 < 192) :
    T.card ≤ 1935 := by
  calc
    T.card ≤ (Finset.Icc (1:ℤ) 1935).card := by
      apply Finset.card_le_card_of_injOn index
      · rintro ⟨a,b,c⟩ ht
        have h := hT _ ht
        have ha : 0 < a := h.1
        have hs' : a < 192 := hs _ ht
        have hm : start (a/24+1) ≤ start 8 := start_mono (by omega) (by omega)
        have hi := (in_block h).2.1.trans_le hm
        rw [show start 8 = 1936 by norm_num [start]] at hi
        exact Finset.mem_Icc.mpr ⟨(in_block h).2.2,by omega⟩
      · rintro ⟨a,b,c⟩ ht ⟨d,e,f⟩ hu he
        exact index_inj (hT _ ht) (hT _ hu) he
    _ = 1935 := by rw [Int.card_Icc]; rfl

/-- A finite set of 1936 distinct reduced representatives suffices. -/
theorem planeSupply_of_card {p : ℕ} {T : Finset (ℤ × ℤ × ℤ)}
    (hT : ∀ t ∈ T, Reduced23 p t) (many : 1936 ≤ T.card) : PlaneSupply p := by
  by_contra hn
  have hs : ∀ t ∈ T, t.1 < 192 := by
    rintro ⟨a,b,c⟩ ht
    obtain ⟨_,hr,hac,hd,rep⟩ := hT _ ht
    exact lt_of_not_ge fun ha => hn ⟨a,b,c,hr,hac,ha,hd,rep⟩
  have := reduced23_small_card hT hs
  omega

/-- Use h(p) = h(-96p) on the primes. The class-number and genus arguments
provide the first two hypotheses, with one reduced representative of each
proper class in the fibre of 23. The final input is unchanged. -/
theorem shape_of_class_count {h B : ℕ → ℕ}
    (large : ∀ᶠ p in throughPrimes, 15488 ≤ h p)
    (classes : ∀ᶠ p in throughPrimes, ∃ T : Finset (ℤ × ℤ × ℤ),
      h p ≤ 8*T.card ∧ ∀ t ∈ T, Reduced23 p t)
    (geometry : ∃ P, ∀ p ≥ P, ∀ [Fact (Nat.Prime p)], Covers p (B p) ∧ RefinedExtremal p (B p)) :
    liminf (primeRatio B) throughPrimes = 1/6 ∧
    (primeSpectrum (primeRatio B)).Infinite ∧
    (primeSpectrum (primeRatio B)).Countable ∧
    (∀ t : ℝ, 1/6 < t → Set.Finite (primeSpectrum (primeRatio B) ∩ Set.Ici t)) ∧
    (∀ x : ℝ, 1/6 < x → x ∈ primeSpectrum (primeRatio B) → AxisSlope x) ∧
    (∀ x : ℝ, AccPt x (𝓟 (primeSpectrum (primeRatio B))) ↔ x = 1/6) := by
  have planes : ∀ᶠ p in throughPrimes, PlaneSupply p := by
    filter_upwards [large,classes] with p hp hc
    obtain ⟨T,hs,ht⟩ := hc
    exact planeSupply_of_card ht (by omega)
  exact shape_of_geometry (eventually_atTop.mp (eventually_inf_principal.mp planes)) geometry

end GrossCrossings.Directional
