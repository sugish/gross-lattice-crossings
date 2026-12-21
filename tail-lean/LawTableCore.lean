import LawWitness
import LawRows

/-!
# Restrictions forced by the finite table and axis 372

The input is the list of thresholds in LawRows. All finite checks in
this file use the kernel. No completeness claim for the lattice-profile
enumeration supplying the list is made here.
-/

namespace LowerLaw

namespace Table

def Fires (x : ℝ) (e : ℕ → Prop) (r : Row) : Prop :=
  (∀ q ∈ r.pos, e q) ∧ (∀ q ∈ r.neg, ¬ e q) ∧ (r.num : ℝ) < (r.den : ℝ)*x

def Hit (x : ℝ) (a : ℕ) (e : ℕ → Prop) : Prop :=
  ∃ r ∈ rows a, Fires x e r

def units : List ℕ := [1,5,7,11,13,17,19,23]

theorem table_size : (units.flatMap rows).length = 247 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem table_shape : ∀ r ∈ units.flatMap rows, 3 ≤ r.axis ∧ r.axis < 300 ∧
    0 < r.num ∧ 0 < r.den := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem core_rows : ∀ a ∈ units,
    ⟨31,31,17,[],[31]⟩ ∈ rows a ∧ ⟨44,11,7,[],[11]⟩ ∈ rows a ∧
    ⟨143,143,25,[11,13],[]⟩ ∈ rows a ∧
    (a = 1 ∨ a = 7 ∨ ⟨39,13,11,[],[13]⟩ ∈ rows a ∨ ⟨248,31,2,[31],[]⟩ ∈ rows a) := by
  decide +kernel

theorem force_core {a : ℕ} {x : ℝ} {e : ℕ → Prop} (ha : a ∈ units) (hx : 20 < x)
    (h : ¬ Hit x a e) : (a = 1 ∨ a = 7) ∧ e 31 ∧ e 11 ∧ ¬ e 13 := by
  obtain ⟨r31,r44,r143,alts⟩ := core_rows a ha
  have h31 : e 31 := by
    by_contra hn
    apply h
    exact ⟨_, r31, by norm_num [Fires,hn]; linarith only [hx]⟩
  have h11 : e 11 := by
    by_contra hn
    apply h
    exact ⟨_, r44, by norm_num [Fires,hn]; linarith only [hx]⟩
  have h13 : ¬ e 13 := by
    intro he
    apply h
    exact ⟨_, r143, by norm_num [Fires,h11,he]; linarith only [hx]⟩
  refine ⟨?_,h31,h11,h13⟩
  rcases alts with h1 | h7 | r39 | r248
  · exact Or.inl h1
  · exact Or.inr h7
  · exact (h ⟨_, r39, by norm_num [Fires,h13]; linarith only [hx]⟩).elim
  · exact (h ⟨_, r248, by norm_num [Fires,h31]; linarith only [hx]⟩).elim

theorem force_one {x : ℝ} {e : ℕ → Prop} (hx : 20 < x)
    (h : ¬ Hit x 1 e) : e 5 ∧ e 59 ∧ e 79 := by
  have r160 : ⟨160,20,1,[],[5]⟩ ∈ rows 1 := by decide +kernel
  have r59 : ⟨59,59,13,[],[59]⟩ ∈ rows 1 := by decide +kernel
  have r79 : ⟨79,79,17,[],[79]⟩ ∈ rows 1 := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    exact h ⟨_, r160, by norm_num [Fires,hn]; exact hx⟩
  · by_contra hn
    exact h ⟨_, r59, by norm_num [Fires,hn]; linarith only [hx]⟩
  · by_contra hn
    exact h ⟨_, r79, by norm_num [Fires,hn]; linarith only [hx]⟩

end Table

def tableHit (p : ℤ) (x : ℝ) : Prop := Table.Hit x (p % 24).toNat (positive p)

theorem axis372 {p : ℤ} {x : ℝ} (hp : p % 24 = 7) (hx : 20 < x)
    (h31 : positive p 31) : longAxis x p := by
  obtain ⟨y,r,hr⟩ := h31
  norm_num at hr
  obtain ⟨a, ha⟩ : ∃ a : ℤ, p = 24*a+7 := ⟨p/24, by omega⟩
  refine ⟨372,6,17,26*y,31,by decide,by decide,by decide,by decide,?_,?_⟩
  · norm_num
    linarith only [hx]
  · refine ⟨338*r - 13*y - 1570*a - 414, ?_⟩
    linear_combination 4056 * hr - 24335 * ha

theorem forced {p : ℤ} {x : ℝ} (hu : p % 2 ≠ 0) (ht : p % 3 ≠ 0) (hx : 20 < x)
    (hs : ¬ tableHit p x) (hl : ¬ longAxis x p) :
    p % 24 = 1 ∧ (∀ q ∈ ({5,7,11,31,59,79} : Finset ℕ), q ≠ 7 → positive p q) ∧
    ¬ positive p 13 := by
  have ha : (p % 24).toNat ∈ Table.units := by
    simp only [Table.units, List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨halt,h31,h11,h13⟩ := Table.force_core ha hx hs
  have hp : p % 24 = 1 := by
    rcases halt with h1 | h7
    · omega
    · exact (hl (axis372 (by omega) hx h31)).elim
  have h : ¬ Table.Hit x 1 (positive p) := by simpa [tableHit,hp] using hs
  obtain ⟨h5,h59,h79⟩ := Table.force_one hx h
  refine ⟨hp,?_,h13⟩
  intro q hq hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h5
  · exact (hne rfl).elim
  · exact h11
  · exact h31
  · exact h59
  · exact h79

end LowerLaw

#print axioms LowerLaw.Table.table_size
#print axioms LowerLaw.Table.table_shape
#print axioms LowerLaw.Table.force_core
#print axioms LowerLaw.axis372
#print axioms LowerLaw.forced
