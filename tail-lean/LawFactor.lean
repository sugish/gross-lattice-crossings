import Mathlib

/-!
# A prime factor detects every composite obstruction

The strict inequalities concern the real cutoff. The sign predicate
`e` is arbitrary. We only use it at prime divisors of the candidate.
The multiplier comparison follows the argument in TailDivisor.
-/

namespace LowerLaw

def small (x : ℝ) (e : ℕ → Prop) (q : ℕ) : Prop :=
  q.Prime ∧ e q ∧
    ((q % 24 = 13 ∧ (q:ℝ) < 3*x) ∨
     (q % 24 = 17 ∧ ((q:ℝ) < x ∨ (e 7 ∧ (q:ℝ) < 25*x/7))) ∨
     (q % 24 = 19 ∧ (q:ℝ) < 5*x) ∨
     (q % 24 = 23 ∧ (q:ℝ) < 25*x))

def danger (x : ℝ) (D : ℕ) : Prop :=
  (D % 24 = 13 ∧ (D:ℝ) < 3*x) ∨ (D % 24 = 17 ∧ (D:ℝ) < x) ∨
  (D % 24 = 19 ∧ (D:ℝ) < 3*x) ∨ (D % 24 = 23 ∧ (D:ℝ) < 25*x)

private def outside (a : ℕ) : Prop :=
  a % 24 = 13 ∨ a % 24 = 17 ∨ a % 24 = 19 ∨ a % 24 = 23

set_option maxHeartbeats 1500000 in
private theorem outside_mul {a b : ℕ} (h : outside (a*b)) : outside a ∨ outside b := by
  let O := fun n : ℕ => n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23
  have tab : ∀ i j : Fin 24, O ((i.val*j.val)%24) → O i.val ∨ O j.val := by
    unfold O
    decide +kernel
  change O ((a*b)%24) at h
  rw [Nat.mul_mod] at h
  exact tab ⟨a%24, Nat.mod_lt _ (by decide)⟩ ⟨b%24, Nat.mod_lt _ (by decide)⟩ h

private theorem outside_factor (n : ℕ) (ho : outside n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ outside q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 1 < n := by unfold outside at ho; omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
    obtain ⟨m,he⟩ := hd
    rw [he] at ho
    rcases outside_mul ho with h | h
    · exact ⟨p,hp,⟨m,he⟩,h⟩
    · have hm : 0 < m := by unfold outside at h; omega
      have hlt : m < n := by rw [he]; exact lt_mul_of_one_lt_left hm hp.one_lt
      obtain ⟨q,hq,hdq,hqo⟩ := ih m hlt h
      exact ⟨q,hq,hdq.trans (by rw [he]; exact dvd_mul_left m p),hqo⟩

private def lo (q : ℕ) : ℕ :=
  if q % 24 = 13 then 3 else if q % 24 = 17 then 1 else if q % 24 = 19 then 5 else 25

private def hi (D : ℕ) : ℕ :=
  if D % 24 = 17 then 1 else if D % 24 = 23 then 25 else 3

private theorem lower_bound {x : ℝ} {e : ℕ → Prop} {q : ℕ} (hp : q.Prime) (he : e q)
    (ho : outside q) (h : ¬small x e q) : (lo q : ℝ)*x ≤ q := by
  refine le_of_not_gt fun hq => h ⟨hp,he,?_⟩
  rcases ho with a | a | a | a <;> simp [lo,a] at hq <;> simp [a,hq]

private theorem upper_bound {x : ℝ} {D : ℕ} (h : danger x D) :
    outside D ∧ (D:ℝ) < (hi D : ℝ)*x := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> simp [outside,hi,a,b]

set_option maxHeartbeats 1000000 in
private theorem exceptional {m q D : ℕ} (he : D = m*q) (hm : 0 < m)
    (ho : outside q) (hd : outside D) (h : m * lo q < hi D) :
    q % 24 = 17 ∧ m = 7 := by
  have hmod : D % 24 = (m % 24 * (q % 24)) % 24 := by rw [he,Nat.mul_mod]
  unfold outside at hd
  unfold hi at h
  rcases ho with a | a | a | a <;> rw [a] at hmod <;> simp only [lo,a] at h <;>
    split_ifs at h <;> omega

/-- The witness can be taken among prime divisors of D. -/
theorem factor_dvd {x : ℝ} {e : ℕ → Prop} {D : ℕ} (hx : 0 < x) (hD : danger x D)
    (hs : ∀ q : ℕ, q.Prime → q ∣ D → e q) : ∃ q : ℕ, q ∣ D ∧ small x e q := by
  obtain ⟨hd,hu⟩ := upper_bound hD
  obtain ⟨q,hq,hdiv,ho⟩ := outside_factor D hd
  have he := hs q hq hdiv
  refine ⟨q,hdiv,?_⟩
  by_cases hs' : small x e q
  · exact hs'
  obtain ⟨m,hm⟩ := hdiv
  rw [Nat.mul_comm] at hm
  have hm0 : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [hm,this,outside] at hd
  have hlt : m * lo q < hi D := by
    have h := mul_le_mul_of_nonneg_left (lower_bound hq he ho hs')
      (Nat.cast_nonneg (α := ℝ) m)
    rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, ← hm] at h
    exact_mod_cast lt_of_mul_lt_mul_right (h.trans_lt hu) hx.le
  obtain ⟨a,rfl⟩ := exceptional hm hm0 ho hd hlt
  have h7 : e 7 := hs 7 (by decide) ⟨q,hm⟩
  have hD23 : D % 24 = 23 := by rw [hm,Nat.mul_mod,a]
  refine ⟨hq,he,Or.inr <| Or.inl ⟨a,Or.inr ⟨h7,?_⟩⟩⟩
  simp [hi,hD23] at hu
  rw [hm,Nat.cast_mul] at hu
  norm_num at hu
  linarith only [hu]

theorem factor {x : ℝ} {e : ℕ → Prop} {D : ℕ} (hx : 0 < x) (hD : danger x D)
    (hs : ∀ q : ℕ, q.Prime → q ∣ D → e q) : ∃ q : ℕ, small x e q := by
  obtain ⟨q,_,h⟩ := factor_dvd hx hD hs
  exact ⟨q,h⟩

end LowerLaw

#print axioms LowerLaw.factor_dvd
#print axioms LowerLaw.factor
