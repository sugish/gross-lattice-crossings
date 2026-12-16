import Mathlib.NumberTheory.LucasPrimality

/-! # Two Lucas certificates for the lower tail -/

namespace GrossCrossings.Directional

private def residue (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, e =>
    let a := residue p n (e/2)
    (a*a*29^(e%2))%p

private theorem cast_residue (p n e : ℕ) (he : e < 2^n) :
    (residue p n e : ZMod p) = (29 : ZMod p)^e := by
  induction n generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [residue,h]
  | succ n ih =>
    rw [pow_succ] at he
    have h := ih (e/2) (by omega)
    rw [residue]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h, ← pow_add]
    congr 1
    omega

private theorem factor_mem (fs : List ℕ) (hpr : ∀ r ∈ fs, Nat.Prime r)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil =>
    simp at hd
    exact (hq.ne_one hd).elim
  | cons a fs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have ha := hpr a (by simp)
      exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime ha).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (Or.inr
        (ih (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) h))

private theorem lucas_check (p : ℕ) (fs : List ℕ)
    (hp : 1 < p) (hsize : p < 2^160) (hfs : fs.prod = p-1)
    (hpr : fs.all (fun q => decide q.Prime) = true)
    (hone : residue p 160 (p-1) = 1)
    (hneq : fs.all (fun q => decide (residue p 160 ((p-1)/q) % p ≠ 1)) = true) :
    p.Prime := by
  have hsize' : p-1 < 2^160 := by omega
  apply lucas_primality p 29
  · rw [← cast_residue p 160 (p-1) hsize', hone, Nat.cast_one]
  · intro q hq hd he
    have hmem : q ∈ fs := factor_mem fs
      (fun r hr => of_decide_eq_true (List.all_eq_true.mp hpr r hr)) q hq (hfs.symm ▸ hd)
    have hx := of_decide_eq_true (List.all_eq_true.mp hneq q hmem)
    have h := cast_residue p 160 ((p-1)/q) ((Nat.div_le_self _ _).trans_lt hsize')
    rw [he] at h
    have hr := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at hr
    exact hx hr

private def oddFactors : List ℕ :=
  [3,7,11,31,59,79,13,17,19,23,37,41,43,47,67,71,167,191,239,263,311,359,383,431,479]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
theorem tail_prime_79 : Nat.Prime 525894337103761469486372055651706132163961741193 := by
  apply lucas_check _ ([2,2,2,79] ++ oddFactors) <;> decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
theorem tail_prime_16 : Nat.Prime 106510245489369411541543707473763267273713770369 := by
  apply lucas_check _ ([2,2,2,2,2,2,2] ++ oddFactors) <;> decide +kernel

end GrossCrossings.Directional
