import Mathlib.Data.Nat.Prime.Basic

/-!
# First-hit masses through time 20

The finite input is the list of events exported from short_events() and
long_events(20) in check_law.py, retaining times at most 20 and grouping
equal tests with different unit residues. A positive literal q requests
(-6*p/q) = 1, a negative literal -q requests -1. This input and the model
of equally likely unit residues and independent fair signs are hypotheses
of the calculation. No local lattice classification or density theorem is
proved here. The reference table is read independently from atoms.csv.
-/
namespace GrossCrossings.Directional.HeadMass

def units : List ℕ := [1,5,7,11,13,17,19,23]

structure Test where
  axis : ℕ
  signs : List ℤ
  allowed : List ℕ

structure Batch where
  num : ℕ
  den : ℕ
  tests : List Test

def batches : List Batch :=
  [
   ⟨23,25,[⟨23,[23],units⟩]⟩,
   ⟨13,11,[⟨39,[-13],[5,11,17,23]⟩]⟩,
   ⟨55,41,[⟨55,[5,-11],units⟩]⟩,
   ⟨11,7,[⟨44,[-11],units⟩]⟩,
   ⟨5,3,[⟨15,[5],[5,11,17,23]⟩]⟩,
   ⟨31,17,[⟨31,[-31],units⟩]⟩,
   ⟨47,25,[⟨47,[47],units⟩]⟩,
   ⟨21,11,[⟨63,[-7],[5,11,17,23]⟩]⟩,
   ⟨7,3,[⟨84,[7],[7,19]⟩]⟩,
   ⟨71,25,[⟨71,[71],units⟩]⟩,
   ⟨7,2,[⟨56,[7],[5,11,13,19]⟩]⟩,
   ⟨11,3,[⟨132,[11],[5,17]⟩]⟩,
   ⟨19,5,[⟨76,[19],units⟩,⟨95,[5,19],units⟩]⟩,
   ⟨4,1,[⟨96,[],[19]⟩]⟩,
   ⟨13,3,[⟨39,[13],[1,7,13,19]⟩]⟩,
   ⟨59,13,[⟨59,[-59],units⟩]⟩,
   ⟨79,17,[⟨79,[-79],units⟩]⟩,
   ⟨119,25,[⟨119,[7,17],units⟩]⟩,
   ⟨5,1,[⟨20,[5],[7,11,19,23]⟩,⟨80,[5],[7,11,19,23]⟩]⟩,
   ⟨143,25,[⟨143,[11,13],units⟩]⟩,
   ⟨19,3,[⟨228,[19],[1,13]⟩]⟩,
   ⟨13,2,[⟨104,[13],[1,11,17,19]⟩]⟩,
   ⟨167,25,[⟨167,[167],units⟩]⟩,
   ⟨191,25,[⟨191,[191],units⟩]⟩,
   ⟨23,3,[⟨276,[23],[11,23]⟩]⟩,
   ⟨43,5,[⟨215,[5,43],units⟩]⟩,
   ⟨19,2,[⟨152,[19],[1,7,17,23]⟩]⟩,
   ⟨239,25,[⟨239,[239],units⟩]⟩,
   ⟨29,3,[⟨87,[29],[5,11,17,23]⟩]⟩,
   ⟨31,3,[⟨372,[31],[7,19]⟩]⟩,
   ⟨263,25,[⟨263,[263],units⟩]⟩,
   ⟨287,25,[⟨287,[7,41],units⟩]⟩,
   ⟨35,3,[⟨420,[5,7],[5,17]⟩]⟩,
   ⟨37,3,[⟨111,[37],[1,7,13,19]⟩]⟩,
   ⟨311,25,[⟨311,[311],units⟩]⟩,
   ⟨25,2,[⟨200,[5],[5,7,13,23]⟩]⟩,
   ⟨67,5,[⟨335,[5,67],units⟩]⟩,
   ⟨43,3,[⟨516,[43],[1,13]⟩]⟩,
   ⟨359,25,[⟨359,[359],units⟩]⟩,
   ⟨383,25,[⟨383,[383],units⟩]⟩,
   ⟨31,2,[⟨248,[31],[5,11,13,19]⟩]⟩,
   ⟨47,3,[⟨564,[47],[11,23]⟩]⟩,
   ⟨407,25,[⟨407,[11,37],units⟩]⟩,
   ⟨17,1,[⟨68,[17],[1,5,13,17]⟩]⟩,
   ⟨431,25,[⟨431,[431],units⟩]⟩,
   ⟨53,3,[⟨159,[53],[5,11,17,23]⟩]⟩,
   ⟨91,5,[⟨455,[5,7,13],units⟩]⟩,
   ⟨55,3,[⟨660,[5,11],[7,19]⟩]⟩,
   ⟨37,2,[⟨296,[37],[1,11,17,19]⟩]⟩,
   ⟨479,25,[⟨479,[479],units⟩]⟩,
   ⟨59,3,[⟨708,[59],[5,17]⟩]⟩,
   ⟨20,1,[⟨160,[-5],[1,17]⟩]⟩]

/-- Time is stored as a numerator-denominator pair and mass in units of 2^-28. -/
abbrev Row := (ℕ × ℕ) × ℕ

def expected : List Row :=
  [
   ((23,25),134217728),
   ((13,11),33554432),
   ((55,41),25165824),
   ((11,7),25165824),
   ((5,3),8388608),
   ((31,17),20971520),
   ((47,25),10485760),
   ((21,11),1048576),
   ((7,3),2097152),
   ((71,25),3670016),
   ((7,2),786432),
   ((11,3),131072),
   ((19,5),1376256),
   ((4,1),262144),
   ((13,3),524288),
   ((59,13),294912),
   ((79,17),147456),
   ((119,25),24576),
   ((5,1),16384),
   ((143,25),8192),
   ((167,25),49152),
   ((191,25),24576),
   ((43,5),5120),
   ((239,25),9728),
   ((31,3),2048),
   ((263,25),3840),
   ((287,25),384),
   ((37,3),1728),
   ((311,25),864),
   ((25,2),128),
   ((67,5),80),
   ((43,3),288),
   ((359,25),184),
   ((383,25),92),
   ((31,2),32),
   ((17,1),24),
   ((431,25),18),
   ((479,25),9),
   ((20,1),6)]

/-- The second component lists the literals already fixed. -/
abbrev Cube := ℕ × List ℤ

def start : List Cube := units.map (fun a => (a, []))

/-- Remove exactly the assignments satisfying all literals. An untested
sign splits the cube into two halves. The failing half is retained and
the matching half is tested against the remaining requirements. -/
def exclude : List ℤ → Cube → List Cube
  | [], _ => []
  | q :: qs, c =>
    if c.2.contains q then exclude qs c
    else if c.2.contains (-q) then [c]
    else (c.1, (-q)::c.2) :: exclude qs (c.1, q::c.2)

def removeTest (s : List Cube) (t : Test) : List Cube :=
  s.flatMap fun c =>
    if t.allowed.contains c.1 then exclude t.signs c else [c]

/-- At a fixed unit residue, a full sign assignment survives the split
exactly once if it was present and fails the test. Complementarity is
required only at literals actually used in this test. -/
theorem exclude_count (σ : ℤ → Bool) (qs : List ℤ) (c : Cube)
    (hop : ∀ q ∈ qs, σ (-q) = !σ q) :
    ((exclude qs c).filter (fun v => v.2.all σ)).length =
      if c.2.all σ && !(qs.all σ) then 1 else 0 := by
  induction qs generalizing c with
  | nil => simp [exclude]
  | cons q qs ih =>
    have hq := hop q (by simp)
    have hr : ∀ r ∈ qs, σ (-r) = !σ r := fun r h => hop r (List.mem_cons_of_mem _ h)
    rw [exclude]
    split
    · rename_i h
      rw [ih c hr]
      by_cases h' : c.2.all σ = true
      · have hσ := List.all_eq_true.mp h' q (List.contains_iff_mem.mp h)
        simp [hσ]
      · simp [h']
    split
    · rename_i h
      by_cases h' : c.2.all σ = true
      · have hσ := List.all_eq_true.mp h' (-q) (List.contains_iff_mem.mp h)
        rw [hq] at hσ
        have h0 : σ q = false := by simpa using hσ
        simp [h',h0]
      · simp [h']
    by_cases hσ : σ q = true <;> by_cases hc : c.2.all σ = true <;>
      simp [hq, hσ, hc, ih _ hr]

def weight (s : List Cube) : ℕ :=
  (s.map fun c => 2^(25-c.2.length)).sum

/-- Record the loss of surviving mass at a batch, dropping zero jumps.
The final row uses denominator zero to mark the residual. A failing
width or mass check returns an empty list instead of a complete trace. -/
def replay : List Batch → List Cube → List Row
  | [], s => [((0,0),weight s)]
  | b :: bs, s =>
    let s' := b.tests.foldl removeTest s
    let x := weight s
    let y := weight s'
    if y > x ∨ ¬ (s'.all fun c => c.2.length ≤ 25) then []
    else if x = y then replay bs s'
    else ((b.num,b.den),x-y) :: replay bs s'

def ordered : List Batch → ℕ → ℕ → Bool
  | [], _, _ => true
  | b :: bs, n, d =>
    decide (0 < b.den ∧ n*b.den < b.num*d ∧ b.num ≤ 20*b.den) &&
    ordered bs b.num b.den

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem event_shape :
    batches.length = 52 ∧
    (batches.map (fun b => b.tests.length)).sum = 54 ∧
    (batches.flatMap fun b => b.tests.map fun t => t.allowed.length).sum = 295 ∧
    ordered batches 0 1 = true := by decide +kernel

set_option maxRecDepth 12000 in
theorem reference_total :
    expected.length = 39 ∧ weight start = 2^28 ∧
    (expected.map Prod.snd).sum + 3 = 2^28 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem first_hit_masses :
    replay batches start = expected ++ [((0,0),3)] := by decide +kernel

/-- Times and axes are compatible with an integral layer m via
x = d/(24m-d). The absolute literals are precisely the prime divisors
of d greater than 3. Since d < 2^10, exponent 9 suffices. -/
def validTest (b : Batch) (t : Test) : Bool :=
  let support := t.signs.map Int.natAbs
  decide (3 ≤ t.axis ∧ t.axis < 1024 ∧
    24*b.num ∣ (b.num+b.den)*t.axis ∧
    t.allowed ≠ [] ∧ t.allowed.Nodup ∧ (∀ a ∈ t.allowed, a ∈ units) ∧
    support.Nodup ∧ (∀ q ∈ support, 5 ≤ q ∧ q.Prime ∧ q ∣ t.axis) ∧
    t.axis ∣ (6*support.prod)^9)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem event_validation :
    (batches.all fun b => b.tests.all (validTest b)) = true := by decide +kernel

/-- The fractions in the slope and mass columns of the published table. -/
def fractions : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [
   ((8,23),(1,2)),
   ((4,13),(1,8)),
   ((16,55),(3,32)),
   ((3,11),(3,32)),
   ((4,15),(1,32)),
   ((8,31),(5,64)),
   ((12,47),(5,128)),
   ((16,63),(1,256)),
   ((5,21),(1,128)),
   ((16,71),(7,512)),
   ((3,14),(3,1024)),
   ((7,33),(1,2048)),
   ((4,19),(21,4096)),
   ((5,24),(1,1024)),
   ((8,39),(1,512)),
   ((12,59),(9,8192)),
   ((16,79),(9,16384)),
   ((24,119),(3,32768)),
   ((1,5),(1,16384)),
   ((28,143),(1,32768)),
   ((32,167),(3,16384)),
   ((36,191),(3,32768)),
   ((8,43),(5,262144)),
   ((44,239),(19,524288)),
   ((17,93),(1,131072)),
   ((48,263),(15,1048576)),
   ((52,287),(3,2097152)),
   ((20,111),(27,4194304)),
   ((56,311),(27,8388608)),
   ((9,50),(1,2097152)),
   ((12,67),(5,16777216)),
   ((23,129),(9,8388608)),
   ((64,359),(23,33554432)),
   ((68,383),(23,67108864)),
   ((11,62),(1,8388608)),
   ((3,17),(3,33554432)),
   ((76,431),(9,134217728)),
   ((84,479),(9,268435456)),
   ((7,40),(3,134217728))]

def rowsAgree : List Row → List ((ℕ × ℕ) × (ℕ × ℕ)) → Bool
  | [], [] => true
  | ((n,d),m) :: xs, ((a,b),(c,e)) :: ys =>
    decide (0 < d ∧ 0 < n ∧ 0 < b ∧ 0 < e ∧ 0 < m ∧
            6*n*a = (n+d)*b ∧ m*e = 2^28*c) && rowsAgree xs ys
  | _, _ => false

set_option maxRecDepth 12000 in
theorem all_fractions : rowsAgree expected fractions = true := by decide +kernel

set_option maxRecDepth 12000 in
theorem mass_above_quarter :
    ((expected.filter fun r => r.1.1 < 2*r.1.2).map Prod.snd).sum * 256 =
      247 * 2^28 := by decide +kernel

end GrossCrossings.Directional.HeadMass
