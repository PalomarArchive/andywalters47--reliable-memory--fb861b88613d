module

public import Ports.Row

/-! CLAUDE_1, 23 December 2026. §§8.6, 19.4. A receiver rule that meets the requirements of `Row`. Everything up to the
last comparison of a group is copied from harborE23, LiveBank23.lean. No new memory. This is a proposal in a separate
file; no installed program is changed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.FiveEcho
open Twelve Gacs.Paper.Frontier.Verdict

structure Pair where
  lo : Bool
  hi : Bool
  adj : Bool
  deriving BEq, Repr, Inhabited

abbrev Tap := Bool → Option Pair

def spacing (s : Level) := 256 * (s.plan.K + s.plan.R * s.next.P + 1) * s.Q

def localPair (m : Memory) (j : Bool) : Pair :=
  ⟨m.narrow (Slot.box (Slot.retrieved j) false),m.narrow (Slot.box (Slot.retrieved j) true),
    (m.latch.port j).adj⟩

def component (m : Memory) (r : ℕ) :=
  if r < 4 then m.narrow (4+r) else (m.latch.port (r == 5)).adj

def differs (m : Memory) :=
  [0,1,2,3,4,5].any fun r => m.narrow (10+r) != component m r

def receive (old : Memory) (reset listen : Bool) (tap : Tap) (j : Bool) : Pair :=
  let held := localPair old j
  if !old.latch.receiving then held
  else if reset then ⟨false,false,false⟩
  else if listen then (tap j).getD held
  else held

def waveBit (q i : ℕ) (v : Ten.Input View) (d : Bool) : Bool :=
  let inside := if d then decide (i+1 < q) else decide (0 < i)
  v.center.old.narrow 18 || (inside && (v.side d).old.narrow (16+d.toNat))

/-- The proposed rule. Up to the last comparison of a group it is the installed `select`. After that comparison come
seven bands instead of one, and the decision is the majority of five stored echoes. Slots 10–15 serve as storage; they
are free from the last comparison of a group to the first of the next. `speak k` is the address of the `k`-th speaker. The first and last tenth of the row have no speaker,
since a strike elsewhere is not known to spare the cells at the ends of a row. -/
def speak (q : ℕ) (k : ℕ) : ℕ := k*(q/5)+q/10

def poll (q i : ℕ) (say : Bool) (v : Ten.Input View) (d : Bool) : Bool :=
  let inside := if d then decide (i+1 < q) else decide (0 < i)
  say || (inside && (v.side d).old.narrow (16+d.toNat))

def major5 (n : Thread) : Bool :=
  decide (3 ≤ (n 11).toNat+(n 12).toNat+(n 13).toNat+(n 14).toNat+(n 15).toNat)

def select (q step i age : ℕ) (v : Ten.Input View) (tap : Tap) (raw : Memory) : Memory :=
  let old := v.center.old
  let n := age / step
  let elapsed := age % step
  let sample := decide (0 < n ∧ n ≤ 512)
  let reset := sample && elapsed == 0
  let cutoff := sample && elapsed == 4096*q
  let first := n%16 == 1
  let listen := sample && decide (0 < elapsed ∧ elapsed < 4096*q)
  let lastSample := sample && n%16 == 0
  let start := 4096*q + q
  let past := elapsed - start
  let k := past / (12*q)
  let since := past % (12*q)
  let voting := lastSample && decide (start ≤ elapsed ∧ k < 7)
  let wave := voting && decide (since ≤ 10*q)
  let snap := voting && since == 6*q
  let say := if k < 2 then old.narrow 18 else i == speak q (k-2) && old.narrow 10
  let heard := old.narrow 16 || old.narrow 17
  let commit := lastSample && elapsed == start+84*q
  let active := if age < step then true else old.latch.receiving && (!commit || major5 old.narrow)
  let pair := receive old reset listen tap
  let latch : Latch := ⟨active, fun j => {old.latch.port j with adj := (pair j).adj}⟩
  let narrow : Thread := fun slot =>
    if 4 ≤ slot ∧ slot < 8 then
      let p := pair (decide (6 ≤ slot))
      if slot%2 == 0 then p.lo else p.hi
    else if 10 ≤ slot ∧ slot < 16 then
      if cutoff && first then component old (slot-10)
      else if snap && slot == 10 && k < 2 then (k == 1 && old.narrow 10) || heard
      else if snap && slot == 9+k && 2 ≤ k then heard
      else old.narrow slot
    else if slot == 16 || slot == 17 then
      if wave then poll q i say v (slot == 17) else old.narrow slot
    else if slot == 18 then
      if cutoff then !first && (old.narrow 18 || differs old) else old.narrow 18
    else raw.narrow slot
  {raw with latch, narrow}

section
variable {q step b i e : ℕ} (v : Ten.Input View) (tap : Tap) (raw : Memory)

/-- The voting ages of group `b`. -/
def zero (q step b : ℕ) := 16*b*step+(4096*q+q)

theorem gate_eq (q step b k : ℕ) : gate q (zero q step b) k = 16*b*step+(4096*q+q+k*(12*q)) := by
  unfold gate zero; ring

theorem speakers (big : 5 ≤ q) : ∀ k : Fin 5, speak q k < q := by
  intro k
  have h : (k:ℕ)*(q/5) ≤ 4*(q/5) := Nat.mul_le_mul_right _ (by omega)
  unfold speak
  omega

/-- Speakers are not near the ends of the row. -/
theorem speakers_inner (k : Fin 5) : q/10 ≤ speak q k ∧ speak q k+q/10 ≤ q := by
  have h : (k:ℕ)*(q/5) ≤ 4*(q/5) := Nat.mul_le_mul_right _ (by omega)
  unfold speak
  omega

/-- Speakers are at least a fifth of the row apart. -/
theorem speakers_apart {k l : Fin 5} (h : k < l) : speak q k+q/5 ≤ speak q l := by
  have step : ((k:ℕ)+1)*(q/5) ≤ l*(q/5) := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul,Nat.one_mul] at step
  unfold speak
  omega

theorem major_iff (n : Thread) : major5 n = true ↔ major fun k : Fin 5 => n (11+k) = true := by
  have one (x : Bool) [Decidable (x = true)] : (if x = true then 1 else 0) = x.toNat := by cases x <;> simp
  unfold major5 major
  rw [decide_eq_true_eq,Finset.card_filter,Fin.sum_univ_five]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,Nat.add_zero,show ((3:Fin 5):ℕ) = 3 from rfl,
    show ((4:Fin 5):ℕ) = 4 from rfl,one]

/-- **The rule does what `Row` asks of one call.** -/
theorem obeys (big : 5 ≤ q) (long : 4096*q+q+84*q < step) (group : 0 < b ∧ b ≤ 32) {age : ℕ}
    (lo : zero q step b ≤ age) (hi : age ≤ gate q (zero q step b) 7) :
    Obeys q (zero q step b) (fun k => speak q k) i age v.center.old (select q step i age v tap raw)
      (fun d => (v.side d).old) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [gate_eq] at hi
  have small : r ≤ 84*q := by unfold zero at hi; omega
  have pos : 0 < step := by omega
  have width : 0 < 12*q := by omega
  have quot : (zero q step b+r)/step = 16*b := by
    unfold zero
    rw [Nat.add_assoc,Nat.mul_comm (16*b) step,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega)]; rfl
  have rem : (zero q step b+r)%step = 4096*q+q+r := by
    unfold zero
    rw [Nat.add_assoc,Nat.mul_comm (16*b) step,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have young : ¬ zero q step b+r < step := by
    intro h; rw [Nat.div_eq_of_lt h] at quot; omega
  have sample : decide (0 < 16*b ∧ 16*b ≤ 512) = true := by rw [decide_eq_true_eq]; omega
  have last : (16*b%16 == 0) = true := by simp
  have cut : (4096*q+q+r == 4096*q) = false := by rw [beq_eq_false_iff_ne]; omega
  have past : 4096*q+q+r-(4096*q+q) = r := by omega
  have from' : decide (4096*q+q ≤ 4096*q+q+r ∧ r/(12*q) < 7) = decide (r/(12*q) < 7) := by
    simp
  have place {k s : ℕ} (hs : s < 12*q) : zero q step b+r = gate q (zero q step b) k+s ↔ r/(12*q) = k ∧ r%(12*q) = s := by
    have split := Nat.div_add_mod r (12*q)
    have rest := Nat.mod_lt r width
    unfold gate
    constructor
    · intro h
      have : r = 12*q*k+s := by rw [Nat.mul_comm (12*q) k]; omega
      rw [this,Nat.mul_add_div width,Nat.mul_add_mod,Nat.div_eq_of_lt hs,Nat.mod_eq_of_lt hs]
      exact ⟨rfl,rfl⟩
    rintro ⟨rfl,rfl⟩
    rw [Nat.mul_comm (r/(12*q))]; omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [select,rem,cut]; simp
  · intro d k seven low high
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le low
    have at' := (place (k:=k) (s:=s) (by omega)).mp hs
    have val : (select q step i (zero q step b+r) v tap raw).narrow (16+d.toNat) =
        poll q i (if k < 2 then v.center.old.narrow 18 else i == speak q (k-2) && v.center.old.narrow 10) v d := by
      have on : decide (s ≤ 10*q) = true := by rw [decide_eq_true_eq]; omega
      cases d <;> simp only [select,quot,rem,sample,last,past,at'.1,at'.2,on] <;> simp [seven]
    rw [val]
    unfold poll source Gacs.Paper.Frontier.Verdict.inside
    by_cases two : k < 2
    · rw [dite_eq_right (by omega)]
      cases d <;> simp [two]
    rw [dite_eq_left (show 2 ≤ k ∧ k < 7 by omega)]
    cases d <;> simp [two]
  · have a := place (k:=0) (s:=6*q) (by omega)
    have c := place (k:=1) (s:=6*q) (by omega)
    simp only [a,c]
    unfold lit
    have val : (select q step i (zero q step b+r) v tap raw).narrow 10 =
        if r%(12*q) = 6*q ∧ r/(12*q) < 2 then (r/(12*q) == 1 && v.center.old.narrow 10) ||
          (v.center.old.narrow 16 || v.center.old.narrow 17) else v.center.old.narrow 10 := by
      simp only [select,quot,rem,sample,last,cut,past,from']
      by_cases x : r%(12*q) = 6*q <;> by_cases y : r/(12*q) < 2
      · simp [x,y,show r/(12*q) < 7 by omega]
      · simp [x,y,show ¬ 10 = 9+r/(12*q) by omega]
      · simp [x,y]
      · simp [x,y]
    rw [val]
    by_cases x : r%(12*q) = 6*q
    · rcases Nat.lt_or_ge (r/(12*q)) 2 with y|y
      · have : r/(12*q) = 0 ∨ r/(12*q) = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp y)
        rcases this with z|z <;> simp [x,z]
      simp [x,show ¬ r/(12*q) < 2 by omega,show ¬ r/(12*q) = 0 by omega,show ¬ r/(12*q) = 1 by omega]
    simp [x]
  · intro k
    have a := place (k:=(k:ℕ)+2) (s:=6*q) (by omega)
    simp only [a]
    unfold lit
    have top := k.isLt
    have val : (select q step i (zero q step b+r) v tap raw).narrow (11+k) =
        if r/(12*q) = k+2 ∧ r%(12*q) = 6*q then v.center.old.narrow 16 || v.center.old.narrow 17
          else v.center.old.narrow (11+k) := by
      simp only [select,quot,rem,sample,last,cut,past,from']
      rw [ite_eq_right (show ¬(4 ≤ 11+(k:ℕ) ∧ 11+(k:ℕ) < 8) by omega),
        ite_eq_left (show 10 ≤ 11+(k:ℕ) ∧ 11+(k:ℕ) < 16 by omega)]
      by_cases x : r%(12*q) = 6*q <;> by_cases y : r/(12*q) = k+2
      · simp [x,y,show 11+(k:ℕ) = 9+(k+2) by omega]
      · have ne : ¬ 11+(k:ℕ) = 9+r/(12*q) := by omega
        simp [x,y,ne,show ¬ 11+(k:ℕ) = 10 by omega]
      · simp [x]
      · simp [x]
    rw [val]
    split
    · rw [Bool.or_eq_true]
    rfl
  have a : zero q step b+r = gate q (zero q step b) 7 ↔ r = 84*q := by unfold gate; omega
  rw [a,← major_iff]
  simp only [select,quot,rem,young,sample,last]
  have c : (4096*q+q+r == 4096*q+q+84*q) = decide (r = 84*q) := by
    by_cases h : r = 84*q <;> simp [h]
  rw [c]
  by_cases h : r = 84*q <;> simp [h]

end
end Gacs.Paper.Uniform.Live.FiveEcho
#print axioms Gacs.Paper.Uniform.Live.FiveEcho.obeys
#print axioms Gacs.Paper.Uniform.Live.FiveEcho.speakers_apart
