module

public import Gacs.Paper.Frontier.RowIdle
public import Gacs.Paper.Frontier.RelayDoor

/-! CLAUDE_1, 23 December 2026. §19.3. On a clean work period the idle quarter leaves, at every pitch, the majority
of the three stored flags the first pass would have read. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Caller.Field WorkBand.Cycle WorkBand.Cycle.Legal

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi u t w : Time} {pivot i k m : ℕ}
    {r : Fin 3}

/-- The gate reads the same bits on the strip as in the call, for any source rail and any output rail. -/
theorem gatedAt {I : Ten.Input View} {x y : ℕ} {src out : j.L.S → Bool} (ne : x ≠ y)
    (on : i < j.s.Q) (h : aligned a j I o i t)
    (source : ∀ (c : View) z, c.old = Caller.bank a.frame j.n z → lines c x = src z)
    (target : ∀ (c : View) z, c.old.narrow = (Caller.bank a.frame j.n z).narrow → lines c y = out z) :
    actBit (visibleRead I) (laneAt j o out i t) (RelayVote.gate j.s.Q i k x y) =
      actBit (RelayVote.read x (laneAt j o src) (laneAt j o out) i t)
        (laneAt j o out i t) (RelayVote.gate j.s.Q i k x y) := by
  have at₀ : visibleRead I (none,x) = laneAt j o src i t := source I.center _ h.1
  have own : visibleRead I (none,y) = laneAt j o out i t := target I.center _ (congrArg Memory.narrow h.1)
  have nxt (b : Bool) (l : b = false → 0 < i) (r' : RelayVote.here i b < j.s.Q) :
      visibleRead I (some b,y) = laneAt j o out (RelayVote.here i b) t := by
    have e := h.2 b l r'
    simp only [visibleRead,absent,Option.any,e.1,Bool.not_true, Bool.false_eq_true,ite_false]
    exact target (I.side b) _ e.2
  have rs : RelayVote.read x (laneAt j o src) (laneAt j o out) i t (none,x) = laneAt j o src i t := by
    simp [RelayVote.read]
  have ro : RelayVote.read x (laneAt j o src) (laneAt j o out) i t (none,y) = laneAt j o out i t := by
    simp [RelayVote.read,ne.symm]
  have rn (b : Bool) : RelayVote.read x (laneAt j o src) (laneAt j o out) i t (some b,y) =
      laneAt j o out (RelayVote.here i b) t := rfl
  have left (l : 0 < i) := nxt false (fun _ => l) (by unfold RelayVote.here;simp;omega)
  have right (h₀ : i+1 < j.s.Q) := nxt true (by simp) h₀
  have size := (stages j.s).1
  unfold RelayVote.gate
  dsimp only
  split_ifs <;> simp only [actBit,at₀,own,rs,ro,rn]
  all_goals try rw [left (by omega)]
  all_goals rw [right (by omega)]

section
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi : Time} {pivot : ℕ}
/-- One stored flag from the end of the first recovery gap on. -/
def heldLate (j : Stage D δ) (o : ℤ) (lo hi : Time) (d : Bool) (i : ℕ) (value : Bool) :=
  ∀ t ∈ Set.Icc lo hi, j.s.compute + (localVisit j.s 0).gap ≤ heightAt j o i t →
    ((Caller.bank D.toTower j.n (j.h (point j o i) t)).latch.port d).adj = value

/-- A window that opens before the first recovery gap is over. -/
def Early (j : Stage D δ) (o : ℤ) (lo : Time) :=
  ∀ i < j.s.Q, heightAt j o i lo + 7000 < j.s.compute + (localVisit j.s 0).gap

theorem earlyStretch (b : Stretch j o lo hi pivot) : Early j o lo := by
  intro i on
  have small := (stages j.s).1
  have warm := compute j.s b.room
  have e := b.small on
  omega

end

variable (p : Passage j o lo hi pivot 0) (low : Early j o lo)
include low

theorem flagMargin (m : ℕ) : ∀ i < j.s.Q, heightAt j o i lo + 7000 < flagStart j.s m := by
  intro i on
  have e := low i on
  unfold flagStart
  omega

include p

omit low in
/-- The three votes of each side execute the spread gate from the stored flag to their own rail. -/
theorem votePerforms (hm : m < 8) (vote : m%4 ≠ 3) :
    Performs j o lo hi (flagStart j.s m) (Live.Ribbon.adj (slotSide m)) (2*Slot.flagCheck (m%4))
      (fun z => ((Caller.bank a.frame j.n z).latch.port (slotSide m)).adj)
      (fun z => (Caller.bank a.frame j.n z).narrow (2*Slot.flagCheck (m%4))) := by
  intro i on u t lower upper act k lt age
  obtain ⟨start,early,_,job⟩ := flagsScheduled (s:=j.s) p.room i hm lt age
  have out : slotOut m = Slot.flagCheck (m%4) := ite_eq_right vote
  have cap : heightAt j o i u + 1 < j.s.process := by
    have := idleRoom (s:=j.s) p.room
    omega
  have small : Slot.flagCheck (m%4) < 25 := by unfold Slot.flagCheck;omega
  obtain ⟨I,agree,step⟩ := rowCall a j p on lower upper act start cap
    (k:=2*Slot.flagCheck (m%4)) (cmd:=RelayVote.operation (rowNeed j.s i m k))
    (by unfold Pulse.own;omega) (by rw [job,← out];exact setsOfRow _ _ _ _)
  rw [voteOrder _ _ _ vote] at step
  refine step.trans (gatedAt a j (k:=k)
    (src:=fun z => ((Caller.bank a.frame j.n z).latch.port (slotSide m)).adj)
    (out:=fun z => (Caller.bank a.frame j.n z).narrow (2*Slot.flagCheck (m%4))) ?_ on agree ?_ ?_)
  · unfold Live.Ribbon.adj;omega
  · intro c z e
    rw [lines,e]
    cases slotSide m <;> rfl
  intro c z e
  rw [lines,feed,ite_eq_left (show Live.Ribbon.stored (2*Slot.flagCheck (m%4)) = true from
    decide_eq_true (Or.inl (by unfold Slot.boxes;omega))),e]

theorem voteValue {value : Bool} (hm : m < 8) (vote : m%4 ≠ 3)
    (tags : trio j.s.Q (heldLate j o lo hi (slotSide m)) value) (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi)
    (hit : heightAt j o i t+1 = flagStart j.s m+347*j.s.Q) :
    Caller.Field.pin a j (2*Slot.flagCheck (m%4)) (atPitch a j o t i) = value := by
  obtain ⟨l,c,q,left,mid,right,h⟩ := tags
  have small : Slot.flagCheck (m%4) < 25 := by unfold Slot.flagCheck;omega
  obtain ⟨u,v,w,hu,hv,hw,out⟩ := physical (by unfold Live.Ribbon.adj;omega) p
    (flagMargin a j low m) (votePerforms a j p hm vote) i on t date hit
  have get {x v n z} (ok : heldLate j o lo hi (slotSide m) x z)
      (seen : spotted j o lo hi (flagStart j.s m) x n v) (pos : 0 < n) :
      laneAt j o (fun z => ((Caller.bank a.frame j.n z).latch.port (slotSide m)).adj) x v = z := by
    exact ok v seen.1 (by have := seen.2;unfold flagStart at this;omega)
  have size := (stages j.s).1
  refine out.trans ?_
  rw [get left hu (by omega),get mid hv (by omega),get right hw (by unfold RelayVote.right;omega)]
  exact h

/-- A rail written in slot `m` and in no later slot up to a given age still has there the value of the end of
that slot. -/
theorem rowBack (on : i < j.s.Q) (range : w ∈ Set.Icc lo hi)
    (after : flagStart j.s m+347*j.s.Q ≤ heightAt j o i w) (cap : heightAt j o i w+1 < j.s.process)
    (later : ∀ d, flagStart j.s m+347*j.s.Q ≤ d → d ≤ heightAt j o i w → d < enter j.s →
      (d-j.s.compute)/slotLong j.s < 8 → slotOut m ≠ slotOut ((d-j.s.compute)/slotLong j.s))
    (input : Time → Bool)
    (last : ∀ ⦃u t : Time⦄, lo < u → t ≤ hi → PhysicalRead j.A (point j o i) u t →
      heightAt j o i u+1 = flagStart j.s m+347*j.s.Q →
      Caller.Field.pin a j (2*slotOut m) (atPitch a j o t i) = input u) :
    ∃ u ∈ Set.Icc lo hi, heightAt j o i u+1 = flagStart j.s m+347*j.s.Q ∧
      Caller.Field.pin a j (2*slotOut m) (atPitch a j o w i) = input u := by
  have size := (stages j.s).1
  have mark : OnRow (2*slotOut m) := by
    have := slotOut_range m
    unfold OnRow;omega
  obtain ⟨u,t,lu,tw,op,hit,_,eq,_⟩ := back p (flagMargin a j low m) on range
    (flagStart j.s m+347*j.s.Q-1) (by omega) (by omega)
    (Caller.Field.pin a j (2*slotOut m)) input (by
      intro x y lx yh real low high
      split
      next same => exact last lx yh real (by omega)
      next far =>
        have past : flagStart j.s m+347*j.s.Q ≤ heightAt j o i x := by omega
        by_cases early : heightAt j o i x < enter j.s
        · have start : j.s.compute ≤ heightAt j o i x := by unfold flagStart at past;omega
          obtain ⟨_,_,e⟩ := rowCall a j p on lx yh real start (by omega) (k:=2*slotOut m)
            (by unfold OnRow at mark;unfold Pulse.own;omega)
            (idleKeep (s:=j.s) start early i (fun few => by
              have := later _ past high early few
              omega))
          exact e
        exact rowKept a j p on lx yh real (not_lt.mp early) (by omega) mark)
  exact ⟨u,⟨lu.le,op.before.le.trans (tw.trans range.2)⟩,by omega,eq⟩

/-- **The voted row.** After the idle quarter every pitch carries the majority of the stored flags. -/
theorem votedRow {d value : Bool} (tags : trio j.s.Q (heldLate j o lo hi d) value) :
    ∀ i < j.s.Q, rowHeld j o lo hi d i value := by
  intro i on w range late cap
  have size := (stages j.s).1
  obtain ⟨total,pos⟩ := slotBudget (s:=j.s) p.room
  have long : slotLong j.s = (localVisit j.s 0).gap+347*j.s.Q := rfl
  let n := if d then 7 else 3
  have hn : n < 8 := by unfold n;split <;> decide
  have rem : n%4 = 3 := by unfold n;split <;> rfl
  have side : slotSide n = d := by unfold n;cases d <;> rfl
  have out : slotOut n = Slot.flag d := by rw [slotOut,ite_eq_left rem,side]
  have quot {x y : ℕ} (h : flagStart j.s x+347*j.s.Q ≤ y) : x+1 ≤ (y-j.s.compute)/slotLong j.s := by
    rw [Nat.le_div_iff_mul_le pos,Nat.succ_mul]
    unfold flagStart at h;omega
  have quot' {x y : ℕ} (h : y < flagStart j.s x+347*j.s.Q) (l : j.s.compute ≤ y) :
      (y-j.s.compute)/slotLong j.s ≤ x := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
    unfold flagStart at h;omega
  have under : flagStart j.s n+347*j.s.Q ≤ enter j.s := by
    have := Nat.mul_le_mul_right (slotLong j.s) (show n+1 ≤ 8 from hn)
    rw [Nat.succ_mul] at this
    unfold flagStart enter;omega
  have tight := idleRoom (s:=j.s) p.room
  let sample (u : Time) (z : ℕ) := Caller.Field.pin a j (2*Slot.flagCheck z) (atPitch a j o u i)
  obtain ⟨u,mem,hit,eq⟩ := rowBack a j p low on range (under.trans late) cap
    (by
      intro y l _ _ top
      have q := quot l
      rw [out]
      generalize (y-j.s.compute)/slotLong j.s = z at q top
      unfold n at q
      cases d <;> simp at q <;> interval_cases z <;> decide)
    (fun u => Live.majority (sample u 0) (sample u 1) (sample u 2))
    (by
      intro u t lu th act age
      obtain ⟨start,early,_,job⟩ := flagsScheduled (s:=j.s) (k:=347*j.s.Q-1) p.room i hn (by omega)
        (show heightAt j o i u = flagStart j.s n+(347*j.s.Q-1) by omega)
      have fine : heightAt j o i u + 1 < j.s.process := by omega
      obtain ⟨I,agree,step⟩ := rowCall a j p on lu th act start fine
        (k:=2*slotOut n) (cmd:=RelayVote.operation (rowNeed j.s i n (347*j.s.Q-1)))
        (by rw [out];unfold Pulse.own Slot.flag;have := Bool.toNat_le d;omega) (by rw [job];exact setsOfRow _ _ _ _)
      rw [tallyOrder _ _ _ rem] at step
      refine step.trans ?_
      have own (z : ℕ) (hz : z < 3) : visibleRead I (none,2*Slot.flagCheck z) = sample u z := by
        change lines I.center _ = _
        rw [lines,feed,ite_eq_left (show Live.Ribbon.stored (2*Slot.flagCheck z) = true from
          decide_eq_true (Or.inl (by unfold Slot.boxes Slot.flagCheck;omega))),agree.1]
        rfl
      unfold RelayVote.ballot
      simp only [actBit,own 0 (by decide),own 1 (by decide),own 2 (by decide)])
  have read (z : ℕ) (hz : z < 3) : sample u z = value := by
    let x := 4*d.toNat+z
    have hx : x < 8 := by have := Bool.toNat_le d;omega
    have xr : x%4 = z := by unfold x;omega
    have xs : slotSide x = d := by unfold x slotSide;cases d <;> simp; omega
    have xo : slotOut x = Slot.flagCheck z := by rw [slotOut,ite_eq_right (by omega),xr]
    have xn : x < n := by unfold x n;cases d <;> simp <;> omega
    have gapStep : flagStart j.s x+347*j.s.Q ≤ heightAt j o i u := by
      have := Nat.mul_le_mul_right (slotLong j.s) xn
      rw [Nat.succ_mul] at this
      unfold flagStart at hit ⊢;omega
    obtain ⟨v,mv,hv,e⟩ := rowBack a j p low on mem gapStep (by omega)
      (by
        intro y l top e _
        have q := quot l
        have q' := quot' (x:=n) (y:=y) (by omega) (by unfold flagStart at l;omega)
        rw [xo]
        generalize (y-j.s.compute)/slotLong j.s = c at q q'
        unfold x at q
        unfold n at q'
        cases d <;> simp at q q' <;> interval_cases z <;> interval_cases c <;> decide)
      (fun v => Caller.Field.pin a j (2*slotOut x) (atPitch a j o v i))
      (by
        intro u t lu th act age
        obtain ⟨start,early,_,job⟩ := flagsScheduled (s:=j.s) (k:=347*j.s.Q-1) p.room i hx (by omega)
          (show heightAt j o i u = flagStart j.s x+(347*j.s.Q-1) by omega)
        have fine : heightAt j o i u + 1 < j.s.process := by omega
        have mark := slotOut_range x
        obtain ⟨I,agree,step⟩ := rowCall a j p on lu th act start fine
          (k:=2*slotOut x) (cmd:=RelayVote.operation (rowNeed j.s i x (347*j.s.Q-1)))
          (by unfold Pulse.own;omega) (by rw [job];exact setsOfRow _ _ _ _)
        have quiet : RelayVote.operation (rowNeed j.s i x (347*j.s.Q-1)) =
            RelayVote.hold (2*slotOut x) := by
          rw [voteOrder _ _ _ (by omega : x%4 ≠ 3),slotOut,ite_eq_right (by omega : ¬x%4 = 3)]
          unfold RelayVote.gate RelayVote.hold
          split_ifs <;> first | rfl | omega
        rw [quiet] at step
        refine step.trans ?_
        change lines I.center (2*slotOut x) = _
        rw [lines,feed,ite_eq_left (show Live.Ribbon.stored (2*slotOut x) = true from
          decide_eq_true (Or.inl (by unfold Slot.boxes;omega))),agree.1]
        rfl)
    have done := voteValue a j p low hx (by omega) (by rw [xs];exact tags) on mv hv
    rw [xr] at done
    rw [xo] at e
    exact e.trans done
  rw [out] at eq
  refine eq.trans ?_
  simp only [read 0 (by decide),read 1 (by decide),read 2 (by decide)]
  cases value <;> rfl

end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj
