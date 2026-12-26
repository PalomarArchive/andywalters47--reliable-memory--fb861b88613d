module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveScalarEntry

/-! §§19.1, 19.7. At the Process entry the Hold bank on the scalar rail is already the
full header code word of the deterministic result, the eight check symbols in the
high boxes included. Each good result request leaves this code word in its vote bank,
no later Compute job writes either box of that bank, and the closing election acts on
both boxes. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section
open Seventeen Desk Desk.Wave
open scoped Template.Eval

private theorem selectTop (i : Ten.Input View) (o : Orders) (shown : Bool → Bool)
    (e : o.move 9 = none) :
    weave i (visible (merge (mirror (o.majority Slot.hold (Slot.vote 0) (Slot.vote 1)
        (Slot.vote 2))) {}) shown) 9 =
      Live.majority (i.center.old.narrow 11) (i.center.old.narrow 13) (i.center.old.narrow 15) := by
  have m : sharedSlot 9 = true := by decide
  have n : Ribbon.stored 9 = true := by decide
  have a : lines i.center 11 = i.center.old.narrow 11 := rfl
  have b : lines i.center 13 = i.center.old.narrow 13 := rfl
  have c : lines i.center 15 = i.center.old.narrow 15 := rfl
  simp [weave,visible,merge,mirror,Orders.majority,Orders.act,Slot.hold,Slot.box,Slot.vote,
    e,m,n,actBit,atSide,screen,absent,a,b,c]

/-- The closing election also fills the high box of Hold from the high boxes of the votes. -/
theorem selectHoldTop (advance : Bool) {i : Ten.Input View} {s : Level} (C : ℕ)
    (z : i.center.head.member = true) (stop : i.center.head.age+1 = s.process)
    (cost : 2+2*((C+42)*s.Q)+2*s.Q ≤ Eval.unit s) :
    (issueWith wires s ⟨.guarded,C,Access.utility s.next⟩ i false advance).mail.narrow 9 =
      Live.majority (i.center.old.narrow 11) (i.center.old.narrow 13) (i.center.old.narrow 15) := by
  let y := i.center
  let j : Visit := ⟨s,y.head.addr,C⟩
  have b : j.issue (Access.utility s.next) y.head y.old.votes.order = blank := by
    rw [Visit.issue,ite_eq_right (fun h => (show y.head.age < j.s.process by
      change i.center.head.age < s.process;omega).not_ge h.1),ite_eq_left z]
    exact finalBlank j cost _ stop
  have hi := stages s
  have k : s.compute ≤ i.center.head.age := by omega
  have done : (clock s i.center.head.age).closing = true := decide_eq_true stop
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late s wires _ i false advance _ k]
  simp only [rawIssue]
  change (⟨s,i.center.head.addr,C⟩ : Visit).issue (Access.utility s.next)
    i.center.head i.center.old.votes.order = blank at b
  simp only [b,z,ite_true,Bool.false_and,Bool.false_eq_true,ite_false,hold,done,
    Protection.before (show i.center.head.age < s.process by omega)]
  have u := Gacs.Paper.Uniform.Live.Deck23.spared s (ports i View.card) Slot.hold true (by decide)
  have stopMail (l : Latch) (u : Bool → Offer) (o : Orders) :
      getBoth s .guarded i.center.head.age l u o = o := by simp [getBoth,getSide,k]
  rw [stopMail]
  have early : (if (Reading.guarded == Reading.guarded) = true then Gacs.Paper.Uniform.Live.Deck23.stage s i
      else send s .guarded (ports i View.card) {}) = Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports i View.card) {} := Gacs.Paper.Uniform.Live.Deck23.stage_late s i k
  rw [early]
  exact selectTop i (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports i View.card) {}) (fun j => (i.side j).head.live)
    (congrArg Prod.fst u)

end
end Gacs.Paper.Uniform.Live.Systematic

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun
open RS

/-- The high box of the vote bank `l`. -/
def topOf (l : Fin 3) := dest l + 1

section quiet
variable (w : Visit) (l : Fin 3)
    (addr : Wave.inside w.s w.addr) (ok : Height.Scale w.s.plan r)

theorem topOdd {a : ℕ} : topOf l ≠ 2*a := by unfold topOf dest;omega

theorem topOff {a : ℕ} (off : a ≠ Slot.vote l.val) : Warp.away (topOf l) a := by
  have e := digit l
  unfold Warp.away Live.low Live.high Slot.box
  simp only [Bool.toNat_false,Bool.toNat_true]
  unfold topOf
  unfold dest at *
  unfold Systematic.relay Slot.work
  omega

include addr ok in
theorem safeLegalTop (a t : ℕ) : spare (w.legalize a t) (topOf l) := by
  unfold Visit.legalize
  dsimp only
  split
  · exact quietZero _ rfl
  split
  · exact quietZero _ rfl
  split
  · exact decoder _ _ _ _ (topOdd l)
  apply encoder _ _ _ _ _ addr ok (.inl rfl)
  · left;unfold Slot.check;omega
  apply topOff
  have e (u : ℕ) : Slot.check u ≠ Slot.vote l.val := by unfold Slot.check Slot.vote;omega
  exact e _

include addr ok in
theorem safePrepareTop (a t : ℕ) : spare (w.prepare a t) (topOf l) := by
  unfold Visit.prepare
  dsimp only
  split
  · apply safeLegalTop w l addr ok
  generalize t - (if a == 0 then 6*w.legalPeriod else 0) = u
  split
  · exact decoder _ _ _ _ (topOdd l)
  split
  · exact quietZero _ rfl
  split
  · exact decoder _ _ _ _ (topOdd l)
  have e (b : Bool) : topOf l ≠ Systematic.pin (.adjArgument b) := by
    have d := digit l
    unfold topOf
    cases b <;> simp [Systematic.pin,Track.number] <;> omega
  have f (b : Bool) : (Scope.adjacent b).number ≠ 6 := by cases b <;> decide
  exact directPin _ (.adjacent _) _ _ _ (e _) (f _)

theorem safeFlagsTop (t : ℕ) : spare (w.flags t) (topOf l) := by
  unfold Visit.flags
  dsimp only
  have f (b : Bool) : (Scope.adjacent b).number ≠ 6 := by cases b <;> decide
  split
  · exact quietZero _ rfl
  split
  · exact quietZero _ rfl
  split <;> exact directPin _ (.adjacent _) _ _ _ (topOdd l) (f _)

include addr ok in
/-- After its own request no Compute job writes the high box of a vote bank. -/
theorem safeComputeTop (n : ℕ) (lo : moment w.s l + w.code ≤ n) :
    spare (w.compute (clock w.s n)) (topOf l) := by
  let c := clock w.s n
  change spare (w.compute c) _
  unfold Visit.compute
  split
  · exact quietZero _ rfl
  rename_i active
  have small : c.round < 3 := by
    by_contra! bad;exact active (by simp [bad])
  split
  · split
    · exact safeFlagsTop w l _
    exact quietZero _ rfl
  split
  · exact safePrepareTop w l addr ok _ _
  split
  · rename_i inTime
    apply encoder _ _ _ _ _ addr ok (.inr (.inl rfl)) (Or.inl (by unfold Slot.vote;omega))
    apply topOff
    intro eq
    have same : c.round = l.val := Nat.add_left_cancel eq
    have e : n-w.s.compute = c.tick + c.round*Eval.span w.s :=
      (Nat.mod_add_div' _ _).symm
    rw [same] at e
    have u : c.unit = Eval.unit w.s := rfl
    unfold moment Wave.due Wave.origin at lo
    omega
  split
  · exact encoder _ _ .random _ _ addr ok (.inr (.inr rfl)) (.inr rfl)
      (topOff l (by unfold Slot.work Slot.vote;omega))
  exact quietZero _ rfl

end quiet

/-- The column of bit `k` of header symbol `g`. -/
def spot (s : Level) (g k : ℕ) := 54*s.P*g+k

theorem spotIn {s : Level} (ok : Height.Scale s.plan r) (g : Fin (Height.checks s+2*4))
    (k : Fin (RS.width (Height.degree s r))) : spot s g.val k.val < s.Q := by
  have a : k.val < 54*s.P := k.isLt.trans_eq (Height.width s ok)
  have b := Nat.mul_le_mul_right (54*s.P) g.isLt
  rw [Nat.succ_mul,Nat.mul_comm g.val] at b
  have f : (Height.checks s+2*4)*(54*s.P) ≤ s.Q := Height.header s ok
  unfold spot
  omega

/-- The information symbols of the deterministic result. -/
def plainBits (v : Literal p m) (y : Wave.Triple s) (r : ℕ)
    (g : Fin (Height.checks s.next)) (k : Fin (RS.width (Height.degree s.next r))) :=
  Upper.readBit (deterministic v y) (spot s.next g.val k.val)

/-- The header code word of the deterministic result. -/
def plainWord (v : Literal p m) (y : Wave.Triple s) (ok : Height.Scale s.plan r) :=
  (RS.binaryCode (n:=Height.checks s.next) (t:=4) (Height.degree s.next r)
    (Height.header_room s.next ok)).encode (plainBits v y r)

variable {root : Turn.seat s.next x = 0}

/-- A good result request prepares the deterministic bit on every column, zero past the stem. -/
theorem preparedEnd (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
    (l : Fin 3) (good : Desk.Wave.Inputs (d.trace v y root) l) {a : ℕ} (b : a < s.next.Q) :
    registers v d x (date s.next a (Pulse.endAge s.next (moment s.next l))) a Header.prepared =
      Upper.readBit (deterministic v y) a := by
  have req := answerCalls h reads md setup l
  have dst : Slot.vote l.val < 30 ∨ Slot.vote l.val = drawSlot :=
    .inl (by unfold Slot.vote;omega)
  have tag : scalarKind .result := .inr (.inl rfl)
  by_cases e₀ : a ≤ Desk.stem Access.fixed s.next
  · rw [Upper.readBit]
    erw [dite_eq_left (Nat.lt_succ_of_le e₀)]
    exact (output reads.cost cap ok codec dst tag req b).symm.trans
      (resultEnd h reads md setup cap ok codec l good ⟨a,Nat.lt_succ_of_le e₀⟩)
  let t := date s.next a (Pulse.endAge s.next (moment s.next l))-1
  have P := (stages s.next).1
  have e : t+1 = date s.next a (Pulse.endAge s.next (moment s.next l)) := by
    unfold t date Pulse.endAge;omega
  have lo : moment s.next l ≤ Wave.count s.next a t := by
    unfold Wave.count t date Pulse.endAge;omega
  have hi : Wave.count s.next a t < Pulse.endAge s.next (moment s.next l) := by
    unfold Wave.count t date Pulse.endAge;omega
  rw [← e,initial reads.cost codec dst tag req b
    (show Pulse.own Header.prepared by unfold Pulse.own Header.prepared;omega) lo hi]
  simp only [Syntax.prepareNarrow,Syntax.preparedBit,Syntax.stop,BusRun.head,
    Scope.number,Int.toNat_natCast,show (5:ℕ) ≠ 6 by decide,show (5:ℕ) ≠ 0 by decide,
    ite_false,written]
  change actBit (BusRun.pin v d x t a) (registers v d x t a Header.prepared)
    (if a < Desk.stem Access.fixed s.next then Act.copy (some true,Ribbon.cpt) else Act.fill false) = _
  rw [ite_eq_right (show ¬a < Desk.stem Access.fixed s.next by omega),Upper.readBit]
  erw [dite_eq_right (show ¬a < Desk.stem Access.fixed s.next+1 by omega)]
  rfl

/-- At the end of a good result request the vote bank holds the code word, checks included. -/
theorem voteCode (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
    (l : Fin 3) (good : Desk.Wave.Inputs (d.trace v y root) l)
    (g : Fin (Height.checks s.next+2*4)) (k : Fin (RS.width (Height.degree s.next r))) :
    registers v d x (date s.next (spot s.next g.val k.val) (halt s.next l))
      (spot s.next g.val k.val)
      (Slot.box (Slot.vote l.val) (decide (¬ g.val < Height.checks s.next))) =
        plainWord v y ok g k := by
  have dst : Slot.vote l.val < 30 := by unfold Slot.vote;omega
  have e := simultaneously reads.cost cap ok codec (.inr (.inl rfl)) (.inl dst)
    (answerCalls h reads md setup l)
  have raw : Stripes.split (Header.raw (Height.checks s.next) (Height.degree s.next r)
      (54*s.next.P) (Pulse.endAge s.next (moment s.next l))
      (Pulse.atAge s.next (BusRun.parallel v d x))) (Fin.last (Seed.width s)) =
        plainBits v y r := by
    funext g k
    rw [Stripes.split,Header.raw,Stripes.stripe_bundle,Pulse.atAge,scalar_bit]
    exact preparedEnd h reads md setup cap ok codec l good
      (spotIn (s:=s.next) ok ⟨g.val,by omega⟩ k)
  let L := Header.identity (Height.checks s.next) (Seed.width s+1)
  have q := congrArg (fun B => Stripes.lane L B (Fin.last (Seed.width s))) e
  change Stripes.lane L (paidAt s.next r (moment s.next l) (Slot.vote l.val)
      (BusRun.parallel v d x)) (Fin.last (Seed.width s)) =
    Stripes.lane L (Stripes.encode _ L _ (Header.raw (Height.checks s.next)
      (Height.degree s.next r) (54*s.next.P) (Pulse.endAge s.next (moment s.next l))
      (Pulse.atAge s.next (BusRun.parallel v d x)))) (Fin.last (Seed.width s)) at q
  rw [Stripes.encode,Stripes.lane_parallel,raw] at q
  have val := congrFun (congrFun q g) k
  rw [Stripes.lane,BusRun.paidAt,Header.read,Stripes.stripe_bundle,Pulse.atAge,scalar_bit] at val
  change registers v d x (date s.next (spot s.next g.val k.val) (halt s.next l))
    (spot s.next g.val k.val)
    (if g.val < Height.checks s.next then Live.low _ else Live.high _) = _ at val
  by_cases l₀ : g.val < Height.checks s.next
  · rw [decide_eq_false (not_not.mpr l₀)]
    rw [ite_eq_left l₀] at val
    exact val
  rw [decide_eq_true l₀]
  rw [ite_eq_right l₀] at val
  exact val

/-- Both boxes of a vote bank stay as the result request left them, up to the closing age. -/
theorem voteKept (h : Colonies v d) (reads : TwoReads v d root y)
    (setup : p.setup = 305) (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (l : Fin 3) (c : Bool) {a : ℕ} (b : a < s.next.Q) :
    (d.memo v x (entry s.next a-1) a).narrow (Slot.box (Slot.vote l.val) c) =
      registers v d x (date s.next a (halt s.next l)) a (Slot.box (Slot.vote l.val) c) := by
  have ain : Wave.inside s.next a := ⟨by omega,by omega⟩
  have lim : halt s.next l + 2*s.next.Q ≤ s.next.process := by
    rw [halt,length _ setup]
    exact (time s.next l (Draw.funded reads.cost)).2
  have endAt : date s.next a (halt s.next l) ≤ entry s.next a-1 := by
    rw [entry_date];have := (stages s.next).1;unfold date;omega
  have mn : s.next.compute ≤ halt s.next l := by
    unfold halt; have := (time s.next l (Draw.funded reads.cost)).1; omega
  cases c
  · refine stable h reads codec ain (k:=Slot.box (Slot.vote l.val) false)
      (by fin_cases l <;> decide) (by fin_cases l <;> decide) ?_ mn endAt (Nat.sub_le _ _)
    intro u g
    rw [halt,length _ setup] at g
    exact safeCompute _ l ain ok _ g
  refine stable h reads codec ain (k:=Slot.box (Slot.vote l.val) true)
    (by fin_cases l <;> decide) (by fin_cases l <;> decide) ?_ mn endAt (Nat.sub_le _ _)
  intro u g
  rw [halt,length _ setup] at g
  exact safeComputeTop _ l ain ok _ g

/-- The idle codec at the closing call: the high box of Hold does not depend on the program. -/
theorem selectAnyTop (advance : Bool) (codec : Need → Rows) {i : Ten.Input View} {s : Level}
    (C : ℕ) (z : i.center.head.member = true) (stop : i.center.head.age+1 = s.process)
    (cost : 2+2*((C+42)*s.Q)+2*s.Q ≤ Eval.unit s) :
    (issueWith codec s ⟨.guarded,C,Access.utility s.next⟩ i false advance).mail.narrow 9 =
      (issueWith wires s ⟨.guarded,C,Access.utility s.next⟩ i false advance).mail.narrow 9 := by
  let y := i.center
  let j : Visit := ⟨s,y.head.addr,C⟩
  have b : j.issue (Access.utility s.next) y.head y.old.votes.order = blank := by
    rw [Visit.issue,ite_eq_right (fun h => (show y.head.age < j.s.process by
      change i.center.head.age < s.process;omega).not_ge h.1),ite_eq_left z]
    exact finalBlank j cost _ stop
  change (⟨s,i.center.head.addr,C⟩ : Visit).issue (Access.utility s.next)
    i.center.head i.center.old.votes.order = blank at b
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late s codec _ i false advance _ (by have := stages s; omega),
    Gacs.Paper.Uniform.Live.Deck23.issue_late s wires _ i false advance _ (by have := stages s; omega)]
  simp only [rawIssue,b,Protection.before (show i.center.head.age < s.process by omega)]
  rfl

/-- The closing election on the high box of Hold. -/
theorem holdTop (h : Colonies v d) (mode : p.mode = .guarded) (reads : TwoReads v d root y)
    (a : Wave.inside s.next i) :
    (d.memo v x (entry s.next i) i).narrow 9 =
      Live.majority ((d.memo v x (entry s.next i-1) i).narrow 11)
        ((d.memo v x (entry s.next i-1) i).narrow 13)
        ((d.memo v x (entry s.next i-1) i).narrow 15) := by
  let T := entry s.next i - 1
  obtain ⟨pos,b,_,_,_⟩ := Wave.arrival s.next a
  have c := (h.sound T (by unfold T;omega) (warmEntry _ _)).clock
  let z := d.site v x T i
  have stage := stages s.next
  have e : Wave.count s.next i T = s.next.process-1 := by
    unfold T;rw [entry_date,last_count];omega
  have age : (current z.blur).head.age = s.next.process-1 :=
    (Seed.located c root a).2.trans (by rw [e,Nat.mod_eq_of_lt (by omega)])
  have pre : (current z.blur).head.age+1 = s.next.process := by omega
  have cut : Access.cut z.blur = false := by
    rw [Access.cut,decide_eq_false_iff_not]
    intro bad
    have late : (current z.blur).head.age = s.next.U-1 := bad.1.1
    omega
  have member : (current z.blur).head.member = true := by
    change decide (z.data.center.2.1.kind = .member) = true
    exact decide_eq_true (Seed.member c x i)
  have w := (Seed.returned c x i reads.cost).narrow 9 (by decide)
  have cfg : p.cfg z.blur.s = ⟨.guarded,p.setup,Access.utility s.next.next⟩ := by
    unfold Plan.cfg;rw [mode];rfl
  have z₁ : (d.memo v x (entry s.next i) i).narrow 9 = (p.call z.blur).effect.mail.narrow 9 := by
    nth_rw 1 [← Nat.sub_add_cancel pos]
    exact w
  rw [z₁,Access.reply,cut,cfg]
  exact (selectAnyTop (i:=Live.looks (Access.input z.blur)) (adv z.blur) p.codec p.setup member pre
    reads.cost.quarter.2).trans (selectHoldTop (adv z.blur)
      (i:=Live.looks (Access.input z.blur)) p.setup member pre reads.cost.quarter.2)

/-- Hold at the Process entry is the full code word of the deterministic result: the
information symbols in the low box, the eight check symbols in the high box. -/
theorem holdCode (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
    (g : Fin (Height.checks s.next+2*4)) (k : Fin (RS.width (Height.degree s.next r))) :
    (d.memo v x (entry s.next (spot s.next g.val k.val)) (spot s.next g.val k.val)).narrow
      (Slot.box Slot.hold (decide (¬ g.val < Height.checks s.next))) = plainWord v y ok g k := by
  have b : spot s.next g.val k.val < s.next.Q := spotIn (s:=s.next) ok g k
  have ain : Wave.inside s.next (spot s.next g.val k.val) := ⟨by omega,by omega⟩
  obtain ⟨bad,gd⟩ := reads.two
  have each (l : Fin 3) (ne : l ≠ bad) :
      (d.memo v x (entry s.next (spot s.next g.val k.val)-1) (spot s.next g.val k.val)).narrow
        (Slot.box (Slot.vote l.val) (decide (¬ g.val < Height.checks s.next))) =
        plainWord v y ok g k :=
    (voteKept h reads setup ok codec l _ b).trans
      (voteCode h reads md setup cap ok codec l (gd l ne) g k)
  by_cases l₀ : g.val < Height.checks s.next
  · rw [decide_eq_false (not_not.mpr l₀)] at each ⊢
    let q : Fin 3 → Bool := fun l =>
      (d.memo v x (entry s.next (spot s.next g.val k.val)-1) (spot s.next g.val k.val)).narrow
        (Slot.box (Slot.vote l.val) false)
    change (d.memo v x (entry s.next (spot s.next g.val k.val)) (spot s.next g.val k.val)).narrow 8 = _
    rw [holdHere h md reads ain]
    change elect q = _
    have f : elect q = Eval.count q := by
      unfold elect Live.majority Eval.count Nine.vote
      cases q 0 <;> cases q 1 <;> cases q 2 <;> rfl
    exact f.trans (Eval.two q _ bad each)
  rw [decide_eq_true l₀] at each ⊢
  let q : Fin 3 → Bool := fun l =>
    (d.memo v x (entry s.next (spot s.next g.val k.val)-1) (spot s.next g.val k.val)).narrow
      (Slot.box (Slot.vote l.val) true)
  change (d.memo v x (entry s.next (spot s.next g.val k.val)) (spot s.next g.val k.val)).narrow 9 = _
  rw [holdTop h md reads ain]
  change elect q = _
  have f : elect q = Eval.count q := by
    unfold elect Live.majority Eval.count Nine.vote
    cases q 0 <;> cases q 1 <;> cases q 2 <;> rfl
  exact f.trans (Eval.two q _ bad each)

end
end Gacs.Paper.Uniform.Live.Parity.Scalar
