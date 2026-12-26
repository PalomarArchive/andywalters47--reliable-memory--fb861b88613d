module

public import Gacs.Paper.Uniform.LiveStep23
public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveOutside
public import Gacs.Paper.Uniform.LiveMailActions
public import Gacs.Paper.Uniform.LiveMailWide

/-! Before Compute the only orders of a member call are the lanes and the
receiving bank. The same order codes drive the narrow bits and the wide rows. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

section early
variable {p : Plan} {z : Sample} (md : p.mode = .guarded)
    (mem : (current z).head.member = true) (young : (current z).head.age < z.s.compute)

include young in
theorem early_cut : Access.cut z = false := by
  rw [Access.cut,decide_eq_false_iff_not]
  intro b
  have y : (current z).head.age = z.s.U-1 := b.1.1
  have := stages z.s
  omega

include young in
theorem early_job : Access.job p z = Live.blank := by
  have f : ¬(Access.visit p z).s.process ≤ (current z).head.age := by
    change ¬z.s.process ≤ _
    have := stages z.s
    omega
  have c : (Live.clock (Access.visit p z).s (current z).head.age).computing = false := by
    change decide (z.s.compute ≤ (current z).head.age ∧ _ ) = false
    exact decide_eq_false (by omega)
  simp [Access.job,Visit.issue,f,Visit.compute,c]

include md young in
theorem early_ops : Access.endingOps p z = Deck23.stage z.s (looks (input z)) := by
  have w := early_cut young
  have g := early_job (p:=p) young
  have q : Access.initialOps .guarded z = Deck23.stage z.s (looks (input z)) := rfl
  have c : (Live.clock z.s (current z).head.age).closing = false := by
    change decide ((current z).head.age+1 = z.s.process) = false
    have := stages z.s
    exact decide_eq_false (by omega)
  simp [Access.endingOps,Access.carry,Access.selected,Access.assigned,g,w,md,q,Live.hold,c,Live.blank,carrying]

theorem displayed (o : Orders) (f : Bool → Bool) (a : ∀ j, f j = true) :
    visible (Live.merge o {}) f = o := by
  have unit (r : Ref) : absent f r = false := by unfold absent; cases r.1 <;> simp [a]
  have direct (b : Act) : screen f b = b := by
    cases b <;> simp [screen,copyShown,andShown,unit]
  have l : (fun i => (o.move i).filter (fun q => f q.1)) = o.move := by
    funext i
    cases e : o.move i <;> simp [a]
  have r : (fun i => if (o.move i).any (fun q => !f q.1) then Act.fill false
      else screen f (o.action i)) = o.action := by
    funext i
    cases e : o.move i <;> simp [a,direct]
  exact congrArg₂ (fun g h => Orders.mk o.put o.get g h) l r

variable (seen : ∀ j, Access.sees z j = true)
include md young seen

theorem early_broad : (p.call z).effect.orders = Deck23.stage z.s (looks (input z)) := by
  rw [Access.orders,early_ops md young,Access.wideOps,Access.codecRows,Access.pending,
    early_job young]
  exact displayed _ _ seen

/-- The bits the lanes and nobody else write. -/
theorem early_thin (q : ℕ) (free : Fit23.owned q = false) :
    (p.call z).effect.mail.narrow q =
      weave (looks (input z)) (Live.mirror (Deck23.stage z.s (looks (input z)))) q := by
  have lo : (Access.current z).head.age < (Access.visit p z).s.process := by
    have := stages z.s
    change _ < z.s.process
    omega
  rw [wovenBits p z q (.inr free),show Protection.route _ p.codec (Access.visit p z) _ _ _ = _
      from Protection.before lo _ _ _ _ _ _,
    early_ops md young,Access.narrowOps,Access.pending,early_job young]
  exact congrArg (fun o => weave (looks (input z)) o q) (displayed _ _ seen)

omit seen in
include mem in
/-- The bits of the receiver on an early member call. -/
theorem early_own (q : ℕ) :
    (p.call z).effect.mail.narrow q =
      (Fit23.sel Fit23.realTap z (Fit23.rawly p z).mail).narrow q := by
  rw [Fit23.after_call,Fit23.after_mail,ite_eq_left]
  simp only [Fit23.hot,early_cut young,mem,md,Bool.not_false,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,young⟩

omit seen in
include mem in
theorem early_latch :
    (p.call z).effect.mail.latch = (Fit23.sel Fit23.realTap z (Fit23.rawly p z).mail).latch := by
  rw [Fit23.after_call,Fit23.after_mail,ite_eq_left]
  simp only [Fit23.hot,early_cut young,mem,md,Bool.not_false,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,young⟩
end early

section codes
variable (s : Level) (i : Ten.Input Card)

theorem tap_code (k : Bool) (d : ℕ) (o : Orders) (m : Mutation) (x : ℕ) (b : Bool) :
    Mail.code (Pace23.tapPair k d o m) x b = if x = d then
      (match m with
        | .move _ src => (some (!k,Slot.box src b),(Mail.code o x b).2)
        | .clear => ((Mail.code o x b).1,.fill false)
        | _ => Mail.code o x b) else Mail.code o x b := by
  cases m
  · exact (ite_self _).symm
  · by_cases e : x = d
    · subst e
      rw [ite_eq_left rfl]
      cases b <;> simp [Mail.code,Pace23.tapPair,Orders.constant,Orders.act,Slot.box]
    rw [ite_eq_right e]
    exact Mail.cleared_else _ _ _ _ e
  · exact (ite_self _).symm
  exact Mail.copied o x d b (some (!k),_)

/-- A link slot obeys its own lane only. -/
theorem link_code (k l pay b : Bool) :
    Mail.code (Deck23.lanesOf s i {}) (Slot.link k l pay) b =
      Mail.code ((Pace23.physical s i k l).write k l {}) (Slot.link k l pay) b := by
  have e : ∀ o : Orders, ∀ w : Pace23.Call,
      Mail.code (w.write k l o) (Slot.link k l pay) b =
        Mail.code ((w.edit .pay).write k l .pay ((w.edit .util).write k l .util o)) (Slot.link k l pay) b := by
    intro o w
    unfold Pace23.Call.write
    dsimp only
    cases w.tap with
    | none => rfl
    | some z =>
      dsimp only
      rw [tap_code,tap_code,ite_eq_right (by cases k <;> cases l <;> cases pay <;> decide),
        ite_eq_right (by cases k <;> cases l <;> cases pay <;> decide)]
  rw [e]
  have pp : (Field.pay == Field.pay) = true := rfl
  have up : (Field.util == Field.pay) = false := rfl
  cases k <;> cases l <;> cases pay <;>
    simp [Deck23.lanesOf,List.foldl,Mail.changed,track,Slot.link,pp,up]

theorem stage_link (v : Ten.Input View) (k l pay b : Bool) :
    Mail.code (Deck23.stage s v) (Slot.link k l pay) b =
      Mail.code ((Pace23.physical s (ports v View.card) k l).write k l {}) (Slot.link k l pay) b := by
  rw [← link_code]
  unfold Deck23.stage
  dsimp only
  have r : ∀ j, Slot.link k l pay ≠ Slot.retrieved j := by
    intro j; cases k <;> cases l <;> cases pay <;> cases j <;> decide
  have t : ∀ j, Slot.link k l pay ≠ Slot.received j := by
    intro j; cases k <;> cases l <;> cases pay <;> cases j <;> decide
  split
  · rw [Deck23.bank_else _ _ _ _ _ _ _ _ _ (r _) (t _),Deck23.bank_else _ _ _ _ _ _ _ _ _ (r _) (t _)]
    rfl
  rfl

/-- The two places of the receiving bank for one packet half. -/
def bay (j pay : Bool) := if pay then Slot.received j else Slot.retrieved j

/-- While side j listens and its lane is lit, the bank obeys the lane's own tap. -/
theorem stage_bay (v : Ten.Input View) (j pay b : Bool)
    (mem : v.center.head.member = true) (young : v.center.head.age < s.compute)
    (rec : v.center.old.latch.receiving = true)
    (no : Seal23.resetting s v.center.head.age = false)
    (yes : Seal23.listening s v.center.head.age = true)
    (lit : Deck23.heard v j = true) :
    Mail.code (Deck23.stage s v) (bay j pay) b =
      Mail.code ((Pace23.physical s (ports v View.card) (!j) true).write (!j) true {}) (bay j pay) b := by
  have other : bay j pay ≠ Slot.retrieved (!j) ∧ bay j pay ≠ Slot.received (!j) := by
    cases j <;> cases pay <;> decide
  have here (o : Orders) (h : Mail.code o (bay j pay) b = Mail.idle) :
      Mail.code (Deck23.bank s v (Deck23.heard v) false true o j) (bay j pay) b =
        Mail.code ((Pace23.physical s (ports v View.card) (!j) true).write (!j) true {}) (bay j pay) b := by
    unfold Deck23.bank Pace23.Call.write
    simp only [rec,lit,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    have base : Mail.code (((Pace23.physical s (ports v View.card) (!j) true).edit .pay).write (!j) true .pay
        (((Pace23.physical s (ports v View.card) (!j) true).edit .util).write (!j) true .util {})) (bay j pay) b = Mail.idle := by
      rw [Mail.changed,Mail.changed,ite_eq_right (by cases j <;> cases pay <;> decide),
        ite_eq_right (by cases j <;> cases pay <;> decide)]
      rfl
    change Mail.code (match (Pace23.physical s (ports v View.card) (!j) true).tap with | none => o | some w => Deck23.wide o j w) _ _ = _
    cases (Pace23.physical s (ports v View.card) (!j) true).tap with
    | none => exact h.trans base.symm
    | some w =>
      dsimp only
      unfold Deck23.wide
      rw [Bool.not_not,tap_code,tap_code,tap_code,tap_code,h,base]
  have clear : Mail.code (Deck23.lanes s v {}) (bay j pay) b = Mail.idle :=
    Deck23.spared s (ports v View.card) _ b (by cases j <;> cases pay <;> decide)
  unfold Deck23.stage
  dsimp only
  rw [ite_eq_left (by simp [mem,young]),no,yes]
  cases j
  · rw [Deck23.bank_else s v _ _ _ _ true _ _ (show _ ≠ Slot.retrieved true from other.1) other.2]
    exact here _ clear
  apply here
  rw [Deck23.bank_else s v _ _ _ _ false _ _ (show _ ≠ Slot.retrieved false from other.1) other.2]
  exact clear
end codes

section step
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {y : ℤ} {n : ℕ}
    (ck : Clocked v d n) {job : Wave.Triple s} (fee : Funded v (task job)) (md : p.mode = .guarded)
    (young : (d.port v 0 n y).center.here.age < s.next.compute)
include ck

theorem shown (y : ℤ) (j : Bool) : Access.sees (d.site v 0 n y).blur j = true := by
  change ((d.port v 0 n y).side j).here.live = true
  rw [Drainage.portSide ck]
  change decide ((d.site v 0 n (y+sign j)).data.center.2.1.kind.live) = true
  rw [Seed.member ck]
  decide

theorem here_member (y : ℤ) : (d.port v 0 n y).center.here.member = true := by
  change decide ((d.site v 0 n y).data.center.2.1.kind = .member) = true
  rw [Seed.member ck]; decide

include fee md young

/-- One stored narrow bit after one early call. -/
theorem thin_step (q : ℕ) (small : q < Ribbon.count) (free : Fit23.owned q = false) :
    (d.memo v 0 (n+1) y).narrow q =
      weave (looks (input (d.site v 0 n y).blur))
        (Live.mirror (Deck23.stage s.next (looks (input (d.site v 0 n y).blur)))) q := by
  have r := (Seed.returned ck 0 y fee).narrow q small
  exact r.trans (early_thin md young (shown ck y) q free)

theorem wide_step (n' : Twenty.Box s) :
    d.array v (0+y) (n+1) (Twenty.mailAt n') =
      (d.activeOrder v 0 n y (Deck23.stage s.next (looks (input (d.site v 0 n y).blur)))).sent
        (d.pack v 0 n y) n' := by
  rw [Seed.next_mail ck 0 y fee n',early_broad md young (shown ck y)]
  rfl
end step

section results
/-- What one mutation leaves in half b of its slot: both planes obey it. -/
def leaves (self back : Thread) (m : Mutation) (k pay b : Bool) (slot : ℕ) : Bool :=
  match m with
  | .keep => self (Slot.box slot b)
  | .clear => false
  | .post _ => self (Slot.box (if pay then Slot.display k else Slot.util) b)
  | .move _ src => back (Slot.box src b)

/-- The order code of a mutation on an idle slot. -/
def codeOf (m : Mutation) (k pay b : Bool) : Mail.Code :=
  match m with
  | .keep => Mail.idle
  | .clear => (none,.fill false)
  | .post _ => Mail.read none (Slot.box (if pay then Slot.display k else Slot.util) b)
  | .move _ src => Mail.read (some (!k)) (Slot.box src b)

theorem lane_code (s : Level) (i : Ten.Input Card) (k l pay b : Bool) :
    Mail.code ((Pace23.physical s i k l).write k l {}) (Slot.link k l pay) b =
      codeOf ((Pace23.physical s i k l).edit (if pay then .pay else .util)) k pay b := by
  have pp : (Field.pay == Field.pay) = true := rfl
  have up : (Field.util == Field.pay) = false := rfl
  unfold Pace23.Call.write
  dsimp only
  have base : Mail.code (((Pace23.physical s i k l).edit .pay).write k l .pay
      (((Pace23.physical s i k l).edit .util).write k l .util {})) (Slot.link k l pay) b =
      codeOf ((Pace23.physical s i k l).edit (if pay then .pay else .util)) k pay b := by
    rw [Mail.changed,Mail.changed]
    cases pay
    · rw [ite_eq_right (by cases k <;> cases l <;> decide),ite_eq_left (by cases k <;> cases l <;> decide)]
      change _ = codeOf ((Pace23.physical s i k l).edit .util) k false b
      generalize (Pace23.physical s i k l).edit .util = e
      cases e <;> rfl
    rw [ite_eq_left (by cases k <;> cases l <;> decide),ite_eq_right (by cases k <;> cases l <;> decide)]
    change _ = codeOf ((Pace23.physical s i k l).edit .pay) k true b
    generalize (Pace23.physical s i k l).edit .pay = e
    cases e <;> rfl
  cases (Pace23.physical s i k l).tap with
  | none => exact base
  | some w =>
    dsimp only
    rw [tap_code,tap_code,ite_eq_right (by cases k <;> cases l <;> cases pay <;> decide),
      ite_eq_right (by cases k <;> cases l <;> cases pay <;> decide)]
    exact base

/-- The tap leaves in its bay exactly the packet half; a post never lands. -/
theorem tap_bay (s : Level) (i : Ten.Input Card) (k pay b : Bool) :
    Mail.code ((Pace23.physical s i k true).write k true {}) (bay (!k) pay) b =
      match (Pace23.physical s i k true).tap with
      | none => Mail.idle
      | some w => match (if pay then w.pay else w.data) with
        | .move _ src => Mail.read (some (!k)) (Slot.box src b)
        | .clear => (none,.fill false)
        | _ => Mail.idle := by
  have base : Mail.code (((Pace23.physical s i k true).edit .pay).write k true .pay
      (((Pace23.physical s i k true).edit .util).write k true .util {})) (bay (!k) pay) b = Mail.idle := by
    rw [Mail.changed,Mail.changed,ite_eq_right (by cases k <;> cases pay <;> decide),
      ite_eq_right (by cases k <;> cases pay <;> decide)]
    rfl
  unfold Pace23.Call.write
  dsimp only
  cases (Pace23.physical s i k true).tap with
  | none => exact base
  | some w =>
    dsimp only
    rw [tap_code,tap_code,base]
    cases pay
    · rw [ite_eq_right (show bay (!k) false ≠ Slot.received (!k) by cases k <;> decide),
        ite_eq_left (show bay (!k) false = Slot.retrieved (!k) from rfl)]
      change _ = match w.data with
        | .move _ src => Mail.read (some (!k)) (Slot.box src b)
        | .clear => (none,.fill false)
        | _ => Mail.idle
      cases w.data <;> rfl
    rw [ite_eq_left (show bay (!k) true = Slot.received (!k) from rfl),
      ite_eq_right (show bay (!k) true ≠ Slot.retrieved (!k) by cases k <;> decide)]
    change _ = match w.pay with
      | .move _ src => Mail.read (some (!k)) (Slot.box src b)
      | .clear => (none,.fill false)
      | _ => Mail.idle
    cases w.pay <;> rfl
end results

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
