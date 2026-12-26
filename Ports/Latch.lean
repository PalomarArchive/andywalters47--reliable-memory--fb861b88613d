module

public import Wait.Window
public import Wait.RowFlag
public import Gacs.Paper.Frontier.Local23

/-! CLAUDE_1, 23 December 2026. §§19.4, 20.2. Once a column has closed its mail latch, the four retrieved digits and
both side tags stay as they are until the first rewrite, and the tags stay to the end of the period. Only the column
itself has to survive: nothing is asked of its neighbours or of the rest of the strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open scoped Template.Eval
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4300
set_option maxHeartbeats 2300000
open Loading.Adj Live.Parity.Height
open Live.Parity Deposit.Charge.Any Legal
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {i : ℕ} {s : Six.Schedule e} {t u v w : Time}

theorem compute_big (j : Stage (Assembly.receiver.design g) g.val) : 3*j.s.Q+5642 < j.s.compute := by
  have size := (stages j.s).1
  have := compute j.s (funded j)
  omega

theorem spacing_big (j : Stage (Assembly.receiver.design g) g.val) : 4*j.s.Q+5642 < Seal23.spacing j.s := by
  have size := (stages j.s).1
  have h : 1*j.s.Q ≤ (j.s.plan.K+j.s.plan.R*j.s.next.P+1)*j.s.Q := Nat.mul_le_mul_right _ (by omega)
  have e : Seal23.spacing j.s = 256*((j.s.plan.K+j.s.plan.R*j.s.next.P+1)*j.s.Q) := by unfold Seal23.spacing; rw [mul_assoc]
  omega

/-- The selector leaves a closed latch closed after the first slot. -/
theorem select_latch {q step i age : ℕ} {v : Ten.Input View} {tap : Seal23.Tap} {raw : Memory}
    (shut : v.center.old.latch.receiving = false) (late : step ≤ age) :
    (Seal23.select q step i age v tap raw).latch = v.center.old.latch := by
  unfold Seal23.select Seal23.receive Seal23.localPair
  simp only [shut,Nat.not_lt.mpr late,ite_false,Bool.false_and,Bool.not_false,ite_true]
  rw [← shut]

/-- The selector leaves the retrieved digits alone while the latch is closed. -/
theorem select_digit {q step i age : ℕ} {v : Ten.Input View} {tap : Seal23.Tap} {raw : Memory}
    (shut : v.center.old.latch.receiving = false) (d lane : Bool) :
    (Seal23.select q step i age v tap raw).narrow (Slot.box (Slot.retrieved d) lane) =
      v.center.old.narrow (Slot.box (Slot.retrieved d) lane) := by
  unfold Seal23.select Seal23.receive Seal23.localPair
  simp only [shut,Bool.not_false,ite_true]
  cases d <;> cases lane <;> rfl

/-- The reply to a member which does not cross keeps a closed latch, once the first slot has come. -/
theorem issue_latch {s : Level} {aux : ℕ} {w : Ten.Input View} {adv same : Bool} (mem : w.center.head.member = true)
    (done : w.center.old.latch.receiving = false) (late : Seal23.spacing s ≤ w.center.head.age) (far : ¬w.center.head.age ≤ 4*s.Q) :
    (issueWith Live.Recover.Receiver.program s ⟨.guarded,305,aux⟩ w false adv same).mail.latch = w.center.old.latch := by
  unfold issueWith
  rw [Seal23.patch_mail]
  split
  · exact select_latch done late
  have open' : (decide (1024 ≤ s.plan.K) && (decide (w.center.head.age ≤ 4*s.Q) &&
      unready w.center.head.age w.center.old.latch)) = false := by
    rw [decide_eq_false far,Bool.false_and,Bool.and_false]
  simp only [rawIssue,Bool.false_eq_true,mem,↓reduceIte,armedHear,open',Bool.and_false,hear,done,
    Bool.not_false,Bool.true_or]

/-- One member call with a closed latch, or from Compute on, keeps the whole latch. -/
theorem shut_step {x y : j.L.S} (paid : Ten.allowed j.M.L j.M.Tr x y)
    (member : (j.cell x).2.kind = .member) (still : (j.cell y).2.kind = .member)
    (early : (j.cell x).2.core.val.age.val < j.s.U-1)
    (late : Seal23.spacing j.s ≤ (j.cell x).2.core.val.age.val)
    (shut : (Caller.bank (Ribbon.receiver305 g).frame j.n x).latch.receiving = false) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n y).latch =
      (Caller.bank (Ribbon.receiver305 g).frame j.n x).latch := by
  have big := spacing_big j
  obtain ⟨input,rfl,step⟩ := paid
  have alive : ((Ribbon.receiver305 g).frame.cell j.n y).2.kind.live := by
    change (j.cell y).2.kind.live
    rw [still];decide
  have live : ((Ribbon.receiver305 g).frame.cell j.n input.center).2.kind = .member := member
  obtain ⟨aux,adv,same,panel,mem⟩ := Loading.memoryStep (n:=j.n) (Ribbon.receiver305 g) step alive early.ne
  obtain ⟨_,_,⟨head,old⟩,_⟩ := Caller.Field.fullStep (n:=j.n) (Ribbon.receiver305 g) step alive early.ne
  have age := congrArg Face.age head
  have role := (congrArg Face.member head).trans (decide_eq_true live)
  have shut' := (congrArg (fun m : Memory => m.latch.receiving) old).trans shut
  have hold := issue_latch (s:=j.s) (aux:=aux) (adv:=adv) (same:=same) role shut' (late.trans age.ge) (by
    have : (Caller.Field.portsAt (Ribbon.receiver305 g).frame j.n input).center.head.age = (j.cell input.center).2.core.val.age.val := age
    omega)
  have eq := hold.trans (congrArg Memory.latch old)
  rw [mem]
  refine (Local23.kept _ _ _ ?_).trans eq
  exact (congrArg (Store.latch j.s).ok eq).mpr (Local23.bank_ok _ _ _)

/-- One member call with a closed latch keeps the four retrieved digits up to the first rewrite. -/
theorem digit_step {x y : j.L.S} (paid : Ten.allowed j.M.L j.M.Tr x y)
    (member : (j.cell x).2.kind = .member) (still : (j.cell y).2.kind = .member)
    (addr : (j.cell x).2.core.val.addr.val = i)
    (young : (j.cell x).2.core.val.age.val < enter j.s)
    (shut : (Caller.bank (Ribbon.receiver305 g).frame j.n x).latch.receiving = false) (d lane : Bool) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n y).narrow (Slot.box (Slot.retrieved d) lane) =
      (Caller.bank (Ribbon.receiver305 g).frame j.n x).narrow (Slot.box (Slot.retrieved d) lane) := by
  let a := Ribbon.receiver305 g
  let idx := Slot.box (Slot.retrieved d) lane
  have low : idx < 8 := by cases d <;> cases lane <;> decide
  have small : idx < Live.Ribbon.count := low.trans_le (by decide)
  obtain ⟨input,rfl,step⟩ := paid
  have alive : (a.frame.cell j.n y).2.kind.live := by
    change (j.cell y).2.kind.live
    rw [still];decide
  have live : (a.frame.cell j.n input.center).2.kind = .member := member
  have room := idleRoom (s:=j.s) (funded j)
  have top : j.s.process ≤ j.s.U-1 := by
    have := (stages j.s).2
    omega
  have off : (a.frame.cell j.n input.center).2.core.val.age.val ≠ j.s.U-1 := by
    change (j.cell input.center).2.core.val.age.val ≠ _
    omega
  obtain ⟨aux,adv,⟨head,old⟩,bits⟩ := Caller.Field.fullStep (n:=j.n) a step alive off
  let I := Caller.Field.portsAt a.frame j.n input
  have same : I.center.old = Caller.bank a.frame j.n input.center := old
  have face : I.center.head = Live.face (j.cell input.center).2
      (Caller.bank a.frame j.n input.center).fresh := head
  have now : I.center.head.age = (j.cell input.center).2.core.val.age.val := by rw [face];rfl
  have pos : I.center.head.addr = i := by rw [face];exact addr
  have mem : I.center.head.member = true := by rw [face];exact decide_eq_true live
  by_cases bound : j.s.compute ≤ I.center.head.age
  · have reply := Legal.assigned (k:=idx) (s:=j.s) I adv aux mem bound
      (by rw [now];omega) (Or.inl (low.trans (by decide))) (cmd:=.keep) (by
        rw [now,pos]
        apply Legal.setsOfSilent
        change silentAt Live.Recover.Receiver.program ((localVisit j.s i).compute
          (Live.clock j.s (j.cell input.center).2.core.val.age.val)) idx
        exact Legal.entrySilent _ _ (now ▸ bound) young (by omega))
    rw [same] at reply
    exact (bits idx small).trans reply
  have hot : Seal23.hot j.s ⟨.guarded,305,aux⟩ I.center.head false = true := by
    simp [Seal23.hot,mem,lt_of_not_ge bound,show (Reading.guarded == Reading.guarded) = true from rfl]
  refine (bits idx small).trans ?_
  have mail := Seal23.patch_mail j.s.Q (Seal23.spacing j.s) j.s ⟨.guarded,305,aux⟩ I (Deck23.tap j.s I (Deck23.heard I)) false
    (rawIssue Live.Recover.Receiver.program j.s ⟨.guarded,305,aux⟩ I false adv)
  rw [ite_eq_left hot] at mail
  refine (congrArg (fun m : Memory => m.narrow idx) mail).trans ((select_digit (by rw [same]; exact shut) d lane).trans ?_)
  exact congrArg (fun m : Memory => m.narrow idx) same

/-- A closed latch seen on one column. -/
structure Closed (e : j.RecoveryWindow) (s : Six.Schedule e) (i : ℕ) (v : Time) : Prop where
  date : v ∈ Set.Ico e.u s.summit
  young : heightAt j e.y i v < j.s.compute
  shut : (Post.memory j e.y i v).latch.receiving = false
  paid : Seal23.spacing j.s ≤ heightAt j e.y i v

theorem Column.warmAt (c : Column e s i) (date : t ∈ Set.Ico e.u s.summit)
    (hot : 3*j.s.Q+5642 < heightAt j e.y i t) : j.pinTime e.u Twelve.reach ≤ t := by
  have warm : EarlyStrip.margin j e.u < t := by
    by_contra! cold
    have drift : heightAt j e.y i t ≤ heightAt j e.y i e.u + 2*2820+2 :=
      j.body_drift (n:=2820) (c.run.1.during le_rfl date.1 date.2.le)
        (by rw [Nat.cast_ofNat];exact cold)
        (fun w m => c.run.2.1 w ⟨m.1,m.2.trans_lt date.2⟩)
    have inside : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
    have on := c.on
    have dist := pitch_distance (s:=j.s) (n:=j.s.Q) c.first.2.1 inside i on (by omega) (by omega)
    have smallAge : heightAt j e.y s.pivot e.u + 4223 ≤ j.s.Q := s.above.start
    change (stateRow j.r j.h e.y e.u s.pivot).age.val + 4223 ≤ j.s.Q at smallAge
    change heightAt j e.y i t ≤ (stateRow j.r j.h e.y e.u i).age.val + _ + _ at drift
    omega
  refine le_trans ?_ warm.le
  rw [Stage.pin_cost]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem Column.up (c : Column e s i) (date : t ∈ Set.Ico e.u s.summit)
    (hot : 3*j.s.Q+5642 < heightAt j e.y i t) (tv : t ≤ v) (endAt : v ≤ s.summit) :
    heightAt j e.y i t ≤ heightAt j e.y i v :=
  Curtain.clock c.run (c.warmAt date hot) tv endAt

/-- **The latch of a surviving column never changes again after it has closed.** -/
theorem Column.latch (c : Column e s i) (z : Closed e s i v) (vt : v ≤ t) (last : t < s.summit) :
    (Post.memory j e.y i t).latch = (Post.memory j e.y i v).latch := by
  have life := c.run.1.during z.date.1 vt last.le
  exact Crossing.localTrace (a:=Ribbon.receiver305 g) (j:=j) (o:=e.y) (i:=i)
    (fun _ m => m.latch = (Crossing.memory (Ribbon.receiver305 g) j e.y i v).latch)
    life (fun w d => c.run.2.1 w ⟨z.date.1.trans d.1,d.2.trans_lt last⟩) rfl (by
      intro a b ha hb _ auth _ ih
      have da : a ∈ Set.Ico e.u s.summit := ⟨z.date.1.trans ha.1,ha.2.trans last⟩
      refine (shut_step auth (life.live a ⟨ha.1,ha.2.le⟩) (life.live b hb) (c.run.2.1 a da) ?_ ?_).trans ih
      · have paid := z.paid
        have big := spacing_big j
        exact paid.trans (c.up z.date (by omega) ha.1 da.2.le)
      exact (congrArg Latch.receiving ih).trans z.shut)

/-- The retrieved digits stay as well, as long as the column has not entered its first rewrite. -/
theorem Column.digits (c : Column e s i) (z : Closed e s i v) (vt : v ≤ t) (last : t < s.summit)
    (young : ∀ w ∈ Set.Ico v t, heightAt j e.y i w < enter j.s) (d lane : Bool) :
    Post.digit j e.y i t d lane = Post.digit j e.y i v d lane := by
  have life := c.run.1.during z.date.1 vt last.le
  have both := Crossing.localTrace (a:=Ribbon.receiver305 g) (j:=j) (o:=e.y) (i:=i)
    (fun _ m => m.narrow (Slot.box (Slot.retrieved d) lane) =
      (Crossing.memory (Ribbon.receiver305 g) j e.y i v).narrow (Slot.box (Slot.retrieved d) lane))
    life (fun w d => c.run.2.1 w ⟨z.date.1.trans d.1,d.2.trans_lt last⟩) rfl (by
      intro a b ha hb _ auth _ ih
      have da : a ∈ Set.Ico e.u s.summit := ⟨z.date.1.trans ha.1,ha.2.trans last⟩
      exact (digit_step auth (life.live a ⟨ha.1,ha.2.le⟩) (life.live b hb) (c.position da) (young a ha)
        ((congrArg Latch.receiving (c.latch z ha.1 da.2)).trans z.shut) d lane).trans ih)
  exact both

/-- At the first call of the rewrites the column still holds what its closed latch held. -/
theorem Column.opening (c : Column e s i) (z : Closed e s i v) (b : Beat e s i (enter j.s) t) (d lane : Bool) :
    Serving.plane j e.y t i (Slot.box (Slot.retrieved d) lane) = Post.digit j e.y i v d lane := by
  have entry : j.s.compute ≤ enter j.s := Nat.le_add_right _ _
  have big := compute_big j
  have vt : v ≤ t := by
    by_contra! late
    have up := c.mono b.date b.age.ge late.le z.date.2.le
    have := z.young
    have := b.age
    omega
  refine c.digits z vt b.date.2 (fun w h => ?_) d lane
  by_contra! old
  exact h.2.not_ge (b.before c le_rfl ⟨z.date.1.trans h.1,h.2.trans b.date.2⟩ old)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.Column.opening
