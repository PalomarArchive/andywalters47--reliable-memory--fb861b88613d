module

public import Mine.NearLeePen
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! A pen with one full wall. On the side r of the opening no letter of colony o stands at all; on the other side only
none that is a member or near Finish. Then no member of colony o lasts in the opening, whatever its letters of age zero
do: a long row toward the full wall cannot exist, so births come only from the open side, and a walk toward the open side
ends at a member or a letter near Finish just outside. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {f : Gap15.Fields A}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt Table)
open Locus
variable {r : Bool} {n m : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}

/-- A live letter that stays live keeps its index. -/
theorem index_kept (law : Table A) (g : (atCell A ⟨x,t⟩).kind.live) (h : (atCell A ⟨x,u⟩).kind.live)
    (act : Gap15.producedAt A x u t) :
    index (atCell A ⟨x,u⟩).toHead = index (atCell A ⟨x,t⟩).toHead := by
  rcases law.switch _ _ (Table.vertical act h g) with k|k
  · have h₀ : (atCell A ⟨x,u⟩).addr = (atCell A ⟨x,t⟩).addr := k.2
    rw [index,index,h₀]
  obtain ⟨_,_,here,_⟩ := Fifteen.finish_survives k g
  have a₀ : (atCell A ⟨x,t⟩).addr.val = index (atCell A ⟨x,u⟩).toHead := here
  conv_rhs => rw [index,a₀]
  exact (Int.emod_emod _ _).symm

/-- Clean observation of the opening and its two neighbouring columns, with the two walls. -/
structure SidePen (f : Gap15.Fields A) (I : Set ℤ) (r : Bool) (o : ℤ) (a c b : Time) extends Scan f I a b where
  warm : a+A.M.P.upper < c
  short' : b ≤ a+Locus.reachSpan s
  checked : ∀ x ∈ I, Locus.Column A x a b
  scans : ∀ x ∈ I, ∀ j, ∀ v ∈ Set.Icc a b, viewed A (near A x j) v
  full : ∀ x ∈ I, near A x r ∉ I → ∀ u ∈ Set.Icc c b, ¬hosted A o (near A x r) u
  wall : ∀ x ∈ I, near A x (!r) ∉ I → ∀ u ∈ Set.Icc c b, hosted A o (near A x (!r)) u →
    ¬durable (atCell A ⟨near A x (!r),u⟩) 40000
  inner : ∀ x ∈ I, ∀ u, hosted A o x u → ¬endCell (!r) (atCell A ⟨x,u⟩).toHead

namespace SidePen
variable (w : SidePen f I r o a c b)
include w

theorem observe_next (loc : x ∈ I) (j : Bool) (time : u ∈ Set.Icc c b) :
    viewed A (near A x j) u :=
  w.scans _ loc j u ⟨le_self_add.trans (w.warm.le.trans time.1),time.2⟩

/-- Depth links toward the full wall stay inside the opening. -/
theorem follow (loc : x ∈ I) (stop : t ≤ b) (enough : c+n*(2*A.M.P.upper) ≤ t)
    (wrong : hosted A o x t) (high : n < depthAt A x t r) : x+(n:ℤ)*(sign r*A.M.B) ∈ I := by
  induction n generalizing x t with
  | zero => simpa using loc
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at enough
    have begin₀ := w.warm.le.trans (le_self_add.trans (le_self_add.trans enough))
    obtain ⟨v,before,early,write,next,kin,edge⟩ := watched w.ground w.strict.watch
      (w.surveyed loc begin₀ stop) wrong.1 (le_add_self.trans begin₀) high
    have due := le_of_add_le_add_right (enough.trans early.le)
    have past : c ≤ v := le_self_add.trans due
    have hi := before.le.trans stop
    have bad : hosted A o x v :=
      ⟨kin.1,by unfold Twelve.colony;rw [index_kept w.work.table wrong.1 kin.1 write];exact wrong.2⟩
    have other := bad.pair w.width kin edge
    have inside : near A x r ∈ I := by
      by_contra outside
      exact w.full _ loc outside v ⟨past,hi⟩ other
    rw [show x+((↑(n+1:ℕ)):ℤ)*(sign r*A.M.B) =
        near A x r+(n:ℤ)*(sign r*A.M.B) by
          cases r <;> simp [Gap15.near,Ten.shift,sign] <;> ring]
    exact ih inside hi due other next

/-- A live letter of colony o has depth at most 21 toward the full wall. -/
theorem capped (loc : x ∈ I) (enough : c+42*A.M.P.upper ≤ t) (end' : t ≤ b) (bad : hosted A o x t) :
    depthAt A x t r ≤ delta := by
  by_contra! high
  have time : c+(delta:Time)*(2*A.M.P.upper) ≤ t := by
    norm_num [delta,←mul_assoc]
    exact enough
  have no := w.short _ (w.follow loc end' time bad high) x loc
  rw [add_sub_cancel_left] at no
  cases r <;> simp [sign,abs_mul] at no

/-- No member of colony o on the side of the full wall ever asks for a birth here. -/
theorem issuer_at (loc : x ∈ I) (enough : c+44*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : (atCell A ⟨near A x r,t⟩).kind = .member)
    (send : (A.F (A.h (near A x r) t)).wish (!r) = .member) :
    Fifteen.baseAt A ⟨near A x r,t⟩ ≠ o := by
  have ct : c ≤ t := le_self_add.trans enough
  have y : (atCell A ⟨near A x r,t⟩).kind.live := by rw [mem];trivial
  have now := w.observe_next loc r ⟨ct,end'⟩
  have day := le_add_self.trans (w.warm.le.trans ct)
  have head₀ := w.toScan.head_ok now day y
  by_contra fail
  have wrong : hosted A o (near A x r) t :=
    ⟨y,((placed _ _ head₀).1 mem).trans fail⟩
  by_cases inside : near A x r ∈ I
  · obtain ⟨v,before,early,read,_⟩ := reads_back w.ground now y day
    obtain ⟨valid,measure⟩ := (priority _ _).mp (w.strict.write _ _ _ read mem send)
    have parent := valid.2.1
    change (f.repair (A.h (near A x r) v)).toActor.kind = .member at parent
    rw [f.actor] at parent
    have prev : (atCell A ⟨near A x r,v⟩).kind.live := by
      change (A.F (A.h (near A x r) v)).kind.live
      rw [parent]; trivial
    have bad : hosted A o (near A x r) v :=
      ⟨prev,by unfold Twelve.colony; rw [index_kept w.work.table y prev read];exact wrong.2⟩
    change delta < ((f.repair (A.h (near A x r) v)).toActor.depth (!(!r))).val at measure
    rw [f.actor,Bool.not_not] at measure
    rw [show c+44*A.M.P.upper=c+42*A.M.P.upper+2*A.M.P.upper by ring] at enough
    exact measure.not_ge (w.capped inside (le_of_add_le_add_right (enough.trans early.le))
      (before.le.trans end') bad)
  exact w.full _ loc inside t ⟨ct,end'⟩ wrong

theorem tail (loc : x ∈ I) (atTime : a ≤ u) (last : t ≤ b) :
    Locus.Column A x u t := by
  have col := w.checked x loc
  exact ⟨col.ground,col.width,col.low,col.high,col.ready.trans atTime,
    fun _ h r => col.check _ ⟨atTime.trans_lt h.1,h.2.trans last⟩ r,
    fun j _ h => col.other j _ ⟨atTime.trans h.1,h.2.trans last⟩⟩

/-- A member or a letter near Finish was there for 312 dwells, or it is a member born from a member on the open side. -/
theorem held (loc : x ∈ I) (enough : c+44*A.M.P.upper ≤ u) (ut : u ≤ t) (end' : t ≤ b)
    (bad : hosted A o x t) (old : durable (atCell A ⟨x,t⟩) 40000) :
    Column.unbroken A x u t ∨ ∃ v ∈ Set.Icc u t, belonging A o (near A x (!r)) v := by
  have begin₀ : a ≤ u := le_self_add.trans (w.warm.le.trans (le_self_add.trans enough))
  have col := w.tail loc begin₀ end'
  have limit : t ≤ u+reachSpan s := end'.trans (w.short'.trans (add_le_add_left begin₀ _))
  by_cases m : (atCell A ⟨x,t⟩).kind = .member
  · by_contra! no
    obtain ⟨lost,none⟩ := no
    obtain ⟨u',v,j,h⟩ := col.broken w.work.table w.germ (Gap15.within_J
      (limit.trans (add_le_add_right (le_self_add.trans (inside_full s)) _))) (by
        have q := w.work.table.budget.cover
        unfold Gap15.lossJ at q
        omega) (o:=Fifteen.baseAt A ⟨x,t⟩) ⟨rfl,m⟩ lost
    have parent := h.parent w.work.table col
    have offered := (h.grant.issued (h.kept v ⟨le_rfl,h.latest⟩).2 w.work.heal).2.2.2.1
    have date := h.prior.le.trans h.latest
    have early := w.warm.le.trans (le_self_add.trans (enough.trans ut))
    have legal := w.toScan.head_ok (w.surveyed loc early end') (le_add_self.trans early) bad.1
    have name : Fifteen.baseAt A ⟨x,t⟩ = o := ((placed x _ legal).1 m).symm.trans bad.2
    rw [name] at parent
    by_cases side : j = r
    · subst j
      exact w.issuer_at loc (enough.trans h.first.le) (date.trans end') parent.2 offered parent.1
    have flip : j = !r := by cases j <;> cases r <;> simp_all
    subst j
    exact none u' ⟨h.first.le,date⟩ parent
  left
  have stock : Mature (atCell A ⟨x,t⟩) 40000 := ⟨bad.1,m,old.resolve_left m⟩
  refine col.old_unbroken w.work.table w.germ limit stock ?_
  have h := w.room
  unfold Gap15.lossJ Gap15.budgetJ
  rw [show Gap15.attribUnits=846302829 by decide]
  omega

/-- One step toward the open side, at most 312 dwells back. -/
theorem step (kill : Purging A) (loc : x ∈ I) (enough : c+44*A.M.P.upper ≤ u) (eq : u+312*A.M.P.upper = t)
    (end' : t ≤ b) (bad : hosted A o x t) (old : durable (atCell A ⟨x,t⟩) m) (cap : m+402 ≤ 40000) :
    near A x (!r) ∈ I ∧ ∃ v ∈ Set.Icc u t, hosted A o (near A x (!r)) v ∧
      durable (atCell A ⟨near A x (!r),v⟩) (m+402) := by
  have pos := A.M.P.pos.trans_le A.M.P.ordered
  have ut : u ≤ t := le_self_add.trans eq.le
  have cu : c ≤ u := le_self_add.trans enough
  have au : a+A.M.P.upper ≤ u := w.warm.le.trans cu
  have finish {v : Time} (hv : v ∈ Set.Icc u t) (h : hosted A o (near A x (!r)) v)
      (d : durable (atCell A ⟨near A x (!r),v⟩) (m+402)) : near A x (!r) ∈ I := by
    by_contra outside
    exact w.wall _ loc outside v ⟨cu.trans hv.1,hv.2.trans end'⟩ h (d.more cap)
  rcases w.held loc enough ut end' bad (old.more (by omega)) with kept|⟨v,hv,par⟩
  swap
  · have live : (atCell A ⟨near A x (!r),v⟩).kind.live := by
      rw [show (atCell A ⟨near A x (!r),v⟩).kind = .member from par.2]; trivial
    have legal := w.toScan.head_ok (w.observe_next loc (!r) ⟨cu.trans hv.1,hv.2.trans end'⟩)
      (le_add_self.trans (au.trans hv.1)) live
    have h : hosted A o (near A x (!r)) v := ⟨live,((placed _ _ legal).1 par.2).trans par.1⟩
    exact ⟨finish hv h (.inl par.2),v,hv,h,.inl par.2⟩
  obtain ⟨g,hg⟩ : ∃ g, g = u+46*A.M.P.upper := ⟨_,rfl⟩
  have gt : g+266*A.M.P.upper = t := by rw [hg,←eq]; ring
  have late : u+A.M.P.upper < g := by
    rw [hg]
    refine add_lt_add_right ?_ _
    exact lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_pos_right (by norm_num) pos)
  have ug : u ≤ g := le_self_add.trans late.le
  have begin₀ : a ≤ u := le_self_add.trans au
  have col := w.tail loc begin₀ end'
  have back (i) (l : g ≤ i) (h : i ≤ t) : hosted A o x i ∧ durable (atCell A ⟨x,i⟩) (m+401) := by
    obtain ⟨live,same⟩ := col.preserved w.work.table kept (late.trans_le l) h le_rfl ⟨bad.1,rfl⟩
    have seen := w.surveyed loc (au.trans (ug.trans l)) (h.trans end')
    obtain ⟨trace⟩ := col.lifetime (z':=⟨x,t⟩) h
      (fun v k => col.old_live kept ((late.trans_le l).trans_le k.1) k.2 w.work.table bad.1)
      (late.trans_le l) le_rfl seen (end'.trans (w.short'.trans (add_le_add_left begin₀ _)))
    have price : t ≤ i+266*A.M.P.upper := gt.ge.trans (add_le_add_left l _)
    rw [col.high] at price
    exact ⟨⟨live,by unfold Twelve.colony;rw [same];exact bad.2⟩,
      (Fence.previous trace w.work.table old).more (Nat.add_le_add_left (trace.calls price) _)⟩
  have run : IntervalChecks A.M A.h x g t :=
    ⟨w.ground.tests,w.ground.regular.right,w.ground.regular.finite,
      fun i l e => (w.ground.letters _ (back i l e).1.1).1,
      fun i l e => (w.survey _ loc i (le_self_add.trans (au.trans (ug.trans l))) (e.trans end')).2⟩
  obtain ⟨i,l,h,off⟩ := kill.interrupt run gt.le
  obtain ⟨str,prior⟩ := back i l h
  have ui := ug.trans l
  have edge := w.inner x loc i str
  have grant : supportsAt (neighborsAt A x i) (!r) := by
    by_contra miss
    apply off
    refine ⟨!r,⟨str.1,miss,w.toScan.unprotected prior (by omega) edge⟩,.inl ?_⟩
    rw [Bool.not_not]
    exact w.capped loc (le_trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) (enough.trans ui)) (h.trans end') str
  obtain ⟨kin,cross⟩ := Locus.contact grant
  have start := au.trans ui
  have first := w.toScan.head_ok (w.surveyed loc start (h.trans end')) (le_add_self.trans start) str.1
  have nxt := str.pair w.width kin edge
  have last := w.toScan.head_ok (w.observe_next loc (!r) ⟨cu.trans ui,h.trans end'⟩) (le_add_self.trans start) nxt.1
  obtain ⟨_,due⟩ := ancient_peer first last prior edge kin cross
  exact ⟨finish ⟨ui,h⟩ nxt due,i,⟨ui,h⟩,nxt,due⟩

set_option maxRecDepth 4096 in
theorem through (kill : Purging A) (loc : x ∈ I) (end' : t ≤ b)
    (e : c+44*A.M.P.upper+(n:Time)*(312*A.M.P.upper) ≤ t)
    (bad : hosted A o x t) (old : durable (atCell A ⟨x,t⟩) m) (cap : m+402*n ≤ 40000) :
    x+(n:ℤ)*(sign (!r)*A.M.B) ∈ I := by
  induction n generalizing x t m with
  | zero => simpa using loc
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at e
    obtain ⟨u,q⟩ := exists_add_of_le (le_add_self.trans e : 312*A.M.P.upper ≤ t)
    rw [add_comm] at q
    have early := le_of_add_le_add_right (e.trans q.le)
    obtain ⟨next,v,stamp,str,lag⟩ := w.step kill loc (le_self_add.trans early) q.symm end' bad old (by omega)
    rw [show x+((↑(n+1:ℕ)):ℤ)*(sign (!r)*A.M.B) = near A x (!r)+(n:ℤ)*(sign (!r)*A.M.B) by
      cases r <;> simp [Gap15.near,Ten.shift,sign] <;> ring]
    exact ih next (stamp.2.trans end') (early.trans stamp.1) str lag (by omega)

/-- No member of colony o, and no letter of it near Finish, stands in the opening 6596 dwells after the start. -/
theorem cleared (kill : Purging A) (loc : x ∈ I) (late : c+6596*A.M.P.upper ≤ t) (end' : t ≤ b)
    (bad : hosted A o x t) (old : durable (atCell A ⟨x,t⟩) 31558) : False := by
  have time : c+44*A.M.P.upper+(delta:Time)*(312*A.M.P.upper) ≤ t := by
    rw [show c+44*A.M.P.upper+(delta:Time)*(312*A.M.P.upper) = c+6596*A.M.P.upper by
      unfold delta;push_cast;ring]
    exact late
  have absurd := w.short _ (w.through kill loc end' time bad old (by unfold delta; norm_num)) x loc
  rw [add_sub_cancel_left] at absurd
  cases r <;> simp [sign,abs_mul] at absurd

end SidePen

end
end Gacs.Paper.Seventeen
