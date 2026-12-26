module

public import Gacs.Paper.S17.FenceGrid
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

/-! The library's `Fence` with a corridor of one protected pitch on each side of the opening, in place of 45.
A donor chain moves one pitch at a time, so a wrong live letter inside the opening can only have come from
inside it. Nothing is asked of any cell beyond the first protected pitch, which may be the end of the row.
Generated from `FenceRoute`, `FenceIssuer`, `FenceLate`, `FenceRoll`, `FenceAdvance` and `FenceClear`. -/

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
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}

/-- Clean observation of the opening and its two neighbouring columns, and no wrong live letter one step outside. -/
structure Pen (f : Gap15.Fields A) (I : Set ℤ) (o : ℤ) (a c b : Time) extends Scan f I a b where
  warm : a+A.M.P.upper < c
  short' : b ≤ a+Locus.reachSpan s
  checked : ∀ x ∈ I, Locus.Column A x a b
  scans : ∀ x ∈ I, ∀ j, ∀ v ∈ Set.Icc a b, viewed A (near A x j) v
  wall : ∀ x ∈ I, ∀ j, near A x j ∉ I → ∀ u ∈ Set.Icc c b, ¬stray A o (near A x j) u

namespace Pen
variable (w : Pen f I o a c b)
include w

theorem observe_next (loc : x ∈ I) (j : Bool) (time : u ∈ Set.Icc c b) :
    viewed A (near A x j) u :=
  w.scans _ loc j u ⟨le_self_add.trans (w.warm.le.trans time.1),time.2⟩

/-- Walk actual Watch-depth links without transporting any
old-age bound. A vertical update keeps the index even at Finish.
Each sibling hop keeps the same origin, even across a false cut. -/
theorem follow (loc : x ∈ I) (stop : t ≤ b)
    (enough : c+n*(2*A.M.P.upper) ≤ t)
    (wrong : stray A o x t) (high : n < depthAt A x t j) :
    x+(n:ℤ)*(sign j*A.M.B) ∈ I := by
  induction n generalizing x t with
  | zero => simpa using loc
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at enough
    have begin₀ := w.warm.le.trans (le_self_add.trans (le_self_add.trans enough))
    obtain ⟨v,before,early,write,next,kin,edge⟩ := watched w.ground w.strict.watch
      (w.surveyed loc begin₀ stop) wrong.1 (le_add_self.trans begin₀) high
    have due := le_of_add_le_add_right (enough.trans early.le)
    have past : c ≤ v := le_self_add.trans due
    have broad : durable (atCell A ⟨x,t⟩) s.U := Or.inr (by omega)
    have idx := (w.toScan.retain wrong.1 kin.1 broad write).1
    have bad : stray A o x v := ⟨kin.1,by unfold Twelve.colony;rw [idx];exact wrong.2⟩
    have other := bad.pair w.width kin edge
    have inside : near A x j ∈ I := by
      by_contra outside
      exact w.wall _ loc j outside v
        ⟨past,before.le.trans stop⟩ other
    rw [show x+((↑(n+1:ℕ)):ℤ)*(sign j*A.M.B) =
        near A x j+(n:ℤ)*(sign j*A.M.B) by
          cases j <;> simp [Gap15.near,Ten.shift,sign] <;> ring]
    exact ih inside (before.le.trans stop) due other next

/-- High depth on a wrong member is impossible in a narrow
interval with an already protected exterior. The older version
with the cut assumption is preserved as a separate case. -/
theorem capped (loc : x ∈ I)
    (enough : c+42*A.M.P.upper ≤ t) (end' : t ≤ b)
    (bad : stray A o x t) (_ : (atCell A ⟨x,t⟩).kind = .member) (j : Bool) :
    depthAt A x t j ≤ delta := by
  by_contra! high
  have time : c+(delta:Time)*(2*A.M.P.upper) ≤ t := by
    norm_num [delta,←mul_assoc]
    exact enough
  have hit := w.follow loc end' time bad high
  have no := w.short _ hit x loc
  rw [add_sub_cancel_left] at no
  cases j <;> simp [sign,abs_mul] at no

/-- The stored wish itself reaches back to an eligible high
depth. A member capable of issuing it cannot have the wrong
name, either on an exterior base or inside the opening. -/
theorem issuer_at (loc : x ∈ I)
    (enough : c+44*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : (atCell A ⟨near A x j,t⟩).kind = .member)
    (send : (A.F (A.h (near A x j) t)).wish (!j) = .member) :
    Fifteen.baseAt A ⟨near A x j,t⟩ = o := by
  have ct : c ≤ t := le_self_add.trans enough
  have y : (atCell A ⟨near A x j,t⟩).kind.live := by rw [mem];trivial
  have now := w.observe_next loc j ⟨ct,end'⟩
  have day := le_add_self.trans (w.warm.le.trans ct)
  have head₀ := w.toScan.head_ok now day y
  by_contra fail
  have wrong : stray A o (near A x j) t :=
    ⟨y,fun no => fail ((((placed _ _ head₀).1 mem).symm).trans no)⟩
  by_cases inside : near A x j ∈ I
  · obtain ⟨v,before,early,read,_⟩ := reads_back w.ground now y day
    obtain ⟨valid,measure⟩ := (priority _ _).mp (w.strict.write _ _ _ read mem send)
    have parent := valid.2.1
    change (f.repair (A.h (near A x j) v)).toActor.kind = .member at parent
    rw [f.actor] at parent
    have prev : (atCell A ⟨near A x j,v⟩).kind.live := by
      change (A.F (A.h (near A x j) v)).kind.live
      rw [parent]; trivial
    have idx := (w.toScan.retain y prev (n:=0) (.inl mem) read).1
    have bad : stray A o (near A x j) v :=
      ⟨prev,by unfold Twelve.colony; rw [idx];exact wrong.2⟩
    change delta < ((f.repair (A.h (near A x j) v)).toActor.depth (!(!j))).val at measure
    rw [f.actor,Bool.not_not] at measure
    rw [show c+44*A.M.P.upper=c+42*A.M.P.upper+2*A.M.P.upper by ring] at enough
    exact measure.not_ge (w.capped inside (le_of_add_le_add_right (enough.trans early.le))
      (before.le.trans end') bad parent j)
  exact w.wall _ loc j inside t ⟨ct,end'⟩ wrong

/-- The complete column can be restricted to a later start
without extending any spatial or temporal guard. -/
theorem tail (loc : x ∈ I) (atTime : a ≤ u) (last : t ≤ b) :
    Locus.Column A x u t := by
  have col := w.checked x loc
  exact ⟨col.ground,col.width,col.low,col.high,col.ready.trans atTime,
    fun _ h r => col.check _ ⟨atTime.trans_lt h.1,h.2.trans last⟩ r,
    fun j _ h => col.other j _ ⟨atTime.trans h.1,h.2.trans last⟩⟩

/-- Any young grant after the initial 44 warm dwells is
aligned. A new germ or extension cannot be mature. Therefore
a stray mature reading requires the same unbroken lifetime. -/
theorem held (loc : x ∈ I)
    (enough : c+44*A.M.P.upper ≤ t) (end' : t ≤ b)
    (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) 40000) :
    Column.unbroken A x (c+44*A.M.P.upper) t := by
  let r := c+44*A.M.P.upper
  have begin₀ : a ≤ r := le_self_add.trans (w.warm.le.trans le_self_add)
  have col := w.tail loc begin₀ end'
  have limit : t ≤ r+reachSpan s := end'.trans (w.short'.trans (add_le_add_left begin₀ _))
  by_cases m : (atCell A ⟨x,t⟩).kind = .member
  · by_contra lost
    obtain ⟨u,v,j,h⟩ := col.broken w.work.table w.germ (Gap15.within_J
      (limit.trans (add_le_add_right (le_self_add.trans (inside_full s)) _))) (by
        have q := w.work.table.budget.cover
        unfold Gap15.lossJ at q
        omega) (o:=Fifteen.baseAt A ⟨x,t⟩) ⟨rfl,m⟩ lost
    have parent := h.parent w.work.table col
    have offered := (h.grant.issued (h.kept v ⟨le_rfl,h.latest⟩).2 w.work.heal).2.2.2.1
    have date := h.prior.le.trans (h.latest.trans end')
    have eq := w.issuer_at loc h.first.le date parent.2 offered
    have early := w.warm.le.trans (le_self_add.trans enough)
    have legal := w.toScan.head_ok (w.surveyed loc early end') (le_add_self.trans early) bad.1
    exact bad.2 (((placed x _ legal).1 m).trans (parent.1.symm.trans eq))
  have stock : Mature (atCell A ⟨x,t⟩) 40000 := ⟨bad.1,m,old.resolve_left m⟩
  refine col.old_unbroken w.work.table w.germ limit stock ?_
  have h := w.room
  unfold Gap15.lossJ Gap15.budgetJ
  rw [show Gap15.attribUnits=846302829 by decide]
  omega

/-- A wrong member or old nonmember 46 dwells after warmup
was present throughout the preceding 266-dwell suffix up to
that cutoff. Every preceding reading has the same residue. -/
theorem rollback (loc : x ∈ I)
    (enough : c+46*A.M.P.upper ≤ u) (le : u ≤ t) (end' : t ≤ b)
    (price : t ≤ u+266*A.M.P.upper)
    (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) m) (cap : m ≤ 40000) :
    stray A o x u ∧ Locus.residue A x u = Locus.residue A x t ∧
      durable (atCell A ⟨x,u⟩) (m+401) := by
  let r := c+44*A.M.P.upper
  have begin₀ : a ≤ r := le_self_add.trans (w.warm.le.trans le_self_add)
  have late : r+A.M.P.upper < u := by
    have pos := A.M.P.pos.trans_le A.M.P.ordered
    refine lt_of_lt_of_le ?_ enough
    rw [show r+A.M.P.upper=c+45*A.M.P.upper by unfold r; ring]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
  have start : r ≤ u := le_self_add.trans late.le
  have col := w.tail loc begin₀ end'
  have held₀ := w.held loc (start.trans le) end' bad (old.more cap)
  obtain ⟨live,eq⟩ := col.preserved w.work.table held₀ late le le_rfl ⟨bad.1,rfl⟩
  have seen := w.surveyed loc (w.warm.le.trans (le_self_add.trans enough)) (le.trans end')
  obtain ⟨trace⟩ := col.lifetime (z':=⟨x,t⟩) le
    (fun v k => col.old_live held₀ (late.trans_le k.1) k.2 w.work.table bad.1)
    late le_rfl seen (end'.trans (w.short'.trans (add_le_add_left begin₀ _)))
  rw [col.high] at price
  exact ⟨⟨live,by unfold Twelve.colony;rw [eq];exact bad.2⟩,eq,
    (Fence.previous trace w.work.table old).more (Nat.add_le_add_left (trace.calls price) _)⟩

/-- A surviving wrong column over 266 upper periods had a
protecting peer at a real observation date in the same suffix.
That peer must still lie inside the opening, since exterior
activation and old stock were excluded separately. -/
theorem advance (kill : Purging A) (loc : x ∈ I)
    (enough : c+46*A.M.P.upper ≤ u) (eq : u+266*A.M.P.upper = t)
    (end' : t ≤ b) (bad : stray A o x t)
    (old : durable (atCell A ⟨x,t⟩) m) (cap : m+402 ≤ 40000)
    (ne : ¬endCell j (atCell A ⟨x,t⟩).toHead) :
    near A x j ∈ I ∧ ∃ v ∈ Set.Icc u t, stray A o (near A x j) v ∧
      durable (atCell A ⟨near A x j,v⟩) (m+402) ∧
      Locus.residue A (near A x j) v = Locus.residue A x t + sign j := by
  have back (i) (l : u ≤ i) (h : i ≤ t) := w.rollback loc (enough.trans l)
    h end' (eq.ge.trans (add_le_add_left l _)) bad old (by omega)
  have before : a+A.M.P.upper ≤ u := w.warm.le.trans (le_self_add.trans enough)
  have run : IntervalChecks A.M A.h x u t :=
    ⟨w.ground.tests,w.ground.regular.right,w.ground.regular.finite,
      fun i l e => (w.ground.letters _ (back i l e).1.1).1,
      fun i l e => (w.survey _ loc i (le_self_add.trans (before.trans l)) (e.trans end')).2⟩
  obtain ⟨i,l,h,off⟩ := kill.interrupt run eq.le
  obtain ⟨str,delta',prior⟩ := back i l h
  have date := enough.trans l
  have edge : ¬endCell j (atCell A ⟨x,i⟩).toHead := by
    unfold endCell
    unfold Locus.residue at delta'
    rw [delta']
    exact ne
  have grant : supportsAt (neighborsAt A x i) j := by
    by_contra miss
    apply off
    refine ⟨j,⟨str.1,miss,w.toScan.unprotected prior (by omega) edge⟩,?_⟩
    by_cases m : (atCell A ⟨x,i⟩).kind = .member
    · exact Or.inl (w.capped loc (le_trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) date)
        (h.trans end') str m (!j))
    exact Or.inr (Or.inl m)
  obtain ⟨kin,cross⟩ := Locus.contact grant
  have start := before.trans l
  have first := w.toScan.head_ok (w.surveyed loc start (h.trans end'))
    (le_add_self.trans start) str.1
  have nxt := str.pair w.width kin edge
  have seen := w.observe_next loc j ⟨le_self_add.trans date,h.trans end'⟩
  have last := w.toScan.head_ok seen (le_add_self.trans start) nxt.1
  obtain ⟨move,due⟩ := ancient_peer first last prior edge kin cross
  have inside : near A x j ∈ I := by
    by_contra outside
    exact w.wall _ loc j outside i ⟨le_self_add.trans date,h.trans end'⟩ nxt
  exact ⟨inside,i,⟨l,h⟩,nxt,due,move.trans (congrArg (· + sign j) delta')⟩

set_option maxRecDepth 4096 in
/-- Repeated observations need neither a simultaneous row
nor permanent support outside. Each step preserves the actual
index displacement on the signed ray. -/
theorem through_opening (kill : Purging A)
    (loc : x ∈ I) (end' : t ≤ b)
    (e : c+46*A.M.P.upper+(n:Time)*(266*A.M.P.upper) ≤ t)
    (bad : stray A o x t) (old : durable (atCell A ⟨x,t⟩) m)
    (cap : m+402*n ≤ 40000) (r : (n:ℤ) ≤ addressRoom s j (Locus.residue A x t)) :
    x+(n:ℤ)*(sign j*A.M.B) ∈ I := by
  induction n generalizing x t m with
  | zero => simpa using loc
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at e
    have ne : ¬endCell j (atCell A ⟨x,t⟩).toHead := by
      cases j <;> simp only [addressRoom,endCell,endAddr,Locus.residue,
        Bool.false_eq_true,ite_true,ite_false] at r ⊢ <;> omega
    obtain ⟨u,q⟩ := exists_add_of_le (le_add_self.trans e : 266*A.M.P.upper ≤ t)
    rw [add_comm] at q
    have early := le_of_add_le_add_right (e.trans q.le)
    obtain ⟨next,v,stamp,str,lag,move⟩ := w.advance kill loc
      (le_self_add.trans early) q.symm end' bad old (by omega) ne
    have left : (n:ℤ) ≤ addressRoom s j (Locus.residue A (near A x j) v) := by
      rw [move]
      cases j <;> simp only [addressRoom,sign,Bool.false_eq_true,ite_true,ite_false] at r ⊢ <;>
        omega
    rw [show x+((↑(n+1:ℕ)):ℤ)*(sign j*A.M.B) =
        near A x j+(n:ℤ)*(sign j*A.M.B) by
      cases j <;> simp [Gap15.near,Ten.shift,sign] <;> ring]
    exact ih next (stamp.2.trans end') (early.trans stamp.1) str lag (by omega) left

/-- By the 21st backward pitch the width is exhausted.
Consequently every member or live actor within 31,558 ages
of Finish in the opening has the designated colony name. -/
theorem cleared (kill : Purging A)
    (loc : x ∈ I) (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (active : (atCell A ⟨x,t⟩).kind.live) (old : durable (atCell A ⟨x,t⟩) 31558) :
    Twelve.colony x (atCell A ⟨x,t⟩).toHead = o := by
  by_contra bad
  obtain ⟨j,q⟩ := far_side (atCell A ⟨x,t⟩).toHead w.room
  have time : c+46*A.M.P.upper+(delta:Time)*(266*A.M.P.upper) ≤ t := by
    rw [show c+46*A.M.P.upper+(delta:Time)*(266*A.M.P.upper) =
      c+5632*A.M.P.upper by unfold delta;push_cast;ring]
    exact late
  have hit := w.through_opening kill loc end' time ⟨active,bad⟩ old
    (by decide) (j:=j) q
  have absurd := w.short _ hit x loc
  rw [add_sub_cancel_left] at absurd
  cases j <;> simp [sign,abs_mul] at absurd

/-- A member of the opening has its physical address after Purge. -/
theorem indexed (kill : Purging A) (inside : Seventeen.baseAt A o n ∈ I)
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : member A (Seventeen.baseAt A o n) t) :
    (A.F (A.h (Seventeen.baseAt A o n) t)).addr.val = (n:ℤ) := by
  have active : (atCell A ⟨Seventeen.baseAt A o n,t⟩).kind.live := by
    rw [show (atCell A ⟨Seventeen.baseAt A o n,t⟩).kind = .member from mem];trivial
  have date := w.warm.le.trans (le_self_add.trans late)
  have legal := w.toScan.head_ok (w.surveyed inside date end') (le_add_self.trans date) active
  have h : Fifteen.baseAt A ⟨Seventeen.baseAt A o n,t⟩ = o :=
    ((placed _ _ legal).1 mem).symm.trans (w.cleared kill inside late end' active (.inl mem))
  change o+(n:ℤ)*A.M.B-(A.F (A.h (Seventeen.baseAt A o n) t)).addr.val*s.B = o at h
  rw [←w.width] at h
  have pos : 0 < (A.M.B:ℤ) := by exact_mod_cast A.M.width
  exact mul_right_cancel₀ pos.ne' (by omega : (A.F (A.h (Seventeen.baseAt A o n) t)).addr.val*
    (A.M.B:ℤ) = n*A.M.B)
end Pen

end
end Gacs.Paper.Seventeen
