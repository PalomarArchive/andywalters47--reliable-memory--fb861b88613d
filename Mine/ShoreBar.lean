module

public import Mine.NearSideEnd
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

/-! A foreign colony cannot spread into pitches that stood when the strike was over. The struck pitches span at most 21,
so no member of the colony there is deep enough to ask for a birth, and the first member of it outside them would have
no parent. -/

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
variable {r : Bool} {n m : ℕ} {o : ℤ} {u v c g T : Time} {I W : Set ℤ}

/-- No member of colony o in the opening asks for a birth away from the full wall. -/
theorem SidePen.no_wish (w : SidePen f I r o a c b) (loc : x ∈ I) (enough : c+44*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : (atCell A ⟨x,t⟩).kind = .member)
    (send : (A.F (A.h x t)).wish (!r) = .member) :
    Fifteen.baseAt A ⟨x,t⟩ ≠ o := by
  have ct : c ≤ t := le_self_add.trans enough
  have y : (atCell A ⟨x,t⟩).kind.live := by rw [mem];trivial
  have now := w.surveyed loc (w.warm.le.trans ct) end'
  have day := le_add_self.trans (w.warm.le.trans ct)
  have head₀ := w.toScan.head_ok now day y
  by_contra fail
  have wrong : hosted A o x t := ⟨y,((placed _ _ head₀).1 mem).trans fail⟩
  obtain ⟨v,before,early,read,_⟩ := reads_back w.ground now y day
  obtain ⟨valid,measure⟩ := (priority _ _).mp (w.strict.write _ _ _ read mem send)
  have parent := valid.2.1
  change (f.repair (A.h x v)).toActor.kind = .member at parent
  rw [f.actor] at parent
  have prev : (atCell A ⟨x,v⟩).kind.live := by
    change (A.F (A.h x v)).kind.live
    rw [parent]; trivial
  have bad : hosted A o x v :=
    ⟨prev,by unfold Twelve.colony; rw [index_kept w.work.table y prev read];exact wrong.2⟩
  change delta < ((f.repair (A.h x v)).toActor.depth (!(!r))).val at measure
  rw [f.actor,Bool.not_not] at measure
  rw [show c+44*A.M.P.upper=c+42*A.M.P.upper+2*A.M.P.upper by ring] at enough
  exact measure.not_ge (w.capped loc (le_of_add_le_add_right (enough.trans early.le))
    (before.le.trans end') bad)

/-- W lies on the open side of I and held no letter of colony o up to the date g. Then no member of colony o and none of
its letters near Finish ever stands in W. -/
theorem bar_step (work : Protocol f) (germ : Gap15.germOrders A) (room : 100000 ≤ s.Q) (warm : a+A.M.P.upper < c)
    (short : T ≤ a+Locus.reachSpan s)
    (pen : ∀ b ≤ T, (∀ x ∈ I, near A x (!r) ∉ I → ∀ u ∈ Set.Icc c b, hosted A o (near A x (!r)) u →
      ¬durable (atCell A ⟨near A x (!r),u⟩) 40000) → SidePen f I r o a c b)
    (edge : ∀ x ∈ I, near A x (!r) ∉ I → near A x (!r) ∈ W)
    (next : ∀ x ∈ W, near A x r ∈ W ∨ near A x r ∈ I)
    (back : ∀ x ∈ W, ∀ u ∈ Set.Icc c T, belonging A o (near A x (!r)) u → near A x (!r) ∈ W)
    (cols : ∀ x ∈ W, Locus.Column A x a T) (view : ∀ x ∈ W, ∀ u ∈ Set.Icc c T, viewed A x u)
    (start : ∀ x ∈ W, ∀ u ∈ Set.Icc c g, ¬hosted A o x u) (late : c+46*A.M.P.upper ≤ g) (n : ℕ) :
    ∀ t, c ≤ t → t ≤ T → t ≤ g+(n:Time)*(s.low/4) → ∀ x ∈ W, hosted A o x t →
      ¬durable (atCell A ⟨x,t⟩) 40000 := by
  have pos : 0 < A.M.P.upper := A.M.P.pos.trans_le A.M.P.ordered
  induction n with
  | zero =>
    intro t ct _ tg x loc bad _
    exact start x loc t ⟨ct,by simpa using tg⟩ bad
  | succ n ih =>
    intro t ct tT tg x loc bad old
    rcases le_or_gt t g with early|gt
    · exact start x loc t ⟨ct,early⟩ bad
    obtain ⟨d,hd⟩ : ∃ d, d = c+44*A.M.P.upper := ⟨_,rfl⟩
    have cd : c ≤ d := by rw [hd]; exact le_self_add
    have ac : a ≤ c := le_self_add.trans warm.le
    have ad : a ≤ d := ac.trans cd
    have dg : d+A.M.P.upper < g := by
      refine lt_of_lt_of_le ?_ late
      rw [hd,show c+44*A.M.P.upper+A.M.P.upper = c+45*A.M.P.upper by ring]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
    have full := cols x loc
    have col : Locus.Column A x d t :=
      ⟨full.ground,full.width,full.low,full.high,full.ready.trans ad,
        fun _ h k => full.check _ ⟨ad.trans_lt h.1,h.2.trans tT⟩ k,
        fun j _ h => full.other j _ ⟨ad.trans h.1,h.2.trans tT⟩⟩
    have limit : t ≤ d+reachSpan s := tT.trans (short.trans (add_le_add_left ad _))
    have kept (whole : Column.unbroken A x d t) : False := by
      obtain ⟨live,same⟩ := col.preserved work.table whole dg gt.le le_rfl ⟨bad.1,rfl⟩
      exact start x loc g ⟨le_self_add.trans late,le_rfl⟩ ⟨live,by unfold Twelve.colony; rw [same]; exact bad.2⟩
    by_cases m : (atCell A ⟨x,t⟩).kind = .member
    swap
    · have stock : Mature (atCell A ⟨x,t⟩) 40000 := ⟨bad.1,m,old.resolve_left m⟩
      refine kept (col.old_unbroken work.table germ limit stock ?_)
      unfold Gap15.lossJ Gap15.budgetJ
      rw [show Gap15.attribUnits=846302829 by decide]
      omega
    by_cases whole : Column.unbroken A x d t
    · exact kept whole
    obtain ⟨u,v,j,h⟩ := col.broken work.table germ (Gap15.within_J
      (limit.trans (add_le_add_right (le_self_add.trans (inside_full s)) _))) (by
        have q := work.table.budget.cover
        unfold Gap15.lossJ at q
        omega) (o:=Fifteen.baseAt A ⟨x,t⟩) ⟨rfl,m⟩ whole
    have parent := h.parent work.table col
    have offered := (h.grant.issued (h.kept v ⟨le_rfl,h.latest⟩).2 work.heal).2.2.2.1
    have legal := full.legal work.table (warm.trans_le ct) bad.1 (view x loc t ⟨ct,tT⟩)
    have name : Fifteen.baseAt A ⟨x,t⟩ = o := ((placed x _ legal).1 m).symm.trans bad.2
    rw [name] at parent
    have du : d ≤ u := h.first.le
    have cu : c ≤ u := cd.trans du
    have ut : u ≤ t := h.prior.le.trans h.latest
    have uT : u ≤ T := ut.trans tT
    have ug : u ≤ g+(n:Time)*(s.low/4) := by
      have := (h.read.trans h.latest).trans tg
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at this
      exact le_of_add_le_add_right this
    have inW (z : ℤ) (hz : z ∈ W) (p : belonging A o z u) : False := by
      have live : (atCell A ⟨z,u⟩).kind.live := by
        rw [show (atCell A ⟨z,u⟩).kind = .member from p.2]; trivial
      have ok := (cols z hz).legal work.table (warm.trans_le cu) live (view z hz u ⟨cu,uT⟩)
      exact ih u cu uT ug z hz ⟨live,((placed _ _ ok).1 p.2).trans p.1⟩ (.inl p.2)
    by_cases side : j = r
    · subst j
      rcases next x loc with inside|struck
      · exact inW _ inside parent
      have P := pen u uT fun y hy out w hw => ih w hw.1 (hw.2.trans uT) (hw.2.trans ug) _ (edge y hy out)
      exact P.no_wish struck (hd.ge.trans du) le_rfl parent.2 offered parent.1
    have flip : j = !r := by cases j <;> cases r <;> simp_all
    subst j
    exact inW _ (back x loc u ⟨cu,uT⟩ parent) parent

/-- The same at every date. -/
theorem unhosted (work : Protocol f) (germ : Gap15.germOrders A) (room : 100000 ≤ s.Q) (warm : a+A.M.P.upper < c)
    (short : T ≤ a+Locus.reachSpan s)
    (pen : ∀ b ≤ T, (∀ x ∈ I, near A x (!r) ∉ I → ∀ u ∈ Set.Icc c b, hosted A o (near A x (!r)) u →
      ¬durable (atCell A ⟨near A x (!r),u⟩) 40000) → SidePen f I r o a c b)
    (edge : ∀ x ∈ I, near A x (!r) ∉ I → near A x (!r) ∈ W)
    (next : ∀ x ∈ W, near A x r ∈ W ∨ near A x r ∈ I)
    (back : ∀ x ∈ W, ∀ u ∈ Set.Icc c T, belonging A o (near A x (!r)) u → near A x (!r) ∈ W)
    (cols : ∀ x ∈ W, Locus.Column A x a T) (view : ∀ x ∈ W, ∀ u ∈ Set.Icc c T, viewed A x u)
    (start : ∀ x ∈ W, ∀ u ∈ Set.Icc c g, ¬hosted A o x u) (late : c+46*A.M.P.upper ≤ g)
    (ct : c ≤ t) (tT : t ≤ T) (loc : x ∈ W) (bad : hosted A o x t) : ¬durable (atCell A ⟨x,t⟩) 40000 := by
  have low : 0 < s.low/4 := div_pos (limits s).2.2.1 (by norm_num)
  obtain ⟨n,hn⟩ := Archimedean.arch t low
  refine bar_step work germ room warm short pen edge next back cols view start late n t ct tT ?_ x loc bad
  rw [nsmul_eq_mul] at hn
  exact hn.trans le_add_self
end
end Gacs.Paper.Seventeen
#print axioms Gacs.Paper.Seventeen.unhosted
