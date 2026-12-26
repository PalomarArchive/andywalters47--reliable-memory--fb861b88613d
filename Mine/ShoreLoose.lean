module

public import Mine.ShoreMid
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

/-! A column of sites whose neighbours need to be tested only while they are live. The statements about `Column` that
the shore needs hold for it with the same proofs. -/

@[expose] public section

namespace Gacs.Paper.Gap15
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {S D : Type} {A : Scene s S D} {G : OpenGap} {a b₁ t T : Time} {x o : ℤ} {m : ℕ}

/-- `halo` asked only of live neighbours. -/
def loose (A : Scene s S D) (G : OpenGap) (a b : Time) :=
  ∀ x, mesh s G x → ∀ j, ∀ u ∈ Set.Icc a b, (atCell A ⟨near A x j,u⟩).kind.live → viewed A (near A x j) u

namespace Sweep
variable (q : Sweep A G a b₁)

/-- `germ_all` from the weaker halo. -/
theorem loose_germ (f : Table A) (orders : germOrders A)
    (ready : A.M.P.upper ≤ a) (see : loose A G a b₁)
    (l : mesh s G x) (e : q.date x ≤ t) (u : t ≤ b₁)
    (d : byTime s a t m) (z : (atCell A ⟨x,t⟩).kind = .germ) :
    (ageAt A ⟨x,t⟩).val ≤ stopAt s + m := by
  induction m generalizing t with
  | zero => exact False.elim (q.empty l e d (by rw [z]; trivial))
  | succ m ih =>
    obtain ⟨v,w,t₀,i,g,_,r,_,hold,act⟩ := q.read_exact l e u (by rw [z]; trivial)
    obtain ⟨letterEq,_,ageEq⟩ := same_letter r
    rw [letterEq] at z
    rw [ageEq]
    have live : (atCell A ⟨x,w⟩).kind.live := by rw [z]; trivial
    have h := i.trans (g.trans u)
    have upper : v ≤ b₁ := le_self_add.trans h
    by_cases a₀ : (atCell A ⟨x,v⟩).kind.live
    · have st := Table.vertical act a₀ live
      rcases f.switch _ _ st with eq|finish
      · have prev : (atCell A ⟨x,v⟩).kind = .germ := eq.1.trans z
        have old := ih t₀.le upper (d.spend (i.trans g)) prev
        have nm : (atCell A ⟨x,v⟩).kind ≠ .member := by rw [prev]; decide
        have inc : (ageAt A ⟨x,w⟩).val ≤ (ageAt A ⟨x,v⟩).val+1 := f.unit st nm
        omega
      have zero : (ageAt A ⟨x,w⟩).val = 0 := (finish_survives finish live).2.1
      omega
    rcases f.inward act hold a₀ live (Or.inl z) with ⟨_,zero⟩|⟨j,v₀⟩
    · omega
    have gift := v₀.germWish z
    have start := (q.stamp x l).1.trans t₀.le
    have obs := see x l j v ⟨start,upper⟩ (by
      change (A.F (A.h (near A x j) v)).kind.live
      rw [gift.1]; trivial)
    obtain ⟨_,_,_,written⟩ := recent_input q.ground obs
      (by rw [gift.1]; trivial) (ready.trans start)
    have bound := orders.cap f written gift.1 gift.2
    rw [←(v₀.copy f q.width).2.2.2]
    exact le_trans bound (Nat.le_add_right _ _)

/-- `cutMember` from the weaker halo. -/
theorem loose_cut (f : Table A) (orders : germOrders A)
    (ready : A.M.P.upper ≤ a) (see : loose A G a b₁)
    (l : mesh s G x) (e : q.date x ≤ t) (u : t ≤ b₁)
    (d : byTime s a t m) (bound : stopAt s + m < s.U-1)
    (live : (atCell A ⟨x,t⟩).kind.live) (cut : (ageAt A ⟨x,t⟩).val = s.U-1) :
    (atCell A ⟨x,t⟩).kind = .member := by
  have large : ¬(ageAt A ⟨x,t⟩).val ≤ stopAt s + m := by omega
  have ng : (atCell A ⟨x,t⟩).kind ≠ .germ :=
    fun k => large (q.loose_germ f orders ready see l e u d k)
  exact (cases_live live ng).resolve_right (fun z => large (q.outside f l e u d live z))

end Sweep
namespace Sweep
variable (w : Sweep A G a T)

/-- `grant` from the weaker halo. -/
theorem loose_grant (f : Table A) (l : mesh s G x) (h : w.date x ≤ t) (end' : t ≤ T)
    (k : belonging A o x t) (orders : germOrders A) (ready : A.M.P.upper ≤ a)
    (see : loose A G a T) (dur : byTime s a t m) (less : stopAt s+m < s.U-1) :
    ∃ i v j, w.date x < i ∧ i+s.low/4 ≤ v ∧ v ≤ t ∧ v < i+A.M.P.upper ∧
      switch A.h x v ∧ Ingress A x i v j ∧ ∀ u ∈ Set.Icc v t, belonging A o x u := by
  obtain ⟨u,v,lo,sw,p₀,hi,prev,live⟩ := w.incoming l h k
  have lt := lo.trans_lt p₀.1
  have pos := zero_le.trans_lt lt
  have test := w.clean _ l v ⟨lt,hi.trans end'⟩ p₀.2.1
  have mem := live _ ⟨le_rfl,hi⟩
  have l₀ : (atCell A ⟨x,v⟩).kind.live := by rw [mem.2]; trivial
  have r := w.ground.regular.right
  have old : A.M.L.present (A.h x u) := by
    rcases prior_live A w.ground test.1 l₀ with ⟨z,_⟩|⟨_,d,e⟩
    · exact False.elim (pos.ne' z)
    have b₀ : leftValue A.h x v (A.h x u) :=
      ⟨u,p₀.1,fun _ a₁ b₁ => throughout r p₀ a₁.le b₁⟩
    rwa [left_unique b₀ d]
  obtain ⟨i,y,lag,upper',eq,act⟩ :=
    observation w.ground.tests r w.ground.regular.finite sw p₀ old test.2
  rw [w.low] at lag
  have vi := (lt_add_of_pos_right i (quarter_pos s)).trans_le lag
  have held : holdsUntil A x i v := fun _ l₁ =>
    (throughout r p₀ (y.le.trans l₁.1) l₁.2).trans eq.symm
  have below := lo.trans_lt y
  have d : byTime s a i m := (vi.le.trans hi).trans dur
  have inert : ¬(atCell A ⟨x,i⟩).kind.live := by
    intro live'
    have fit := w.stable_base f l below.le (vi.le.trans (hi.trans end')) d less act live' l₀
    have y' : (atCell A ⟨x,i⟩).kind = .member := by
      rcases f.switch _ _ (Table.vertical act live' l₀) with z|z
      · exact z.1.trans mem.2
      exact w.loose_cut f orders ready see l below.le (vi.le.trans (hi.trans end'))
        d less live' z.1
    have past : memberLetter A o x (A.h x i) := ⟨fit.trans mem.1,y'⟩
    rw [eq] at past
    exact prev past
  rcases f.inward act held inert l₀ (Or.inr mem.2) with z|⟨j,e⟩
  · have c := z.1
    rw [mem.2] at c; contradiction
  exact ⟨i,v,j,below,lag,hi,upper',p₀.2.1,e,live⟩

end Sweep
end
end Gacs.Paper.Gap15

namespace Gacs.Paper.Seventeen.Locus
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {S D : Type} {A : Scene s S D} {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {z' : Event}

/-- `Column` with the tests of a neighbour asked only while it is live. -/
structure Loose (A : Scene s S D) (x : ℤ) (a b : Time) : Prop where
  ground : Ground A
  width : A.M.B = s.B
  low : A.M.P.lower = s.low
  high : A.M.P.upper = s.high
  ready : A.M.P.upper ≤ a
  check : ∀ v ∈ Set.Ioc a b, switch A.h x v → Fifteen.tested A ⟨x,v⟩ ∧ Fourteen.guard A.M A.h x v true
  other : ∀ j u, u ∈ Set.Icc a b → (atCell A ⟨Gap15.near A x j,u⟩).kind.live → viewed A (Gap15.near A x j) u

namespace Loose
variable (c : Loose A x a b)

include c in
/-- At a late live switch after the opening date, the
preceding switch follows the opening too. The bound uses
actual occupancy of its previous letter. -/
theorem previous (z : a+A.M.P.upper < t) (done : t ≤ b)
    (sw : switch A.h x t) (live : (atCell A ⟨x,t⟩).kind.live) :
    ∃ i, a < i ∧ switch A.h x i ∧ Seven.nextSwitch A.h x i t ∧
      ∃ u, i < u ∧ A.h x u = A.h x i ∧ producedAt A x u t := by
  have pos : 0 < t := zero_le.trans_lt z
  have r := c.ground.regular.right
  obtain ⟨i,y,w,_⟩ := Thirteen.prior c.ground.regular.finite pos sw
  obtain ⟨test,guard⟩ := c.check t ⟨le_self_add.trans_lt z,done⟩ sw
  have old : A.M.L.present (A.h x i) := by
    rcases prior_live A c.ground test live with ⟨bad,_⟩|⟨j,g,h⟩
    · exact (pos.ne' bad).elim
    have t' : leftValue A.h x t (A.h x i) := ⟨i,w.1,fun _ l k => throughout r w l.le k⟩
    rwa [left_unique t' g]
  have short := Fourteen.upper c.ground.tests w old (arm_self A.M guard) r
  obtain ⟨u,l,_,_,eq,d⟩ := observation c.ground.tests r c.ground.regular.finite y w old guard
  exact ⟨i,lt_of_add_lt_add_right (z.trans_le short),y,w,u,l,eq,d⟩

include c in
/-- Through a live suffix every earlier observation in the suffix
has exactly the final address residue. The warmup before u
can contain arbitrary deaths. -/
theorem preservedFrom (f : Table A) {t : Time}
    (alive : Column.unbroken A x a b ∨ ∀ v ∈ Set.Icc u t, (atCell A ⟨x,v⟩).kind.live)
    (late : a+A.M.P.upper < u) (order : u ≤ t) (done : t ≤ b)
    (last : presentResidue A x t o) : presentResidue A x u o := by
  have r := c.ground.regular.right
  have finite := c.ground.regular.finite
  obtain ⟨z,zt,sw,eq,maximal⟩ := Thirteen.latest r finite x t
  have out : presentResidue A x z o := by
    unfold presentResidue at last
    simp only [atCell,eq] at last
    exact last
  rcases le_or_gt z u with zu|uz
  · have same : A.h x u = A.h x t := by
      by_contra different
      obtain ⟨j,l,m,k⟩ := change_between r order (Ne.symm different)
      exact l.not_ge ((maximal j m k).trans zu)
    unfold presentResidue
    simp only [atCell,same]
    exact last
  obtain ⟨v,av,q,step,w,_,e,d⟩ := c.previous (late.trans uz) (zt.trans done) sw out.1
  have v₀ : (atCell A ⟨x,v⟩).kind.live := by
    rcases alive with h|alive
    · exact h v ⟨av,step.1.le.trans (zt.trans done)⟩ q
    rcases le_total u v with l|l
    · exact alive v ⟨l,step.1.le.trans zt⟩
    have k := alive u ⟨le_rfl,order⟩
    simp only [atCell,throughout r step l uz] at k
    exact k
  have prev : presentResidue A x v o := by
    refine ⟨v₀,?_⟩
    have l : (atCell A ⟨x,w⟩).kind.live := by simp only [atCell,e]; exact v₀
    have agreement := live_index (f.switch _ _ (Table.vertical d l out.1)) out.1
    have z₀ : index (atCell A ⟨x,w⟩).toHead = o := agreement.trans out.2
    simp only [atCell,e] at z₀
    exact z₀
  rcases le_total v u with l|l
  · unfold presentResidue
    simp only [atCell,throughout r step l uz]
    exact prev
  exact preservedFrom f (alive.imp_right fun g b k => g b ⟨k.1,k.2.trans (step.1.le.trans zt)⟩)
    late l (step.1.le.trans (zt.trans done)) prev
termination_by (c.ground.regular.finite x t).toFinset.card
decreasing_by
  apply Finset.card_lt_card
  refine ⟨fun j y => ?_,?_⟩
  · rw [Set.Finite.mem_toFinset] at y ⊢
    exact ⟨y.1.trans (step.1.le.trans zt),y.2⟩
  intro h
  have r₀ := h ((finite x t).mem_toFinset.mpr
    (show z ≤ t ∧ switch A.h x z from ⟨zt,sw⟩))
  exact step.1.not_ge (((finite x v).mem_toFinset.mp r₀).1)

include c in
/-- On a column with no dead switch, every late-enough prior
observation is occupied at exactly the final address residue. -/
theorem preserved (f : Table A) (alive : Column.unbroken A x a b)
    (late : a+A.M.P.upper < u) {t : Time} (order : u ≤ t) (done : t ≤ b)
    (last : presentResidue A x t o) : presentResidue A x u o := by
  exact c.preservedFrom f (Or.inl alive) late order done last

include c in
/-- `Column.broken` for a loose column. -/
theorem broken (f : Table A) (orders : germOrders A)
    (budget : byTime s a b m) (slack : stopAt s + m < s.U-1)
    (mem : belonging A o x b) (trouble : ¬Column.unbroken A x a b) :
    ∃ u v side, Taken A x a b o u v side := by
  unfold Column.unbroken at trouble
  push Not at trouble
  obtain ⟨d,⟨after,upto⟩,act,off⟩ := trouble
  let w : Sweep A (oneGap s x) a b := {
    ground := c.ground
    width := c.width
    low := c.low
    date := fun _ => d
    stamp := by
      intro y hy
      rw [one_mesh.mp hy]
      exact ⟨after.le,upto,act,off⟩
    clean := by
      intro y hy t ht sw
      rw [one_mesh.mp hy] at sw ⊢
      exact c.check t ⟨after.trans ht.1,ht.2⟩ sw }
  have halo₀ : loose A (oneGap s x) a b := by
    intro y hy
    rw [one_mesh.mp hy]
    exact c.other
  obtain ⟨u,v,j,l,r,e,n,g,h,h'⟩ := w.loose_grant f (one_mesh.mpr rfl) upto le_rfl mem
    orders c.ready halo₀ budget slack
  exact ⟨u,v,j,after.trans l,r,e,n,g,h,h'⟩
end Loose

/-- `Column.old_unbroken` for a loose column. -/
theorem Loose.old_unbroken (c : Loose A x a t) (law : Table A)
    (orders : germOrders A) (span : t ≤ a+reachSpan s)
    (stock : Mature (atCell A ⟨x,t⟩) m)
    (limit : m ≤ lossJ s) : Column.unbroken A x a t := by
  by_contra interruption
  unfold Column.unbroken at interruption
  push Not at interruption
  obtain ⟨d,⟨after,upto⟩,act,off⟩ := interruption
  let w : Sweep A (oneGap s x) a t := {
    ground := c.ground
    width := c.width
    low := c.low
    date := fun _ => d
    stamp := by
      intro y hy
      rw [one_mesh.mp hy]
      exact ⟨after.le,upto,act,off⟩
    clean := by
      intro y hy q hq sw
      rw [one_mesh.mp hy] at sw ⊢
      exact c.check q ⟨after.trans hq.1,hq.2⟩ sw }
  have halo₀ : loose A (oneGap s x) a t := by
    intro y hy
    rw [one_mesh.mp hy]
    exact c.other
  have l : mesh s (oneGap s x) x := one_mesh.mpr rfl
  have paid := within_J (span.trans (add_le_add_right
      (le_self_add.trans (inside_full s) : reachSpan s ≤ attribSpan s) _))
  have small : (ageAt A ⟨x,t⟩).val ≤ stopAt s+budgetJ s := by
    by_cases g : (atCell A ⟨x,t⟩).kind = .germ
    · exact w.loose_germ law orders c.ready halo₀ l upto le_rfl paid g
    exact w.outside law l upto le_rfl paid stock.live ((cases_live stock.live g).resolve_left stock.former)
  have cost := law.budget.cover
  have large : s.U-1 ≤ (ageAt A ⟨x,t⟩).val+m := stock.age
  unfold lossJ at limit cost
  omega

/-- `Column.old_live` for a loose column. -/
theorem Loose.old_live (c : Loose A x a t)
    (alive : Column.unbroken A x a t)
    (late : a+A.M.P.upper < v) (end' : v ≤ t)
    (law : Table A) (live : (atCell A ⟨x,t⟩).kind.live) :
    (atCell A ⟨x,v⟩).kind.live := by
  exact (c.preserved law alive late end' le_rfl
    (show presentResidue A x t (index (atCell A ⟨x,t⟩).toHead) from ⟨live,rfl⟩)).1

/-- `Column.legal` for a loose column. -/
theorem Loose.legal (c : Loose A x a b) (law : Table A)
    (late : a+A.M.P.upper < t)
    (live : (atCell A ⟨x,t⟩).kind.live)
    (seen : viewed A x t) :
    Twelve.legal (atCell A ⟨x,t⟩).toHead := by
  obtain ⟨_,_,_,act⟩ := recent_input c.ground seen live (le_add_self.trans late.le)
  exact law.place _ _ act live

/-- `heldFrom.colony` for a loose column. -/
theorem heldFrom.loose_colony (h : heldFrom A o t z') (c : Loose A z'.x a b) (law : Table A)
    (late : a+A.M.P.upper < t) (done : z'.t ≤ b)
    (seen : viewed A z'.x z'.t) :
    Twelve.colony z'.x (atCell A ⟨z'.x,t⟩).toHead = o := by
  have lon := c.legal law (late.trans_le h.1) (h.2.2 _ ⟨h.1,le_rfl⟩) seen
  have eq := (placed z'.x _ lon).1 h.2.1.2
  have p : presentResidue A z'.x z'.t (index (atCell A z').toHead) :=
    ⟨h.2.2 _ ⟨h.1,le_rfl⟩,rfl⟩
  have same := (c.preservedFrom law (.inr h.2.2) late h.1 done p).2
  unfold Twelve.colony
  rw [same]
  exact eq.trans h.2.1.1

/-- `heldFrom.current` for a loose column. -/
theorem heldFrom.loose_current (h : heldFrom A o t z') (c : Loose A z'.x a b) (law : Table A)
    (late : a+A.M.P.upper < t) (done : z'.t ≤ b)
    (seen : viewed A z'.x z'.t) (sample : viewed A z'.x t)
    (actual : (atCell A ⟨z'.x,t⟩).kind = .member) :
    belonging A o z'.x t ∧ innerAddr s (addrAt A ⟨z'.x,t⟩) := by
  have legal := c.legal law late (h.2.2 _ ⟨le_rfl,h.1⟩) sample
  have k := (placed z'.x _ legal).1 actual
  exact ⟨⟨k.symm.trans (h.loose_colony c law late done seen),actual⟩,(inner_iff _ _).mp k⟩

/-- `Column.lifetime` for a loose column. -/
theorem Loose.lifetime (c : Loose A z'.x a b) (after : t ≤ z'.t)
    (activeAfter : ∀ q ∈ Set.Icc t z'.t, (atCell A ⟨z'.x,q⟩).kind.live)
    (late : a+A.M.P.upper < t) (done : z'.t ≤ b)
    (seen : viewed A z'.x t) (cost : b ≤ a+reachSpan s) :
    Nonempty (Holding A z'.x t z'.t) := by
  have live := activeAfter t ⟨le_rfl,after⟩
  obtain ⟨w,wt,warm,sw⟩ := recent_live c.ground seen live (le_add_self.trans late.le)
  have r := c.ground.regular.right
  obtain ⟨u,ut,stamp,first,last⟩ := Thirteen.latest r c.ground.regular.finite z'.x t
  have opened : a < u := (lt_of_add_lt_add_right (late.trans warm)).trans_le (last _ wt sw)
  have active (v : Time) (l : v ∈ Set.Icc u z'.t) :
      (atCell A ⟨z'.x,v⟩).kind.live := by
    rcases le_total t v with m|m
    · exact activeAfter v ⟨m,l.2⟩
    have eq : A.h z'.x v = A.h z'.x t := by
      by_contra diff
      obtain ⟨b,h,g,q⟩ := change_between r m (Ne.symm diff)
      exact h.not_ge ((last _ g q).trans l.1)
    simp only [atCell,eq]
    exact live
  have o : Occupation A z'.x u z'.t :=
    ⟨c.ground,stamp,ut.trans after,fun v l => (c.ground.letters _ (active v l)).1,
      fun _ l sw => arm_self _ (c.check _ ⟨opened.trans l.1,l.2.trans done⟩ sw).2⟩
  obtain ⟨v,vt,k,end',paid,list,test⟩ := o.history
  rw [c.low] at paid
  refine ⟨⟨k.n,fun i => A.h z'.x (k.t i),?_,?_,
    dwell_length paid opened.le (vt.trans (done.trans cost)),?_,?_⟩⟩
  · rw [k.first]
    exact first.symm
  · rw [k.last]
    exact end'
  · have lastUse := warm.trans_le (add_le_add_left (last _ wt sw) _)
    rw [c.high] at lastUse
    calc
      _ ≤ u+s.high+(k.n:Time)*s.low := add_le_add_left lastUse.le _
      _ = u+(k.n:Time)*s.low+s.high := by ring
      _ ≤ _ := add_le_add_left (paid.trans vt) _
  intro i low
  exact ⟨test i low,active _ (list i low.le),active _ (list _ low)⟩

/-- `initial_segment` for a loose column. -/
theorem Loose.initial (d : Loose A x a b) (law : Table A)
    (unbroken : Column.unbroken A x a b)
    (old : belonging A o x b) (len : a+s.high < t) (early : t ≤ b) :
    heldFrom A o t ⟨x,b⟩ := by
  refine ⟨early,old,?_⟩
  intro u l
  have seen : presentResidue A x b (index (atCell A ⟨x,b⟩).toHead) :=
    ⟨by rw [old.2]; trivial,rfl⟩
  rw [←d.high] at len
  exact (d.preserved law unbroken (len.trans_le l.1) l.2 le_rfl seen).1

end
end Gacs.Paper.Seventeen.Locus
