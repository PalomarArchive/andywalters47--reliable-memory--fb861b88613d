module

public import Gacs.Paper.S17.MarkTrace
public import Finish.Shift
public import Gacs.Paper.S17.Before
public import Gacs.Paper.S17.LaneDrift
public import Gacs.Paper.S17.MarkCalls
public import Gacs.Paper.Gap15.Approval
public import Gacs.Paper.Gap15.ClearAge
public import Gacs.Paper.Control.Maintain
public import Gacs.Paper.Control.Survivor
public import Gacs.Paper.Control.Donor

/-! CLAUDE_1, 23 December 2026. §§13.6, 14.19, 17.2. Where the mark of a refilled member comes from. A newborn
copies it from its donor, a survivor from its member neighbours, and no donor above age U-2Q is marked. So a
young refilled member at the last age is never marked. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

/-- Under the condition of the window a marked cell is not in the last 2Q ages. -/
theorem serene.dry [Shift] {s : Level} {x : Cell s} (h : serene x) (low : x.age.on+2*s.Q < s.U)
    (mark : x.doomed = true) : x.age.val+2*s.Q < s.U := by
  rcases h with still|⟨_,off⟩
  · rwa [on_still still] at low
  exact (Bool.false_ne_true (off.symm.trans mark)).elim

/-- Nor is it at the last age. -/
theorem serene.inside [Shift] {s : Level} {x : Cell s} (h : serene x) (low : x.age.on < s.U-1)
    (mark : x.doomed = true) : x.age.val ≠ s.U-1 := by
  rcases h with still|⟨_,off⟩
  · rw [on_still still] at low; exact low.ne
  exact (Bool.false_ne_true (off.symm.trans mark)).elim

section
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a b t u : Time} {f : Gap15.Fields A} {r : Bool}

/-- A marked newborn has a marked donor, and every newborn has the age of its donor at the read. -/
theorem born_same (birth : Ingress A x u t r) :
    ((atCell A ⟨x,t⟩).doomed = true → (atCell A ⟨near A x r,u⟩).doomed = true) ∧
      (atCell A ⟨x,t⟩).age = (atCell A ⟨near A x r,u⟩).age := by
  obtain ⟨_,_,_,_,eq⟩ := birth.explainsAt
  have mark := congrArg (fun c : Cell s => c.doomed) eq
  have age := congrArg (fun c : Cell s => c.age) eq
  have lent : (atCell A ⟨x,t⟩).doomed = true → ((seen A x u).side r).toCell.doomed = true :=
    fun h => animate_marked _ _ (mark.symm.trans h)
  change _ = ((seen A x u).side r).toCell.age at age
  rw [birth.observed.1] at lent age
  exact ⟨lent,age⟩

/-- The donor of an entrance is a member from the read on, also at the start of the watched stretch. -/
theorem donor_kept (P : Protocol f) (q : Ground A) (c : FrontTests A x a t) (ab : a < b) (k : b ≤ t)
    (g : u < b) (h : b < u+A.M.P.upper) (d : Ingress A x u b r) (m : member A x b) :
    member A (near A x r) u ∧ member A (near A x r) (max a u) := by
  obtain ⟨time,clean,tests⟩ := past_ready c ab k g.le h
  obtain ⟨latent,due,z,_,_⟩ := d.issued m P.heal
  have dim := preceding P.wait q clean latent due d.2.2.2 P.ratio
  obtain ⟨life,_⟩ := P.together_from_dim d m q time dim (tests r) g.le h
  obtain ⟨mark,addr,window⟩ := P.marked_from_dim d m q time dim (tests r) g.le
  have o := d.explainsAt
  simp only [Gap15.issuer,show (atCell A ⟨x,b⟩).kind = .member from m,reduceCtorEq,ite_false] at o
  have adj := o.2.2.1
  rw [d.observed.1] at adj
  have donor : (A.F (A.h (near A x r) u)).kind = .member := by
    rw [← f.actor]
    exact z.1
  have live : (A.F (A.h x b)).kind.live := by
    rw [show (A.F (A.h x b)).kind = .member from m]; trivial
  have inside := (inner_iff x _).mp ((placed x _ (P.table.place _ _ d.1 live)).1 m)
  have room := donor_interior (j := r) (z := (A.F (A.h x b)).toCell)
    (v := (A.F (A.h (near A x r) u)).toCell) inside addr adj
  have first := max_lt ab g
  have R := window.flight first.le (fun v l => life v ⟨l.1,l.2.trans first.le⟩)
  exact ⟨donor,(retained_donor q R P.renew donor room mark (le_max_right a u)).1.trans donor⟩

end

/-- Ages one step apart on the circle. -/
theorem ring_near {s : Level} {x y : Age s} (h : |offset x y| ≤ 1) :
    y.val = x.val ∨ y.val = x.val+1 ∨ x.val = y.val+1 ∨ (x.val+1 = s.U ∧ y.val = 0) ∨
      (x.val = 0 ∧ y.val+1 = s.U) := by
  have hx := x.isLt
  have hy := y.isLt
  have up := ordinary_upper h
  have down := ordinary_upper (Gacs.Paper.Frontier.Stage.reverse_amount h)
  unfold reverseCut at up down
  omega

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a b t u v w : Time} {r : Bool}

open Control in
/-- One call back above age U-2Q: the mark was there, and the age was at most one lower. -/
theorem mark_back {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (m : i.center.2.kind = .member) (m' : z.kind = .member) (mark : z.core.val.doomed = true)
    (high : j.s.U-2*j.s.Q < z.core.val.age.val) :
    (Control.cells i).center.doomed = true ∧ z.core.val.age.val ≤ (Control.cells i).center.age.val+1 := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  have close := ring_near (j.unit_on f m m')
  change z.core.val.age.val = (Control.cells i).center.age.val ∨
    z.core.val.age.val = (Control.cells i).center.age.val+1 ∨
    (Control.cells i).center.age.val = z.core.val.age.val+1 ∨
    ((Control.cells i).center.age.val+1 = j.s.U ∧ z.core.val.age.val = 0) ∨
    ((Control.cells i).center.age.val = 0 ∧ z.core.val.age.val+1 = j.s.U) at close
  have st := stages j.s
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at eq
    have dd : z.core.val.doomed =
        if Control.decision i then i.center.2.result.doomed else Control.headDoom i :=
      congrArg Head.doomed eq
    by_cases zero : (Control.cells i).center.age.val = 0
    · exfalso
      have no : ¬Control.decision i := fun h => by have := h.1; omega
      rw [ite_eq_right no,Control.headDoom_zero i m zero] at dd
      exact Bool.noConfusion (dd.symm.trans mark)
    have no : ¬Control.decision i := fun h => by have := h.1; omega
    rw [ite_eq_right no] at dd
    exact ⟨(Control.end_retained i (by omega)).symm.trans (Control.headDoom_true i (dd.symm.trans mark)),
      by omega⟩
  rw [e] at eq
  have : z.core.val.age.val = 0 := congrArg (fun h => h.age.val) eq
  omega

open Control in
/-- One call forward: away from the decision an unmarked member stays unmarked, unless a neighbour lends a mark. -/
theorem mark_off {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (m : i.center.2.kind = .member) (m' : z.kind = .member) (off : (Control.cells i).center.doomed = false)
    (kept : Control.keepDoom i = false) (far : (Control.cells i).center.age.val ≠ j.s.process) :
    z.core.val.doomed = false := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at eq
    have dd : z.core.val.doomed =
        if Control.decision i then i.center.2.result.doomed else Control.headDoom i :=
      congrArg Head.doomed eq
    rw [ite_eq_right (fun h : Control.decision i => far h.1),Control.headDoom_false i kept] at dd
    exact dd
  rw [e] at eq
  exact (congrArg Head.doomed eq).trans off

/-- A port that lends a field shows the letter on the adjacent site. -/
theorem lender (port : Control.fieldPort (j.readControl x t) r) :
    member j.A (near j.A x r) t ∧
      ((Control.cells (j.readControl x t)).side r).doomed = (j.A.F (j.A.h (near j.A x r) t)).doomed := by
  have adj : (view j.A.M.L j.A.F j.A.M.B (atTime j.A.h t) x).adjacent r := port.1.1.1
  have see := (location j.A.M.L j.A.F adj).2.2
  have m := port.2.2
  change j.A.F ((ports j.A.M.L (Ten.neighborhood j.A.M.L j.A.M.B (atTime j.A.h t) x)).side r) = _ at see
  change (j.A.F ((ports j.A.M.L (Ten.neighborhood j.A.M.L j.A.M.B (atTime j.A.h t) x)).side r)).kind = _ at m
  change _ = j.A.F (j.A.h (near j.A x r) t) at see
  rw [see] at m
  refine ⟨m,?_⟩
  change (j.A.F ((ports j.A.M.L (Ten.neighborhood j.A.M.L j.A.M.B (atTime j.A.h t) x)).side r)).doomed = _
  rw [see]

/-- **A refilled member at the last age is unmarked**, while it is young. -/
theorem child_open (f : funded j.s) (size : 100000000000 ≤ j.s.Q) (birth : Ingress j.A x u w r)
    (run : MemberRun j.A x w b) (short : b ≤ w+100000*j.s.high)
    (mark : (j.A.F (j.A.h x b)).doomed = true) : (j.A.F (j.A.h x b)).age.val ≠ j.s.U-1 := by
  intro last
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks := short_grid g run (limits j.s).2.2.2.2 short
  have all : ∀ c ≤ g.n, (j.A.F (j.h x (g.date (g.n-c)))).doomed = true ∧
      j.s.U-1 ≤ (j.A.F (j.h x (g.date (g.n-c)))).age.val+c := by
    intro c
    induction c with
    | zero => intro _; rw [Nat.sub_zero,g.last]; exact ⟨mark,last.ge⟩
    | succ c ih =>
      intro hc
      have prev := ih (by omega)
      obtain ⟨i,hi⟩ : ∃ i, g.n-(c+1) = i := ⟨_,rfl⟩
      rw [show g.n-c = i+1 by omega] at prev
      rw [hi]
      have ki : i < g.n := by omega
      by_cases change : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [change] at prev
        exact ⟨prev.1,by omega⟩
      obtain ⟨y,called,eq⟩ := PairGrid.active (A:=j.A) g run ki change
      have came := run.live _ ⟨(g.point ki.le).1,(g.point ki.le).2.1⟩
      unfold member at came
      rw [←eq] at came
      have back := mark_back (j.physical (atTime j.h y) x _ called.called) came
        (run.live _ ⟨(g.point ki).1,(g.point ki).2.1⟩) prev.1
        (show j.s.U-2*j.s.Q < (j.A.F (j.h x (g.date (i+1)))).age.val by have := prev.2; omega)
      change (j.A.F (j.A.h x y)).doomed = true ∧
        (j.A.F (j.h x (g.date (i+1)))).age.val ≤ (j.A.F (j.A.h x y)).age.val+1 at back
      rw [eq] at back
      refine ⟨back.1,?_⟩
      have up := back.2
      change _ ≤ (j.A.F (j.h x (g.date i))).age.val+1 at up
      omega
  have first := all g.n le_rfl
  rw [Nat.sub_self,g.first] at first
  have m := run.live w ⟨le_rfl,run.first⟩
  have same := born_same birth
  have gate := (birth.issued m (j.protocol f).heal).2.2.1.2.2.2.2.2.1
  apply gate
  have dm : (j.A.F (j.A.h (near j.A x r) u)).doomed = true := same.1 first.1
  have da : (j.A.F (j.A.h x w)).age = (j.A.F (j.A.h (near j.A x r) u)).age := same.2
  refine ⟨dm,?_⟩
  change j.s.U-2*j.s.Q < (j.A.F (j.A.h (near j.A x r) u)).age.val
  rw [←da]
  have := first.2
  change j.s.U-1 ≤ (j.A.F (j.A.h x w)).age.val+g.n at this
  omega

end Stage
end
end Gacs.Paper.Frontier

#print axioms Gacs.Paper.Frontier.Stage.child_open
