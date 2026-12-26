module

public import Mine.Final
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

/-! Two fields of the seam input proved: the colours agree across the seam, and every joined pair is on
the same clock layer. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k m : ℕ} {v a b w z : Time}
  {r : Rims j.s} {x : ℤ}

/-- A joined pair is on one clock layerOn, unless the known side is at the very start or end. -/
theorem same_layer {x y : Cell j.s} {dir : Bool} (h : siblings x y dir)
    (low : 0 < x.age.on) (high : x.age.on < j.s.U-1) : commonOn x y :=
  common_inner (link_facts _ _ _ h).1 low high

theorem layer_near {x y : Cell j.s} (h : commonOn x y) :
    x.age.on ≤ y.age.on+1 ∧ y.age.on ≤ x.age.on+1 := by
  rcases h with ⟨_,l⟩|⟨_,l⟩
  · have := l.1; have := l.2; omega
  have := l.1; have := l.2; omega

/-- Over the whole budget an exterior clock stays 4Q short of Finish. -/
theorem Urgent.exterior_calm (q : e.Urgent i v a b) (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : w ∈ Set.Icc a e.v) (seen : e.planted r a w) : serene (stateRow j.r j.h e.y w k) :=
  q.quiet k ext.1 (cover k ext.1 ext.2).2.1 w date (q.standing cover ext date seen)

theorem Urgent.long_young (q : e.Urgent i v a b) (cover : e.contained r) (ext : flank (j:=j) r k)
    (date : w ∈ Set.Icc a e.v) (short : w ≤ v+60000000*j.s.high) (seen : e.planted r a w) :
    (stateRow j.r j.h e.y w k).age.on + 4*j.s.Q < j.s.U := by
  rcases le_total w b with pre|late
  · have age := q.initial_age ⟨date.1,pre⟩ ext.1
    omega
  let y := Nineteen.place j.s e.y k
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  have all := q.standing cover ext date seen
  have run : MemberRun j.A y b w :=
    ⟨j.ground,late,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have room : w ≤ b+((60000020:ℕ):Time)*j.s.high := by
    refine short.trans ((add_le_add_left q.land.room _).trans (le_of_eq ?_))
    push_cast
    ring
  have ticks : g.n ≤ 2*60000020+2 := j.grid_span run g room
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age
  have up (i : ℕ) (l : i ≤ g.n) : (age i).on ≤ (age 0).on+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run g l
      have lt : (age (i+1)).on < j.s.U-1 :=
        (seen _ ext _ ⟨ab.trans (g.point l).1,(g.point l).2.1⟩).2
      have h := (on_upper m).resolve_right (fun q => lt.ne q.2)
      omega
  have fin : (stateRow j.r j.h e.y w k).age.on ≤ (stateRow j.r j.h e.y b k).age.on+g.n := by
    have := up g.n le_rfl
    dsimp only [age] at this
    rw [g.last,g.first] at this
    exact this
  have start := q.initial_age ⟨le_self_add.trans q.land.near.le,le_rfl⟩ ext.1
  have size := q.core.size
  omega

/-- A pitch outside the opening keeps the colour it had before the strike. -/
theorem Urgent.kept_hue (q : e.Urgent i v a b) (cover : e.contained r) (seen : e.planted r a z)
    (fl : flank (j:=j) r k) (date : w ∈ Set.Icc a z) (stop : z ≤ e.v) :
    (Seventeen.row j.A e.y w k).color = (Seventeen.row j.A e.y a k).color := by
  let y := Nineteen.place j.s e.y k
  have run := q.standing cover fl ⟨date.1,date.2.trans stop⟩
    (fun n g t h => seen n g t ⟨h.1,h.2.trans date.2⟩)
  obtain ⟨p⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have bit := j.earlier_bit p run j.retained (n:=p.n) le_rfl
  rw [p.last] at bit
  exact bit

/-- The two sides of a lone seam have one colour. -/
theorem Urgent.seam_hue (q : e.Urgent i v a b) (cover : e.contained r) (seen : e.planted r a z)
    (l : 0 < r.L) (h : r.R < j.s.Q) (on : k+1 < j.s.Q) (date : w ∈ Set.Icc a z) (stop : z ≤ e.v)
    (joined : ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y w m) :
    (Seventeen.row j.A e.y w k).color = (Seventeen.row j.A e.y w (k+1)).color := by
  have old := (q.land.base a ⟨le_rfl,le_self_add.trans q.land.near.le⟩).1.1.1.2
  obtain ⟨lo,hi⟩ := seam_hues on joined
  have ll := q.kept_hue cover seen (k:=0) (by unfold flank; omega) date stop
  have rr := q.kept_hue cover seen (k:=j.s.Q-1) (by unfold flank; omega) date stop
  refine lo.symm.trans (ll.trans ((Chain.linked_hue (j:=j) (m:=0) (n:=j.s.Q-1) (Nat.zero_le _) ?_).trans
    (rr.symm.trans hi.symm)))
  exact fun n _ n₁ => old n (by change n+1 < j.s.Q; omega)

/-- Every joined pair around a lone seam is on one clock layerOn, if the two lips are past tick 22. -/
theorem Urgent.seam_layers (q : e.Urgent i v a b) (cover : e.contained r)
    (l : 0 < r.L) (h : r.R < j.s.Q) (kl : r.L ≤ k+1) (kr : k < r.R)
    (date : w ∈ Set.Icc a e.v) (short : w ≤ v+60000000*j.s.high) (seen : e.planted r a w)
    (left : 22 < (Seventeen.row j.A e.y w (r.L-1)).age.on)
    (right : 22 < (Seventeen.row j.A e.y w r.R).age.on)
    (joined : ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y w m) (outer : ∀ m < j.s.Q,
      (m < r.L ∨ r.R ≤ m) → 0 < (Seventeen.row j.A e.y w m).age.on) :
    ∀ m, m+1 < j.s.Q → m ≠ k →
      commonOn (Seventeen.row j.A e.y w m) (Seventeen.row j.A e.y w (m+1)) := by
  have width := r.middle l h
  unfold delta at width
  have sizes := stages j.s
  have cap (m) (on : m < j.s.Q) (out : m < r.L ∨ r.R ≤ m) :
      (Seventeen.row j.A e.y w m).age.on + 4*j.s.Q < j.s.U :=
    q.long_young cover ⟨on,out⟩ date short seen
  have lo (s : ℕ) (hs : r.L-1+s ≤ k) :
      (Seventeen.row j.A e.y w (r.L-1+s)).age.on ≤ (Seventeen.row j.A e.y w (r.L-1)).age.on+s ∧
      (Seventeen.row j.A e.y w (r.L-1)).age.on ≤ (Seventeen.row j.A e.y w (r.L-1+s)).age.on+s := by
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨a₀,a₁⟩ := ih (by omega)
      have c := cap (r.L-1) (by omega) (.inl (by omega))
      have near := layer_near (same_layer (joined (r.L-1+s) (by omega) (by omega))
        (by omega) (by omega))
      rw [show r.L-1+(s+1) = r.L-1+s+1 by omega]
      omega
  have hi (s : ℕ) (hs : k+1+s ≤ r.R) :
      (Seventeen.row j.A e.y w (r.R-s)).age.on ≤ (Seventeen.row j.A e.y w r.R).age.on+s ∧
      (Seventeen.row j.A e.y w r.R).age.on ≤ (Seventeen.row j.A e.y w (r.R-s)).age.on+s := by
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨a₀,a₁⟩ := ih (by omega)
      have c := cap r.R h (.inr le_rfl)
      have link := joined (r.R-(s+1)) (by omega) (by omega)
      unfold joint at link
      rw [show r.R-(s+1)+1 = r.R-s by omega] at link
      have near := layer_near (same_layer (Thirteen.swap _ _ _ link) (by omega) (by omega))
      omega
  intro m on ne
  by_cases out : m < r.L ∨ r.R ≤ m
  · exact same_layer (joined m on ne) (outer m (by omega) out) (by
      have := cap m (by omega) out
      omega)
  rcases lt_or_gt_of_ne ne with c|c
  · have b₀ := lo (m-(r.L-1)) (by omega)
    rw [show r.L-1+(m-(r.L-1)) = m by omega] at b₀
    have := cap (r.L-1) (by omega) (.inl (by omega))
    exact same_layer (joined m on ne) (by omega) (by omega)
  have b₀ := hi (r.R-m) (by omega)
  rw [show r.R-(r.R-m) = m by omega] at b₀
  have := cap r.R h (.inr le_rfl)
  exact same_layer (joined m on ne) (by omega) (by omega)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.same_layer
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.seam_hue
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.seam_layers
