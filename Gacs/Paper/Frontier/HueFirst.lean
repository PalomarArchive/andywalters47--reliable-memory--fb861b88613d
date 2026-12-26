module

public import Gacs.Paper.Frontier.HueOutside
public import Gacs.Paper.Frontier.CradleBoundary

/-! §21.12. The space-time colour boundary fails at a first date, at one site.
`FirstWrong` is what remains to be excluded there. Nothing here reads the germ
rules. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control

/-- On finitely many sites a right-constant history that is bad at some date
is bad at a first one. -/
theorem first_bad {S : Type} {h : History ℤ S} (right : rightConstant h)
    {I : Set ℤ} (fin : I.Finite) (P : ℤ → S → Prop) {a t : Time} {y : ℤ}
    (inside : y ∈ I) (at' : a ≤ t) (good : ∀ z ∈ I, ¬P z (h z a)) (bad : P y (h y t)) :
    ∃ z ∈ I, ∃ u, a < u ∧ u ≤ t ∧ P z (h z u) ∧
      ∀ w ∈ I, ∀ v, a ≤ v → v < u → ¬P w (h w v) := by
  let A : Set Time := {u | a ≤ u ∧ ∃ z ∈ I, P z (h z u)}
  have some : A.Nonempty := ⟨t,at',y,inside,bad⟩
  have low : a ≤ sInf A := le_csInf some fun _ q => q.1
  choose e later flat using fun z => right z (sInf A)
  obtain ⟨m,above,small⟩ : ∃ m, sInf A < m ∧ ∀ z ∈ I, m ≤ e z := by
    rcases I.eq_empty_or_nonempty with none | one
    · exact ⟨sInf A+1,lt_add_of_pos_right _ one_pos,by simp [none]⟩
    obtain ⟨z,_,least⟩ := fin.exists_minimalFor e I one
    refine ⟨e z,later z,fun w on => ?_⟩
    rcases le_total (e z) (e w) with k | k
    · exact k
    exact least on k
  obtain ⟨u,⟨_,z,on,hit⟩,close⟩ := exists_lt_of_csInf_lt some above
  have since : sInf A ≤ u := csInf_le' ⟨‹_›,z,on,hit⟩
  rw [flat z u since (close.trans_le (small z on))] at hit
  refine ⟨z,on,sInf A,lt_of_le_of_ne low ?_,csInf_le' ⟨at',y,inside,bad⟩,hit,?_⟩
  · intro same
    exact good z on (same ▸ hit)
  intro w win v av early wrong
  exact early.not_ge (csInf_le' ⟨av,w,win,wrong⟩)

/-- Sites of the wide window beyond the hole padded by P. -/
def beyond {p : Design} {δ : ℝ} (R : Rise p δ) (P l h : ℤ) : Set ℤ :=
  {y | |y-R.x| ≤ 240*Lift21.big p.plan R.n ∧
    (y+P ≤ l ∨ h+P ≤ y)}

/-- The printed start condition of one level, with its one hole: at `start n`
every place of the wide window outside the hole has an occupied cell within three
widths, shows only the message colour, and carries no colony cell. -/
def StartStrip {p : Design} {δ : ℝ} (R : Rise p δ) (l h : ℤ) : Prop :=
  ∀ y, Lift21.left p.plan R.n R.x ≤ y → y+(B p.plan.R R.n:ℤ) ≤ Lift21.right p.plan R.n R.x →
    (y+(B p.plan.R R.n:ℤ) ≤ l ∨ h ≤ y) →
    SelfOrg.germBlue (SelfOrg.shown p.orbit) R.w R.m.msg R.n (start p.plan R.n) y

/-- The colours up to `start n` around this same hole. -/
theorem strip_past {p : Design} {δ : ℝ} (R : Rise p δ) (big : 2*SelfOrg.cost ≤ p.plan.R)
    (init : (lower R).startBirth)
    (input : Lift21.LocalInput (lower R).trial p.orbit (lower R).n R.x (lower R).w)
    {l h : ℤ} (strip : StartStrip R l h) :
    ∀ y, |y-R.x| ≤ 300*Lift21.big p.plan R.n → ∀ v : Time, v ≤ start p.plan R.n →
      (lower R).present y v → (y+((lower R).M.B:ℤ) ≤ l ∨ h ≤ y) →
      (lower R).hue ((lower R).h y v) = R.m.msg 0 := by
  intro y near v past current outside
  have quiet := firstStill (r:=lower R) input big init near
  obtain ⟨on,same⟩ := hold (lower R) big quiet past current
  have wide : 23*B p.plan.R R.n ≤ B p.plan.R (R.n+1) := (Eleven.step p.plan.large R.n).bigW
  unfold Lift21.big at near
  rw [abs_le] at near
  have blue := strip y (by
    change R.x-Lift21.guard*(B p.plan.R (R.n+1):ℤ) ≤ y
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) (by
    change y+(B p.plan.R R.n:ℤ) ≤ R.x+(Lift21.guard+2:ℤ)*B p.plan.R (R.n+1)
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) outside
  have ink := blue.1.2.2 y (start p.plan R.n) _ (by
    unfold SelfOrg.across
    rw [sub_self,abs_zero]
    exact (show (0:ℤ) < B p.plan.R R.n by exact_mod_cast (scales_pos p.plan.large R.n).1))
    ⟨le_rfl,by
      have h : 0 < (Eleven.upper p.plan.R R.n:Time) := by exact_mod_cast (scales_pos p.plan.large R.n).2.2
      exact lt_add_of_pos_right _ (mul_pos (by positivity) h)⟩ ((lower R).display.mpr ⟨on,rfl⟩)
  exact same.symm.trans ((p.color R.n _).symm.trans (congrFun ink 0))

/-- No first cell of the wrong colour beyond the padded hole of the start
condition. The coverage in `StartStrip` is needed: in an uncovered stretch an
isolated birth takes the colour of the blank vacancy. -/
def NoFirstAt {p : Design} {δ : ℝ} (R : Rise p δ) (P : ℤ) : Prop :=
  ∀ l h : ℤ, l ≤ h → h-l ≤ 7*Lift21.span p.plan R.n → 3*(h-l) < Lift21.big p.plan R.n →
    StartStrip R l h →
    (∀ y, |y-R.x| ≤ 300*Lift21.big p.plan R.n → ∀ v : Time, v ≤ start p.plan R.n →
      (lower R).present y v → (y+((lower R).M.B:ℤ) ≤ l ∨ h ≤ y) →
      (lower R).hue ((lower R).h y v) = R.m.msg 0) →
    ∀ z ∈ beyond R P l h, ∀ u : Time, (start p.plan R.n:Time) < u → byStart R u →
      (lower R).present z u →
      (∀ w ∈ beyond R P l h, ∀ v < u, (lower R).present w v →
        (lower R).hue ((lower R).h w v) = R.m.msg 0) →
      (lower R).hue ((lower R).h z u) = R.m.msg 0

/-- Some padding between one body and a quarter of an upper body holds. -/
def NoFirst {p : Design} {δ : ℝ} (R : Rise p δ) : Prop :=
  ∃ P : ℤ, (B p.plan.R R.n:ℤ) ≤ P ∧ 4*P ≤ Lift21.big p.plan R.n ∧ NoFirstAt R P

theorem outside_of_noFirst {p : Design} {δ : ℝ} (R : Rise p δ)
    (big : 2*SelfOrg.cost ≤ p.plan.R) (init : (lower R).startBirth)
    (input : Lift21.LocalInput (lower R).trial p.orbit (lower R).n R.x (lower R).w)
    (none : NoFirst R) : Outside R := by
  obtain ⟨P,one,slim,none⟩ := none
  obtain ⟨l,h,le,width,tiny,strip⟩ := input.initial
  have old := strip_past R big init input (l:=l) (h:=h) strip
  have pos : 0 < ((lower R).s.B:ℤ) := by
    exact_mod_cast (scales_pos p.plan.large R.n).1
  have room : 0 ≤ (Lift21.big p.plan R.n:ℤ) := by positivity
  have before : ∀ y ∈ beyond R P l h, ∀ v : Time, v ≤ start p.plan R.n →
      (lower R).present y v → (lower R).hue ((lower R).h y v) = R.m.msg 0 := by
    intro y at' v past on
    refine old y (at'.1.trans (by omega)) v past on ?_
    change y+(B p.plan.R R.n:ℤ) ≤ l ∨ h ≤ y
    have pos' : 0 < (B p.plan.R R.n:ℤ) := by exact_mod_cast (scales_pos p.plan.large R.n).1
    rcases at'.2 with k | k
    · exact .inl (by omega)
    exact .inr (by omega)
  refine ⟨l,h,P,tiny,slim,?_⟩
  intro y near v date on off
  by_contra wrong
  have inside : y ∈ beyond R P l h := ⟨near.trans (by omega),off⟩
  rcases le_total v (start p.plan R.n:Time) with past | late
  · exact wrong (before y inside v past on)
  have fin : (beyond R P l h).Finite :=
    (Set.finite_Icc (R.x-240*Lift21.big p.plan R.n) (R.x+240*Lift21.big p.plan R.n)).subset
      fun z hz => by have := abs_le.mp hz.1; exact ⟨by omega,by omega⟩
  obtain ⟨z,at',u,after,uv,⟨here,bad⟩,least⟩ :=
    first_bad (lower R).ground.regular.right fin
      (fun _ s => (lower R).M.L.present s ∧ (lower R).hue s ≠ R.m.msg 0)
      inside late (fun z hz q => q.2 (before z hz _ le_rfl q.1)) ⟨on,wrong⟩
  refine bad (none l h le width tiny strip old z at' u after (uv.trans date) here ?_)
  intro w hw q early live
  rcases le_total q (start p.plan R.n:Time) with past | since
  · exact before w hw q past live
  by_contra no
  exact least w hw q since early ⟨live,no⟩

/-- The field, from the exclusion of a first wrong cell and the upper header. -/
theorem local_ink_of_noFirst (g : Goal) (R : Rise (Assembly.receiver.design g) g.val)
    (init : (lower R).startBirth) (run : Stage.evaluated Assembly.receiver g (lower R))
    (none : NoFirst R) (header : Header R) : LocalInk R := by
  refine local_ink g R init run (barrier_of_outside R ?_) header
  refine outside_of_noFirst R ?_ init R.localInput none
  exact (show 2*SelfOrg.cost ≤ 2*SelfOrg.cost from le_rfl).trans (Assembly.receiver.large g)

#print axioms local_ink_of_noFirst
end
end Gacs.Paper.Frontier.Cradle.Splice
