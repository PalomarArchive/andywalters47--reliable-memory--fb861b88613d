module

public import Sound23.Sea
public import Sound23.Window
public import Wait.Past

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk)
variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b c t u v w d l s z E T o' p q r : Time}
    {i k n m N M K : ℕ}

theorem side_of_hit_window {e : LocalWindow j} {dir : Bool} (band : j.protectedBand e.y e.a o' e.v)
    (hit : j.strike e.y o' e.v X c) (first : o'+5*j.s.high ≤ a) (last : t ≤ e.v)
    (left : 1000 ≤ i) (right : i+1000 ≤ j.s.Q/2)
    (far : 460*(j.s.B:ℤ) ≤ |X-Phase.Flank.P j e.y dir i|)
    (row : cohort j.r j.h e.y t)
    (fresh : ∀ k < j.s.Q, 30*(j.s.B:ℤ) ≤ |X-pitch j e.y k| → ∀ z ∈ Set.Icc a t,
      Twelve.colony (pitch j e.y k) (atCell j.A ⟨pitch j e.y k,z⟩).toHead = e.y →
      ¬Mature (atCell j.A ⟨pitch j e.y k,z⟩) (15000000*j.s.Q)) :
    Phase.Flank.Side j e.y dir i a t := by
  have pos := Damage.positive j.s
  obtain ⟨l,la⟩ := exists_add_of_le (show 3*j.s.high ≤ a by
    rify at first pos ⊢; linarith only [first,pos,NNReal.coe_nonneg o'])
  rw [add_comm] at la
  have base : o'+2*j.s.high ≤ l := by rify at first la ⊢; linarith only [first,la]
  have floor : 2*j.s.high ≤ l := le_add_self.trans base
  have lpast : l+j.s.high ≤ a := by rify at la pos ⊢; linarith only [la,pos]
  have la' : l ≤ a := le_self_add.trans lpast
  have near (k : ℕ) (loc : Stage.around i 420 k) :
      Spine.edge j.s dir k < j.s.Q ∧ 30*(j.s.B:ℤ) ≤ |X-Phase.Flank.P j e.y dir k| := by
    unfold Stage.around at loc
    have on : k < j.s.Q := by omega
    refine ⟨edgeInside j.s on dir,?_⟩
    have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    have shift : |Phase.Flank.P j e.y dir i-Phase.Flank.P j e.y dir k| ≤ 420*(j.s.B:ℤ) := by
      have eq : Phase.Flank.P j e.y dir i-Phase.Flank.P j e.y dir k =
          ((Spine.edge j.s dir i:ℤ)-(Spine.edge j.s dir k:ℤ))*j.s.B := by
        simp only [Phase.Flank.P,pitch,Nineteen.place]; ring
      rw [eq,abs_mul,abs_of_pos B]
      refine mul_le_mul_of_nonneg_right ?_ B.le
      rw [abs_le]
      have hi : i < j.s.Q := by omega
      cases dir <;> simp only [Spine.edge,Bool.false_eq_true,↓reduceIte] <;> omega
    have tri := abs_sub_le X (Phase.Flank.P j e.y dir k) (Phase.Flank.P j e.y dir i)
    rw [abs_sub_comm (Phase.Flank.P j e.y dir k)] at tri
    omega
  have quiet (k : ℕ) (loc : Stage.around i 420 k) :
      Quiet j.s j.L j.h (Phase.Flank.P j e.y dir k) l e.v :=
    hit_columns_at band hit base le_rfl _ (near k loc).1 (near k loc).2
  have geom (k : ℕ) (loc : Stage.around i 300 k) :
      sector j.s e.y (Phase.Flank.P j e.y dir k) dir := by
    unfold Stage.around at loc
    refine (sectorIndex (by omega)).mpr ?_
    cases dir <;> simp [Twelve.center] <;> omega
  have place (k m : ℕ) (loc : Stage.around i 300 k) (cap : m ≤ 120) :
      (Locus.ray j.s (Phase.Flank.P j e.y dir k) dir).place m = Phase.Flank.P j e.y dir (k+m) ∧
        Stage.around i 420 (k+m) := by
    unfold Stage.around at loc ⊢
    exact ⟨Phase.Flank.step j e.y dir k m (by omega),by omega⟩
  refine ⟨left,right,?_,?_,?_,?_,?_⟩
  · rify at first pos ⊢
    have : (0:ℝ) ≤ o' := NNReal.coe_nonneg o'
    linarith only [first,pos,this]
  · intro k loc p q ap pq qt span
    have lp : l ≤ p := la'.trans ap
    have cols (m) (cap : m ≤ 120) := (quiet _ (place k m loc cap).2).inside lp (qt.trans last)
    refine ⟨geom k loc,pq,span,?_,?_,?_⟩
    · intro m cap
      rw [(place k m loc cap).1]
      exact j.quiet_column (cols m cap) (floor.trans lp)
    · intro m cap z date
      rw [(place k m loc cap).1]
      exact j.quiet_see (cols m cap) (floor.trans lp) date.1 date.2
    intro m cap z date
    dsimp only
    rw [(place k m loc cap).1]
    have ok := near _ (place k m loc cap).2
    exact fresh _ ok.1 ok.2 z ⟨ap.trans (le_self_add.trans date.1),date.2.trans qt⟩
  · intro k loc p q ap pq qt
    have loc' : Stage.around i 420 k := by unfold Stage.around at loc ⊢; omega
    refine ⟨?_,?_⟩
    · change 3*j.s.high ≤ p
      exact (le_add_self.trans la.ge).trans ap
    intro y side z lo hi
    refine j.quiet_test (quiet k loc') floor ?_ ?_ (hi.trans (qt.trans last))
    · rcases side with rfl|⟨r,rfl⟩
      · simp
      change |Ten.shift _ r j.s.B-_| ≤ _
      cases r <;> simp [Ten.shift,sub_eq_add_neg]
    change p < z+3*j.s.high at lo
    rify at la ap lo pos ⊢; linarith only [la,ap,lo,pos]
  · intro k loc
    exact Sprout.stamped row (near k (by unfold Stage.around at loc ⊢; omega)).1
  intro k loc z date
  have loc' : Stage.around i 420 k := by unfold Stage.around at loc ⊢; omega
  refine (j.quiet_test (quiet k loc') floor (by simp) ?_ (date.2.trans last)).2
  exact lpast.trans_lt (lt_of_le_of_lt date.1 (lt_add_of_pos_right _ pos)) |>.trans_le' (by
    exact le_self_add)



end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
