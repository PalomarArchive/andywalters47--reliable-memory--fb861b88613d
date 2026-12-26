module

public import Phase22.Hot

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}
variable (w : RimTests j.A o y true a b) (span : b ≤ a+10000000000*j.s.high)
include w span

theorem markedClass (clear : Gone j o y a b u D q) (hot : Hot j o y a b D q) (limit : q ≤ 43)
    (warm : beginRim j.s a ≤ u) (done : t ≤ b)
    (here : Line j o y a (i+1) t q)
    {n : ℕ} (left : i+1+n = q) (late : u+markTime j.s (n+1) ≤ t) :
    (j.fields.repair (j.A.h ((ray j.s y true).place (i+1)) t)).decaying = true := by
  induction n generalizing i t with
  | _ =>
    have cnt := here.distance.1.trans (limit.trans (by decide : 43 ≤ 75))
    have allowance := (markStep j.s u _).trans late
    have step (d : Time) (_cost : u+d+j.s.high+3200007*j.s.high ≤ t) :
        family j.fields (ray j.s y true) o (startRim j.s a) (i+1) q (u+d+j.s.high) t ∨
        ∃ v, v < t ∧ u+d+j.s.high < v+j.s.high ∧
          Line j o y a (i+1+1) v q ∧
          (j.fields.repair (j.A.h ((ray j.s y true).place (i+1+1)) v)).decaying = false :=
      w.priorOrGift (j.protocol (Sprout.funds j)) j.clearClock cnt ((warm.trans le_self_add).trans le_self_add) done here
    rcases step _ allowance with run|raised
    · apply (w.service j.writes j.clearClock cnt ((warm.trans le_self_add).trans le_self_add)
        done run).marked _ allowance
      intro z h
      have now : z ∈ Set.Icc u b :=
        ⟨(le_self_add.trans le_self_add).trans h.1,h.2.trans done⟩
      exact (least w span clear hot limit warm now (run _ h)).imp_right And.right
    obtain ⟨v,early,long,prior,open'⟩ := raised
    have time := (lt_of_add_lt_add_right long).le
    first
    | have := prior.distance.1; omega
    | rename_i ih
      exact False.elim <| Bool.false_ne_true (open'.symm.trans
        (ih (early.le.trans done) prior (by omega) time))

theorem settledClass (clear : Gone j o y a b u D q) (hot : Hot j o y a b D q) (limit : q ≤ 43)
    (warm : beginRim j.s a ≤ u) (cut : u+markTime j.s (q+1) ≤ v)
    (done : t ≤ b) (here : Line j o y a i t q) :
    family j.fields (ray j.s y true) o (startRim j.s a) i q v t := by
  have paid : beginRim j.s a ≤ v := warm.trans (le_self_add.trans cut)
  refine (w.priorOrGift (j.protocol (Sprout.funds j)) j.clearClock (here.distance.1.trans (limit.trans (by decide : 43 ≤ 75))) paid done here).resolve_right ?_
  rintro ⟨z,late,reach,older,notYet⟩
  have now : u+markTime j.s q ≤ z :=
    le_of_add_le_add_right ((le_self_add.trans ((markStep j.s u q).trans cut)).trans reach.le)
  have width := older.distance.1
  have ready := (add_le_add_right (markMono j.s (show q-(i+1)+1 ≤ q by omega)) u).trans now
  exact Bool.false_ne_true (notYet.symm.trans
    (markedClass w span clear hot limit warm (late.le.trans done) older
      (show i+1+(q-(i+1)) = q by omega) ready))

/-- Absence of this hot class after the grant deadline propagates one
coordinate per marked Die budget toward the center.
Exposure follows from absence on the outward side alone. -/
theorem recedes (clear : Gone j o y a b u D q) (hot : Hot j o y a b D q) (limit : q ≤ 43)
    (warm : beginRim j.s a ≤ u) (cut : u+markTime j.s (q+1) ≤ v)
    (miss : ¬Line j o y a 0 v q)
    (late : v+killTime j.s i ≤ t) (done : t ≤ b) :
    ¬Line j o y a i t q := by
  have uv := (le_self_add.trans cut : u ≤ v)
  induction i generalizing t with
  | zero =>
    intro h
    have g := settledClass w span clear hot limit warm cut done h
    exact miss (g v ⟨le_rfl,le_self_add.trans late⟩)
  | succ i ih =>
    intro h
    have pos := h.distance.1
    have g := settledClass w span clear hot limit warm cut done h
    rw [killStep] at late
    have sub : v ≤ v+killTime j.s i := le_self_add
    apply (w.service j.writes j.clearClock (pos.trans (limit.trans (by decide : 43 ≤ 75))) ((warm.trans uv).trans sub) done
      (q:=q) (fun z k => g z ⟨sub.trans k.1,k.2⟩)).dies _ _ late
    · intro z h
      have time : u+markTime j.s (q-(i+1)+1) ≤ z :=
        (add_le_add_right (markMono j.s (by omega : q-(i+1)+1 ≤ q+1)) _).trans
          (cut.trans (sub.trans h.1))
      exact markedClass w span clear hot limit warm (h.2.trans done)
        (g z ⟨sub.trans h.1,h.2⟩) (by omega : i+1+(q-(i+1)) = q) time
    intro z k
    have zz := sub.trans k.1
    have seen := least w span clear hot limit warm
      ⟨uv.trans zz,k.2.trans done⟩ (g z ⟨zz,k.2⟩)
    exact seen.resolve_right (fun l => ih k.1 (k.2.trans done) l.1)

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
