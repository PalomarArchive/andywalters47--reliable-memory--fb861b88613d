module

public import Gacs.Paper.Frontier.DuetClipped

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

/-- The same set of exempt symbols suffices for all of the physical
rechecks and for the last writes of the previous encoder. -/
theorem commonSpace (e : j.Task) (s : Six.Schedule (completed e).window)
    (cap : captures j.r j.h e.x e.u) :
    ∃ scar, Shield e s scar ∧
    ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
      ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
        let i := Caller.offset j.s f k
        Stage.inside j.s i (Twelve.reach+108) ∧
          ∀ n, Stage.around i (Twelve.reach+108) n →
            Fourteen.guard j.M j.h (Nineteen.place j.s e.x n) e.u true := by
  let A := Ribbon.receiver305 g
  let job := (completed e).window
  obtain ⟨scar,edge,covers⟩ :=
    Curtain.spaceWithEdge job A.scale A.margins.smallGap A.width s.above.core.size
  refine ⟨scar,⟨edge,?_⟩,?_⟩
  · intro p away within bit fit
    obtain ⟨mid,safe⟩ := covers p away within bit fit
    have band := fun v d =>
      Curtain.priorStand s.above (room_of_width j.s (Assembly.receiver.room g)) mid safe cap
        (v:=v) d
    obtain ⟨life,free⟩ := Stage.patch_ready (mid.smaller (by decide))
      (safe.sub (by decide) le_rfl s.above.date.2) s.above.date.1 (fun v d => (band v d).1)
    exact ⟨life,fun v d => (band v ⟨d.1,d.2.le⟩).2 d.2,free⟩
  intro f away k
  have width := Height.width j.s A.scale
  have kt : k.val < 54*j.s.P := k.isLt.trans_eq width
  obtain ⟨mid,dry⟩ := covers _ away f.isLt _ kt
  exact ⟨mid.smaller (by decide), fun n h =>
    dry n (h.weaken (by decide)) _ ⟨le_rfl,e.event.2.2.1.1.le⟩⟩

theorem transfer : Transfer := by
  intro g j e w z b h cap hold s
  obtain ⟨scar,shield,quiet⟩ := commonSpace e s cap
  obtain ⟨clip,span⟩ := h.clipped hold
  have fee : byTime j.s (e.u-18*j.s.high) e.u 108 := by
    apply h.ceiling.ge.trans
    apply add_le_add le_rfl
    rw [Nat.cast_ofNat]
    have d := (limits j.s).2.2.2.2
    rify at d ⊢;linarith
  refine ⟨scar,shield,?_⟩
  intro f away k
  let A := Ribbon.receiver305 g
  have on : Caller.offset j.s f k < j.s.Q := Scalar.inside (s:=j.s) A.scale f k
  obtain ⟨mid,guard⟩ := quiet f away k
  refine ⟨Caller.protectedEnd A j clip on span tsub_le_self fee mid ?_,
    Caller.spent A j clip on⟩
  intro n near v time
  exact shieldBack e h.dry (Nat.lt_of_succ_lt (Stage.around.inner mid near).2)
    (guard _ near) time.1 time.2

#print axioms transfer

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

