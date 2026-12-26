module

public import Gacs.Paper.Uniform.Sprout

/-! I → Upper.emit. Both endpoint relays, dominance,
the proposed size measurement and §14.4 stage writes
use the original values and the proposed new age. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical Control
noncomputable section

def measuring : Gate 70 (fun x => (sprout none x).kind = .germ ∧
    ¬gGrowing (sprout none x).toCell) :=
  Gate.and (atKind none .germ).widen (Gate.neg (expandingAt none))

def onLine (j : Bool) : Gate 70 (fun x =>
    x.seen.adjacent j ∧ (x.seen.side j).2.kind = .germ ∧
      (x.seen.side j).2.sprout.addr.val = x.seen.center.2.sprout.addr.val + sign j) :=
  Gate.and (adj j).yes.widen
    (Gate.and (atKind (some j) .germ).widen
      (Signed.eq (headIn (some j)).addr.widen ((headIn none).addr.add (Signed.lit (sign j)))))

def endsStep (j : Bool) : Signed 74 (fun x => (Control.endsStep x.seen j).val) :=
  (Signed.ite (Gate.and (atKind none .germ).widen (onLine j)).widen
    ((recIn (some j)).ends j).widen ((recIn none).ends j).widen).rename (by
      intro x
      change (if x.seen.center.2.sprout.kind = .germ ∧ x.seen.adjacent j ∧ (x.seen.side j).2.kind = .germ ∧
          (x.seen.side j).2.sprout.addr.val = x.seen.center.2.sprout.addr.val + sign j then
          ((x.seen.side j).2.ends j).val else (x.seen.center.2.ends j).val) = _
      unfold Control.endsStep
      dsimp only
      split_ifs <;> rfl)

def fromCenter {d : ℕ} {f : Sample → Bool → Bool}
    (b : ∀ j, Bit (d+66) (fun x => f x j)) :
    Bit (d+68) (fun x => f x (decide ((site none x).addr.val < center x.s))) :=
  (Bit.ite ((outwardAt none false).widen (by omega)) (b true) (b false)).rename (by
    intro x; by_cases h : (site none x).addr.val < center x.s <;>
      simp [outward,h])

def distEnd (j : Bool) : Signed 54 (fun x => spanTo x.seen.center.2.ends j) :=
  (((recIn none).ends j).sub middle.widen).abs

def chooseEnd : Gate 61 (fun x =>
    (x.seen.center.2.ends false).val = germEnd x.s false ∨
      ((x.seen.center.2.ends true).val ≠ germEnd x.s true ∧
        spanTo x.seen.center.2.ends true ≤ spanTo x.seen.center.2.ends false)) :=
  Gate.or (covers none false).widen (Gate.and (Gate.neg (covers none true).widen)
    ((distEnd true).le (distEnd false)))

def direction : Bit 72 (fun x => Control.dirStep x.seen) :=
  Bit.ite measuring
    (Bit.ite (central none).widen (Bit.ofGate chooseEnd.widen)
      (fromCenter (d := 0) (f := fun x j => (x.seen.side j).2.dir)
        (fun j => (localIn (some j)).dir.widen))) (localIn none).dir.widen

def startAge : Gate 67 (fun x =>
    (sprout none x).age = (sprout none x).stageStart ∧ x.seen.center.2.marchWait.val = p₁-3) :=
  Gate.and (((headIn none).age.eq (cellIn none).stageStart.widen).rewrite
    (q := fun x => (sprout none x).age = (sprout none x).stageStart) (fun _ => Fin.val_inj))
    (Num.eq (localIn none).marchWait.widen (Num.lit (p₁-3)))

def birthAge : Gate 66 (fun x => (sprout none x).age.val = 0) :=
  (headIn none).age.eq (Num.lit 0)

def randomDate : Gate 72 (fun x =>
    (sprout none x).age = (sprout none x).stageStart ∧ x.seen.center.2.marchWait.val = p₁-3 ∧ (sprout none x).age.val ≠ 0) :=
  (Gate.and startAge.widen (Gate.neg birthAge).widen).rewrite (fun _ => and_assoc)

def population : Signed 53 (fun x => Fourteen.population x.seen.center.2.ends) :=
  (((recIn none).ends true).sub ((recIn none).ends false)).add (Signed.lit 1)

def report : Num 60 (fun x => (Fourteen.report x.seen.center.2.ends).val) :=
  let b := Gate.and (Signed.lt (Signed.lit 0) population)
    (Signed.le population ((Signed.lit 5).mul (Signed.ofNat sizeQ)).widen)
  (choose b population.toNat.widen (Num.lit 0)).rename (by
    intro x; rw [Fourteen.report]; split_ifs <;> rfl)

def runDate : Num 61 (fun x => (site none x).stageStart.val +
    ((site none x).stageEnd.val-(site none x).stageStart.val)/10) :=
  let z := cellIn none
  z.stageStart.widen.add ((z.stageEnd.sub z.stageStart).div (Num.lit 10))

def countChange : Gate 105 (fun x => (sprout none x).kind = .germ ∧
    (Control.ageOut x.seen).val = (sprout none x).age.val+1 ∧
    (Control.ageOut x.seen).val + 1 = (sprout none x).stageStart.val+
      ((sprout none x).stageEnd.val-(sprout none x).stageStart.val)/10) :=
  -- Germs cannot use the member-only clock correction.
  let a := marchAge.widen (k := 99)
  (Gate.and (atKind none .germ).widen
    (Gate.and (a.eq ((headIn none).age.add (Num.lit 1)).widen)
      (((marchAge.widen (k := 98)).add (Num.lit 1)).eq runDate.widen))).rewrite (by
    intro x
    change (x.seen.center.2.kind = .germ ∧ _) ↔ x.seen.center.2.kind = .germ ∧ _
    apply and_congr_right
    intro g
    rw [Control.ageOut,ite_eq_right (by simp [g])]
    rfl)

def size : Num 107 (fun x => (Control.sizeStep x.seen (Control.ageOut x.seen)).val) :=
  (choose countChange report.widen (cellIn none).size.widen).rename (by
    intro x
    simp only [Control.sizeStep,sprout,atSite]
    exact (apply_ite Fin.val _ _ _).symm)

def stageTrigger : Gate 67 (fun x =>
    (site none x).kind = .germ ∧ (site none x).age.val = (site none x).stageEnd.val) :=
  Gate.and (atKind none .germ) ((headIn none).age.eq (cellIn none).stageEnd.widen)

def start : Num 69 (fun x => (stageUpdate (site none x)).stageStart.val) :=
  (choose stageTrigger (headIn none).age.widen (cellIn none).stageStart.widen).rename
    (by intro x; rw [stageUpdate]; split_ifs <;> rfl)

/-- The update is age + R times the old size on equality.
In particular the simultaneous size measurement is not fed back. -/
def finish : Num 69 (fun x => (stageUpdate (site none x)).stageEnd.val) :=
  (choose stageTrigger
    (Num.add (headIn none).age.widen (Num.mul ratio.widen (cellIn none).size.widen))
    (cellIn none).stageEnd.widen).rename (by intro x; rw [stageUpdate]; split_ifs <;> rfl)

end
end Gacs.Paper.Uniform.Template
