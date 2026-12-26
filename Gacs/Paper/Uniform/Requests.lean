module

public import Gacs.Paper.Uniform.Face

/-! I → Upper.emit. Translate the actual raw Request pair,
keeping the old dying, effective member wish, and unmasked
Creating fields distinct. This includes corrupted zero waits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical Control
noncomputable section

namespace RequestView
variable {d k : ℕ} {u v : Sample → Request} {p : Sample → Prop}
def widen (x : RequestView d u) (h : d ≤ k := by decide) : RequestView k u :=
  ⟨x.on.widen h,x.wait.widen h⟩

def branch [DecidablePred p] (c : Gate d p) (t : RequestView d u) (b : RequestView d v) :
    RequestView (d+2) (fun x => if p x then u x else v x) :=
  ⟨(Bit.ite c t.on b.on).rename (by intro x; by_cases h : p x <;> simp [h]),
    (choose c t.wait b.wait).rename (by intro x; by_cases h : p x <;> simp [h])⟩

def pure (q : Request) : RequestView (d+1) (fun _ => q) :=
  ⟨Bit.pure q.on,Num.lit q.wait.val⟩

end RequestView

abbrev prior (j : Bool) (x : Sample) := x.seen.center.2.req j

def ordinary (j : Bool) : RequestView 76 (fun x =>
    ⟨(prior j x).on || (waitStep true (prior j x).wait).1,(waitStep true (prior j x).wait).2⟩) :=
  let q := requestIn none j
  let f := fires (fun x => (prior j x).wait) (Bit.pure true) q.wait
  ⟨Bit.or q.on.widen f,(tick (fun x => (prior j x).wait) (Bit.pure true) q.wait).widen⟩

def immediate (j : Bool) : Bit 74 (fun x =>
    (prior j x).on || decide ((prior j x).wait.val ≤ rearmDebt)) :=
  Bit.or (requestIn none j).on.widen
    (Bit.ofGate ((requestIn none j).wait.le (Num.lit rearmDebt)))

def onPort (j : Bool) : RequestView 84 (fun x =>
    requestStep (x.seen.adjacent j) (decide ((x.seen.side j).2.kind ≠ .vac)) (prior j x)) :=
  RequestView.branch (adj j).yes.widen (RequestView.pure rearmed)
    (RequestView.branch (immediate j).yes.widen (ordinary j).widen
      (RequestView.branch (Bit.ofGate (Gate.neg (atKind (some j) .vac))).yes.widen
        (RequestView.pure rearmed)
        (RequestView.branch
          (Num.eq (requestIn none j).wait.widen (Num.lit (rearmDebt+1)))
          (RequestView.pure ⟨false,⟨9,by decide⟩⟩) (ordinary j))))

def boldAt (j g : Bool) : Gate 103 (fun x => ¬Control.meek g (!j) (Control.wishStep x.seen j) ∨ ¬Control.urged g (x.seen.side j).2 j) :=
  (Gate.or (d := 101)
    (Gate.neg (d := 99) (Num.lt (d := 97) (wish j) (Num.lit (Fourteen.ext g (!j)).strength)))
    ((Gate.neg (d := 65) (Gate.neg (d := 64) ((Num.eq (d := 61) ((localIn (some j)).growWait j g)
      (Num.lit (loaded Gap15.growDelay).val)).rewrite
        (q := fun x => (x.seen.side j).2.growWait j g = loaded _) (fun _ => Fin.ext_iff.symm)))).widen)).rewrite
    (fun _ => Iff.rfl)

def kinAt (j : Bool) : Gate 75 (fun x => Control.kin x.seen j) :=
  Gate.implies (d := 72) (Gate.or (atKind none .germ) (atKind none .latent)).widen
    (Gate.implies (d := 70) (livingAt (some j)).widen
      (Gate.and (d := 70) (atKind (some j) .germ).widen (Bit.eq (headIn none).color (localIn (some j)).raise.widen).widen))

def bold (j : Bool) : Gate 105 (fun x => Control.bold x.seen j) := Gate.and (Gate.both (boldAt j)) (kinAt j).widen

def shutting (j : Bool) : RequestView 102 (fun x => shut (x.seen.adjacent j) (prior j x)) :=
  RequestView.branch (d := 100)
    ((Gate.and (d := 76) (adj j).no.widen
      ((Gate.and (d := 74) (requestIn none j).on.yes.widen
        (Gate.neg (d := 72) (Num.eq (d := 69) (requestIn none j).wait (Num.lit 0)))).widen (k := 76))).widen)
    (RequestView.pure (d := 99) ⟨true,⟨0,by decide⟩⟩) (RequestView.pure (d := 99) rearmed)

def guarded (j : Bool) : RequestView 112 (fun x =>
    guardedStep (x.seen.adjacent j) (decide ((x.seen.side j).2.kind ≠ .vac)) (decide (Control.bold x.seen j)) (prior j x)) :=
  RequestView.branch (d := 110)
    (((Gate.and (d := 106) (Gate.neg (d := 70) (atKind (some j) .vac).widen).widen (Gate.neg (d := 104) (bold j))).rewrite
      (q := fun x => (decide ((x.seen.side j).2.kind ≠ .vac) && !decide (Control.bold x.seen j)) = true)
      (fun _ => by
        rw [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
        exact Iff.rfl)).widen)
    (shutting j).widen (onPort j).widen

def calls : Calls := fun j =>
  (RequestView.branch (d := 112) (atKind none .vac).widen (RequestView.pure (d := 111) unloaded)
    (guarded j)).widen

end
end Gacs.Paper.Uniform.Template
