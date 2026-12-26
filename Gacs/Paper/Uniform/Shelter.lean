module

public import Gacs.Paper.Uniform.Sibling

/-! I → Upper.emit. Distinguish the literal §13 legitimacy
test from the separately charged Purge and Die protection
dates. Both read the same old center and adjacent pair. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Seventeen
open scoped Classical
noncomputable section

def Gate.ite {p q r : Sample → Prop} {d : ℕ} [DecidablePred p]
    (c : Gate d p) (t : Gate d q) (z : Gate d r) : Gate (d+2) (fun x => if p x then q x else r x) :=
  (choose c t z).rename (by intro x; by_cases h : p x <;> simp [h])

def outwardAt (i : Spot) (j : Bool) : Gate 66 (fun x => outward (site i x) j) :=
  match j with
  | false => (headIn i).addr.lt middle.widen
  | true => middle.widen.lt (headIn i).addr

def extensionAt (i : Spot) : Gate 66 (fun x => extension x.s (site i x).age.val) :=
  Gate.and (Num.lt (Num.lit 0) (headIn i).age) ((headIn i).age.le compute.widen)

def growthAt (i : Spot) : Gate 66 (fun x => growth x.s (site i x).age.val) :=
  Gate.and (Num.lt growing.widen (headIn i).age) ((headIn i).age.le stop.widen)

def windowAt (i : Spot) : Gate 66 (fun x =>
    Gap15.growAt x.s < (site i x).age.val ∧ (site i x).age.val ≤ Gap15.stopAt x.s) :=
  Gate.and (Num.lt growAt.widen (headIn i).age) ((headIn i).age.le stopAt.widen)

def germAt (i : Spot) : Gate 66 (fun x => germExpansion x.s (site i x).age.val) :=
  Gate.and (Num.lt (Num.lit 0) (headIn i).age) ((headIn i).age.le stop.widen)

def armAt (i : Spot) (j : Bool) : Gate 68 (fun x => (site i x).kind.extension j) :=
  Gate.or (atKind i (.channel j)) (atKind i (.growth j))

def anyGrowth (i : Spot) : Gate 68 (fun x => ∃ j, (site i x).kind = .growth j) :=
  Gate.either (fun j => atKind i (.growth j))

def spreading (i : Spot) : Gate 73 (fun x => expanding (site i x).toHead) :=
  Gate.ite (atKind i .germ).widen (germAt i).widen
    (Gate.and (Gate.either (fun j => armAt i j))
      (Gate.or (extensionAt i).widen (growthAt i).widen))

def reachedEnd (i : Spot) (j : Bool) : Gate 67 (fun x => (site i x).addr.val = germEnd x.s j) :=
  (headIn i).addr.eq (germEdge j).widen

def central (i : Spot) : Gate 67 (fun x => (site i x).addr.val = center x.s) :=
  (headIn i).addr.eq middle.widen

def memberEnd (i : Spot) (j : Bool) :
    Gate 72 (fun x => (site i x).kind = .member ∧ endCell j (site i x).toHead) :=
  Gate.and (atKind i .member).widen (atEndCell i j)

def appropriate (i : Spot) (j : Bool) : Gate 79 (fun x => legitimate (site i x) j) :=
  Gate.or (memberEnd i j).widen
    (Gate.or
      (Gate.and (armAt i j).widen (spreading i).widen)
      (Gate.or
        (Gate.and (anyGrowth i).widen
          (Gate.and (Num.lt stop.widen (headIn i).age.widen) (atEndCell i j)))
        (Gate.and (atKind i .germ).widen
          (Gate.and (outwardAt i j).widen
            (Gate.or (Num.lt (headIn i).age.widen stop.widen) (reachedEnd i j).widen)))))

def sheltered (i : Spot) (j : Bool) : Gate 79 (fun x => protectedNow (site i x) j) :=
  Gate.or (memberEnd i j).widen
    (Gate.or
      (Gate.and (armAt i j).widen
        (Gate.or (extensionAt i).widen (windowAt i).widen))
      (Gate.or
        (Gate.and (anyGrowth i).widen
          (Gate.and (Num.lt stopAt.widen (headIn i).age.widen) (atEndCell i j)))
        (Gate.and (atKind i .germ).widen
          (Gate.and (Gate.or (outwardAt i j).widen (central i).widen)
            (Gate.or (Num.lt (headIn i).age.widen stopAt.widen) (reachedEnd i j).widen)))))

def exposedAt (j : Bool) : Gate 88 (fun x => exposed (Control.cells x.seen) j) :=
  Gate.and (livingAt none).widen
    (Gate.and (Gate.neg (pairAt j)) (Gate.neg (appropriate none j).widen))

def bareAt (j : Bool) : Gate 88 (fun x => Control.unsheltered (Control.cells x.seen) j) :=
  Gate.and (livingAt none).widen
    (Gate.and (Gate.neg (pairAt j)) (Gate.neg (sheltered none j).widen))

def holdsEdge (j : Bool) : Gate 86 (fun x => supportsAt (Control.cells x.seen) j) :=
  Gate.and (pairAt j)
    (Gate.implies (cutAcross (some j) none).widen (atKind (some j) .member).widen)

end
end Gacs.Paper.Uniform.Template
