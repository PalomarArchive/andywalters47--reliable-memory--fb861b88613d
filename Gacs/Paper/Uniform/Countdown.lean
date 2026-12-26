module

public import Gacs.Paper.Uniform.Shelter

/-! I → Upper.emit. Translate both outputs of Wait. In
particular a zero old value reloads without a firing, while
a one fires and reloads only on an active call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen
open scoped Classical
noncomputable section
variable {d n : ℕ} {v : Sample → Bool} {f g : Sample → ℕ}

def Num.max (a : Num d f) (b : Num d g) : Num (d+5) (fun x => max (f x) (g x)) :=
  (choose (a.le b) (b.widen (by omega)) (a.widen (by omega))).rename
    (by intro x; exact (max_def _ _).symm)

def Num.min (a : Num d f) (b : Num d g) : Num (d+5) (fun x => min (f x) (g x)) :=
  (choose (a.le b) (a.widen (by omega)) (b.widen (by omega))).rename
    (by intro x; exact (min_def _ _).symm)

def fires (w : Sample → Counter n) (active : Bit (d+1) v)
    (left : Num (d+1) (fun x => (w x).val)) :
    Bit (d+6) (fun x => (waitStep (v x) (w x)).1) :=
  (Bit.and (active.widen (k := d+5) (by omega))
      (Bit.ofGate (left.eq (Num.lit 1)))).rename (by
    intro x
    cases e : v x <;> simp [e,waitStep]
    split_ifs <;> simp_all)

def tick (w : Sample → Counter n) (active : Bit (d+1) v)
    (left : Num (d+1) (fun x => (w x).val)) :
    Num (d+7) (fun x => (waitStep (v x) (w x)).2.val) :=
  (choose (d := d+5) (Gate.and (active.yes.widen (by omega)) ((Num.lit 1).lt left))
    ((left.sub (Num.lit 1)).widen (by omega)) (Num.lit n)).rename (by
      intro x
      cases v x
      · simp [waitStep,loaded]
      simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,true_and,loaded]
      split_ifs <;> first | rfl | omega)

def count (a : Num (d+1) f) :
    Num (d+11) (fun x => (Thirteen.count (f x)).val) :=
  Num.min (Num.lit healSpan) ((Num.lit 1).max a)

def depth (j : Bool) : Num 89 (fun x => (Control.depthStep x.seen j).val) :=
  let rear : Gate 86 (fun x => Seventeen.observesRear (Control.read x.seen) j) :=
    Gate.and (pairAt j) (Gate.neg (atEndCell none j)).widen
  let last : Gate 84 (fun x => Control.lastCount (x.seen.side j).2) :=
    Gate.rewrite ((Gate.and (d := 73) ((timerIn (some j)).dying.yes.widen)
      ((timerIn (some j)).wait.eq (d := 69) (Num.lit 1))).widen (show 74 ≤ 84 by decide))
        (fun _ => Iff.rfl)
  let far := count (d := 68) (((watchIn (some j)).depth j).add (Num.lit 1))
  let own := (watchIn none).depth j
  ((choose rear
    ((choose (d := 84) last (Num.min (d := 79) own.widen far).widen far.widen).widen
      (show 86 ≤ 86 by decide))
    (Num.lit (Thirteen.count 1).val)).widen (show 88 ≤ 89 by decide)).rename (by
      intro x; unfold Control.depthStep; split_ifs <;> rfl)

def dying (j : Bool) : Bit 71 (fun x => Control.watchStep x.seen j) :=
  Bit.ite (Gate.neg (atKind (some j) .vac).widen) (timerIn (some j)).dying
    ((watchIn none).dying j).widen

def pricePermit (j : Bool) :
    Gate 84 (fun x => EndPermit (site none x) (site (some j) x) j) :=
  Gate.and (atKind none .member).widen
    (Gate.and (atEndCell none j).widen
      (Gate.and (Gate.neg (atKind (some j) .member)).widen
        (Gate.and
          (Num.le sizeU.widen ((headIn none).age.add (Num.lit 105)).widen)
          (Num.eq ((headIn (some j)).age.add (Num.lit 1)).widen (headIn none).age.widen))))

def marchOk : Gate 93 (fun x => mayMarch (Control.cells x.seen)) :=
  Gate.and (Signed.eq (cellIn none).frozen.widen (Signed.lit 0))
    (Gate.and (Num.lt (headIn none).age.widen (sizeU.sub (Num.lit 1)).widen)
      (Gate.both (fun j =>
        Gate.implies (adj j).yes.widen
          (Gate.implies (sib (now none) (now (some j)) j).widen
            (Gate.or (sib nextCenter (now (some j)) j) (pricePermit j))))))

end
end Gacs.Paper.Uniform.Template
