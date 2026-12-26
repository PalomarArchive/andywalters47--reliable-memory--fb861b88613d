module

public import Gacs.Paper.Uniform.LiveSealGate
public import Gacs.Paper.Uniform.LiveDispatch

@[expose] public section

/- commonLatch, fit question. The woven narrow bit already has depth 246.
The conditional's last branch adds no simultaneous register, so the receiver
goes in front of it at the same depth. Taps are a parameter with a stated depth. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access
open scoped Classical
noncomputable section

variable {m : ℕ}

/-- The expensive old value sits in the free branch. -/
def Form.before {u v d : ℕ} {p : Sample → Prop} [DecidablePred p] {f g : Sample → ℕ}
    (c : Test m u p) (a : Form m v f) (b : Form m d g)
    (hu : u+2 ≤ d) (hv : v+1 ≤ d) : Form m d (fun x => if p x then f x else g x) where
  value x := if c.value x = 0 then b.value x else a.value x
  code :=
    { term := .choose c.code.term a.code.term b.code.term
      small := by
        have := c.code.small; have := a.code.small; have := b.code.small
        rw [Expr.height]; omega
      names x := ⟨c.code.names x,a.code.names x,b.code.names x⟩
      correct x := by
        rw [Expr.read,c.code.correct]
        split <;> first | exact a.code.correct _ | exact b.code.correct _ }
  right x h := by
    rw [c.right x h,a.right x h,b.right x h]
    by_cases q : p x <;> simp [q]

def Flag.before {u v d : ℕ} {c a b : Sample → Bool}
    (x : Flag m u c) (y : Flag m v a) (z : Flag m d b)
    (hu : u+2 ≤ d) (hv : v+1 ≤ d) : Flag m d (fun t => if c t then a t else b t) :=
  (Form.before (p := fun t => c t = true) (Flag.yes x) y z hu hv).change
    (by intro t _; cases h : c t <;> simp [h])

structure TapCode (m : ℕ) (tap : Sample → Seal23.Tap) where
  seen : ∀ j, Flag m 160 (fun x => (tap x j).isSome)
  lo : ∀ j, Flag m 160 (fun x => ((tap x j).getD default).lo)
  hi : ∀ j, Flag m 160 (fun x => ((tap x j).getD default).hi)
  adj : ∀ j, Flag m 160 (fun x => ((tap x j).getD default).adj)

end
end Gacs.Paper.Uniform.Live.Fit23
