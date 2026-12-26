module

public import Gacs.Paper.Uniform.LiveSchedule

/-! I → F. The consumer of the calendar and of a compiled
coding program. The code terms must give actual local and
peer operations for the specified Need on both banks.
This link assumes their existence, not the correctness of
their execution as a long error-correcting computation. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Template
open scoped Classical
noncomputable section

structure CircuitRows (p : Plan) (m : ℕ) (v : Sample → Need) where
  wide : Wiring m 204 (fun t => (p.codec (v t)).wide)
  narrow : Wiring m 204 (fun t => (p.codec (v t)).narrow)

variable {m : ℕ} (p : Plan)

def protect {v : Sample → Need} (c : Demand m 144 v) (r : CircuitRows p m v) :
    Wiring m 206 (fun t => scalarJob (v t) (p.codec (v t)).narrow) :=
  let a := Test.either (c.scope.eq (Form.const 1)) (c.scope.eq (Form.const 2))
  (Wiring.choose a.widen Wiring.clear r.narrow).rename (by
    intro t
    unfold scalarJob
    cases (v t).scope <;> try rfl
    all_goals rename_i b; cases b <;> rfl)

def dispatch (q : Issued m 144 (pending p)) (r : CircuitRows p m q.name) :
    CodecTerms p m :=
  ⟨(Wiring.choose (Flag.yes q.enabled).widen (r.wide.widen (e := 206)) Wiring.clear).rename
      (by intro t; unfold wideOps codecRows; rcases q.exact t with h|h <;> rw [h] <;> rfl),
   (Wiring.choose (Flag.yes q.enabled).widen (protect p q.call r) Wiring.clear).rename
      (by intro t; unfold narrowOps codecRows; rcases q.exact t with h|h <;> rw [h] <;> rfl)⟩

def install (arm : Arm p m) (h : Schedule m 144 (job p))
    (r : CircuitRows p m h.request.name) : Literal p m :=
  let a := (h.localOps.widen (e := 160)).apply (initial p.mode m)
  written p arm h.leg a.widen (dispatch p h.request r)

end
end Gacs.Paper.Uniform.Live.Access
