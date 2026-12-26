module

public import Gacs.Paper.Uniform.LiveSeal
public import Gacs.Paper.Uniform.LiveFenceGate

/-! §9.9 → §18.4. Existing Q register, old calling age and candidate
stamp. Depth 138 inside the unchanged rackOut allowance of 170. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

variable {m : ℕ} {u : Sample → Letter}

def sealTest (v : Packet m 129 u) :
    Test m 134 (fun x =>
      (pre x).center.here.age ≤ (v.data x).posted + 2*x.s.Q ∧
      (v.data x).posted ≤ (pre x).center.here.age + 2*x.s.Q) := by
  let q : Form m 1 (fun x => x.s.Q) := Form.use sizeQ
  let margin := (Form.mul (Form.const 2) q).widen (e:=129)
  let t := (age m).widen (e:=129)
  let p := v.tag.posted
  exact Test.both (t.widen.le (p.add margin)) (p.widen.le (t.add margin))

def timedWrite (v : Packet m 129 u) :
    Packet m 136 (fun x => match u x with
      | none => none
      | some z => if (pre x).center.here.age ≤ z.posted + 2*x.s.Q ∧
          z.posted ≤ (pre x).center.here.age + 2*x.s.Q then some z else none) := by
  exact (Packet.choose (sealTest v) v.widen Packet.absent).rename (by
    intro x
    rcases v.exact x with h|h
    · rw [h]
    rw [h];split <;> rfl)

def selectedWrite (v : Packet m 129 u) :
    Packet m 138 (fun x => ageSeal x.s .age false (pre x).center.here .guarded (u x)) :=
  Packet.choose (p:=fun x => (pre x).center.here.member = true)
    (Flag.yes (member m)).widen (timedWrite v) v.widen

def sealedWrite (md : Reading) (l : Bool) (f : Field) (v : Packet m 122 u) :
    Packet m 138 (fun x => ageSeal x.s f l (pre x).center.here md (fence x.s md (u x))) := by
  cases md with
  | literal => exact v.widen
  | guarded =>
    cases l <;> cases f
    · exact selectedWrite (screenWrite .guarded v)
    all_goals exact (screenWrite .guarded v).widen

end
end Gacs.Paper.Uniform.Live.Access
