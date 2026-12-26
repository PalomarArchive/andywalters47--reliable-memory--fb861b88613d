module

public import Gacs.Paper.Uniform.FixedRead

/-! I → §19.7. The actual Uniform program writes its computed
decision *and* finite local work field on every occupied output.
The high part and the symbolic orders are separate expressions.
Neither can masquerade as a Cpt update. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Table
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

variable (v : Writer) (x : Sample)
def output : Upper.Output x.bottom x.slots :=
  Upper.tr x.bottom x.slots (v.rules calls) (settings x.bottom x.slots) x.data

def clean (x : Sample) := Ten.clean (Upper.alphabet x.s (Upper.aux x.bottom x.slots)) x.data

theorem executed (h : clean x) :
    let b := x.slots.bus x.bottom
    let z := Boot.out (v.rows calls) x
    let d := output v x
    Binary.code d.1 = b.controlOf z ∧ b.utilityOfAux d.2 = b.utilityOf z := by
  intro b z d
  let k := b.command z
  let a := Twenty.bulk (Upper.alphabet x.s (Upper.aux x.bottom x.slots))
    (Upper.project x.bottom x.slots) x.data
  have e : b.project (Binary.code d.1) d.2 = Twenty.execute k a :=
    v.correct calls x.bottom x.slots x.data h
  constructor
  · rw [← b.controlOf_proj (Binary.code d.1) d.2,e]
    exact b.control_execute z a
  rw [← b.utilityOf_proj (Binary.code d.1) d.2,e]
  funext i
  simp only [Twenty.execute,k,b.safe_command,Bus.header,Bus.fields,Bus.utilityOf,
    Fin.append_left,Fin.append_right]

theorem result (h : clean x) (p : (next x).kind ≠ .vac) :
    (output v x).1.result = v.vote x.blur := by
  have t := Binary.injective x.s ((executed v x h).1.trans (v.control calls x))
  exact (congrArg (fun d => d.result) t).trans (Control.put_result _ _ p)

theorem written (h : clean x) (p : (next x).kind ≠ .vac) (old : x.data.center.2.1.kind ≠ .vac) {k : ℕ} (w : k ≤ Boot.available x) :
    Nat.ofBits ((x.slots.bus x.bottom).utilityOfAux (output v x).2) % 2^k =
      v.mail x.blur % 2^k := by
  rw [(executed v x h).2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : i < k
  · have a : i < Boot.available x := l.trans_le w
    have j : i < (x.slots.bus x.bottom).utility := a.trans_le (Nat.sub_le _ _)
    have e : (v.rows calls).aux x = v.mail x.blur := ite_eq_right (show ¬Writer.resetAt x from fun e => e.elim p old)
    rw [Nat.testBit_ofBits_lt _ _ j,decide_eq_true l,Bool.true_and,Bool.true_and]
    exact (Boot.body_low (v.rows calls) x ⟨i,j⟩ a).trans (by rw [e])
  simp [l]

/-- Future high fields and orders still need explicit literal
syntax. This interface reserves room for them alongside Cpt. -/
structure Spare where
  upper : Sample → ℕ
  stream : Sample → ℕ
  write : Num 252 (fun y => upper y.blur)
  issue : Num 254 (fun y => stream y.blur)

variable (α : Type) [Fintype α]

def keep : Spare where
  upper y := high α (data .center y)
  stream _ := 0
  write := (masked .center).widen.div (Num.lit (radix α))
  issue := Num.lit 0

set_option genInjectivity false in
structure Program where
  field : Sample → α
  latches : Sample → Control.Decision
  code : Wire 253 (fun y => field y.blur)
  latchCode : Block 180 (fun _ => Binary.result) (fun y => latches y.blur)

variable {α} (a : Program α) (s : Spare)

def writer : Writer where
  vote := a.latches
  mail y := join (a.field y) (s.upper y)
  order := s.stream
  voteCode := a.latchCode
  mailCode := joined a.code s.write
  orderCode := s.issue

/-- Only enough bits for this field are requested. Even a
truncated or malformed high part cannot alter its value. -/
theorem installed [Nonempty α] (h : clean x) (p : (next x).kind ≠ .vac)
    (old : x.data.center.2.1.kind ≠ .vac) (w : size α ≤ Boot.available x) :
    low α (Nat.ofBits ((x.slots.bus x.bottom).utilityOfAux (output (writer a s) x).2)) =
      a.field x.blur := by
  rw [← eq_iff,read_low]
  have e := written (writer a s) x h p old w
  change _ % radix α = _ % radix α at e
  rw [e,← read_low]
  exact congrArg idx (first (a.field x.blur) (s.upper x.blur))

end
end Gacs.Paper.Uniform.Template.Table

