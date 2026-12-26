module

public import Gacs.Paper.Uniform.ScalarFactor

/-! §19.8 → 20. Reducing the packet alphabet to a singleton commutes exactly with the raw transition. No stronger visibility check or alternative rule is needed. The descriptor bits still have their usual positions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.WidthZero
open Twelve Frontier Twenty
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
variable {s : Level} {a : Upper.Sizes}


theorem loader (v : Upper.Raw s a) (adj : Bool → Bool) :
    Upper.load s (thin a) (letter s a v) adj = Upper.load s a v adj := by
  simp only [Upper.load,letter,output,Bus.load,keep_utility];rfl

theorem projected (v : Upper.Output s a) :
    (Upper.project s (thin a) (output s a v)).1 = (Upper.project s a v).1 := by
  simp only [Upper.project,output,Bus.project,keep_utility];rfl

theorem narrow (v : Upper.Raw s a) :
    Live.Desk.narrow (letter s a v) = Live.Desk.narrow v := by
  simp only [Live.Desk.narrow,letter,output,keep_utility];rfl

theorem settings (s : Level) (a : Upper.Sizes) :
    Template.settings s (thin a) = Template.settings s a := rfl

theorem commandHeader (b : Bus s) (x : Word b.count) :
    (b.command x).header = b.header (b.controlOf x) (b.utilityOf x) := by
  rw [Bus.command];split <;> rfl

variable (P : Nine.Rules) (F : Nine.Params) (i : Ten.Input (Upper.Raw s a))

theorem command :
    Upper.command s (thin a) P F (input s a i) = Upper.command s a P F i := by
  simp only [Upper.command,Upper.triple,input,loader];rfl

theorem send :
    (Upper.send s (thin a) P F (input s a i)).1 = (Upper.send s a P F i).1 := by
  simp only [Upper.send,execute,commandHeader]
  rw [command];rfl

theorem writer :
    output s a (Upper.write s a P F i) = Upper.write s (thin a) P F (input s a i) := by
  have h := send P F i
  let r := Upper.send s a P F i
  let q := Upper.send s (thin a) P F (input s a i)
  have d : Upper.select (input s a i) = Upper.select i := rfl
  have u : ((thin a).bus s).utilityOf q.1 = (a.bus s).utilityOf r.1 :=
    congrArg (a.bus s).utilityOf h
  have c : ((thin a).bus s).controlOf q.1 = (a.bus s).controlOf r.1 :=
    congrArg (a.bus s).controlOf h
  apply Prod.ext
  · simp only [Upper.write,output,d]
    exact congrArg (Control.put (Control.update (Upper.select i)))
      (congrArg (Upper.latch s.next) c.symm)
  simp only [output,Upper.write,d]
  split
  · exact keep_zero s a
  apply (keep_join (s:=s) (a:=a) ((a.bus s).utilityOf r.1) r.2).trans
  exact congrArg₂ ((thin a).bus s).join u.symm (unique q.2).symm

/-- Commutation on every input. No reachable-state, funding, timing or field-validity premise. -/
theorem transition :
    output s a (Upper.tr s a P F i) = Upper.tr s (thin a) P F (input s a i) := by
  rw [Upper.tr,Upper.tr,writer,masked]


end
end Gacs.Paper.Uniform.WidthZero

