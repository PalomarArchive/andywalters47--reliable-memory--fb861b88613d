module

public import Gacs.Paper.Uniform.EvalPanel
public import Gacs.Paper.Uniform.EvalLaw

/-! I → F, Algorithm 19.7. The locally maintained decision
is made once from the three separate Vote panels on the last
Compute age. The existing receiver reads this latch at process.
The encoded upper hue has no authority to recolor a lower cell.
The remaining scalar and symbolic orders still have to be
issued by literal expressions. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier Table
open scoped Classical
noncomputable section

def vacant (z : Lane → Bool) := !(z (.kind 0) || z (.kind 1) || z (.kind 2))
def read (p : Panel) (r : Fin 3) (l : Lane) := p (r,l)
def count (g : Fin 3 → Bool) := Nine.vote (g 0) (g 1) (g 2)

def decision (p : Panel) : Control.Decision :=
  ⟨count (fun r => vacant (read p r)),fun j => count (fun r => p (r,.ask j)),
    count (fun r => p (r,.ink))⟩

def lastAge (x : Sample) := age x + 1 = x.s.process
def closing : Gate 67 lastAge := Num.eq (Num.add clock (Num.lit 1)) process.widen

variable (M : Computer) (α : Type) [Fintype α] [Nonempty α]

def commit (x : Sample) :=
  if lastAge x then decision (panel M α .center x) else x.data.center.2.1.result

def finalCount : Block 47 (fun _ => Binary.result)
    (fun x => decision (panel M α .center x.blur)) :=
  lookup (readPanel M α .center) (fun z => numberOf Binary.result (decision z))

def issue : Block 180 (fun _ => Binary.result) (fun x => commit M α x.blur) :=
  Block.ite (p := fun x => lastAge x.blur) (A := fun _ => Binary.result)
    (a := fun x => decision (panel M α .center x.blur))
    (b := fun x => x.blur.data.center.2.1.result)
    closing.widen (finalCount M α).widen (localIn none).result.widen

structure Adjunct (β : Type) [Fintype β] where
  extra : Sample → β
  update : Wire 237 (fun x => extra x.blur)

def stored : Adjunct α where
  extra x := (rest M (Buffer α) .center x).2
  update := (lookup (strip M (Buffer α) .center) (fun p => idx p.2)).widen

variable {α} (b : Adjunct α)
def localTracks : Tracks (Buffer α) where
  store x := (keep M α x,b.extra x)
  issue := commit M α
  write := Table.pair (panels M α).widen b.update (fun p c => idx (p,c))
  vote := issue M α

variable (f : Feeder) (s : Spare) (x : Sample)
def write := rule M f (localTracks M b) s

theorem panel_step (h : Proper M (Buffer α) x) :
    (after M f (localTracks M b) s x).2.1 = keep M α x.blur := by
  rw [update M f _ s x h]; rfl

theorem count_step (h : Proper M (Buffer α) x) (t : lastAge x) :
    (Table.output (write M b f s) x).1.result = decision (panel M α .center x.blur) :=
  (Table.result _ _ h.clean h.present).trans (ite_eq_left t)

theorem retain_step (h : Proper M (Buffer α) x) (t : ¬ lastAge x) :
    (Table.output (write M b f s) x).1.result = x.data.center.2.1.result :=
  (Table.result _ _ h.clean h.present).trans (ite_eq_right t)

end
end Gacs.Paper.Uniform.Template.Eval
