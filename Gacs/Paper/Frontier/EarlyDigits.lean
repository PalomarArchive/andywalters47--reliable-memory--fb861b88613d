module

public import Gacs.Paper.Uniform.EvalPlaces
public import Gacs.Paper.Frontier.Word
public import Gacs.Paper.Control.FirstRead

/-! §§19.5 and 21.3. Locate the eight sufficient digits of a newborn
record in the actual binary format. They read three kind bits, the
dying flag and one high bit from each of the four extension clocks. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start
open Eleven Twelve Thirteen Fourteen Nineteen Twenty Gacs.Paper.Uniform
open Strong (Word)
open Binary (bit depth timer both kind watch localData)
open Template.Eval (bears)
open scoped Classical
noncomputable section

variable {s : Level}


def atLocal (s : Level) (k : ℕ) :=
  (Binary.cell s).width + ((both (Binary.address s)).width + ((Binary.number (100*s.U+1)).width + k))

def deathIndex := bit.width + ((both depth).width + ((both bit).width + 0))
def ticks := Binary.number (Gap15.growDelay+1)
def sideIndex (j g : Bool) : ℕ :=
  let b := if g then ticks.width+28 else 28
  if j then (both ticks).width+b else b

def waitIndex (j g : Bool) :=
  watch.width + (((Binary.number (Gap15.markDelay+1)).width +
    ((Binary.number (Control.releaseDelay+1)).width +
      ((Binary.number (p₂+1)).width + (Binary.number (p₁+1)).width))) + sideIndex j g)

theorem death (x : Control.D s) :
    bears (Binary.code x) (atLocal s deathIndex) x.death.dying := by
  suffices q : bears (localData.put x.toLocal) deathIndex x.death.dying from q.right.right.right
  simp only [Binary.localData,Binary.watch,Binary.pair,Binary.via,deathIndex]
  apply bears.left
  iterate 3 apply bears.right
  apply bears.left
  exact (bears.single _).left

theorem waitBit (x : Control.D s) (j g : Bool) :
    bears (Binary.code x) (atLocal s (waitIndex j g)) ((x.growWait j g).val.testBit 28) := by
  suffices q : bears (localData.put x.toLocal) (waitIndex j g)
      ((x.growWait j g).val.testBit 28) from q.right.right.right
  simp only [Binary.localData,Binary.pair,Binary.via,waitIndex]
  iterate 2 apply bears.right
  iterate 2 apply bears.left
  have ok : ∀ z : Counter Gap15.growDelay, bears (ticks.put z) 28 (z.val.testBit 28) :=
    fun _ => ⟨by decide,rfl⟩
  cases j <;> cases g
  · exact (ok _).left.left
  · exact (ok _).right.left
  · exact (ok _).left.right
  · exact (ok _).right.right

end
end Gacs.Paper.Frontier.Start
