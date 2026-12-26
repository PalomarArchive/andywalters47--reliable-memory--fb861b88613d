module

public import Gacs.Paper.Uniform.LiveReaderSpan

/-! §§9.9, 19.5. Every timed local field, including strict positivity of depths and the delayed request bit, has its own comparison in the fixed reader. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Frontier
namespace Span
local infixr:68 " ◇ " => join

def timer (n : ℕ) : Span m (fun _ => (Binary.timer n).width)
    (fun _ => (Recover.Test.clock n).check) :=
  bit ◇ constant (n+1)

def request : Span m (fun _ => Binary.request.width)
    (fun _ => Recover.Test.req.check) :=
  bit ◇ constant (Seventeen.creatingDelay+1)

def vote : Span m (fun _ => Binary.result.width) (fun _ => Recover.Test.decision.check) :=
  bit ◇ twin bit ◇ bit

def timing : Span m (fun _ => Binary.watch.width) (fun _ => Recover.Test.timing.check) :=
  bit ◇ twin depth ◇ twin bit ◇ timer p₁ ◇ twin (constant 8) ◇ twin request ◇
    constant (healSpan+1) ◇ bit

def localFields : Span m (fun _ => Binary.localData.width) (fun _ => Recover.Test.data.check) :=
  timing ◇ (constant (Gap15.markDelay+1) ◇ constant (Control.releaseDelay+1) ◇
  constant (p₂+1) ◇ constant (p₁+1)) ◇ (twin (twin (constant (Gap15.growDelay+1))) ◇
  constant (p₁+1) ◇ constant (coolTime+1) ◇ constant 129) ◇
  (bit ◇ bit ◇ twin depth) ◇ twin (twin depth) ◇ twin bit ◇ vote

end Span

end
end Gacs.Paper.Uniform.Live.Recover.Script

