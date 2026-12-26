module

public import Gacs.Paper.Uniform.LiveCleanScan
public import Gacs.Paper.Frontier.Ribbon
public import Gacs.Paper.Gap15.CycleLine
public import Gacs.Paper.Uniform.ScalarRead

/-! §§19.3–5. Every stored bit below the decoder is read from the
given lower letter. The bottom uses the physical page, with erased
data for the artificial damage tag. Each subsequent floor uses the
same narrow projection as the running upper interpreter. Data in the
separate bulk banks are invisible before any error check. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height

variable {s : Level} {r : ℕ}
structure Site (s : Level) where
  narrow : ℕ → Bool

def blank (s : Level) : Site s := ⟨fun _ => false⟩

def bottom (x : Physical.Letter s) : Site s :=
  ⟨(Physical.memory x.2).narrow⟩

def above (s : Level) (v : Upper.Raw s (WidthZero.thin (Physical.slots s))) : Site s.next :=
  ⟨(Access.current (Turn.Powered.view (s:=s) (a:=WidthZero.thin (Physical.slots s))
    (fun _ => v) 0)).old.narrow⟩

def atSite (p : Tower) : ∀ n, (p.floor n).S → Site (p.lev n)
  | 0, z => if z.2 then blank _ else bottom (siteLetter p.low z.1)
  | n+1, z => above (p.lev n) z

def sites (p : Tower) (n : ℕ) (v : Block (p.floor n).S (p.lev n).Q) (i : ℕ) :=
  if h : i < (p.lev n).Q then atSite p n (v ⟨i,h⟩) else blank _

def narrowRows (xs : ℕ → Site s) : Parity.Layout.Pass 1 :=
  fun _ _ i v => (xs i).narrow v

end Ribbon
end
end Gacs.Paper.Frontier
