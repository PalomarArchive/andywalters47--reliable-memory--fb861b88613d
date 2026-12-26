module

public import Gacs.Paper.Uniform.Emit
public import Gacs.Paper.Uniform.Supply

/-! I → §§19–20. Bind the same program, arguments, allocation
and bus to the exact five Design.programAt checks. The two
physical allocation inequalities and the bound on the narrow
input width remain explicit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Writer
open Nine Twelve Frontier
open scoped Classical
noncomputable section
variable (v : Writer) (r : Calls) (W : ℕ) (s : Level) (a : Upper.Sizes)

def source := Uniform.program (v.rules r) W
def reserve := allocation (v.rules r) (more s a) W (Upper.total s a)

def fits := narrow (v.rules r) (more s a) W (Upper.total s a)

/-- For arbitrary exposed widths satisfying the numeric size
test, a single machine and one fixed rule list work across all
levels, supplied with scalar boundaries and clock constants. -/
theorem computes (h : v.fits r W s a) :
    Nine.computes (v.source r W).machine (v.source r W).interpr (v.rules r) (settings s a)
      (Upper.total s a) (v.source r W).cost
      (v.reserve r W s a).space (v.reserve r W s a).pos :=
  uniform (v.rules r) (more s a) W _ (positive _ _) h (v.legal r s a)

variable (p : Design) (n : ℕ)

theorem fields (fixed : p.program = v.source r W)
    (args : p.args n = settings (p.lev n) (p.slots n))
    (h : v.fits r W (p.lev n) (p.slots n)) :
    let c := v.reserve r W (p.lev n) (p.slots n)
    p.interpreter n c ∧ p.runtime n c ∧
    Upper.invisible (p.lev n) (p.slots n) p.program.rules (p.args n) ∧
    Upper.emit (p.lev n) (p.slots n) p.program.rules (p.args n) ∧
    Upper.erase (p.lev n) (p.slots n) p.program.rules (p.args n) := by
  intro c
  unfold Design.interpreter Design.runtime
  rw [fixed,args]
  exact ⟨v.computes r W _ _ h,le_rfl,
    v.invisible r _ _,v.emit r _ _,v.erase r _ _⟩

theorem ready (fixed : p.program = v.source r W)
    (args : p.args n = settings (p.lev n) (p.slots n))
    (h : v.fits r W (p.lev n) (p.slots n))
    (room : (v.reserve r W (p.lev n) (p.slots n)).space+1 ≤ (p.lev n).Q)
    (time : 3*(v.reserve r W (p.lev n) (p.slots n)).time ≤ (p.lev n).compute) :
    let f := p.frame n (v.reserve r W (p.lev n) (p.slots n)) room time
    Twenty.compiled p.program f ∧ Twenty.instruction p.program f := by
  obtain ⟨i,t,m,a,e⟩ := v.fields r W p n fixed args h
  exact p.programAt n _ room time i t m a e

end
end Gacs.Paper.Uniform.Template.Writer
