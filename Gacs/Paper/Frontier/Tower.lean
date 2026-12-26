module

public import Gacs.Paper.Frontier.Root
public import Gacs.Paper.Frontier.Layer

/-! All scales of the same machine. Occupied, dormant and bad projections agree with the physical alphabet and its upper alphabets. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Seven (MarkedRule Det Rand attach)
open Control (D S)
variable {s : Level} {k : ℕ}

/-- Width and parameter strings can vary with the level. Both
the control and the command text remain fixed. -/
structure Tower extends Chip

namespace Tower
variable (p : Tower)

/-- For 3.1 the simulated alphabets use the scalar factor of the original
transition. Packet addresses, order bits and scalar widths are unchanged.
The physical bottom keeps its full packet banks. See WidthZero.transition. -/
def slots (n : ℕ) : Upper.Sizes :=
  { Physical.slots (atLevel p.base n) with packet := 0 }
def args (n : ℕ) := Uniform.Template.settings (atLevel p.base n) (p.slots n)

def aux (n : ℕ) := Upper.aux (atLevel p.base n) (p.slots n)
def above (n : ℕ) := Upper.layer p.program.rules (p.args n)
  (atLevel p.base n) (p.slots n)
def levels := p.floors p.above
abbrev lev (n : ℕ) := atLevel p.base n
abbrev floor (n : ℕ) := floorAt p.levels n

/-- The artificial bad mark attached by §10 is a vacancy.
Its stored color bit is still observable by the all-letter Ink
interface. No such letter is a clean neighborhood input. -/
def damaged (s : Level) (b : Bool) : S s :=
  (false,{Control.blankData s with
    core := ⟨{(Control.blankData s).core.val with color := b},trivial⟩})

def cell : ∀ n, (p.floor n).S → S (p.lev n)
  | 0, v => if v.2 then damaged p.low (Strong.read p.base.color v.1 0)
            else unpack p.low p.cells v.1
  | _+1, v => Upper.peel v

theorem color (n : ℕ) (v : (p.floor n).S) :
    ((p.floor n).display v).color 0 = (p.cell n v).2.core.val.color := by
  cases n with
  | zero =>
    change Ten.Base p.base.q at v
    rcases v with ⟨w,_|_⟩ <;> rfl
  | succ => rfl

theorem present (n : ℕ) (v : (p.floor n).S) :
    (p.floor n).L.present v ↔ (p.cell n v).2.kind ≠ .vac := by
  cases n with
  | zero =>
    change Ten.Base p.base.q at v
    rcases v with ⟨w,_|_⟩
    · exact iff_of_true (by change false ≠ true; decide)
        (parse p.low p.cells (Det w)).1.property
    exact iff_of_false (fun h => h rfl) (fun h => h rfl)
  | succ => rfl

theorem latent_iff (n : ℕ) (v : (p.floor n).S) :
    v ∈ (p.floor n).L.latent ↔ (p.cell n v).2.kind = .latent := by
  cases n with
  | zero =>
    change Ten.Base p.base.q at v
    rcases v with ⟨w,_|_⟩
    · exact ⟨And.right,fun h => ⟨rfl,h⟩⟩
    exact iff_of_false (fun h => Bool.noConfusion (show true = false from h.1))
      (fun h => Kind.noConfusion (show Kind.vac = .latent from h))
  | succ => rfl

/-- At every level cells of one color fit. -/
theorem fits_ink (n : ℕ) {a b : (p.floor n).S} (h : (p.cell n a).2.core.val.color = (p.cell n b).2.core.val.color) :
    (p.floor n).L.fits a b := by
  cases n with
  | zero =>
    refine .inr (funext fun i => ?_)
    have e : i = 0 := by omega
    rw [e]
    have k := ((p.color 0 a).trans h).trans (p.color 0 b).symm
    exact k
  | succ => exact .inr h

theorem fits_iff (n : ℕ) {a b : (p.floor n).S} (u : (p.floor n).L.present a) (v : (p.floor n).L.present b) :
    (p.floor n).L.fits a b ↔ Control.fits (n = 0) (p.cell n a) (p.cell n b) := by
  cases n with
  | zero =>
    change Ten.Base p.base.q at a b
    rcases a with ⟨a,_|_⟩
    swap
    · exact (u rfl).elim
    rcases b with ⟨b,_|_⟩
    swap
    · exact (v rfl).elim
    constructor
    · rintro (h|h)
      · exact .inl ⟨rfl,h⟩
      exact .inr (congrFun h 0)
    rintro (h|h)
    · exact .inl h.2
    exact p.fits_ink 0 h
  | succ => exact Iff.rfl

/-- At the bottom a latent cell fits everything. -/
theorem fits_low {n : ℕ} (low : n = 0) {a : (p.floor n).S} (l : (p.cell n a).2.kind = .latent) (b : (p.floor n).S) :
    (p.floor n).L.fits a b := by
  subst low
  exact .inl (.inl ((p.latent_iff 0 a).mpr l).2)

/-- Above the bottom the fit is equality of colors. -/
theorem fits_up {n : ℕ} (up : n ≠ 0) {a b : (p.floor n).S} (h : (p.floor n).L.fits a b) :
    (p.cell n a).2.core.val.color = (p.cell n b).2.core.val.color := by
  cases n with
  | zero => exact (up rfl).elim
  | succ => exact h.resolve_left fun k => Nat.succ_ne_zero _ k.1

theorem no_bad_blank (n : ℕ) (v : (p.floor n).S) (h : ¬(p.floor n).L.present v)
    (g : v ∉ (p.floor n).L.bad) : (p.floor n).L.vacancy.vac ∉ (p.floor n).L.bad := by
  cases n with
  | zero => exact (h g).elim
  | succ => exact fun t => t.2 rfl

theorem peeks (n : ℕ) :
    p.cell n (p.floor n).L.vacancy.vac = Control.vac (p.lev n) := by
  cases n <;> rfl

end Tower

end
end Gacs.Paper.Frontier
