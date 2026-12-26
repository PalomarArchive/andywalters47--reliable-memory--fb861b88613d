module

public import Gacs.Paper.S14.Interval

/-! Inputs and obligations for Pass-germ-size and
Pass-dominant on a fixed, fully visible germ during
a computation interval. The reset of a G-edge at
the physical endpoint uses p.172 and is explicit:
an outside consecutive address would matter. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Rob)

variable {s : Level} {S D : Type}

structure Reading (s : Level) (S D : Type) where
  M : Rob S D
  h : History ℤ S
  F : S → Sprout s
  e : Ends s
  z : ℤ
  start : Time
  stop : Time
  choose : Sprout s → Prop

variable (a : Reading s S D)

def block := Set.Icc (a.e false).val (a.e true).val
def era := Set.Icc a.start a.stop
def site (i : ℤ) := a.z + i*a.M.B
def output (i : ℤ) (t : Time) := a.F (a.h (site a i) t)

def perception (i : ℤ) (t : Time) :=
  ports a.M.L (Ten.neighborhood a.M.L a.M.B (atTime a.h t) (site a i))

def germView (i : ℤ) (t : Time) : Input (Sprout s) :=
  let v := perception a i t
  ⟨a.F v.center,fun j => a.F (v.side j),v.adjacent⟩

def passResult (i : ℤ) (t : Time) (x : Sprout s) :=
  let u := germView a i t
  let w := bothEnds u (a.choose u.center)
  x.ends = w.ends ∧ x.dir = w.dir ∧
  x.dominant = passDominant u (a.M.L.rand (a.h (site a i) t))

structure Computing : Prop where
  cover : coversCenter a.e
  positive : 0 < a.M.B
  test : passed a.M a.h
  right : rightConstant a.h
  finiteChanges : finiteSwitches a.h
  space : ∀ t ∈ era a, separated a.M.L.vacancy a.M.B (atTime a.h t)
  sound : ∀ i ∈ block a, ∀ t ∈ era a, guard a.M a.h (site a i) t true
  visible : ∀ i ∈ block a, ∀ t ∈ era a, seenLetter a.M.L (a.h (site a i) t)
  address : ∀ i ∈ block a, ∀ t ∈ era a, (output a i t).addr.val = i
  phase : ∀ i ∈ block a, ∀ t ∈ era a, passing (germView a i t)
  links : ∀ i ∈ block a, ∀ j, i+sign j ∈ block a →
    ∀ t ∈ era a, ∀ y, Ten.straddles (site a i) (site a (i+sign j)) y → a.h y t ∉ a.M.L.bad
  boundary : ∀ j, ∀ t ∈ era a, ¬edgeZero (germView a (a.e j).val t) j
  writes : ∀ i ∈ block a, ∀ t ∈ era a, ∀ y,
    Ten.produced a.M.L a.M.Tr
      (Ten.neighborhood a.M.L a.M.B (atTime a.h t) (site a i)) y →
    passResult a i t (a.F y)

variable {a} (k : Computing a)
include k

/-- A valid interior port reads the honest adjacent
germ cell one body to the left or right, using the
actual nearest-neighbor definition of the medium. -/
theorem same_row {i : ℤ} (l : i ∈ block a) (j : Bool) (g : i+sign j ∈ block a)
    {t : Time} (e : t ∈ era a) :
    (germView a i t).side j = output a (i+sign j) t := by
  have h := k.visible _ l _ e
  have m := k.visible _ g _ e
  have n := k.positive
  have shift : site a (i+sign j) = Ten.shift (site a i) j a.M.B := by
    cases j <;> simp [site,sign,Ten.shift] <;> ring
  have ne : Ten.neighbor a.M.L a.M.B (atTime a.h t) (site a i) j (site a (i+sign j)) := by
    refine ⟨h.1,m.1,?_,k.links _ l _ g _ e⟩
    rw [shift]
    cases j <;> simp [Ten.nearSide,Ten.shift] <;> omega
  have eq := Ten.port_of_neighbor a.M.L (k.space _ e) ne
  simp only [germView,perception,ports,Ten.neighborhood,eq,atTime,m,ite_true,output]

end
end Gacs.Paper.Fourteen
