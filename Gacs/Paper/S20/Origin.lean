module

public import Gacs.Paper.S20.Birth

/-! Consumer F. Lemma 20.3 in the wide
window needs actual coverage of the parent
during a birth and absence of incompatible
reads near a rising germ. These obligations
concern the clean, unexpired lower snapshots,
including those from an earlier date. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) {x : ℤ} {v : Time}

def shows (x : ℤ) (v : Time) (z : A.S) :=
  ¬marked s L h x v ∧ unobstructed r h x v ∧ ∃ t, Nineteen.last r h x t v ∧
    A.L.present (fromRow r h x t) ∧ fromRow r h x t = z

def standing (x : ℤ) (v : Time) := ∃ z, shows r h x v z

/-- An unexpired occupied representation
supplies the actual current upper letter. -/
theorem seen (d : discrete h) {z : A.S} (k : shows r h x v z) :
    A.L.present (decoded r h x v) ∧ decoded r h x v = z := by
  obtain ⟨e,clear,t,l,g,rfl⟩ := k
  rw [at_last r h d l e clear]
  exact ⟨g,rfl⟩

/-- Every live upper letter has a clean
unexpired, uncontested lower witness, and conversely. -/
theorem covered (d : discrete h) : standing r h x v ↔ A.L.present (decoded r h x v) := by
  constructor
  · rintro ⟨_,k⟩
    exact (seen r h d k).1
  intro e
  obtain ⟨t,k,_,z⟩ := actual r h d e
  exact ⟨_,fun g => e (A.L.holes ((marked_iff r h x v).mpr g)),alone r h e,t,k,z ▸ e,rfl⟩

def earlyGap (s : Level) (v t : Time) := (v:ℝ)-s.next.low/2 < t

def fromArm (k : Spawn r h x v) (j : Bool) :=
  let y := Ten.shift x j s.next.B
  k.input.side (!j) = A.L.vacancy.vac ∧
  k.input.side j ∉ A.L.latent ∧
  (∃ a, a < v ∧ ∀ t, a < t → t < v → shows r h y t (k.input.side j)) ∧
  standing r h y v

def fromGerm (x : ℤ) (v : Time) :=
  ∃ a < v, ∀ t, a < t → t < v → ∀ y, standing r h y t → 3*(s.next.B:ℤ) ≤ |y-x|

/-- An arm with a continuing parent
gives a potential creator on the correct
side, with the same sender occupied at birth. -/
theorem arm_origin (d : discrete h) (p : found r h x v) (k : Spawn r h x v)
    {j : Bool} (e : fromArm r h k j) :
    Ten.byArm A.L A.Tr s.next.B (decoded r h) x s.next.low v j := by
  obtain ⟨w,visible,⟨a,l,z⟩,q⟩ := e
  obtain ⟨t,i,jt⟩ := exists_between l
  have occ := (z t i jt).2.2
  have on : A.L.present (k.input.side j) := by
    obtain ⟨_,_,f,u⟩ := occ
    exact u ▸ f
  exact ⟨⟨_,⟨a,l,fun _ b c => (seen r h d (z _ b c)).2⟩,⟨on,visible⟩,p.2.1,k.input,rfl,k.empty,w,
    k.clean,by rw [born_value r h p k,k.legal]⟩,(covered r h d).mp q⟩

/-- A germ with the pre-birth clearance
leaves every previous occupied body outside
the specified enlarged interval. -/
theorem germ_origin (d : discrete h) (k : fromGerm r h x v) :
    Ten.isolatedBefore A.L s.next.B (decoded r h) x v := by
  obtain ⟨u,p,k⟩ := k
  refine ⟨u,p,?_⟩
  intro t b c y z
  have g := k _ b c _ ((covered r h d).mpr z)
  rw [le_abs] at g
  apply Set.disjoint_left.mpr
  rintro i ⟨a₀,b₀⟩ ⟨t₀,t₁⟩
  omega

end
end Gacs.Paper.Twenty
