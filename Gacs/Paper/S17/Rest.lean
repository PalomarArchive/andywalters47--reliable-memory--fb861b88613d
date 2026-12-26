module

public import Gacs.Paper.S17.Breaks

/-! Lemma 17.2 → §20.2. Combine the serial sweep and the
single remaining pair. Avoid any assumption that a grant at
one address waited for the previously scheduled one. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

/-- The post-purge description used in parts 1 and 2 of
17.2, with the weaker exact age test needed for a first entry.
It does not specify the outcome of any replacement. -/
structure Remnant (A : Scene s S D) (x : ℤ) (r : Rims s) (a t : Time) : Prop where
  ground : Ground A
  clear : ∀ i, r.L ≤ i → i < r.R → ¬member A (baseAt A x i) a
  initial : ∀ i, i+1 < s.Q → i+1 < r.L ∨ r.R ≤ i → joint A x a i
  hot : ∀ i, r.L ≤ i → i < r.R → FrontTests A (baseAt A x i) a t
  small : ∀ i, r.L ≤ i → i < r.R → young A (baseAt A x i) a t

/-- The local attempted turns and actual grants supply
occupancy and the first-entry argument at any time from
the end of the scheduled sweep to the common deadline. -/
theorem Crossing.filled (c : Crossing A z p x r a t) (d : Remnant A x r a t)
    (g : Fills A z p) (w : WritesFace p) (P : Protocol f)
    (l : rounds A a r.length ≤ b) (k : b ≤ t) :
    Filled A x r a b := by
  refine ⟨d.ground,le_self_add.trans l,d.clear,
    fun i u => (c.placed g w P l k i u).1,?_,?_,?_⟩
  · intro i h y
    have b₀ := d.hot i h y
    exact ⟨b₀.warm,fun j o v o₀ m => b₀.test j o v o₀ (m.trans k)⟩
  · exact fun i h y u m j => d.small i h y u m (j.trans k)
  exact fun i h u m j => c.steady.aligned i h u m (j.trans k)

/-- The surviving left and right pieces have to be long
enough to contain a seam. An actual exposed pair can only
occur within the short central opening between them. -/
theorem Filled.bounds (k : Filled A x r a t) (P : Protocol f)
    {i : ℕ} (g : seamAt A x r a t i) :
    0 < r.L ∧ r.R < s.Q ∧ i+1-r.L + (r.R-(i+1)) ≤ delta := by
  obtain ⟨l,d⟩ := k.interior P g
  have b := r.middle l d
  obtain ⟨_,p₀,v,_⟩ := g
  exact ⟨l,d,by omega⟩

end
end Gacs.Paper.Seventeen
