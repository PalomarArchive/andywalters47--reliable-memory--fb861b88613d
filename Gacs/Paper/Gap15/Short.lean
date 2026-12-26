module

public import Gacs.Paper.Gap15.Issuer

/-! G → 15.16. Control the issuing donor between the actual read and the animation without requiring a common death timer. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t : Time}

def checkedSwitches (A : Scene s S D) (x : ℤ) (a t : Time) :=
  ∀ b ∈ Set.Ioc a t, switch A.h x b → Fourteen.armGuard A.M A.h x b

def permittedWrite (A : Scene s S D) (v w : S) :=
  Ten.allowed A.M.L A.M.Tr v w

/-- If a predicate on occupied states holds at the read and
survives one or two allowed writes from that very letter then
it holds throughout the next two lower periods. The first dwell
may have arbitrarily little time left. -/
theorem shortHold (g : Ground A) (d : t ≤ a+2*A.M.P.lower)
    (c : checkedSwitches A x a t) (P : S → Prop)
    (occupied : ∀ v, P v → A.M.L.present v)
    (init : P (A.h x a))
    (once : ∀ w, permittedWrite A (A.h x a) w → P w)
    (twice : ∀ b ∈ Set.Ioc a t, (∀ y ∈ Set.Icc a b, P (A.h x y)) →
      permittedWrite A (A.h x a) (A.h x b) →
      ∀ w, permittedWrite A (A.h x b) w → P w) :
    ∀ u ∈ Set.Icc a t, P (A.h x u) := by
  intro u h
  let r := g.regular.right
  let f := g.regular.finite
  let E := {z | a < z ∧ z ≤ u ∧ switch A.h x z ∧ ¬P (A.h x z)}
  have finite : E.Finite := (f x u).subset fun _ m => ⟨m.2.1,m.2.2.1⟩
  by_contra bad
  have ne : finite.toFinset.Nonempty := by
    obtain ⟨z,b,i,e,last⟩ := latest r f x u
    have az : a < z := by
      obtain ⟨y,m,n,o⟩ := change_between r h.1 (fun l => bad (l.symm ▸ init))
      exact m.trans_le (last y n o)
    exact ⟨z,finite.mem_toFinset.mpr ⟨az,b,i,by rwa [← e]⟩⟩
  let z := finite.toFinset.min' ne
  have spec : z ∈ E := finite.mem_toFinset.mp (Finset.min'_mem _ ne)
  obtain ⟨az,zu,sz,fail⟩ := spec
  have good (y : Time) (l : a ≤ y) (k : y < z) : P (A.h x y) := by
    by_contra fail'
    obtain ⟨v,b,i,e,last⟩ := latest r f x y
    obtain ⟨h,o,j,c₀⟩ := change_between r l (fun d => fail' (d.symm ▸ init))
    exact (b.trans_lt k).not_ge (Finset.min'_le _ _ (finite.mem_toFinset.mpr
      ⟨o.trans_le (last _ j c₀),b.trans (k.le.trans zu),i,by rwa [← e]⟩))
  have prev (w : Time) (l : a < w) (m : w < z) : A.M.L.present (A.h x w) :=
    occupied _ (good _ l.le m)
  have cz := c z ⟨az,zu.trans h.2⟩ sz
  obtain ⟨w,sw,n,_⟩ := prior f (zero_le.trans_lt az) sz
  rcases le_or_gt w a with l|l
  · have eq := throughout r n l az
    have old := occupied _ init
    rw [eq] at old
    exact fail (once _ (by rw [eq]; exact prior_legal r n (permitted g.tests r f sw n old cz)))
  have old := prev w l n.1
  have z₁ := lower g.tests sw n old (arm_direct _ cz)
  have cw := c w ⟨l,n.1.le.trans (zu.trans h.2)⟩ sw
  obtain ⟨v,sv,m,_⟩ := prior f (zero_le.trans_lt l) sw
  have va : v ≤ a := by
    by_contra! e
    have w₁ := lower g.tests sv m (prev v e (m.1.trans n.1)) (arm_direct _ cw)
    have y : a+2*A.M.P.lower < z := by
      rw [two_mul,← add_assoc]
      exact (add_lt_add_left ((add_lt_add_left e _).trans_le w₁) _).trans_le z₁
    exact y.not_ge (zu.trans (h.2.trans d))
  have eq := throughout r m va l
  have start := occupied _ init
  rw [eq] at start
  apply fail
  exact twice w ⟨l,n.1.le.trans (zu.trans h.2)⟩ (fun _ h => good _ h.1 (h.2.trans_lt n.1))
    (by rw [eq]; exact prior_legal r m (permitted g.tests r f sv m start cw)) _
    (prior_legal r n (permitted g.tests r f sw n old cz))

end
end Gacs.Paper.Gap15
