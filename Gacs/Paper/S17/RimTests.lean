module

public import Gacs.Paper.S17.Heir
public import Gacs.Paper.S17.OldSite

/-! G → F. Local physical premises for a short slice at either outer sector of an attributed colony. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- `j` points from the disputed start into this colony. -/
def ray (s : Level) (y : ℤ) (j : Bool) : Rim :=
  ⟨fun i => y+((i:ℤ)*sign j)*s.B,j⟩

/-- The whole finite collar is outside the inward exception
of 14.19. The disputed pitch itself can be an endcell. -/
def sector (s : Level) (o y : ℤ) (j : Bool) :=
  ∃ g : ℤ, y = o+g*s.B ∧ innerAddr s g ∧
    (if j then g+200 ≤ center s else center s+200 ≤ g)

/-- Physical columns and real switch views including a warm
history. In the one-island case the estimate is used only
where this collar lies entirely outside the island. -/
structure RimTests (A : Scene s S D) (o y : ℤ) (j : Bool) (a b : Time) : Prop where
  geometry : sector s o y j
  first : a ≤ b
  span : b ≤ a+11000000000*s.high
  columns : ∀ i ≤ 120, Column A ((ray s y j).place i) a b
  see : ∀ i ≤ 120, ∀ t ∈ Set.Icc a b, viewed A ((ray s y j).place i) t
  older : ∀ i ≤ 120, ∀ t ∈ Set.Icc (a+2*s.high) b,
    let x := (ray s y j).place i
    Twelve.colony x (atCell A ⟨x,t⟩).toHead = o →
    ¬Mature (atCell A ⟨x,t⟩) (15000000*s.Q)

/-- Only genuine member absences at the chosen physical
site, charged in ordinary elapsed time. -/
def misses (A : Scene s S D) (o y : ℤ) (a b : Time) : Set ℝ :=
  {w | w ∈ Set.Ioc (a:ℝ) (b:ℝ) ∧ ¬belonging A o y w.toNNReal}

/-- Cost at a terminal observation displaced by at most
32 pitches. The centered observation pays the smaller tariff. -/
def tariff (k : ℕ) : ℕ := if k = 0 then 3200000000 else 9400000000

/-- Local implication needed to continue an actual inspection
backward through any wholly protected short slice. -/
def sliceBound (A : Scene s S D) :=
  ∀ {o y : ℤ} {j : Bool} {a b : Time} {k : ℕ}, RimTests A o y j a b →
    k ≤ 32 → belonging A o ((ray s y j).place k) b →
    volume (misses A o y a b) ≤ ENNReal.ofReal ((tariff k:ℝ)*s.high)

end
end Gacs.Paper.Seventeen.Locus
