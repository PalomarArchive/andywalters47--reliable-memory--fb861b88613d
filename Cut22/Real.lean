module

public import Cut22.Donor
public import Cut22.Clocks
public import Cut22.Close
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! Physical calls and their consequences within the tested band of a real window. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k i : ℤ} {a N n m u w u' w' : ℕ} {t v : Time} {dir : Bool}

/-- The first 50 upper dwells of the window are only used as the past. -/
def warmup (j : Stage p d) : ℕ := 50*highN j.s

/-- The calls which touch a claim, each with its earliest read. -/
structure Acts (j : Stage p d) (z : ℤ) (a N : ℕ) (i : ℤ) (u w : ℕ) : Prop where
  low : 0 ≤ i
  high : i < j.s.Q
  start : highN j.s ≤ u
  stop : w ≤ N
  touched : claim j z i (date a (warmup j+u)) ∨ claim j z i (date a (warmup j+w))
  call : Call j z a i (warmup j+u) (warmup j+w)
  least : ∀ r, Call j z a i r (warmup j+w) → warmup j+u ≤ r

theorem load_top (j : Stage p d) (z : ℤ) (a n : ℕ) (i : ℤ) : load j z a n i ≤ Erosion.top :=
  Nat.lt_succ_iff.mp (j.fields.repair (j.A.h (pt j z i) (date a n))).healing.isLt

def lev (j : Stage p d) (z : ℤ) (a n : ℕ) (i : ℤ) : ℕ := if claim j z i (date a n) then load j z a n i else 0
def mrk (j : Stage p d) (z : ℤ) (a n : ℕ) (i : ℤ) : Prop := claim j z i (date a n) ∧ stamp j z a n i

theorem lev_on (c : claim j z i (date a n)) : lev j z a n i = load j z a n i := ite_eq_left c
theorem lev_le : lev j z a n i ≤ load j z a n i := by unfold lev; split <;> omega

/-- The same letter gives the same claim, load and mark. -/
theorem same_state (h : j.A.h (pt j z i) (date a n) = j.A.h (pt j z i) (date a m)) :
    (claim j z i (date a n) ↔ claim j z i (date a m)) ∧ lev j z a n i = lev j z a m i ∧
      (mrk j z a n i ↔ mrk j z a m i) := by
  have c : claim j z i (date a n) ↔ claim j z i (date a m) := by
    unfold claim member Stage.markAt; rw [h]
  refine ⟨c,?_,?_⟩
  · unfold lev load loadAt; simp only [c,h]
  · unfold mrk stamp markAt; rw [c,h]

/-- The two sides in the form of the row. -/
theorem sides {P : Bool → Prop} : (∀ dir, Contested.inner j i dir → P dir) ↔
    (i < j.s.Q-1 → P true) ∧ (0 < i → P false) :=
  ⟨fun h => ⟨h true,h false⟩,fun h dir => by cases dir; exacts [h.2,h.1]⟩

theorem side_or {P : Bool → Prop} : (∃ dir, Contested.inner j i dir ∧ P dir) ↔
    (i < j.s.Q-1 ∧ P true) ∨ (0 < i ∧ P false) :=
  ⟨fun ⟨dir,h⟩ => by cases dir; exacts [.inr h,.inl h],fun h => h.elim (fun h => ⟨true,h⟩) fun h => ⟨false,h⟩⟩

def leftBirth (j : Stage p d) (z : ℤ) (a N w : ℕ) (i : ℤ) : Prop :=
  ∃ u, Acts j z a N i u w ∧ Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) false

namespace Window
variable {anchor : ℤ} (W : Window j z a (warmup j+N) anchor)
include W

theorem act_of (zone : anchor-304 ≤ i ∧ i ≤ anchor+304) (n0 : 2*highN j.s ≤ n) (nN : n < N) (i0 : 0 ≤ i) (iQ : i < j.s.Q)
    (ne : j.A.h (pt j z i) (date a (warmup j+(n+1))) ≠ j.A.h (pt j z i) (date a (warmup j+n)))
    (on : claim j z i (date a (warmup j+n)) ∨ claim j z i (date a (warmup j+(n+1)))) : ∃ u, Acts j z a N i u (n+1) := by
  have e : ∃ r, Call j z a i r (warmup j+(n+1)) := W.call_of (by omega) (n := warmup j+n) (by omega) (by omega)
    (by omega) (by omega) (next_date (n := warmup j+n) ne) (on.imp And.left And.left)
  have c := Nat.find_spec e
  have s := c.spread
  have pos := lag_pos j.s
  obtain ⟨u,hu⟩ : ∃ u, Nat.find e = warmup j+u := ⟨Nat.find e-warmup j,by omega⟩
  rw [hu] at c s
  refine ⟨u,i0,iQ,by omega,by omega,?_,c,fun r h => by rw [←hu]; exact Nat.find_min' e h⟩
  refine on.imp_left fun x => ?_
  rwa [←(same_state (j := j) (z := z) (i := i) (a := a) (s.2.2.1 (warmup j+n) (by omega) (by omega))).1]


theorem load_rule (zone : anchor-304 ≤ i ∧ i ≤ anchor+304) (c : Acts j z a N i u w)
    (p : claim j z i (date a (warmup j+u))) (q : claim j z i (date a (warmup j+w))) :
    lev j z a (warmup j+w) i = lev j z a (warmup j+u) i ∨
    (lev j z a (warmup j+w) i = 0 ∧ ¬mrk j z a (warmup j+w) i ∧
      ∀ dir, Contested.inner j i dir →
        lev j z a (warmup j+u) (mate i dir) ≤ lev j z a (warmup j+u) i ∧
          ∀ n, u ≤ n+highN j.s → n ≤ u → touch j z a (warmup j+n) (edge i dir)) := by
    rw [lev_on p,lev_on q]
    by_cases e : load j z a (warmup j+w) i = load j z a (warmup j+u) i
    · exact .inl e
    obtain ⟨x,y,clean,one⟩ := c.call.release p q e
    have uw := c.call.lt
    have stop := c.stop
    have start := c.start
    have two (dir : Bool) (g : Contested.inner j i dir) :
        lev j z a (warmup j+u) (mate i dir) ≤ load j z a (warmup j+u) i ∧
          ∀ n, u ≤ n+highN j.s → n ≤ u → touch j z a (warmup j+n) (edge i dir) :=
      ⟨lev_le.trans (W.settled (by omega) c.low c.high (by omega) p g clean.1 clean.2).2,fun n l h =>
        W.long_link (by omega) c.low c.high (by unfold warmup; omega) (by omega) p clean one g (warmup j+n) (by omega) (by omega)⟩
    exact .inr ⟨x,fun h => y h.2,two⟩

theorem clean_rule (zone : anchor-304 ≤ i ∧ i ≤ anchor+304) (c : Acts j z a N i u w)
    (p : claim j z i (date a (warmup j+u))) (q : claim j z i (date a (warmup j+w)))
    (r : mrk j z a (warmup j+u) i) (s : ¬mrk j z a (warmup j+w) i) :
    ∀ dir, Contested.inner j i dir → touch j z a (warmup j+u) (edge i dir) ∧
      lev j z a (warmup j+u) (mate i dir) ≤ lev j z a (warmup j+u) i := by
    have uw := c.call.lt
    have stop := c.stop
    have clean := c.call.clears p q r.2 fun h => s ⟨q,h⟩
    rw [lev_on p]
    have two (dir : Bool) (g : Contested.inner j i dir) :=
      W.settled (by omega) c.low c.high (by omega) p g clean.1 clean.2
    exact fun dir g => ⟨(two dir g).1,lev_le.trans (two dir g).2⟩

theorem birth_rule (zone : anchor-304 ≤ i ∧ i ≤ anchor+304) (c : Acts j z a N i u w)
    (p : ¬claim j z i (date a (warmup j+u))) (q : claim j z i (date a (warmup j+w))) :
    ∃ dir, Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) dir ∧
      (dir = false ↔ leftBirth j z a N w i) ∧
      lev j z a (warmup j+w) i = lev j z a (warmup j+u) (mate i dir)+1 ∧
      lev j z a (warmup j+u) (mate i dir) < Erosion.top ∧ ¬mrk j z a (warmup j+u) (mate i dir) ∧
      touch j z a (warmup j+w) (edge i dir) ∧
      (∀ n, u ≤ n+highN j.s → n ≤ u+4*highN j.s → n ≤ N → touch j z a (warmup j+n) (edge (mate i dir) dir)) ∧
      (0 < lev j z a (warmup j+u) (mate i dir) → w+2*highN j.s ≤ N →
        mrk j z a (warmup j+(w+2*highN j.s)) (mate i dir)) := by
    have uw := c.call.lt
    have stop := c.stop
    have start := c.start
    have cases' : ∃ dir, Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) dir ∧
        (dir = false ↔ ∃ u, Acts j z a N i u w ∧ Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) false) := by
      by_cases l : ∃ u, Acts j z a N i u w ∧ Birth j z a (warmup j+N) i (warmup j+u) (warmup j+w) false
      · obtain ⟨u',c',b⟩ := l
        have : u' = u := by have := c.least _ c'.call; have := c'.least _ c.call; omega
        subst this
        exact ⟨false,b,iff_of_true rfl ⟨_,c',b⟩⟩
      · obtain ⟨dir,b⟩ := W.birth (by omega) c.low c.high (by unfold warmup; omega) (by omega) c.call p q
        refine ⟨dir,b,iff_of_false (fun e => l ⟨u,c,by rwa [e] at b⟩) l⟩
    obtain ⟨dir,b,side⟩ := cases'
    have main : lev j z a (warmup j+w) i = lev j z a (warmup j+u) (mate i dir)+1 ∧
        lev j z a (warmup j+u) (mate i dir) < Erosion.top ∧ ¬mrk j z a (warmup j+u) (mate i dir) ∧
        touch j z a (warmup j+w) (edge i dir) ∧
        (∀ n, u ≤ n+highN j.s → n ≤ u+4*highN j.s → n ≤ N → touch j z a (warmup j+n) (edge (mate i dir) dir)) ∧
        (0 < lev j z a (warmup j+u) (mate i dir) → w+2*highN j.s ≤ N →
          mrk j z a (warmup j+(w+2*highN j.s)) (mate i dir)) := by
      rw [lev_on q,lev_on b.donor]
      have s := c.call.spread
      have H := lag_high j.s
      refine ⟨b.count _ le_rfl (by omega) (by omega),b.gives.2.2.2.1,fun h => ?_,b.meet,fun n x y e =>
        W.rear_span (by unfold mate; split <;> omega) b.low b.high (by unfold warmup; omega) (by omega) b.donor b.gives b.sign (warmup j+n)
          (by omega) (by omega) (by omega),fun g e => ⟨W.donor_lives (by omega) b (by omega) (by omega) (by omega),?_⟩⟩
      · have := b.gives.2.2.2.2.1
        exact Bool.false_ne_true (this.symm.trans h.2)
      · have := W.donor_mark (by omega) (by unfold warmup; omega) c.call b g (by omega)
        rwa [Nat.add_assoc] at this
    exact ⟨dir,b,side,main⟩

end Window
end
end Gacs.Paper.Contested
