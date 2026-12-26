module

public import Gacs.Paper.S20.Arms

/-! Consumer F, 19.13 and 20.6 to
21.8. Recover the color of a represented
colony from the specific accepted utility
packet at the actual stored date, which can precede
the latest structural observation. Follow lower observations
link by link and use fitting in variant
one. G supplies the trace through the
wake and the two arm runs. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)

structure Ink where
  base : ∀ i, (L.display i).color 0 = (r.state i).color
  field : ∀ c z, A.L.present z → (A.display (r.tracks.paint c z)).color 0 = c

variable {b : Bottom} (q : Scheme b) (w : Sample b)
    (n : ℕ) (x : ℤ) (a : ℕ)

def pigment (y : ℤ) (t : Time) :=
  ((q.read n).state (hist (scheme q) n w y t)).color

def visible (y : ℤ) (t : Time) :=
  (floorAt q.levels n).display (hist (scheme q) n w y t)

inductive Origin (ink : Ink (q.read n)) : ℤ → Time → Prop
  | packet {y t} (present : live q w n t y) {k z r d}
      (inside : downArea b.plan n x k) (over : across b.plan (n+1) k z)
      (date : recent b.plan (n+1) a r) (near : |y-z| < 2*(B b.plan.R (n+1):ℤ))
      (good : ¬marked (atLevel b n) (floorAt q.levels n) (hist (scheme q) n w) z r)
      (clear : unobstructed (q.read n) (hist (scheme q) n w) z r)
      (last : Nineteen.last (q.read n) (hist (scheme q) n w) z d r)
      (held : (floorAt q.levels (n+1)).L.present
        (fromRow (q.read n) (hist (scheme q) n w) z d))
      {saved} (heldAt : currentWord (q.read n) (hist (scheme q) n w) z saved d)
      (copy : (q.read n).tracks.hue
        (Nineteen.block (atLevel b n) (floorAt q.levels n) (hist (scheme q) n w) z saved) = pigment q w n y t) : Origin ink y t
  | follow {y t z r} (older : Origin ink z r) (earlier : r < t)
      (touch : |y-z| ≤ (B b.plan.R n:ℤ)) (present : live q w n t y)
      (same : pigment q w n y t = pigment q w n z r) : Origin ink y t

/-- In the one-bit readout, agreement
at the single coordinate gives exact
message agreement. -/
theorem colors {j k : Strong.Word 1} (e : j 0 = k 0) : j = k := by
  funext i
  rwa [Subsingleton.elim i 0]

/-- A lower trace starting at a packed
color witness yields the actual colored
lineage used by E. No assertion about
the initial color is needed. -/
theorem rooted (ink : Ink (q.read n)) {y : ℤ} {t : Time} (k : Origin q w n x a ink y t) :
    Lineage (scheme q) w n x a y t (visible q w n y t) := by
  induction k with
  | @packet y t p i z r d l j e ne g clear v h saved heldAt c =>
    have row := at_last (q.read n) (hist (scheme q) n w) (grid q w n) v g clear
    have full := (actual (q.read n) _ (grid q w n) (show
      (floorAt q.levels (n+1)).L.present
        (decoded (q.read n) (hist (scheme q) n w) z r) by rwa [row]))
    obtain ⟨v',b₀,yes,_⟩ := full
    rw [unique_last _ _ b₀ v] at yes
    obtain ⟨earlier,h₀,bits⟩ := yes
    rw [h₀.unique heldAt] at bits
    have full' := (content_present _).mp (by rw [← retained_at (grid q w n) heldAt]; exact h)
    have data := retained_at (grid q w n) heldAt
    refine .represented (v := visible q w (n+1) z r) (displayed q w n t p) l j e ?_ ne ?_
    · exact displayed q w (n+1) r (y := z) (by
        unfold live
        erw [next_history,row]
        exact h)
    apply colors
    erw [visible,visible,ink.base,next_history,row,fromRow,data,content,
      ink.field _ _ full',c]
    rfl
  | follow _ l m p c ih =>
    refine .inherit ih l m (displayed q w n _ p) (colors ?_)
    unfold visible
    erw [ink.base,ink.base]
    exact c

end
end Gacs.Paper.Twenty
