module

public import Gacs.Paper.Frontier.Port

/-! G → F. Exact types for §18.1 through the Retrieve.intact field and the whole §19.4 consumer. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {c : Controls r} {M : Ten.Rob L.S L.D}
    {x y : ℤ} {a b u v t : Time}

/-- The observable log of the trial reads. It does not include
their correctness or a hypothesis that any trial is accepted. -/
structure Log (s : Level) (S : Type) where
  left : ℝ
  right : ℝ
  count : ℕ
  msg : Fin count → Receipt s S
  window : Bool → ℝ → Prop

variable (d : Log s L.S)

/-- At any safe trial the relay proof, code positions, two
damage allowances, flags and geometry yield both actual ports. -/
theorem intact (routes : ∀ i, agrees (L := L) (d.msg i) → ∀ j,
      Side r h x j (d.msg i).time ((d.msg i).letters j)) :
    ∀ i, agrees (L := L) (d.msg i) → ∀ j,
      deliveredPort r h x j (d.msg i).time ((d.msg i).letters j) :=
  fun i valid j => (routes i valid j).deliver (valid j)

/-- Fill precisely the Retrieve used by Played.work. The
communication log, its timing, route extraction and the held
first-read latch remain obligations on a common physical run. -/
def retrieve (e : Evaluation r h x a v u)
    (span : d.left+108*unitT s ≤ d.right)
    (safety : ∀ j, Dwell s (d.window j) (arriving r h x j) d.left d.right)
    (frequent : ∀ t, d.left ≤ t → t+4*unitT s ≤ d.right →
      ∃ i, t ≤ ((d.msg i).time:ℝ) ∧ ((d.msg i).time:ℝ) ≤ t+4*unitT s)
    (reads : ∀ i j, d.window j (d.msg i).time → safeAge s ((d.msg i).letters j).age)
    (early : ∀ i, u < (d.msg i).time ∧ (d.msg i).time+s.next.low/4 ≤ v)
    (routes : ∀ i, agrees (L := L) (d.msg i) → ∀ j,
      Side r h x j (d.msg i).time ((d.msg i).letters j))
    (frozen : ∀ i, agrees (L := L) (d.msg i) →
      (∀ j, j < i → ¬agrees (L := L) (d.msg j)) →
        ∀ w : Ten.Input U.S, w.center = decoded r h x u →
          (∀ j, ∃ c, w.side j = r.tracks.paint c (unpackMail r ((d.msg i).letters j)).1) →
          (∀ j, w.adjacent j = (unpackMail r ((d.msg i).letters j)).2) →
          (∀ j, w.adjacent j = true → U.L.fits w.center (w.side j)) → U.Tr e.read = U.Tr w) :
    Retrieve r h e where
  l := d.left
  upper := d.right
  interval := span
  count := d.count
  messages := d.msg
  windows := d.window
  safety := safety
  frequent := frequent
  reads := reads
  early := early
  intact := intact d routes
  frozen := frozen

end
end Gacs.Paper.Frontier
