module

public import Gacs.Paper.S20.Mail

/-! Consumer F. Freeze on the first safe
pair as in 19.4. Supply the two sides
separately on the actual receipt list.
The proof constructs the common time,
including its one-quarter-period lag. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) {x : ℤ} {a u v : Time}

structure Retrieve (e : Evaluation r h x a v u) where
  l : ℝ
  upper : ℝ
  interval : l+108*unitT s ≤ upper
  count : ℕ
  messages : Fin count → Receipt s L.S
  windows : Bool → ℝ → Prop
  safety : ∀ j, Dwell s (windows j) (arriving r h x j) l upper
  frequent : ∀ t, l ≤ t → t+4*unitT s ≤ upper →
    ∃ i, t ≤ ((messages i).time:ℝ) ∧ ((messages i).time:ℝ) ≤ t+4*unitT s
  reads : ∀ i j, windows j (messages i).time → safeAge s ((messages i).letters j).age
  early : ∀ i, u < (messages i).time ∧ (messages i).time+s.next.low/4 ≤ v
  intact : ∀ i, agrees (L := L) (messages i) → ∀ j,
    deliveredPort r h x j (messages i).time ((messages i).letters j)
  frozen : ∀ i, agrees (L := L) (messages i) →
    (∀ j, j < i → ¬agrees (L := L) (messages j)) →
      ∀ w : Ten.Input A.S, w.center = decoded r h x u →
        (∀ j, ∃ c, w.side j = r.tracks.paint c (unpackMail r ((messages i).letters j)).1) →
        (∀ j, w.adjacent j = (unpackMail r ((messages i).letters j)).2) →
        (∀ j, w.adjacent j = true → A.L.fits w.center (w.side j)) → A.Tr e.read = A.Tr w

/-- The finite log contains a first
pair with safe ages, even when each
side has a different dwell covering
the communication window. -/
theorem receives {e : Evaluation r h x a v u} (g : Retrieve r h e) :
    ∃ i, agrees (L := L) (g.messages i) ∧
      ∀ j, j < i → ¬agrees (L := L) (g.messages j) := by
  obtain ⟨t,l,b,k⟩ := simultaneous (g.safety false) (g.safety true) g.interval
  obtain ⟨i,j,q⟩ := g.frequent t l b
  have m : agrees (L := L) (g.messages i) :=
    fun y => g.reads i y (by cases y; exact (k _ j q).1; exact (k _ j q).2)
  let z := Finset.univ.filter (fun i => agrees (L := L) (g.messages i))
  have p : z.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩⟩
  refine ⟨z.min' p,(Finset.mem_filter.mp (z.min'_mem p)).2,?_⟩
  exact fun y d w => d.not_ge (z.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩))

/-- Correct packets and adjacency bits
at the first freeze make both ports
agree simultaneously. The home letter
is unchanged up to that time. -/
theorem read_together (d : discrete h) (b : Regular A.L.vacancy s.next.B (decoded r h))
    (p : paired r h x a u v) {e : Evaluation r h x a v u} (g : Retrieve r h e) :
    commonRead r h x a v u e := by
  obtain ⟨i,y,z⟩ := receives r h g
  have k := g.early i
  have t := (limits s.next).2.2.1
  have c : (g.messages i).time < v :=
    (lt_add_of_pos_right _ (by positivity : 0 < s.next.low/4)).trans_le k.2
  have a' : decoded r h x (g.messages i).time = decoded r h x u := by
    by_contra ne
    obtain ⟨w,m,l,n⟩ := change_between (right_discrete (decoded_grid r h d)) k.1.le ne
    exact c.not_ge ((p.2.2.1.2.2 w m n).trans l)
  have sides := fun j => read_port r h x b (g.intact i y j)
  refine ⟨_,k.1,k.2,⟨?_,fun j => (port_clean r h x b).1⟩,?_⟩
  · change decoded r h x (g.messages i).time ∉ A.L.bad
    rw [a']
    exact fun bad => p.2.1 (A.L.holes bad)
  exact g.frozen i y z _ a' (fun j => (sides j).1) (fun j => (sides j).2) (fun j => (port_clean r h x b).2)

end
end Gacs.Paper.Twenty
