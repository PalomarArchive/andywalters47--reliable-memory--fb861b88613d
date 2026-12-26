module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandCorrected
public import Gacs.Paper.Frontier.Receipt
public import Gacs.Paper.Frontier.WorkBandTogether

/-! §§18–20. The first safe trial can be selected before a physical computation has been extracted. The time and decoded input are the same ones later used in the interpretation proof. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
variable (j : Stage D δ) (e : j.Task)

/-- Only the existing receipt tests before frozen. There is no captured output here. -/
structure Channels (l : Log j.s j.L.S) : Prop where
  span : l.left+108*unitT j.s ≤ l.right
  window : ∀ d, Dwell j.s (l.window d) (arriving j.r j.h e.x d) l.left l.right
  frequent : ∀ t, l.left ≤ t → t+4*unitT j.s ≤ l.right →
    ∃ i, t ≤ ((l.msg i).time:ℝ) ∧ ((l.msg i).time:ℝ) ≤ t+4*unitT j.s
  reads : ∀ i d, l.window d (l.msg i).time → safeAge j.s ((l.msg i).letters d).age
  early : ∀ i, e.u < (l.msg i).time ∧ (l.msg i).time+j.s.next.low/4 ≤ e.v
  routes : ∀ i, Twenty.agrees (L := j.L) (l.msg i) → ∀ d,
    Side j.r j.h e.x d (l.msg i).time ((l.msg i).letters d)

def First (l : Log j.s j.L.S) (i : Fin l.count) :=
  Twenty.agrees (L := j.L) (l.msg i) ∧
  ∀ k, k < i → ¬Twenty.agrees (L := j.L) (l.msg k)

variable {j : Stage D δ} {e : j.Task} {l : Log j.s j.L.S}

theorem Channels.first (h : Channels j e l) : ∃ i, First j l i := by
  obtain ⟨t,a,b,v⟩ := Twenty.simultaneous (h.window false) (h.window true) h.span
  obtain ⟨i,c,d⟩ := h.frequent t a b
  have ready : Twenty.agrees (L := j.L) (l.msg i) :=
    fun s => h.reads i s (by cases s; exact (v _ c d).1; exact (v _ c d).2)
  let z := Finset.univ.filter (fun i => Twenty.agrees (L := j.L) (l.msg i))
  have p : z.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ready⟩⟩
  refine ⟨z.min' p,(Finset.mem_filter.mp (z.min'_mem p)).2,?_⟩
  exact fun y d w => d.not_ge (z.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩))

/-- At the first safe trial the letters are those of the real neighborhood up to the color. -/
theorem Channels.exact (h : Channels j e l) {i : Fin l.count} (gate : First j l i) (d : Bool) :
    (∃ c, (Ten.neighborhood j.U.L j.s.next.B (atTime (decoded j.r j.h) (l.msg i).time) e.x).side d =
        j.r.tracks.paint c (Twenty.unpackMail j.r ((l.msg i).letters d)).1) ∧
      (Ten.neighborhood j.U.L j.s.next.B (atTime (decoded j.r j.h) (l.msg i).time) e.x).adjacent d =
        (Twenty.unpackMail j.r ((l.msg i).letters d)).2 :=
  Twenty.read_port j.r j.h e.x (Nineteen.regular j.r j.h j.gridline) (intact l h.routes i gate.1 d)

/-- The neighborhood which is read at a trial. -/
def nearAt (j : Stage D δ) (e : j.Task) (t : Time) :=
  Ten.neighborhood j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x

theorem nearClean {t : Time} (time : t ∈ Set.Ico e.u e.v) : Ten.clean j.U.L (nearAt j e t) := by
  refine ⟨?_,fun d => (Twenty.port_clean j.r j.h e.x (Nineteen.regular j.r j.h j.gridline)).1⟩
  change decoded j.r j.h e.x t ∉ j.U.L.bad
  rw [beforeNext j e time]
  exact fun hit => e.event.2.1 (j.U.L.holes hit)

theorem Channels.date (h : Channels j e l) (i : Fin l.count) : (l.msg i).time ∈ Set.Ico e.u e.v := by
  have k := h.early i
  have pos := (limits j.s.next).2.2.1
  exact ⟨k.1.le,(lt_add_of_pos_right _ (by positivity : 0 < j.s.next.low/4)).trans_le k.2⟩

/-- The corrected letters show the ports of the real neighborhood. -/
theorem Channels.sees (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} {e : j.Task}
    {l : Log j.s j.L.S} (init : j.startBirth) (h : Channels j e l) {i : Fin l.count} (gate : First j l i) :
    j.sees (intended j e (l.msg i)) = j.sees (nearAt j e (l.msg i).time) := by
  have center : (nearAt j e (l.msg i).time).center =
      Nineteen.content j.r.tracks (block j.s j.L j.h e.x e.u) :=
    (beforeNext j e (h.date i)).trans (taskContent goal e init)
  refine j.sees_read (center.symm ▸ taskOld goal e init) center (fun d => .inl ?_)
    (fun d touch => (j.contact_hue touch).trans (congrArg j.hueOf center))
  have side := h.exact gate d
  exact ⟨side.2,side.1⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
