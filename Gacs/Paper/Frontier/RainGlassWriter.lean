module

public import Gacs.Paper.Frontier.RainGlassDates

/-! All writer addresses at a fresh uninterrupted capture have a common colour and have already completed all program ballots. A single surviving nonmember from the earlier reading forces the witness. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}
theorem CutDates.suffix (dates : CutDates j.s v₀ w t h) (c : ClearHistory j o h)
    (body : FreshBody j o h) {q : Time} (later : w ≤ q) (limit : q ≤ h)
    (site : i < j.s.Q) : Nonempty (Locus.Holding j.A (pitch j o i) q h) := by
  have vis := c.strip le_rfl dates.floor dates.scope
  obtain ⟨col,seen⟩ := vis.site (l:=(i:ℤ)) (by unfold innerAddr;omega)
  have atW : v₀+j.s.high < w :=
    lt_of_le_of_lt (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _) dates.back
  exact col.lifetime (z':=⟨Splice.pitch j o i,h⟩) limit (fun y span =>
    (dates.intact c body).held i site y ⟨later.trans span.1,span.2⟩)
    (atW.trans_le later) le_rfl (seen q ⟨le_self_add.trans (atW.le.trans later),limit⟩) dates.scope

theorem CutDates.writer (dates : CutDates j.s v₀ w t h) (c : ClearHistory j o h)
    (body : FreshBody j o h) (funds : funded j.s)
    (row : cohort j.r j.h o h) : ∃ d, Voted j o v₀ w d := by
  obtain ⟨k,site,old⟩ := body.newAt
  rw [←dates.end₀,add_tsub_cancel_right] at old
  let y := Splice.pitch j o k
  have tw : w ≤ t := le_self_add.trans dates.fee.le
  have th : t ≤ h := le_self_add.trans dates.end₀.le
  obtain ⟨p⟩ := dates.suffix c body tw th site
  have tab := j.table funds
  have hold : ∀ m, m ≤ p.n → index (j.A.F (p.letters 0)).toHead =
      index (j.A.F (p.letters m)).toHead := by
    intro m small
    induction m with
    | zero => rfl
    | succ m ih =>
      exact (ih (by omega)).trans
        (live_index (tab.switch _ _ (p.move m small)) (p.move m small).2.2)
  have addr := hold p.n le_rfl
  rw [p.first,p.last] at addr
  have actual : index (atCell j.A ⟨y,t⟩).toHead = k := addr.trans (row.1.2 k site)
  have parent : Twelve.colony y (atCell j.A ⟨y,t⟩).toHead = o := by
    rw [Twelve.colony,actual]
    exact add_sub_cancel_right _ _
  have mature : Mature (atCell j.A ⟨y,t⟩) (768*j.s.Q) :=
    ⟨(dates.intact c body).held k site t ⟨tw,th⟩,old,
     (p.old tab old (row.2 k site).2).trans (Nat.add_le_add_left (Splice.price p dates.price) _)⟩
  exact ⟨_,Splice.dated j funds (c.strip th dates.floor (th.trans dates.scope)) parent
    mature dates.back dates.fee⟩
end
end Gacs.Paper.Frontier.Cradle.Glass


