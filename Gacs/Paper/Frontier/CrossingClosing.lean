module

public import Gacs.Paper.Frontier.CrossingWave

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open RoundCast
open Ballots (beginAge endAge)

variable {z : Ten.Input j.U.S}
  (b : Stretch j o lo hi pivot) (data : Two j o lo hi z)
  (scope : z.center.2.1.kind = .vac ∨ (issued a j z).kind ≠ .vac)
include b data scope

/-- The invariant for the third bank uses one of the first two
at each subsequent closing call, even when the clock stalls. -/
theorem closing (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi)
    (last : heightAt j o i t + 1 = j.s.process) :
    tag (decide (z.center.2.1.kind = .vac)) (choose (memory a j o i t).votes) := by
  let wipe := decide (z.center.2.1.kind = .vac)
  have mouth := Nat.lt_of_succ_lt (WorkBand.Orders.door (j:=j) (sized a) z)
  have initial (r : Fin 3) (early : r ≠ 2) (d : Feeds j o lo hi r z) :
      ∀ k < j.s.Q, ∀ q ∈ Set.Icc lo hi, heightAt j o k q + 1 = j.s.process →
        right a j o k q wipe r := by
    intro k aware q time h
    have h₀ := bounds b.room mouth aware r
    exact wave b d scope (fun eq => False.elim (early eq)) k aware q time (by omega)
  have firstTwo (k : ℕ) (aware : k < j.s.Q) (q : Time) (time : q ∈ Set.Icc lo hi)
      (due : heightAt j o k q + 1 = j.s.process) :
      tag wipe (memory a j o k q).votes.joined ∨ tag wipe (memory a j o k q).votes.broadcast := by
    rcases data.1 0 1 (by decide) with l|m
    · exact Or.inl (initial 0 (by decide) l k aware q time due)
    · exact Or.inr (initial 1 (by decide) m k aware q time due)
  have aux (h : Feeds j o lo hi 2 z) : right a j o i t wipe 2 := by
    have h₀ := bounds b.room mouth on 2
    apply wave b h scope _ i on t date (by omega)
    intro _ k aware q time due third
    apply voteTwo
    rcases firstTwo k aware q time due with l|m
    · exact Or.inr (Or.inl ⟨l,third⟩)
    exact Or.inr (Or.inr ⟨m,third⟩)
  apply voteTwo
  by_cases lastOk : Feeds j o lo hi 2 z
  · rcases firstTwo i on t date last with l|m
    · exact Or.inr (Or.inl ⟨l,aux lastOk⟩)
    exact Or.inr (Or.inr ⟨m,aux lastOk⟩)
  exact Or.inl ⟨initial 0 (by decide) ((data.1 0 2 (by decide)).resolve_right lastOk) i on t date last,
    initial 1 (by decide) ((data.1 1 2 (by decide)).resolve_right lastOk) i on t date last⟩

theorem recorded : received a j o lo hi (decide (z.center.2.1.kind = .vac)) := by
  intro i on t date
  refine ⟨closing b data scope on date,?_⟩
  have mouth := Nat.lt_of_succ_lt (WorkBand.Orders.door (j:=j) (sized a) z)
  have size := (stages j.s).1
  have small := b.small on
  have cheap := compute j.s b.room
  have proc := (stages j.s).2.2.1
  apply advance b on (fun k v => j.s.process ≤ k →
    tag (decide (z.center.2.1.kind = .vac)) v.votes.order) le_rfl date.1 date.2
  · intro h;omega
  · intro _ _ _ h;omega
  intro q v day out call _ _ up prior late
  have := roomFor j.s 2 b.room
  have := (Ballots.spanSize j.s 2 b.room).2.2
  change tag _ (bank 2 (memory a j o i v).votes)
  rw [tagEq (after b on day out call.called (r:=2) (by omega))]
  split
  next h => exact closing b data scope on day h.2
  next h =>
    have : heightAt j o i q + 1 ≠ j.s.process := fun h' => h ⟨rfl,h'⟩
    exact prior (by omega)

end
end Gacs.Paper.Frontier.WorkBand.Crossing
