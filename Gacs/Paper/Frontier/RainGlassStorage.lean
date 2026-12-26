module

public import Gacs.Paper.Frontier.RainGlassLastGoal

/-! The tape at a tally follows the real later instructions after each completed pass. -/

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

theorem slotOfAge : LastGoal := by
  intro s m lo hi
  unfold Rain.verdict Rain.width at hi
  by_cases one : m < Rain.base s + 512*s.Q
  · refine ⟨0,m-Rain.base s,by omega,?_⟩
    simp only [Rain.turn,Fin.val_zero,Nat.zero_mul,Nat.add_zero,Nat.add_sub_of_le lo]
  by_cases two : m < Rain.base s + 1024*s.Q
  · refine ⟨1,m-(Rain.base s+512*s.Q),by omega,?_⟩
    change m = Rain.base s + 1*(512*s.Q)+_
    omega
  refine ⟨2,m-(Rain.base s+1024*s.Q),by omega,?_⟩
  change m = Rain.base s + 2*(512*s.Q)+_
  omega

theorem storage : StorageGoal := by
  intro g K a δ j o b u v₀ row i site l t here lo hi
  have cap := fee j.s l a.scale
  have space := (Rain.cost.1 j.s (Stage.Pending.room_of_width j.s a.margins.smallGap)).2.2.2.2 l
  have base := (extent j.s l).1
  have entry := podium (a:=a) (l:=l) row site (le_refl _)
  have step := atOrBefore entry here (by omega)
  apply preserve a j row i site _ _ entry.1.le step here.2
    (base.trans ((Nat.le_add_right _ _).trans entry.2.2.1.ge))
    (Ballot.Running j.s l (board (a:=a) j o u v₀ l (Ballot.plan j.s l).duration i)) .first
  intro v w start after fin event prev
  have age := entry.2.2.1.ge.trans (minAge (a:=a) row site entry.1.le after (fin.trans here.2) event)
  have high := (ordered a j row i site v t start (event.before.le.trans fin) here.2).trans_lt hi
  rcases lt_or_ge (tickAt j (pitch j o i) v) (Rain.verdict j.s) with early|tallying
  · obtain ⟨m,k,lim,eq⟩ := slotOfAge j.s _ (by omega) early
    obtain ⟨job,old,_,write⟩ := fire a j row i site v w start (fin.trans here.2) event m k lim eq
    rw [write]
    apply Ballot.Running.write _ site job
    · rintro rfl
      omega
    rw [old];exact prev
  obtain ⟨_,old,write⟩ := tally a j row i site v w start (fin.trans here.2) event tallying high
  rw [write]
  apply Ballot.Running.tally
  rw [old];exact prev

end
end Gacs.Paper.Frontier.Cradle.Glass

