module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainBand

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

def advance (s : Level) (n : ℕ) : Time := n*(145000000*s.high)

/-- Peeling the two endpoints inward on a level interval costs
one wall budget per pitch, in both directions at once. -/
theorem reachIn (P : Panel (g:=g) j o a b)
    (start : a+6600000000*j.s.high ≤ u) (level : flat (g:=g) j o a b u v)
    (cap : n < 64) (ut : u ≤ t) (space : t+advance j.s (n+1) ≤ v) :
    locked (g:=g) j o n a t ∧ locked (g:=g) j o (127-n) a t := by
  have peel (m : ℕ) (m64 : m < 64) (c : Time) (uc : u ≤ c)
      (cv : c+145000000*j.s.high ≤ v)
      (lives : ∀ z ∈ Set.Icc c (c+145000000*j.s.high),
        onRow (g:=g) j o m z ∧ onRow (g:=g) j o (127-m+1) z) :
      locked (g:=g) j o m a c ∧ locked (g:=g) j o (127-m) a c := by
    have flat' : flat (g:=g) j o a b c (c+145000000*j.s.high) := by
      intro z r
      obtain ⟨e,stop⟩ := level z ⟨uc.trans r.1,r.2.trans cv⟩
      exact ⟨e.trans (level c ⟨uc,le_self_add.trans cv⟩).1.symm,stop⟩
    refine ⟨wallStep (D:=true) P (start.trans uc) le_rfl flat' (by omega)
      (by simp;omega) (fun z r => (lives z r).1),reverse.mp ?_⟩
    exact wallStep P (start.trans uc) le_rfl flat' (by omega) (by simp)
      (fun z r => (lives z r).2)
  induction n generalizing t with
  | zero =>
    have tv : t+145000000*j.s.high ≤ v := by simpa [advance] using space
    apply peel _ cap _ ut tv
    intro z r
    have range := (level z ⟨ut.trans r.1,r.2.trans tv⟩).2
    exact ⟨P.ends z ⟨start.trans (ut.trans r.1),range⟩ _ (.inl rfl),
      P.ends z ⟨start.trans (ut.trans r.1),range⟩ _ (.inr rfl)⟩
  | succ m ih =>
    have next : t+145000000*j.s.high+advance j.s (m+1) ≤ v := by
      refine le_trans ?_ space
      simp only [advance,Nat.cast_succ]; exact le_of_eq (by ring)
    apply peel _ cap _ ut (le_self_add.trans next)
    intro z r
    obtain ⟨l,r'⟩ := ih (by omega) (ut.trans r.1) ((add_le_add_left r.2 _).trans next)
    have back := (pair r').1
    rw [show 127-(m+1)+1 = 127-m by omega]
    exact ⟨(pair l).2,back⟩

theorem sweep (P : Panel (g:=g) j o a b)
    (start : a+6600000000*j.s.high ≤ u) (level : flat (g:=g) j o a b u v)
    (space : u+10000000000*j.s.high ≤ v)
    (date : t ∈ Set.Icc u (u+3*j.s.high)) : solid (g:=g) j o a t := by
  have both (n : ℕ) (cap : n < 64) :=
    reachIn P start level cap date.1
  have room (n : ℕ) (cap : n < 64) : t+advance j.s (n+1) ≤ v := by
    apply le_trans _ space
    refine (add_le_add date.2 (show advance j.s (n+1) ≤ advance j.s 64 from ?_)).trans ?_
    · unfold advance
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1 ≤ 64 from cap)) zero_le
    rw [advance,←mul_assoc,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  intro i lim
  rcases lt_or_ge i 64 with k|k
  · exact (both i k (room _ k)).1
  have right : 127-i < 64 := by omega
  have edge := (both _ right (room _ right)).2
  rwa [show 127-(127-i) = i by omega] at edge


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

