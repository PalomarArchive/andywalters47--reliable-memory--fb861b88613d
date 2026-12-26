module

public import Survey23.Wall
public import Survey23.OneCore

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
namespace Chain.Interior

theorem score_cap (j : MachineStage g) (o : ℤ) (a t : Time) :
    score (g:=g) j o a t ≤ 501 := by
  have split : Disjoint (holes (g:=g) j o t) (edges (g:=g) j o a t) := by
    refine Finset.disjoint_left.mpr ?_
    intro i l r
    exact (memHole.mp l).2 (pair (memLink.mp r).2).1
  have small : holes (g:=g) j o t ∪ edges (g:=g) j o a t ⊆ Finset.range 501 := by
    intro i h
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp h with l|r
    · exact Nat.lt_succ_of_le (memHole.mp l).1
    exact Nat.lt_succ_of_lt (memLink.mp r).1
  unfold score
  rw [←Finset.card_union_of_disjoint split]
  exact (Finset.card_le_card small).trans (Finset.card_range _).le

/-- One of the 502 successive trials has constant score. -/
theorem plateau (P : Panel (g:=g) j o a b) (limit : a+40000000000000*j.s.high ≤ b) :
    ∃ u v, a+6600000000*j.s.high ≤ u ∧ u+70000000000*j.s.high ≤ v ∧ v ≤ b ∧
      flat (g:=g) j o a b u v := by
  let s := a+6600000000*j.s.high
  let step := 70000000000*j.s.high
  let τ := fun n : ℕ => s+n*step
  have endDate (n : ℕ) (ok : n ≤ 502) : τ n ≤ b := by
    have nt : (n:Time) ≤ 502 := by exact_mod_cast ok
    refine le_trans ?_ limit
    refine (add_le_add_right (mul_le_mul_of_nonneg_right nt (show 0 ≤ step from zero_le)) s).trans ?_
    unfold s step
    rw [←mul_assoc,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have start (n) : s ≤ τ n := le_self_add
  have stepAt (n) : τ (n+1) = τ n+step := by
    simp only [τ,Nat.cast_succ,add_mul,one_mul,add_assoc]
  by_contra miss
  have bill (n : ℕ) (ok : n ≤ 502) : n ≤ score (g:=g) j o a (τ n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have end' := endDate (n+1) ok
      have room : τ n+70000000000*j.s.high ≤ τ (n+1) := (stepAt n).symm.le
      have up := count P (start n) (le_self_add.trans room) end'
      have old := ih (by omega)
      rcases up.eq_or_lt with e|strict
      · exfalso
        have level : flat (g:=g) j o a b (τ n) (τ (n+1)) := by
          intro z r
          exact ⟨le_antisymm
            ((count P ((start n).trans r.1) r.2 end').trans e.ge)
            (count P (start n) r.1 (r.2.trans end')),r.2.trans end'⟩
        exact miss ⟨τ n,τ (n+1),start n,room,end',level⟩
      exact old.trans_lt strict
  have impossible := (bill 502 le_rfl).trans (score_cap _ _ _ _)
  omega

theorem slot_at (j : MachineStage g) (cap : i ≤ 500) : slot j.s i < j.s.Q := by
  have := reach_modulus j.s
  simp only [slot,Twelve.center]
  omega

theorem index_of_mid (h : OneCore.mid (g:=g) j o x) :
    ∃ i, 50 ≤ i ∧ i ≤ 450 ∧ x = siteAt (g:=g) j o i := by
  obtain ⟨k,pos,side⟩ := h
  have := reach_modulus j.s
  rw [abs_le] at side
  let i := (k-Twelve.center j.s+250).toNat
  have eq : k = (slot j.s i:ℤ) := by
    simp only [slot,i,Twelve.center] at side ⊢
    omega
  refine ⟨i,by unfold i;omega,by unfold i;omega,?_⟩
  rw [pos,eq]
  rfl

theorem local_lanes (P : Panel (g:=g) j o a b) :
    ∀ x, OneCore.mid (g:=g) j o x → Lane (g:=g) j o x a b := by
  intro x mid
  obtain ⟨i,_,hi,rfl⟩ := index_of_mid mid
  exact P.lane i (by omega)

/-- A grant on the inner 401 sites cannot persist long enough to force
the opposite firm edge at its birth. -/
theorem short_grant (P : Panel (g:=g) j o a b)
    (start : a+6600000000*j.s.high ≤ u) (level : flat (g:=g) j o a b u v) :
    OneCore.bill (g:=g) j o a u v := by
  intro x l p q D mid lv uq gift
  obtain ⟨i,lo,hi,rfl⟩ := index_of_mid mid
  have flatBefore : flat (g:=g) j o a b u l :=
    fun z date => level z ⟨date.1,date.2.trans lv⟩
  have flatAfter : flat (g:=g) j o a b q l := by
    intro z date
    obtain ⟨eq,limit⟩ := flatBefore z ⟨uq.le.trans date.1,date.2⟩
    exact ⟨eq.trans (flatBefore q ⟨uq.le,gift.latest⟩).1.symm,limit⟩
  have behind := birthEnd (D:=!D) P start flatBefore (by omega : 0 < i)
    (by omega) uq (by rw [Bool.not_not];exact gift : Taken j.A (siteAt (g:=g) j o i)
      (startRim j.s a) l o p q (!!D))
  exact lt_of_not_ge (fun held => behind.2
    (wallStep P (start.trans uq.le) held flatAfter lo hi gift.kept))
end Chain.Interior

end Passage
end Spine
end FirstInk
end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
