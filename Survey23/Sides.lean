module

public import Survey23.Level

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

/-- Traverse the inner interval from a single surviving site.
Each step spends one short grant lifetime and retains every earlier date. -/
theorem walk (P : Panel (g:=g) j o a b)
    (start : a+6600000000*j.s.high ≤ u) (level : flat (g:=g) j o a b u v)
    {k : ℕ} (left : 50 ≤ k) (right : k ≤ 450)
    (lo : 50 ≤ i) (hi : i ≤ 450) (eastward : i ≤ k+m) (westward : k ≤ i+m)
    (room : u+(m:Time)*(145000000*j.s.high) ≤ v)
    (life : ∀ z ∈ Set.Icc u (u+(m:Time)*(145000000*j.s.high)), onRow (g:=g) j o i z) :
    onRow (g:=g) j o k u := by
  induction m generalizing i with
  | zero =>
    have eq : k=i := by omega
    exact eq.symm ▸ life u ⟨le_rfl,le_self_add⟩
  | succ m ih =>
    by_cases same : i = k
    · subst i;exact life u ⟨le_rfl,le_self_add⟩
    let next := if i < k then i+1 else i-1
    have advance : u+((m+1:ℕ):Time)*(145000000*j.s.high) =
        u+(m:Time)*(145000000*j.s.high)+145000000*j.s.high := by
      rw [Nat.cast_succ,add_mul,one_mul,add_assoc]
    rw [advance] at room life
    refine ih (i:=next) (by unfold next;split <;> omega) (by unfold next;split <;> omega)
      (by unfold next;split <;> omega) (by unfold next;split <;> omega)
      (le_self_add.trans room) ?_
    intro w date
    have stop := add_le_add_left date.2 (145000000*j.s.high)
    have flatAt : flat (g:=g) j o a b w (w+145000000*j.s.high) := by
      intro z hz
      obtain ⟨eq,zb⟩ := level z ⟨date.1.trans hz.1,hz.2.trans (stop.trans room)⟩
      exact ⟨eq.trans (level w ⟨date.1,date.2.trans (le_self_add.trans room)⟩).1.symm,zb⟩
    have step (D : Bool) := (wallStep (D:=D) P (start.trans date.1) le_rfl flatAt lo hi
      (fun z hz => life z ⟨date.1.trans hz.1,hz.2.trans stop⟩)).flip.here
    unfold next
    split
    · have h := step true
      rwa [east] at h
    have h := step false
    have eq : near j.A (siteAt (g:=g) j o i) false = siteAt (g:=g) j o (i-1) := by
      conv => lhs; rw [show i = (i-1)+1 by omega]
      exact west j o _
    rwa [eq] at h

theorem tips (P : Panel (g:=g) j o a b)
    (start : a+6600000000*j.s.high ≤ u) (level : flat (g:=g) j o a b u v)
    (space : u+70000000000*j.s.high ≤ v)
    (here : OneCore.mid (g:=g) j o x) (seen : belonging j.A o x v) :
    ∀ D, ∃ k < j.s.Q, sector j.s o (pitch j o k) D ∧ belonging j.A o (pitch j o k) u := by
  have beg : beginRim j.s a ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 6600000000)
      zero_le) _).trans start
  obtain ⟨y,mid,held⟩ := OneCore.recover (local_lanes P) beg
    (level v ⟨le_self_add.trans space,le_rfl⟩).2 (short_grant P start level) here seen space
  obtain ⟨i,lo,hi,rfl⟩ := index_of_mid mid
  intro D
  let k := if D then 50 else 450
  have left : 50 ≤ k := by unfold k;split <;> omega
  have right : k ≤ 450 := by unfold k;split <;> omega
  have width := reach_modulus j.s
  refine ⟨slot j.s k,slot_at j (by omega),?_,?_⟩
  · refine ⟨slot j.s k,rfl,?_⟩
    cases D <;> simp [k,innerAddr,slot,Twelve.center] <;> omega
  have short : u+((400:ℕ):Time)*(145000000*j.s.high) ≤ u+60000000000*j.s.high := by
    rw [←mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have enough : u+60000000000*j.s.high ≤ v :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans space
  exact walk P start level left right lo hi (by omega) (by omega)
    (short.trans enough) (fun z hz => held z ⟨hz.1,hz.2.trans short⟩)
end Chain.Interior

end Passage
end Spine
end FirstInk
end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
