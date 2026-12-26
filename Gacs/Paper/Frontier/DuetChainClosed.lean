module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainCross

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

theorem bound (j : MachineStage g) (o : ℤ) (a u : Time) :
    score (g:=g) j o a u ≤ 257 := by
  have h : (holes (g:=g) j o u).card ≤ 129 :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have e : (edges (g:=g) j o a u).card ≤ 128 :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  unfold score
  omega

/-- In 258 consecutive blocks some block must have equal
scores at its ends. Monotonicity makes the entire block level,
so the two inward sweeps apply simultaneously. -/
theorem closedBand : ClosedBand := by
  intro g j o a b P limit
  let s := a+6600000000*j.s.high
  let step := 10000000000*j.s.high
  let τ := fun n : ℕ => s+n*step
  have endDate (n : ℕ) (ok : n ≤ 258) : τ n ≤ b := by
    have nt : (n:Time) ≤ 258 := by exact_mod_cast ok
    refine le_trans ?_ limit
    refine (add_le_add_right (mul_le_mul_of_nonneg_right nt (show 0 ≤ step from zero_le)) s).trans ?_
    unfold s step
    rw [←mul_assoc,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have start (n) : s ≤ τ n := le_self_add
  have stepAt (n) : τ (n+1) = τ n+step := by
    simp only [τ,Nat.cast_succ,add_mul,one_mul,add_assoc]
  by_contra miss
  have bill (n : ℕ) (ok : n ≤ 258) : n ≤ score (g:=g) j o a (τ n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have end' := endDate (n+1) ok
      have room : τ n+10000000000*j.s.high ≤ τ (n+1) := (stepAt n).symm.le
      have up := count P (start n) (le_self_add.trans room) end'
      have old := ih (by omega)
      rcases up.eq_or_lt with e|strict
      · exfalso
        have level : flat (g:=g) j o a b (τ n) (τ (n+1)) := by
          intro z r
          exact ⟨le_antisymm
            ((count P ((start n).trans r.1) r.2 end').trans e.ge)
            (count P (start n) r.1 (r.2.trans end')),r.2.trans end'⟩
        apply miss
        exact ⟨τ n,start n,(add_le_add_right (mul_le_mul_of_nonneg_right
          (by norm_num) zero_le) _).trans (room.trans end'),fun _ h => sweep P (start n) level room h⟩
      exact old.trans_lt strict
  have impossible := (bill 258 le_rfl).trans (bound _ _ _ _)
  omega


/-- At the paid-band caller the existing 3 trillion H suffices even when
the capture waits out all markers. No new premise about the lane. -/
def LongBand : Prop :=
  ∀ {g : Goal} {j : MachineStage g} {o : ℤ} {a b : Time},
    Panel (g:=g) j o a b → a+3000000000000*j.s.high ≤ b →
    ∃ w, a+6600000000*j.s.high ≤ w ∧ w+900000000001*j.s.high ≤ b ∧
      ∀ z ∈ Set.Icc w (w+900000000001*j.s.high), solid (g:=g) j o a z

theorem scoreCap (P : Panel (g:=g) j o a b)
    (start : a+6600000000*j.s.high ≤ t) (stop : t ≤ b) :
    score (g:=g) j o a t ≤ 128 := by
  have split : Disjoint (holes (g:=g) j o t) (edges (g:=g) j o a t) := by
    refine Finset.disjoint_left.mpr ?_
    intro i l r
    exact (memHole.mp l).2 (pair (memLink.mp r).2).1
  have small : holes (g:=g) j o t ∪ edges (g:=g) j o a t ⊆ Finset.range 128 := by
    intro i h
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp h with l|r
    · rcases memHole.mp l with ⟨le,no⟩
      exact lt_of_le_of_ne le (fun e => no (P.ends t ⟨start,stop⟩ i (.inr e)))
    · exact (memLink.mp r).1
  unfold score
  rw [←Finset.card_union_of_disjoint split]
  exact (Finset.card_le_card small).trans (Finset.card_range _).le

theorem fullScore (s : solid (g:=g) j o a t) :
    128 ≤ score (g:=g) j o a t := by
  have h : Finset.range 128 ⊆ edges (g:=g) j o a t := by
    intro i l
    exact memLink.mpr ⟨Finset.mem_range.mp l,s i (Finset.mem_range.mp l)⟩
  exact ((Finset.card_range _).ge.trans (Finset.card_le_card h)).trans (Nat.le_add_left _ _)

theorem longBand : LongBand := by
  intro g j o a b P limit
  let s := a+6600000000*j.s.high
  let step := 10000000000*j.s.high
  let τ := fun n : ℕ => s+n*step
  have endDate (n : ℕ) (ok : n ≤ 129) : τ n ≤ b := by
    have nt : (n:Time) ≤ 129 := by exact_mod_cast ok
    refine le_trans ?_ limit
    refine (add_le_add_right (mul_le_mul_of_nonneg_right nt (show 0 ≤ step from zero_le)) s).trans ?_
    unfold s step
    rw [←mul_assoc,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have start (n) : s ≤ τ n := le_self_add
  have stepAt (n) : τ (n+1) = τ n+step := by
    simp only [τ,Nat.cast_succ,add_mul,one_mul,add_assoc]
  by_contra miss
  have bill (n : ℕ) (ok : n ≤ 129) : n ≤ score (g:=g) j o a (τ n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have end' := endDate (n+1) ok
      have room : τ n+10000000000*j.s.high ≤ τ (n+1) := (stepAt n).symm.le
      have up := count P (start n) (le_self_add.trans room) end'
      have old := ih (by omega)
      rcases up.eq_or_lt with e|strict
      · exfalso
        have level : flat (g:=g) j o a b (τ n) (τ (n+1)) := by
          intro z r
          exact ⟨le_antisymm
            ((count P ((start n).trans r.1) r.2 end').trans e.ge)
            (count P (start n) r.1 (r.2.trans end')),r.2.trans end'⟩
        have hsolid := sweep P (start n) level room (Set.left_mem_Icc.mpr
          (show τ n ≤ τ n+3*j.s.high from le_self_add))
        have cap := fullScore hsolid
        have win : τ n+910000000001*j.s.high ≤ b := by
          have fit : (n:Time) ≤ 129 := by exact_mod_cast (show n ≤ 129 by omega)
          apply le_trans _ limit
          refine (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right fit
            (show 0 ≤ step from zero_le)) s) _).trans ?_
          unfold s step
          rw [←mul_assoc, add_assoc, add_assoc, ←add_mul, ←add_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
        apply miss
        refine ⟨τ n,start n,(add_le_add_right (mul_le_mul_of_nonneg_right
          (by norm_num) zero_le) _).trans win,?_⟩
        intro w h
        have space : w+10000000000*j.s.high ≤ b := by
          refine (add_le_add_left h.2 _).trans (le_trans ?_ win)
          rw [add_assoc,←add_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
        have steady : flat (g:=g) j o a b w b := by
          intro z hz
          have lo := (start n).trans h.1
          exact ⟨le_antisymm ((scoreCap P (lo.trans hz.1) hz.2).trans
            (cap.trans (count P (start n) h.1 (hz.1.trans hz.2))))
            (count P lo hz.1 hz.2),hz.2⟩
        exact sweep P ((start n).trans h.1) steady space
          (Set.left_mem_Icc.mpr (show w ≤ w+3*j.s.high from le_self_add))
      exact old.trans_lt strict
  have impossible := (bill 129 le_rfl).trans (scoreCap P (start 129) (endDate _ le_rfl))
  omega



end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

