module

public import Ports.Filled
public import Door24
public import Sent24
public import Relay24

/-! commonLatch on the joint tree, 24 Dec. **A sound sample of a clear task is truthful.**
Clear twin of CLAUDE_1's `Relayed.truthful`: the quiet date before the sample comes from the side's own island
date, the neighbour's word from `sent_clear` with the neighbour's own mask, and the receiver's columns are all
alive (`home_columns`), so no common mask is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass Duet Duet.Any Loading Live.Recover Gap15
open scoped Classical
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
  {q : Six.Schedule (completed e).window} {scar : Fin 2 → ℕ} {a b c d t v₀ T : Time} {k : Bool} {z : ℕ → Take} {w : j.U.S}
  {o y : ℤ} {lo hi : ℕ → Time} {m : ℕ} {lost : Finset ℕ}

variable {v : Bool → Time}

/-- **All columns of a clear task off the edge live through**, for every mask. -/
theorem home_columns (init : j.startBirth) (cold : e.clearWork) (q : Six.Schedule (completed e).window)
    (zero : scar 0 = 0) : Duet.Any.Columns (completed e).window q scar := by
  have cap := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  have cover : Curtain.Covers (completed e).window scar := Curtain.covers_clean zero fun n b => by
    obtain ⟨X,w,hX,_⟩ := Curtain.hit_of (completed e).window b
    exact cold w ⟨X,hX⟩
  exact (Duet.Any.shield_of cover q cap).1.columns cap

/-- **A sound sample of a clear task is truthful** at its beginning, for every mask of the colony on the side. -/
theorem Relayed.truthful_clear (R : Relayed e q z lo hi lost) (first : Thrust.FirstWord g j) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (cold : e.clearWork)
    (sc : ∀ k, Clear24.SideClean e k (v k)) (on : m < 16) (use : m ∉ lost) (quiet : Quiet e lo hi m)
    (offs : ∀ k, Shelter.OffDate j lo hi (v k) m) (sound : Thrust.Sound e k lo hi m) :
    ∃ o, Ten.nearSide j.s.next.B e.x k o ∧ (j.s.next.B:ℤ) ≤ |o-e.x| ∧
      ∀ scar, Thrust.BandMask e o scar → (z m).truthful e q scar k (lo m) := by
  obtain ⟨o1,half,big,_⟩ := Thrust.arc_sizes j
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  have open' (t) (ht : t ∈ Set.Icc (lo m) (hi m)) := Thrust.soon_open init (R.cal.soon m on t ht)
  have start : e.u+1002*Thrust.arc j.s ≤ lo m := by
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h]; exact R.first
    exact R.first.trans ((R.cal.span 0 (by omega)).trans (le_self_add.trans (R.cal.apart 0 m h on)))
  have len := R.cal.span m on
  have here : lo m ∈ Set.Icc (lo m) (hi m) := ⟨le_rfl,len⟩
  have stop : hi m ≤ e.v := (MailTime.earlyTime g j e init cold (R.cal.soon m on _ ⟨len,le_rfl⟩)).2.le
  -- the last quiet date before the sample, for this side
  obtain ⟨d,ed,off,dl⟩ : ∃ d, e.u ≤ d ∧ (hi m+20*j.s.high ≤ v k ∨ v k+20*j.s.high ≤ d) ∧ d+1002*Thrust.arc j.s ≤ lo m := by
    rcases (offs k).split with h|h
    · exact ⟨e.u,le_rfl,.inl h.le,start⟩
    refine ⟨max e.u (v k+20*j.s.high),le_max_left _ _,.inr (le_max_right _ _),?_⟩
    rcases le_total e.u (v k+20*j.s.high) with le|le
    · rw [max_eq_right le]; exact h.le
    rwa [max_eq_left le]
  have early : e.u+12000000000*halfRead j.s ≤ lo m := by
    rify at start big half o1 ⊢; linarith only [start,big,half,o1]
  have room : d+100*j.s.high+12000000000*halfRead j.s ≤ lo m := by
    rify at dl big half o1 ⊢; linarith only [dl,big,half,o1]
  rcases sound with ⟨o,side,ready⟩|silent
  · have far : (j.s.next.B:ℤ) ≤ |o-e.x| :=
      Thrust.far_speaker (Shelter.clean_sides (sc false) (sc true)) init (R.cal.soon m on _ here) start
        ((offs false).out here) ((offs true).out here) side (ready _ here).cell
    have calm : j.clearBand o d (hi m) := (sc k).band cold side far ed stop off
    obtain ⟨f,steady⟩ := Thrust.steady_calm init wide calm side len (R.cal.soon m on) ed early room ready
    have A := (steady _ here).1
    have me : j.U.L.present (decoded j.r j.h e.x (lo m)) :=
      (beforeNext j e ⟨(open' _ here).1.le,(open' _ here).2⟩).symm ▸ e.event.2.1
    refine ⟨o,side,far,fun scar mask => ?_⟩
    have cols := home_columns init cold q mask.zero
    -- the word of the colony, at every date of the sample
    have held : ∀ t ∈ Set.Icc (lo m) (hi m),
        Solid (Thrust.wordOf j o f) ∧ Duet.Any.Holds g j scar o t (Thrust.wordOf j o f) ∧ rowHue j o t = rowHue j o f := by
      intro t ht
      obtain ⟨A',cur,_⟩ := steady t ht
      obtain ⟨x,cell,gate⟩ := A'.cell
      exact Thrust.sent_clear first init wide mask side A'.soon A'.calm A'.early A'.room cell gate cur
    have clean := (held _ here).1
    have bits : ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
        ∀ n : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
          (z m).digit (posAt j.s (Ribbon.receiver305 g).degree p n) k (laneAt j.s p) =
            Ribbon.canonical (Ribbon.receiver305 g).scale (Thrust.wordOf j o f) p n := by
      intro p out n
      obtain ⟨t,ht,eq⟩ := (R.served m on use quiet k o side ready _ (cols p out n)).1 (laneAt j.s p)
      exact eq.trans ((held t ht).2.1 p out n)
    have paint := (steady _ here).2.2
    by_cases live : j.U.L.present (decoded j.r j.h o (lo m))
    · have input := side_shown init wide (R.cal.soon m on _ here) (k:=k) ⟨side,live⟩ (steady _ here).2.1 (held _ here).2.2
      exact .of_word clean bits ((congrArg (j.paints · _) input.1).mpr paint) fun i c => ((R.served m on use quiet k o side ready i c).2).trans input.2.symm
    refine .of_empty clean bits (fun on => live ((j.paints_present paint).mpr on)) (side_dark fun p shown => ?_)
    rcases Thrust.speaker_apart_calm A init shown.2 with h|h
    · exact live (h ▸ shown.2)
    have legal := (Nineteen.regular j.r j.h j.gridline).legal (lo m)
    have a1 : e.x < p → e.x+(j.s.next.B:ℤ) ≤ p := legal e.x p me shown.2
    have a2 : p < e.x → p+(j.s.next.B:ℤ) ≤ e.x := legal p e.x shown.2 me
    have sp := shown.1
    rw [le_abs] at h far
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side sp <;> omega
  have none : ∀ o, ¬Thrust.Shown e k o (lo m) := fun o shown => (silent _ here o shown.1).2 shown
  refine ⟨Ten.shift e.x k j.s.next.B,?_,?_,fun scar mask => ?_⟩
  · cases k <;> simp [Ten.nearSide,Ten.shift] <;> omega
  · cases k <;> simp [Ten.shift]
  exact .of_blank (home_columns init cold q mask.zero) (R.blank m on use quiet k fun t ht o side => (silent t ht o side).1) (side_dark none)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.home_columns
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Relayed.truthful_clear
