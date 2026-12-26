module

public import Sound23.Jetty
public import Sound23.Through

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk)
variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b c t u v w w₀ d d₀ l s z E E₀ T A o' p q r : Time}
    {i k n m N M K : ℕ}

theorem low_after_turn_late {e : LocalWindow j} (band : j.protectedBand e.y e.a o' e.v)
    (hit : j.strike e.y o' e.v X c)
    (f₀ : Strip j e.y d₀ a E₀) (oa : o'+5*j.s.high+20000000000*j.s.high ≤ E₀) (aE : a+20000000000*j.s.high ≤ E₀)
    (f : Strip j e.y u (u+200000*j.s.high) E) (Ev : E ≤ e.v)
    (Eu : E₀ ≤ u) (uE : u ≤ E₀+3*halfRead j.s) (uN : u+200000*j.s.high+20000000000*j.s.high ≤ (N:Time))
    (near : (N:Time) ≤ E₀+2*halfRead j.s+30000000100*j.s.high)
    (NA : (N:Time) ≤ A) (done : A ≤ E) (heat : hot j e.y A)
    (all : ∀ t ∈ Set.Icc (N:Time) A, fullHeat j e.y t)
    (turn : (∃ p : ℕ, a+20000000000*j.s.high ≤ (p:Time) ∧ (p:Time) ≤ E₀ ∧ ¬fullHeat j e.y p ∧
        ∀ v, (p:Time) ≤ v → v ≤ E₀ → candidate j.r j.h e.y v → ¬patient j.r j.h e.y v) ∨
      (members j.r j.h e.y E₀ ∧ j.s.U ≤ (stateRow j.r j.h e.y E₀ (j.s.Q/2)).age.val+2*j.s.Q)) :
    ∃ i, Dusk.Bulk j.s i ∧ 7*posAge j (pitch j e.y i) N ≤ j.s.Q := by
  by_contra! up
  have wide := Debit.broadWidth j
  have big := large j
  have NE := NA.trans done
  have uN' : u ≤ (N:Time) := (le_self_add.trans le_self_add).trans uN
  have down (k) (ink : Dusk.Bulk j.s k) :
      posAge j (pitch j e.y k) N+10000000000*j.s.Q ≤ j.s.U := by
    have rise := f.rises uN NA done all ink
    have top := heat k (bulk ink).site
    change _ ≤ min (posAge j (pitch j e.y k) A) (j.s.U-posAge j (pitch j e.y k) A) at top
    omega
  let a' := max a (o'+5*j.s.high)
  have paid : a'+20000000000*j.s.high ≤ E₀ :=
    by unfold a';rw [←max_add_add_right];exact max_le aE oa
  have spent : Spent (g:=g) j e.y a' E₀ := fun t dt =>
    f₀.spent t ⟨(le_max_left _ _).trans dt.1,dt.2⟩
  have back (k) (ink : Dusk.Bulk j.s k) (off : 460*(j.s.B:ℤ) ≤ |X-pitch j e.y k|) :=
    (throughWindow band hit (le_max_right _ _) spent f₀.row paid f Ev Eu uE uN' NE near ink off
      (all N ⟨le_rfl,NA⟩ k ink) (up k ink)).2
  have warm : fullHeat j e.y E₀ := warm_before f₀.row back up (fun k ink => by
    have := down k ink; omega)
  have mem := one_period f₀.row warm
  rcases turn with ⟨p,ap,pE,cold,none⟩|⟨_,old⟩
  · have late : (p:Time)+1 ≤ E₀ := by
      have le := Nat.le_floor pE
      have ne : p ≠ ⌊E₀⌋₊ := fun eq => cold (by rw [eq]; exact (grid j e.y E₀).mp warm)
      have := (Nat.cast_le (α:=Time)).mpr (show p+1 ≤ ⌊E₀⌋₊ from lt_of_le_of_ne le ne)
      rw [Nat.cast_succ] at this
      exact this.trans (Nat.floor_le zero_le)
    rcases f₀.fresh ap (by rwa [Nat.ceil_natCast]) late le_rfl warm with ⟨v,pv,vE,cand,full⟩|⟨i,ink,low⟩
    · exact none v pv vE cand full
    obtain ⟨k,ink',left,right,off⟩ := away ink e.y X
    have level := pitch_distance (n:=3000) mem.2.1 (bulk ink).site _ (bulk ink').site left right
    have one := back k ink' off
    have two := up k ink'
    change posAge j (pitch j e.y k) E₀ ≤ posAge j (pitch j e.y i) E₀+3000 at level
    omega
  have ink : Dusk.Bulk j.s 4000 := by unfold Dusk.Bulk; omega
  obtain ⟨k,ink',left,right,off⟩ := away ink e.y X
  have mid : j.s.Q/2 < j.s.Q := by omega
  have site := (bulk ink').site
  have level := pitch_distance (n:=j.s.Q) mem.2.1 site _ mid (by omega) (by omega)
  change (stateRow j.r j.h e.y E₀ (j.s.Q/2)).age.val ≤ posAge j (pitch j e.y k) E₀+_ at level
  have one := back k ink' off
  have two := down k ink'
  omega


theorem slim {e : j.New} {x : Soundings.Row j e}
    (date : b + 20*j.s.high = x.z) (near : b < E₀ + 2*halfRead j.s) :
    e.a+5*j.s.high+20000000000*j.s.high ≤ E₀ := by
  have gap : e.a+j.s.next.high < e.v := e.late
  have price := x.cost
  have H := Span.wide j
  have hi := Damage.positive j.s
  rify at date near gap price H hi ⊢
  linarith only [date,near,gap,price,H,hi]

theorem cap {e : j.New} {x : Soundings.Row j e}
    (date : b + 20*j.s.high = x.z) (clear : Clear j x.o a b) (wide : a+2*j.s.high ≤ b) :
    ∃ s, e.a+j.s.high ≤ s ∧ s+2*j.s.high ≤ b ∧ Clear j x.o s b := by
  have H := Damage.positive j.s
  have enough := slim date (E₀:=b) (lt_add_of_pos_right _ (by have := positive j;positivity))
  refine ⟨max a (e.a+j.s.high),le_max_right _ _,?_,fun t h => clear t ⟨(le_max_left _ _).trans h.1,h.2⟩⟩
  rw [←max_add_add_right]
  refine max_le wide ?_
  rify at enough H ⊢;linarith only [enough,H]

#print axioms low_after_turn_late
#print axioms slim
#print axioms cap
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
