module

public import Reach22.Lane
public import Reach22.Local

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reach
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Spine Spine.Passage Spine.Passage.Chain

variable {E : Time} {D : Bool} {m : ℕ}


/-- Keep both possible starting pitches in the same sector. -/
theorem separated (j : MachineStage g) (o : ℤ) (side : sector j.s o (pitch j o i) D) :
    ∃ k, sector j.s o (pitch j o k) D ∧ (k+2000=i ∨ i+2000=k) := by
  have src := (atSide j o D i).mp side
  have wide := stockWidth j
  by_cases before : 2000 ≤ i ∧ (D = true ∨ Twelve.center j.s+2200 ≤ (i:ℤ))
  · refine ⟨i-2000,(atSide j o D _).mpr ?_,.inl (by omega)⟩
    cases D
    · have left := before.2.resolve_left Bool.false_ne_true
      change i-2000 < j.s.Q ∧ Twelve.center j.s+200 ≤ (↑(i-2000:ℕ):ℤ)
      omega
    change i < j.s.Q ∧ (i:ℤ)+200 ≤ Twelve.center j.s at src
    change i-2000 < j.s.Q ∧ (↑(i-2000:ℕ):ℤ)+200 ≤ Twelve.center j.s
    omega
  refine ⟨i+2000,(atSide j o D _).mpr ?_,.inr rfl⟩
  cases D <;> simp [Twelve.center] at src before ⊢ <;> omega

theorem chooseFar (j : MachineStage g) (o X : ℤ) (side : sector j.s o (pitch j o i) D) :
    ∃ k, sector j.s o (pitch j o k) D ∧ 1000*(j.s.B:ℤ) ≤ |X-pitch j o k| ∧
      k ≤ i+2000 ∧ i ≤ k+2000 := by
  by_cases far : 1000*(j.s.B:ℤ) ≤ |X-pitch j o i|
  · exact ⟨i,side,far,by omega,by omega⟩
  obtain ⟨k,other,diff⟩ := separated j o side
  have price : |pitch j o k - pitch j o i| = 2000*(j.s.B:ℤ) := by
    change |o+(k:ℤ)*j.s.B-(o+(i:ℤ)*j.s.B)| = _
    rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    have eq : |(k:ℤ)-i| = 2000 := by
      rcases diff with l|r
      · rw [abs_of_nonpos (by omega)]
        omega
      rw [abs_of_nonneg (by omega)]
      omega
    rw [eq]
  have tri := abs_sub_le (pitch j o k) X (pitch j o i)
  rw [abs_sub_comm _ X] at tri
  exact ⟨k,other,by omega,by omega,by omega⟩

theorem approach (src : sector j.s o (pitch j o i) D) (dst : sector j.s o (pitch j o k) D)
    (left : i ≤ k+(m+1)) (right : k ≤ i+(m+1)) (ne : i ≠ k) :
    ∃ h, (h=i+1 ∨ i=h+1) ∧ sector j.s o (pitch j o h) D ∧ h ≤ k+m ∧ k ≤ h+m := by
  rw [atSide] at src dst
  rcases lt_or_gt_of_ne ne with lt|gt
  · refine ⟨i+1,.inl rfl,(atSide j o D _).mpr ?_,by omega,by omega⟩
    cases D <;> simp only [Bool.false_eq_true,ite_true,ite_false] at src dst ⊢ <;> omega
  refine ⟨i-1,.inr (by omega),(atSide j o D _).mpr ?_,by omega,by omega⟩
  cases D <;> simp only [Bool.false_eq_true,ite_true,ite_false] at src dst ⊢ <;> omega

namespace Before
variable (f : Before j e c X z x b E)
include f

theorem walk (pick : StockEnd j e.x b E q n)
    (src : sector j.s e.x (pitch j e.x i) D) (dst : sector j.s e.x (pitch j e.x k) D)
    (left : i ≤ k+m) (right : k ≤ i+m) (base : q+1 ≤ a)
    (space : a+(m:Time)*(5000000000*j.s.high) ≤ t)
    (stop : t ≤ E) (home : belonging j.A e.x (pitch j e.x i) t) :
    ∃ v ∈ Set.Icc a E, belonging j.A e.x (pitch j e.x k) v := by
  induction m generalizing i t with
  | zero =>
    have same : i=k := by omega
    subst k
    exact ⟨t,⟨le_self_add.trans space,stop⟩,home⟩
  | succ m ih =>
    by_cases eq : i=k
    · subst k
      exact ⟨t,⟨le_self_add.trans space,stop⟩,home⟩
    obtain ⟨h,next,side,lt,gt⟩ := approach src dst left right eq
    have on := ((atSide j e.x D h).mp side).1
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at space
    obtain ⟨v,date,seen⟩ := f.step pick src on next (base.trans le_self_add) space stop home
    exact ih side lt gt date.1 (date.2.trans stop) seen

/-- Supply only observations away from the strike. The rolling
fronts pay the walk of up to 2000 pitches into the missing collar. -/
theorem carry (pick : StockEnd j e.x b E q n) (base : q+1 ≤ a)
    (seen : ∀ i, i < j.s.Q → ∀ D, sector j.s e.x (pitch j e.x i) D →
      1000*(j.s.B:ℤ) ≤ |X-pitch j e.x i| →
      ∃ t ∈ Set.Icc (a+10000000000000*j.s.high) E, belonging j.A e.x (pitch j e.x i) t) :
    Sightings j e.x a E := by
  intro i _ D side
  obtain ⟨k,way,far,left,right⟩ := chooseFar j e.x X side
  have on := ((atSide j e.x D k).mp way).1
  obtain ⟨t,date,mem⟩ := seen k on D way far
  refine f.walk pick way side left right base ?_ date.2 mem
  rw [Nat.cast_ofNat,←mul_assoc]
  norm_num
  exact date.1

theorem sightings (pick : StockEnd j e.x b E q n)
    (late : b+5000*halfRead j.s ≤ z) (enough : b+1202*halfRead j.s ≤ E)
    (space : q+1+14000000000000*j.s.high ≤ E) :
    Sightings j e.x (q+1+3014000000000*j.s.high) E := by
  refine f.carry pick le_self_add ?_
  intro i on D side far
  have pos := Damage.positive j.s
  have room : q+1+3014000000000*j.s.high+10000000000000*j.s.high+4000000000*j.s.high ≤ E := by
    rify at space pos ⊢
    linarith only [space,pos]
  obtain ⟨t,lo,hi,mem⟩ := f.observation pick late enough on side far
    (le_self_add.trans le_self_add) room
  exact ⟨t,⟨lo.le,hi⟩,mem⟩

end Before
end
end Gacs.Paper.Frontier.Cradle.Glass.Reach
