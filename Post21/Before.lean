module

public import Post21.Prefix

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
open Live.Desk Stage.Doom WorkBand.Loading WorkBand.Loading.Adj Stage.RecoveryWindow Spread Impact
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c : Time} {l : Fin 3} {m : ℕ} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

theorem Prefix.beforeRamp (pre : Prefix j o c z a u p)
    (warm : a+j.s.high < u) (full : Ink (g:=g) j o a u dye)
    (ready : BeforeCut (g:=g) j o u l) : ∃ v, p ≤ v+2*j.s.high ∧ v < u ∧ 2*j.s.high ≤ v ∧
      (∀ i < j.s.Q, posAge j (pitch j o i) v < Rain.base j.s) ∧
      ∀ w ∈ Set.Icc v u, Cradle.Splice.Mark j o w dye (lossJ j.s) := by
  let r := j
  let d := dye
  have funds := Gap15.affordable (room_of_width j.s (Assembly.receiver.room g))
  have mark : Cradle.Splice.Mark r o u d (12000*r.s.Q) := by
    intro i site
    obtain ⟨bank,hue⟩ := full i site
    obtain ⟨m,base,_⟩ := bank u warm le_rfl
    refine ⟨⟨m.live,m.former,?_⟩,base,hue u warm le_rfl⟩
    change j.s.U-1 ≤ posAge j (pitch j o i) u + 12000*j.s.Q
    have age := ready i site
    unfold Duet.commit Duet.launch Rain.base at age
    omega
  have h : ∃ k, Ramp r o u d k :=
    ⟨⌊u⌋₊,Nat.floor_le zero_le,fun _ e => onGrid r mark e.1 e.2⟩
  have ramp := Nat.find_spec h
  have minimal := fun j (lt : j < Nat.find h) => Nat.find_min h lt
  generalize Nat.find h = n at ramp minimal
  have last := ramp.2 n ⟨le_rfl,ramp.1⟩
  have units : (1:Time) ≤ r.s.Q := by
    exact_mod_cast (show 1 ≤ r.s.Q by have := (stages r.s).1;omega)
  have pu := pre.paid.trans (le_self_add.trans warm.le)
  have lag : p < (n:Time) := by
    by_contra! le
    exact pre.window.absent dye (ramp.2 p ⟨le,pu⟩)
  have gap : 1200*r.s.high < n := pre.window.ready.trans_lt lag
  have pos : 1 ≤ r.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper r.s.plan.R r.s.n from
      (scales_pos r.s.plan.large r.s.n).2.2)
  cases n with
  | zero => simp at gap
  | succ k =>
    let t := (↑(k+1:ℕ):Time)
    let v := (k:Time)
    have tk : t = v+1 := by simp [t,v]
    have earlier : v < t := by rw [tk];simp
    change 1200*r.s.high < t at gap
    let a₀ := t-400*r.s.high
    have back : a₀+400*r.s.high = t :=
      tsub_add_cancel_of_le (by (rify at gap pos ⊢;linarith only [gap,pos]))
    have floor : 2*r.s.high ≤ a₀ := by (rify at back gap pos ⊢;linarith only [back,gap,pos])
    have lag' : a₀+267*r.s.high < v := by (rify at tk back pos ⊢;linarith only [tk,back,pos])
    have window : t ≤ a₀ + reachSpan r.s := by
      apply back.ge.trans
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        ((by norm_num : (400:Time) ≤ 10000000).trans
          (le_mul_of_one_le_right zero_le units)) zero_le) _
    change p < t at lag
    have start : p ≤ v+2*j.s.high := by
      rify at lag tk pos ⊢;linarith only [lag,tk,pos]
    have survey : Cradle.Splice.Survey r o a₀ t := pre.window.survey
      (ramp.1.trans le_self_add) (lag.le.trans le_self_add) floor window
    have below : ¬Cradle.Splice.Mark r o v d (12000*r.s.Q) := stepBack ramp minimal
    have retreat := rollback r funds survey last
    have fee : 12000*r.s.Q ≤ lossJ r.s := by
      unfold lossJ budgetJ
      rw [show attribUnits=846302829 by decide]
      omega
    refine ⟨v,start,earlier.trans_le ramp.1, floor.trans (le_self_add.trans lag'.le),?_,?_⟩
    · intro i site
      by_contra! late
      apply below
      intro j edge
      obtain ⟨m,addr,col⟩ := (retreat v lag' earlier.le).1 j edge
      have spread := (retreat v lag' earlier.le).2 i site j edge
      refine ⟨⟨m.live,m.former,?_⟩,addr,col⟩
      change r.s.U-1 ≤ posAge r (pitch r o j) v + 12000*r.s.Q
      unfold Rain.base at late
      dsimp only [r] at spread ⊢
      omega
    intro w range
    rcases le_total w t with early|late
    · exact (retreat _ (lag'.trans_le range.1) early).1
    intro i site
    obtain ⟨m,addr,col⟩ := ramp.2 w ⟨late,range.2⟩ i site
    exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩



theorem Prefix.beforeRun (pre : Prefix j o c z a u p)
    (warm : a+j.s.high < u) (full : Ink (g:=g) j o a u dye)
    (ready : BeforeCut (g:=g) j o u l) : ∃ v, c+2*j.s.high ≤ v ∧ ReadyPass (g:=g) j o dye l v u := by
  obtain ⟨v,start,inside,floor,low,active⟩ := pre.beforeRamp warm full ready
  have funds := Gap15.affordable (room_of_width j.s (Assembly.receiver.room g))
  have band : Wing.Band j o v u dye l :=
    ⟨inside,floor,active,fun i site r date =>
      pre.window.view (date.2.trans le_self_add) (start.trans (add_le_add_left date.1 _))
        (floor.trans date.1) site,
      fun i on => (low i on).trans_le (Nat.le_add_right _ _),ready⟩
  refine ⟨v,le_of_add_le_add_right (pre.begin.trans start),band,Wing.aligned (a:=Ribbon.receiver305 g) band funds ?_⟩
  intro r q after eq last
  have vq := after.trans (le_self_add.trans eq.le)
  apply pre.window.survey (last.trans le_self_add) (start.trans (add_le_add_left vq _))
    (floor.trans after)
  rw [←eq]
  have size : (1:Time) ≤ j.s.Q := by
    exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    ((by norm_num : (268:Time) ≤ 10000000).trans
      (le_mul_of_one_le_right zero_le size)) zero_le) _


end
end Gacs.Paper.Frontier.Cradle.Glass.Post
