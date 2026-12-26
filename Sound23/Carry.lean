module

public import Sound23.Window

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
open Cradle.Glass.Phase.Flank (P)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s c E T o' : Time}
    {i k n m l : ℕ} {dir : Bool}

/-- One of two far apart members lives through the strike. -/
theorem surviveWindow (e : LocalWindow j) (band : j.protectedBand e.y e.a o' e.v)
    (oa : o'+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b) (rows : Clear j e.y a b)
    (bt : b ≤ T) (cost : T ≤ b+30000000000*j.s.high) (tv : T ≤ e.v)
    (hk : Stage.inside j.s k 200000000000) (hl : Stage.inside j.s l 200000000000)
    (gap : k+400000000030 ≤ l) :
    ∃ x, (x = k ∨ x = l) ∧ ∀ t ∈ Set.Icc b T, belonging j.A e.y (pitch j e.y x) t ∧
      MemberRun j.A (pitch j e.y x) b t := by
  have at' : a ≤ T := (le_self_add.trans warm).trans bt
  have base : a ≤ b := le_self_add.trans warm
  have use (i : ℕ) (room : Stage.inside j.s i 200000000000)
      (clean : j.cleanStrip e.y i 200000000000 a T) :
      ∀ t ∈ Set.Icc b T, belonging j.A e.y (pitch j e.y i) t ∧
        MemberRun j.A (pitch j e.y i) b t := by
    have cone := j.reserve_cone (o:=e.y) (m:=0) (n:=200000000000) (Sprout.funds j)
      (by rwa [Nat.zero_add]) warm
      (fun w h => ⟨(rows w h).1,fun k near => by
        have on := Nat.lt_of_succ_lt (Stage.around.inner
          (by rwa [Nat.zero_add] : Stage.inside j.s i (0+200000000000)) near).2
        have := (rows w h).2 k on
        omega⟩) (by rwa [Nat.zero_add]) bt (cost.trans (add_le_add_right (long_cone j.s) _))
    have self : Stage.around i 0 i := ⟨le_rfl,le_rfl⟩
    have on : i < j.s.Q := by unfold Stage.inside at room; omega
    intro t date
    have run : MemberRun j.A (pitch j e.y i) b t :=
      ⟨j.ground,date.1,fun w g => (cone _ ⟨base.trans g.1,g.2.trans date.2⟩).1.life i self,
        fun w g => clean i (self.weaken (Nat.zero_le _)) w ⟨base.trans g.1,g.2.trans date.2⟩⟩
    refine ⟨?_,run⟩
    have eq := run.fixed (j.table (Sprout.funds j))
    have mem : (atCell j.A ⟨pitch j e.y i,t⟩).kind = .member := run.live t ⟨date.1,le_rfl⟩
    refine ⟨((Twelve.placed _ _ (j.data (pitch j e.y i) t).core.property).1 mem).symm.trans ?_,mem⟩
    have res : index (atCell j.A ⟨pitch j e.y i,b⟩).toHead = (i:ℤ) :=
      (rows b ⟨base,le_rfl⟩).1.1.2 i on
    have now : index (atCell j.A ⟨pitch j e.y i,t⟩).toHead = (i:ℤ) := eq.trans res
    change pitch j e.y i-index (atCell j.A ⟨pitch j e.y i,t⟩).toHead*j.s.B = e.y
    rw [now]
    unfold Cradle.Splice.pitch Nineteen.place
    ring
  by_cases good : j.cleanStrip e.y k 200000000000 a T
  · exact ⟨k,.inl rfl,use k hk good⟩
  refine ⟨l,.inr rfl,use l hl ?_⟩
  unfold cleanStrip at good
  push Not at good
  obtain ⟨p,hp,r,hr,bad⟩ := good
  intro q hq s hs
  have pon := Nat.lt_of_succ_lt (Stage.around.inner hk hp).2
  have qon := Nat.lt_of_succ_lt (Stage.around.inner hl hq).2
  exact e.two_tests band pon qon (by unfold Stage.around at hp hq; omega)
    (oa.trans hr.1) (hr.2.trans tv) (oa.trans hs.1) (hs.2.trans tv) bad


theorem carryWindow (e : LocalWindow j) (f : Strip j e.y d w E) (band : j.protectedBand e.y e.a o' e.v)
    (oa : o'+j.s.high ≤ a) (warm : a+2*j.s.high ≤ b) (rows : Clear j e.y a b)
    (bw : b ≤ w) (start : w ≤ c) (span : T = c+11000000000*j.s.high)
    (cost : T ≤ b+30000000000*j.s.high) (stop : T ≤ E) (tv : T ≤ e.v)
    (inside : Dusk.Bulk j.s i) (first : c+6600000000*j.s.high ≤ s) (last : s ≤ T)
    (here : belonging j.A e.y (pitch j e.y i) s) :
    Phase.phase j (pitch j e.y i) s ≤ Phase.phase j (pitch j e.y i) b+300000000000000000000000000 ∧
    Phase.phase j (pitch j e.y i) b ≤ Phase.phase j (pitch j e.y i) s+300000000000000000000000000 := by
  have wide := Debit.broadWidth j
  have bc : b ≤ c := bw.trans start
  have cT : c+6600000000*j.s.high ≤ T := first.trans last
  have bT : b ≤ T := bc.trans (le_self_add.trans cT)
  obtain ⟨m,lo,hi,dir,rfl⟩ := (bulk inside).position
  have row := (rows b ⟨le_self_add.trans warm,le_rfl⟩).1
  have finish (x : ℕ) (xl : 1000 ≤ x) (xr : x+1000 ≤ j.s.Q/2) (near : x ≤ m+1000000000000)
      (near' : m ≤ x+1000000000000)
      (live : ∀ t ∈ Set.Icc b T, belonging j.A e.y (P j e.y dir x) t ∧
        MemberRun j.A (P j e.y dir x) b t) :
      Phase.phase j (P j e.y dir m) s ≤ Phase.phase j (P j e.y dir m) b+300000000000000000000000000 ∧
      Phase.phase j (P j e.y dir m) b ≤ Phase.phase j (P j e.y dir m) s+300000000000000000000000000 := by
    have drift : Phase.phase j (P j e.y dir x) T ≤ Phase.phase j (P j e.y dir x) b+60000000006 ∧
        Phase.phase j (P j e.y dir x) b ≤ Phase.phase j (P j e.y dir x) T+60000000006 :=
      long_run (o:=e.y) (i:=Spine.edge j.s dir x) (fun t h => (live t h).2) bT cost
    have mem := (live T ⟨bT,le_rfl⟩).1
    have out := f.wander start span stop dir 1000000000000 lo hi xl xr near' near
      first last cT le_rfl here mem
    have back := f.wander start span stop dir 1000000000000 xl xr lo hi near near'
      cT le_rfl first last mem here
    have sm : Spine.edge j.s dir m < j.s.Q := by cases dir <;> simp [Spine.edge] <;> omega
    have sx : Spine.edge j.s dir x < j.s.Q := by cases dir <;> simp [Spine.edge] <;> omega
    have g1 : Spine.edge j.s dir m ≤ Spine.edge j.s dir x+1000000000000 := by
      cases dir <;> simp [Spine.edge] <;> omega
    have g2 : Spine.edge j.s dir x ≤ Spine.edge j.s dir m+1000000000000 := by
      cases dir <;> simp [Spine.edge] <;> omega
    have r1 := phase_near row sm sx g1 g2
    have r2 := phase_near row sx sm g2 g1
    change Phase.phase j (P j e.y dir x) b ≤ Phase.phase j (P j e.y dir m) b+_ at r1
    change Phase.phase j (P j e.y dir m) b ≤ Phase.phase j (P j e.y dir x) b+_ at r2
    omega
  have choose (x y : ℕ) (xl : 300000000000 ≤ x) (xy : x+400000000030 ≤ y)
      (yr : y+300000000000 ≤ j.s.Q/2) :
      ∃ z, (z = x ∨ z = y) ∧ ∀ t ∈ Set.Icc b T, belonging j.A e.y (P j e.y dir z) t ∧
        MemberRun j.A (P j e.y dir z) b t := by
    cases dir
    · obtain ⟨z,pick,live⟩ := surviveWindow (k:=j.s.Q-1-y) (l:=j.s.Q-1-x) e band oa warm rows bT cost tv
        (by unfold Stage.inside; omega) (by unfold Stage.inside; omega) (by omega)
      rcases pick with rfl|rfl
      · exact ⟨y,.inr rfl,by exact live⟩
      · exact ⟨x,.inl rfl,by exact live⟩
    · obtain ⟨z,pick,live⟩ := surviveWindow (k:=x) (l:=y) e band oa warm rows bT cost tv
        (by unfold Stage.inside; omega) (by unfold Stage.inside; omega) xy
      exact ⟨z,pick,by exact live⟩
  by_cases left : m+2000000000000 ≤ j.s.Q/2
  · obtain ⟨z,pick,live⟩ := choose (m+300000000000) (m+900000000000) (by omega) (by omega) (by omega)
    exact finish z (by omega) (by omega) (by omega) (by omega) live
  obtain ⟨z,pick,live⟩ := choose (m-900000000000) (m-300000000000) (by omega) (by omega) (by omega)
  exact finish z (by omega) (by omega) (by omega) (by omega) live



end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
