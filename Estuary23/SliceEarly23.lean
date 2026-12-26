module

public import Estuary23.Pin
public import Harbor23.Result
public import Gacs.Paper.Frontier.ShelterWidth
public import Gacs.Paper.Frontier.ShelterSelect
public import Gacs.Paper.Frontier.WorkBandCoverage

/-! At a late physical bid stop on the first high, or at the bid if earlier.
The protected Compute at a real following task precedes this stop. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open scoped Classical
noncomputable section
set_option maxRecDepth 4200
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1300000
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {T c D : Time}

structure Range (j : MachineStage g) (o : ℤ) (c T D : Time) : Prop where
  order : c ≤ D
  endAt : D ≤ T
  low : lowRow j.r j.h o (seedAt j.s c)
  run : j.RimStrip o (seedAt j.s c) D (j.s.Q/2)
  old : ∀ i, i < j.s.Q → j.s.process+2*j.s.Q < heightAt j o i D
  finish : D = T ∨ (c+j.s.next.low ≤ D ∧ Stretch j o (seedAt j.s c) D (j.s.Q/2))

theorem truncate (stamp : captures j.r j.h o c) (cost : 3*j.s.high ≤ c)
    (dry : j.clearBand o (leadIn j.s c) T) (since : c ≤ T)
    (mem : belonging j.A o x T)
    (late : j.s.process+4*j.s.Q < (j.data x T).core.val.age.val) :
    ∃ D, Range j o c T D := by
  let w := seedAt j.s c
  have room : 400000000 ≤ j.s.plan.R := le_trans (by decide) (Assembly.receiver.room g)
  have q := (stages j.s).1
  have wc := seed_date cost
  have one : w+j.s.high ≤ c := by
    apply le_trans _ wc.le
    rw [two_mul];exact add_le_add_right le_self_add _
  have begin : w ≤ c := le_self_add.trans one
  have young (t : Time) (l : w ≤ t) (r : t ≤ c) :=
    stamp.2.1 t r (wc.ge.trans (add_le_add_left l _))
  have start (t : Time) (l : w ≤ t) (r : t ≤ c) : j.openAge o (j.s.Q/2) t := by
    have h := (young t l r).2
    have bound := fresh_charge room
    change 4*(stateRow j.r j.h o t (j.s.Q/2)).age.val ≤ 3*j.s.Q at h
    unfold openAge
    omega
  have punch : ∃ D, c ≤ D ∧ D ≤ T ∧ (∀ t ∈ Set.Ico w D, j.belowAt o (j.s.Q/2) t) ∧
      (¬j.belowAt o (j.s.Q/2) D ∨ D=T) := by
    by_cases h : ∃ v ∈ Set.Icc w T, ¬j.belowAt o (j.s.Q/2) v
    · obtain ⟨D,first,last,high,before⟩ := j.find_high (start _ le_rfl begin) h
      exact ⟨D,le_of_not_gt (fun k => high (start _ first.le k.le).early),last,before,.inl high⟩
    push Not at h
    exact ⟨T,since,le_rfl,fun t k => h t ⟨k.1,k.2.le⟩,.inr rfl⟩
  obtain ⟨D,first,last,before,why⟩ := punch
  have warm : j.warmRow o w D := fun t h cold => (young t h.1 (cold.le.trans wc.le)).1
  have run : j.RimStrip o w D (j.s.Q/2) :=
    ⟨Gap15.affordable room,⟨by omega,by omega⟩,
      j.outer_rim (fun z l t h k => dry z l t (le_self_add.trans_lt h) (k.trans (add_le_add_left last _))),
      j.pitch_dry (b:=D) (u:=leadIn j.s c)
        (fun z l t h k => dry z l t h (k.trans (add_le_add_left last _))) le_rfl (begin.trans first) warm,
      warm,before⟩
  have large : ∃ i < j.s.Q, j.s.process+4*j.s.Q < heightAt j o i D := by
    rcases why with top|eq
    · refine ⟨j.s.Q/2,by omega,?_⟩
      have mult : 6*j.s.Q ≤ j.s.plan.R*j.s.next.P*j.s.Q :=
        Nat.mul_le_mul_right _ (le_trans (by omega : 6 ≤ j.s.plan.R)
          (Nat.le_mul_of_pos_right _ (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1))
      change ¬heightAt j o (j.s.Q/2) D + j.s.Q < j.s.U at top
      unfold Level.U Level.stop Level.growing at top
      omega
    obtain ⟨i,on,rfl⟩ := Doom.aligned (j:=j) mem
    exact ⟨i,on,eq ▸ late⟩
  refine ⟨D,first,last,(young w le_rfl begin).2,run,?_,?_⟩
  · intro i on
    obtain ⟨k,ok,maxk⟩ := large
    have dist : heightAt j o k D ≤ heightAt j o i D + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q)
        (run.rows D ⟨begin.trans first,le_rfl⟩).2.1 on k ok (by omega) (by omega)
    omega
  · rcases why with high|eq
    · have time := one.trans first
      have paid := run.reached time (start _ le_self_add one) high
      exact .inr ⟨run.elapsed room wc paid stamp.2.1.now.2 high,
        run,room,(young _ le_rfl begin).2.opening,time,high⟩
    exact .inl eq

theorem beforeStrike (k : j.Task) (init : j.startBirth) (h : Range j k.x k.u T D)
    (other : Bool) :
    let p := Shelter.read k GTargets.relight_bound init other
    p.b ≤ D := by
  let s := itinerary k GTargets.relight_bound init
  let r := alternative (skip k GTargets.relight_bound init) other
  let p := Shelter.read k GTargets.relight_bound init other
  have paid : fitsSix k s r p := scheduled k GTargets.relight_bound init other
  have endAt := (s.compute r).right
  have old := h.old p.i (Nat.lt_of_succ_lt p.core.inner.2)
  rw [paid.1] at old
  have cap := (roundRange j.s r (le_trans (by decide) (Assembly.receiver.room g))).2.2
  change p.b ≤ D
  rw [paid.2.2.1]
  exact le_of_not_gt fun late => old.not_ge ((endAt.earlier D h.order late).le.trans cap)

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
