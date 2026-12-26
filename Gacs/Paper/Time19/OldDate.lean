module

public import Gacs.Paper.Time19.BeforeReset

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

open Stage.WindowCost Stage.WindowCost.LiveWindow FinishSpan
variable {b d y : Time} {n i k : ℕ}

theorem oldStage (h : LiveWindow j o lo b t (j.s.Q/2)) (alarm : Alarm j o b t) :
    ∃ v ∈ Set.Icc b t,
      (∀ y ∈ Set.Icc b v, ∀ i < j.s.Q, ¬lowAt j o y i) ∧
      j.s.U ≤ atPitch j o v (j.s.Q/2)+j.s.Q/2+2 := by
  let P (z : Time) := ∃ i < j.s.Q, lowAt j o z i
  have width := (stages j.s).1
  have on : 0 < j.s.Q := by omega
  have early : ¬P b := fun ⟨_,g,f⟩ => h.startOld g f
  have late : P t := ⟨0,on,(alarm.close 0 on).2⟩
  have stable : ∀ u v, b ≤ u → u ≤ v → v ≤ t → ⌊u⌋₊ = ⌊v⌋₊ → P v → P u := by
    rintro u v _ _ _ eq ⟨i,k,r⟩
    exact ⟨i,k,(sameLow eq).mpr r⟩
  obtain ⟨u,v,bu,d,vt,present,wait⟩ := entry early late h.span stable
  have before (y : Time) (date : y ∈ Set.Icc b u) (i : ℕ) (on : i < j.s.Q) : ¬lowAt j o y i :=
    fun r => wait y ⟨date.1,date.2.trans_lt d.1⟩ ⟨i,on,r⟩
  obtain ⟨i,inside,new⟩ := present
  have prior := before _ ⟨bu,le_rfl⟩
  have cut := (h.reset inside bu d vt (prior i inside) new).1
  have dt := d.1.le.trans vt
  have m := LiveWindow.regular (h.alive _ ⟨bu,dt⟩).1 (.inl prior)
  have c : j.s.Q / 2 < j.s.Q := by omega
  have near := pitch_distance (s:=j.s) (n:=j.s.Q/2) m.2.1 c i inside (by omega) (by omega)
  refine ⟨u,⟨bu,dt⟩,before,?_⟩
  unfold atPitch at cut ⊢
  omega

theorem oldDate (h : LiveWindow j o lo b t (j.s.Q/2))
    (room : 400000000 ≤ j.s.plan.R) (guard : Twenty.guarded j.r j.h o a false)
    (start : a ≤ b) (last : t ≤ a+2*j.s.next.high)
    (date : v ∈ Set.Icc b t)
    (old : ∀ y ∈ Set.Icc b v, ∀ i < j.s.Q, ¬lowAt j o y i)
    (near : j.s.U ≤ atPitch j o v (j.s.Q/2)+j.s.Q/2+2) :
    ∃ y ∈ Set.Icc b v, Nineteen.reserve j.s j.L j.h o y ∧
      members j.r j.h o y ∧ highRow j.r j.h o y := by
  have q := spare j.s room
  have on : j.s.Q/2 < j.s.Q := by omega
  have stretch : b+shiftBack j.s < v := by
    by_contra! short
    have upper := firstUpper h
    have back := highDrift h on le_rfl date.1 date.2 short (fun _ d => old _ d _ on)
    omega
  obtain ⟨w,eq⟩ := exists_add_of_le (le_add_self.trans stretch.le : shiftBack j.s ≤ v)
  rw [add_comm] at eq
  have bw := le_of_add_le_add_right (stretch.le.trans eq.le)
  have wv := (le_self_add.trans eq.ge : w ≤ v)
  have dry : ∃ y ∈ Set.Icc w v, Nineteen.reserve j.s j.L j.h o y := by
    rcases twoDates room guard (start.trans bw) eq.symm (date.2.trans last) with x|x
    · exact ⟨_,⟨le_rfl,wv⟩,x⟩
    exact ⟨_,⟨wv,le_rfl⟩,x⟩
  obtain ⟨y,⟨wy,yv⟩,safe⟩ := dry
  have inside := bw.trans wy
  have drift := highDrift h on inside yv date.2 (eq.le.trans (add_le_add_left wy _))
    (fun _ d => old _ ⟨inside.trans d.1,d.2⟩ _ on)
  refine ⟨y,⟨inside,yv⟩,safe,LiveWindow.regular
    (h.alive _ ⟨inside,yv.trans date.2⟩).1 (.inl (old _ ⟨inside,yv⟩)),?_⟩
  change 4*j.s.U ≤ 4*atPitch j o y (j.s.Q/2) + 3*j.s.Q
  omega

end
end Gacs.Paper.Frontier.Time19
