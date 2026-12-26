module

public import Cont.Rivalshore

/-! **The rival's arm leads up to pitch Q-1.** `Rivalsite` collects what is known about the row o of a rival and the bases near its target. From the first growth
wish of o up to its last growth age, pitch Q-1 of the arm leads one upper dwell after its first growth cell (`Rivalsite.leads`).

WARNING, as in `Leftland`: `L : Law j.s j.M` contains the candidate rules R1-R3. This says nothing about the present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y z : ℤ} {a N n m₀ N₁ : ℕ} {a₁ t₁ lo v e : Time}

structure Rivalsite (j : Stage p d) (o : ℤ) (a N m₀ N₁ : ℕ) (lo : Time) : Prop where
  land : landClean j o a N
  wide : 160000000000000000 ≤ j.s.Q
  K : 4096 ≤ j.s.plan.K
  st : ∀ i, i ≤ N → upright j o (date a i)
  dry : j.rimClear o lo (date a N)
  l₀ : lo+j.s.high < date a 0
  calm : bareN j ≤ m₀
  late : Ext.clearN j ≤ m₀
  fit : Ext.clearN j+warmup j ≤ N
  sU : stopAt j.s+1 < j.s.U
  bases : Rivalbases j (o+(j.s.Q:ℤ)*j.s.B) a N m₀ N₁

namespace Rivalsite
variable (S : Rivalsite j o a N m₀ N₁ lo)
include S

theorem warm : j.M.P.upper < date a m₀ :=
  lt_of_le_of_lt le_add_self (S.l₀.trans_le (date_le.mpr (Nat.zero_le _)))

theorem inside (l : o-(j.s.Q:ℤ)*j.s.B < z) (u : z < o+(j.s.Q:ℤ)*j.s.B) : Clean j z a N := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have e1 : ((j.s.Q:ℤ)+2)*j.s.B = (j.s.Q:ℤ)*j.s.B+2*j.s.B := by ring
  exact S.land z (by rw [e1]; linarith) (by nlinarith [(stages j.s).1])

theorem own : Clean j o a N := by
  have B := wide_body j
  exact S.inside (by linarith [B.1,B.2.1,B.2.2]) (by linarith [B.1,B.2.1,B.2.2])

theorem sites (y0 : o+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < o+2*((j.s.Q:ℤ)*j.s.B)) : ∀ i : ℤ, |i| ≤ j.s.Q → Ext.Site j (pt j y i) a N := by
  intro i hi'
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have e1 : ((j.s.Q:ℤ)+2)*j.s.B = (j.s.Q:ℤ)*j.s.B+2*j.s.B := by ring
  have h := abs_le.mp hi'
  have h1 : i*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right h.2 B0.le
  have h2 : -(j.s.Q:ℤ)*j.s.B ≤ i*j.s.B := mul_le_mul_of_nonneg_right h.1 B0.le
  refine (S.land _ ?_ ?_).site0
  · unfold pt; rw [e1]; linarith
  · unfold pt; linarith

theorem safe (y0 : rootAt j o ≤ y) (y1 : y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B) : ∀ q, date a 0 ≤ q → q ≤ date a N → guard j.M j.h y q true := by
  intro q l u
  have B := wide_body j
  have e1 : ((j.s.Q:ℤ)+2)*j.s.B = (j.s.Q:ℤ)*j.s.B+2*j.s.B := by ring
  have T := (S.land y (by rw [e1]; rw [rootAt_eq] at y0; linarith [B.1]) (by linarith [B.1,B.2.1,B.2.2])).site0
  exact (T.tests y (.inl rfl) q (l.trans le_self_add) u).2

/-- An arm cell to the right over the target's body belongs to o. -/
theorem arm_own (y0 : o+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < o+2*((j.s.Q:ℤ)*j.s.B)) (n0 : m₀ ≤ n) (nN : n ≤ N) (w : Ext.wing j y true (date a n)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ j.s.Q ∧ y = rootAt j o+m*j.s.B ∧ Ext.spot j (endOf j o true) true (m:ℤ) = y ∧ Ext.onAt j (endOf j o true) true a m n := by
  have s1 : sign true = 1 := rfl
  obtain ⟨k,k0,kQ,yk,ad⟩ := Ext.arm_of_row (D := true) (S.sites y0 y1) (fun z l u => S.inside l u) S.wide S.st (n := n)
    (by rw [s1]; linarith) (by rw [s1]; linarith) (S.late.trans n0) nN S.fit w
  have kn : (((k+1).toNat:ℕ):ℤ) = k+1 := Int.toNat_of_nonneg (by omega)
  have yk' : y = rootAt j o+(k+1)*j.s.B := by rw [yk,rootAt_eq,s1]; unfold pt; ring
  have sp : Ext.spot j (endOf j o true) true (((k+1).toNat:ℕ):ℤ) = y := by
    rw [kn,yk',rootAt_eq]
    show pt j (pt j o ((j.s.Q:ℤ)-1)) (1*(k+1)) = _
    unfold pt; ring
  refine ⟨(k+1).toNat,by omega,by omega,by rw [kn]; exact yk',sp,by rw [sp]; exact w,?_⟩
  rw [sp,ad,kn,s1]
  unfold away
  simp only [ite_true]
  ring

/-- **No arm cell stands beyond o** as long as its end cell is not in the growth ages. -/
theorem no_arm (n0 : m₀ ≤ n) (nN : n ≤ N) (low : ∀ i, i ≤ n → heightAt j o (endIx j.s true) (date a i) ≤ growAt j.s)
    (high : ∀ i, n ≤ i+j.s.Q*(801*highN j.s) → i ≤ n → j.s.compute+269*j.s.Q < heightAt j o (endIx j.s true) (date a i))
    (y0 : o+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < o+2*((j.s.Q:ℤ)*j.s.B)) : (j.data y (date a n)).kind ≠ .growth true := fun bad => by
  obtain ⟨m,_,_,_,_,on⟩ := S.arm_own y0 y1 n0 nN (.inr bad)
  exact S.own.armless (D := true) S.land.arms S.dry S.l₀ S.K S.wide (S.calm.trans n0) nN (fun i ii _ => by rw [ageAt_root]; exact low i ii)
    (fun i near ii _ => by rw [ageAt_root]; exact high i near ii) m on

/-- A late channel cell to the right does not stand there. -/
theorem no_channel (n0 : m₀ ≤ n) (nN : n ≤ N) (y0 : o+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < o+2*((j.s.Q:ℤ)*j.s.B))
    (c : (j.data y (date a n)).kind = .channel true) : (j.data y (date a n)).core.val.age.val ≤ growAt j.s := by
  by_contra! low
  obtain ⟨m,_,_,_,sp,on⟩ := S.arm_own y0 y1 n0 nN (.inl c)
  have gr := S.own.channels S.land.arms S.dry S.l₀ S.K S.wide (n := n) (S.calm.trans n0) nN on (by
    unfold Ext.ageAt
    rw [sp]
    exact (Nat.sub_le _ _).trans_lt low)
  rw [sp] at gr
  exact Kind.noConfusion (c.symm.trans gr)

omit S in
theorem pitch_eq (m : ℕ) : pitchAt j.M (rootAt j o) true (m+1) = o+(j.s.Q:ℤ)*j.s.B+(m:ℤ)*j.s.B := by
  unfold pitchAt
  simp only [ite_true]
  change rootAt j o+((m+1:ℕ):ℤ)*(j.s.B:ℤ) = _
  rw [rootAt_eq]; push_cast; ring

omit S in
theorem pitch_in {m : ℕ} (mQ : m < j.s.Q) : o+(j.s.Q:ℤ)*j.s.B ≤ pitchAt j.M (rootAt j o) true (m+1) ∧
    pitchAt j.M (rootAt j o) true (m+1)+j.s.B ≤ o+2*((j.s.Q:ℤ)*j.s.B) := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have h : ((m:ℤ)+1)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have h0 : 0 ≤ (m:ℤ)*j.s.B := by positivity
  rw [pitch_eq]
  constructor
  · linarith
  · linarith

theorem birth_word (L : Law j.s j.M) (cell : L.cell = j.cell) (y0 : rootAt j o ≤ y) (y1 : y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B) {σ : Time}
    (l : date a m₀ ≤ σ) (u : σ ≤ date a N) (b : Ten.birth j.M.L j.h y σ) : plainWord (L.at' j.h y σ) := by
  have : L.at' j.h y σ = j.data y σ := by unfold Law.at' Stage.data; rw [cell]
  rw [this]
  exact stage_word (S.warm.trans_le l) (S.safe y0 y1 σ ((date_le.mpr (Nat.zero_le _)).trans l) u) b

/-- **The verge of the rival's arm**, for the pitches 1 to Q-1. -/
theorem verge (L : Law j.s j.M) (cell : L.cell = j.cell) (a0 : date a m₀+2*j.s.high ≤ a₁) (tN : t₁ ≤ date a N₁) :
    Verge L j.h (rootAt j o) true (j.s.Q-1) a₁ t₁ := by
  have two := (stages j.s).1
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have m0 : date a m₀ ≤ a₁ := le_self_add.trans a0
  have nn : date a N₁ ≤ date a N := date_le.mpr S.bases.le
  have rt := rootAt_eq (j := j) (o := o)
  have B := wide_body j
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at' Stage.data; rw [cell]
  have place : ∀ m ≤ j.s.Q-1+1, rootAt j o ≤ pitchAt j.M (rootAt j o) true m ∧ pitchAt j.M (rootAt j o) true m < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B := by
    intro m mQ
    rcases m with _|m
    · have : pitchAt j.M (rootAt j o) true 0 = rootAt j o := by unfold pitchAt; simp
      rw [this]; constructor <;> linarith [rt,B.1,B.2.1,B.2.2]
    · have h := pitch_in (j := j) (o := o) (m := m) (by omega)
      constructor <;> linarith [rt,h.1,h.2,B.1]
  refine ⟨j.ok.2,j.ground.regular,(limits j.s).2.2.2.2,fun m h q l u => ?_,fun m m1 mQ q l u b => ?_,fun m m1 mQ q l u sm => ?_⟩
  · exact S.safe (place m h).1 (place m h).2 q ((date_le.mpr (Nat.zero_le _)).trans (m0.trans l)) (u.trans (tN.trans nn))
  · exact (S.birth_word L cell (place m (by omega)).1 (place m (by omega)).2 (m0.trans l.le) (u.trans (tN.trans nn)) b).1.1
  · obtain ⟨i,rfl⟩ : ∃ i, m = i+1 := ⟨m-1,by omega⟩
    have on : j.M.L.present (j.h (pitchAt j.M (rootAt j o) true (i+1)) q) := by
      refine (L.present _).mpr fun h => ?_
      have h' : (L.at' j.h (pitchAt j.M (rootAt j o) true (i+1)) q).kind = .vac := h
      rcases sm with c|c
      · exact Kind.noConfusion (c.symm.trans h')
      · exact Kind.noConfusion (c.1.symm.trans h')
    rw [data_eq] at sm
    rw [pitch_eq] at sm on ⊢
    exact S.bases.open L cell (l := (i:ℤ)) (by omega) (by omega) S.warm (a0.trans l) (u.trans tN)
      (fun y y0 y1 q l u => S.safe (by rw [rt]; linarith) (by linarith) q ((date_le.mpr (Nat.zero_le _)).trans l) (u.trans nn)) on sm

/-- **The ground of the rival's arm**, for the pitches 1 to Q-1. -/
theorem ground (L : Law j.s j.M) (cell : L.cell = j.cell) (a0 : date a m₀+2*j.s.high ≤ a₁) (tN : t₁ ≤ date a N₁)
    (idle : ∀ m : ℕ, 1 ≤ m → m ≤ j.s.Q-1 → ∀ q, a₁ ≤ q → q ≤ a₁+j.s.high → (j.data (pitchAt j.M (rootAt j o) true m) q).kind ≠ .growth true) :
    Ground' L j.h (rootAt j o) true (endAddr j.s true) (j.s.Q-1) j.s.Q a₁ t₁ := by
  have two := (stages j.s).1
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have rt := rootAt_eq (j := j) (o := o)
  have nn : date a N₁ ≤ date a N := date_le.mpr S.bases.le
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at' Stage.data; rw [cell]
  refine ⟨span_end j.s true,fun m m1 mQ q l u => by rw [data_eq]; exact idle m m1 mQ q l u,fun m m1 mQ q l u lv n => ?_⟩
  obtain ⟨i,rfl⟩ : ∃ i, m = i+1 := ⟨m-1,by omega⟩
  have pl := pitch_in (j := j) (o := o) (m := i) (by omega)
  have y0 : rootAt j o ≤ pitchAt j.M (rootAt j o) true (i+1) := by linarith [rt,pl.1]
  have y1 : pitchAt j.M (rootAt j o) true (i+1) < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B := by linarith [pl.2]
  refine L.quiet_inner (a₀ := date a m₀) j.ok.2 j.ground.regular a0 S.sU
    (fun τ l u => S.safe y0 y1 τ ((date_le.mpr (Nat.zero_le _)).trans l) (u.trans (tN.trans nn)))
    (fun σ l u b => (S.birth_word L cell y0 y1 l.le (u.trans (tN.trans nn)) b).1.1) (fun e l u on m ad => ?_) (fun e l u c => ?_) l u lv n
  · rw [data_eq] at m ad
    obtain ⟨i₁,k0,k1,_,eq⟩ := at_date l.le (u.trans tN)
    have same : j.data (pitchAt j.M (rootAt j o) true (i+1)) e = j.data (pitchAt j.M (rootAt j o) true (i+1)) (date a i₁) := by
      unfold Stage.data; rw [eq]
    rw [same] at m ad
    obtain ⟨r,r0,rQ,c,ep,ad'⟩ := claim_of (j := j) (y := pitchAt j.M (rootAt j o) true (i+1)) (t := date a i₁) m
    have hr : r = (j.s.Q:ℤ)-1 := ad'.symm.trans ad
    have e' : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    have h2 : ((i:ℤ)+2)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
    have h0 : 0 ≤ (i:ℤ)*j.s.B := by positivity
    refine S.bases.left _ ?_ ?_ i₁ k0 k1 r c
    · rw [hr,e',pitch_eq]; linarith
    · rw [hr,e',pitch_eq]; linarith
  · rintro ⟨_,low,_⟩
    rw [data_eq] at c low
    obtain ⟨i₁,k0,k1,_,eq⟩ := at_date l.le (u.trans tN)
    have same : j.data (pitchAt j.M (rootAt j o) true (i+1)) e = j.data (pitchAt j.M (rootAt j o) true (i+1)) (date a i₁) := by
      unfold Stage.data; rw [eq]
    rw [same] at c low
    exact absurd (S.no_channel k0 (k1.trans S.bases.le) pl.1 (by linarith [pl.2]) c) (not_le.mpr low)

end Rivalsite
end
end Gacs.Paper.SteadyBirth
