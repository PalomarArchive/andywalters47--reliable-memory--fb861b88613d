module

public import Post21.Result
public import Gacs.Paper.Frontier.DuetConeSide
public import Gacs.Paper.S17.PriceAnimation

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cone
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage Barrier Splice
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000

/-- At the actual read, trace a home member back to a conversion within
the clean cone. No legality assumption at all at the first reentry pitch. -/
theorem terminal {g : Goal} {j : MachineStage g} {e : j.New} {b : Time} {y : ℤ} {i : ℕ}
    (floor : 3*j.s.high ≤ b) (gap : AfterGap (g:=g) j e.x y b)
    (endAt : b ≤ e.v) (on : i < j.s.Q) (final : belonging j.A e.x (pitch j e.x i) e.v)
    (shield : ∀ k < j.s.Q, ∀ u, b ≤ u → arrives j.s i k u e.v →
      switch j.h (pitch j e.x k) u → viewed j.A (pitch j e.x k) u) :
    ∃ k < j.s.Q, ∃ u r, b ≤ u ∧ arrives j.s i k u e.v ∧ r < u ∧ u < r+j.s.high ∧
      TerminalRead j e.x (pitch j e.x k) r u := by
  obtain ⟨w,date⟩ := exists_add_of_le (show j.s.high ≤ b from
    (one_mul j.s.high).symm.le.trans ((mul_le_mul_of_nonneg_right
      (by norm_num : (1:Time) ≤ 3) zero_le).trans floor))
  rw [add_comm] at date
  have wb : w < b := date.symm ▸ lt_add_of_pos_right w (positive j.s)
  have low : 2*j.s.high ≤ w := by rify at date floor ⊢;linarith only [date,floor]
  have after (z : ℤ) (u : Time) (wu : w ≤ u) (m : belonging j.A e.x z u) : b ≤ u := by
    by_contra! fails
    apply gap.2 z u fails _ m
    have size := huge j
    have pos := positive j.s
    rw [mul_assoc]
    change b ≤ u+600*halfRead j.s
    rify at size pos date wu ⊢;linarith only [size,pos,date,wu]
  by_contra none
  suffices empty : ∀ n : ℕ, ∀ k < j.s.Q, ∀ t, w ≤ t → arrives j.s i k t e.v →
      ⌊t⌋₊ ≤ n → ¬belonging j.A e.x (pitch j e.x k) t by
    exact empty _ _ on _ (wb.le.trans endAt) (by simp [arrives]) le_rfl final
  intro n
  induction n using Nat.strong_induction_on with
  | ind n less =>
    intro k site t start cone cap mem
    let x := pitch j e.x k
    obtain ⟨z,zt,fired,same,last⟩ := Thirteen.latest j.ground.regular.right
      j.ground.regular.finite x t
    have member : belonging j.A e.x x z := by
      change j.h x t = j.h x z at same
      change Twelve.origin x (j.data x z).core.val.toHead = e.x ∧ (j.data x z).kind = .member
      unfold Stage.data;rw [←same];exact mem
    have wz : w < z := by
      by_contra! step
      have held : j.h x t = j.h x w := by
        by_contra ne
        obtain ⟨r,wr,rt,atR⟩ := change_between j.ground.regular.right start ne
        exact wr.not_ge ((last _ rt atR).trans step)
      apply wb.not_ge
      apply after x w le_rfl
      change Twelve.origin x (j.data x w).core.val.toHead = e.x ∧ (j.data x w).kind = .member
      unfold Stage.data;rw [←held];exact mem
    have bz := after x z wz.le member
    have near := cone.earlier zt
    have seen := shield k site z bz near fired z le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    have active : (atCell j.A ⟨x,z⟩).kind.live := by rw [member.2];trivial
    obtain ⟨p,sw,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt wz) fired
    have old : j.A.M.L.present (j.A.h x p) := by
      rcases prior_live j.A j.ground seen.1 active with ⟨zero,_⟩|⟨_,value,present⟩
      · exact False.elim ((zero_le.trans_lt wz).ne' zero)
      have prev : leftValue j.A.h x z (j.A.h x p) :=
        ⟨p,step.1,fun _ a₁ b₁ => throughout j.ground.regular.right step a₁.le b₁⟩
      rwa [left_unique prev value]
    obtain ⟨r,pr,lag,soon,eq,call⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite sw step old seen.2
    have rz := (lt_add_of_pos_right r (quarter_pos j.s)).trans_le lag
    have wr : w < r := lt_of_add_lt_add_right ((date.ge.trans bz).trans_lt soon)
    have absent : ∀ l < j.s.Q, arrives j.s i l r e.v → ¬belonging j.A e.x (pitch j e.x l) r := by
      intro l ln here
      obtain ⟨m,zm⟩ := switches_integer j.gridline fired
      have mh : m ≤ n := (Nat.le_floor (zm.ge.trans zt)).trans cap
      exact less ⌊r⌋₊ (lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr (rz.trans_eq zm)) mh)
        _ ln r wr.le here le_rfl
    have held : holdsUntil j.A x r z := fun _ range =>
      (throughout j.ground.regular.right step (pr.le.trans range.1) range.2).trans eq.symm
    have law := j.table (funds j)
    have prior : (atCell j.A ⟨x,r⟩).kind.live := by
      by_contra inert
      rcases law.inward call held inert active (Or.inr member.2) with germ|⟨side,grant⟩
      · exact Kind.noConfusion (germ.1.symm.trans member.2)
      obtain ⟨_,base,kind,_⟩ := grant.copy law rfl
      have source : belonging j.A e.x (Gap15.near j.A x side) r :=
        ⟨base.trans member.1,kind.trans member.2⟩
      obtain ⟨l,ln,loc⟩ := Splice.spot source
      have link : (k:ℤ)+sign side = (l:ℤ) := by
        have pos : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
        apply mul_right_cancel₀ pos.ne'
        apply add_left_cancel (a:=e.x)
        rw [add_mul,←add_assoc]
        change neighborSite j.s x side = pitch j e.x l
        rw [Twelve.site_eq]
        exact loc
      rw [loc] at source
      exact absent l ln (near.side lag (by unfold Stage.around;cases side <;> simp [sign] at link <;> omega)) source
    have motion := law.switch _ _ (Table.vertical call prior active)
    have no : (atCell j.A ⟨x,r⟩).kind ≠ .member := by
      intro sameKind
      have fit : baseAt j.A ⟨x,r⟩ = baseAt j.A ⟨x,z⟩ := by
        by_contra diff
        obtain ⟨_,_,outer,_,_⟩ := changed_origin _ _ x active motion diff
        exact outer ((inner_iff x _).mp ((Twelve.placed x _ (j.legal_read x r)).1 sameKind))
      exact absent k site (near.earlier rz.le) ⟨fit.trans member.1,sameKind⟩
    have finish := motion.resolve_left (fun stay => no (stay.1.trans member.2))
    change liveFinish (atCell j.A ⟨x,r⟩) (atCell j.A ⟨x,z⟩) at finish
    obtain ⟨age,_,addr,_⟩ := finish_survives finish active
    refine none ⟨k,site,z,r,bz,near,rz,soon,⟨p,sw,step,pr,eq⟩,lag,call,member,?_,prior,no,age.ge⟩
    unfold Twelve.colony
    rw [←addr]
    exact member.1

end
end Gacs.Paper.Frontier.Cradle.Glass.Cone

