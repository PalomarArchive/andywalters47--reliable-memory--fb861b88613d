module

public import Finish.Tail
public import Gacs.Paper.S17.ApertureCount
public import Gacs.Paper.S17.ClockRead
public import Gacs.Paper.S17.LaneStart

/-! CLAUDE_1, 23 December 2026. §17.2. A refilled member keeps nearly the whole budget of the old lips: it takes
over its donor's, and one dwell spends at most one unit. So no refilled member is marked in the last 2Q ages. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.unusedTactic false
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

theorem tail_same {s : Level} {x y : Cell s} (m : x.doomed = true → y.doomed = true) (a : x.age = y.age) :
    tailRoom y ≤ tailRoom x := by
  unfold tailRoom
  by_cases h : x.doomed = true
  · rw [ite_eq_left h,ite_eq_left (m h),a]
  rw [ite_eq_right h]
  split_ifs
  · exact min_le_left _ _
  exact le_rfl

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k : ℕ} {a b t : Time}
namespace Chain
variable {r : Rims j.s}

theorem StripOn.room (g : StripOn j x r a b) (f : funded j.s) (N : ℕ) :
    ∀ t ∈ Set.Icc a b, t < N → ∀ k, r.L ≤ k → k < r.R → member j.A (Seventeen.baseAt j.A x k) t →
      ∃ n : ℕ, a+(n:Time)*j.s.low ≤ t ∧
        j.s.Q ≤ tailRoom (atCell j.A ⟨Seventeen.baseAt j.A x k,t⟩)+150002+n := by
  induction N with
  | zero => intro t _ no; exact (no.not_ge (by simp)).elim
  | succ N ih =>
    intro t date before k lo hi live
    let y := Seventeen.baseAt j.A x k
    have tested := (g.inspect k (hi.trans_le r.inside)).narrow le_rfl date.2
    obtain ⟨u,w,dir,aw,birth⟩ := restoration j.ground (j.protocol f).table tested
      (fun v l h => g.young k lo hi v l (h.trans date.2)) le_rfl live
      ⟨a,⟨le_rfl,date.1⟩,g.empty k lo hi⟩
    obtain ⟨s,st,sw,same,last⟩ := latest j.ground.regular.right j.ground.regular.finite y t
    have ws : w ≤ s := last w birth.ordered birth.started
    have sN : s ≤ N := by
      obtain ⟨m,rfl⟩ := switches_integer j.gridline sw
      have : (m:Time) < ((N+1:ℕ):Time) := st.trans_lt before
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    suffices claim : ∃ n : ℕ, a+(n:Time)*j.s.low ≤ s ∧
        j.s.Q ≤ tailRoom (atCell j.A ⟨y,s⟩)+150002+n by
      obtain ⟨n,h,room⟩ := claim
      refine ⟨n,h.trans st,?_⟩
      have eq : atCell j.A ⟨y,t⟩ = atCell j.A ⟨y,s⟩ := by unfold atCell; rw [same]
      rw [eq]
      exact room
    have run : MemberRun j.A y w s := ⟨j.ground,ws,fun _ h => birth.held _ ⟨h.1,h.2.trans st⟩,
      fun _ h => tested.check (.inl rfl) (aw.le.trans h.1) (h.2.trans st)⟩
    rcases ws.eq_or_lt with rfl|later
    · have m := run.live w ⟨le_rfl,le_rfl⟩
      have kept := donor_kept (j.protocol f) j.ground tested aw birth.ordered birth.before birth.short
        birth.born m
      have copy := born_same birth.born
      have lent := tail_same copy.1 copy.2
      suffices claim : ∃ n : ℕ, a+(n:Time)*j.s.low ≤ w ∧
          j.s.Q ≤ tailRoom (atCell j.A ⟨near j.A y dir,u⟩)+150002+n by
        obtain ⟨n,h,room⟩ := claim
        refine ⟨n,h,?_⟩
        change tailRoom (atCell j.A ⟨near j.A y dir,u⟩) ≤ tailRoom (atCell j.A ⟨y,w⟩) at lent
        change j.s.Q ≤ tailRoom (atCell j.A ⟨y,w⟩)+150002+n
        omega
      obtain ⟨l,eq,alt⟩ := g.next lo hi dir
      change near j.A y dir = _ at eq
      rw [eq] at kept ⊢
      have close : a < u+j.s.high := aw.trans birth.short
      rcases alt with ⟨l',h'⟩|out
      · rcases lt_or_ge u a with early|late
        · rw [max_eq_left early.le] at kept
          exact (g.empty l l' h' kept.2).elim
        obtain ⟨n,h,room⟩ := ih u ⟨late,birth.before.le.trans (st.trans date.2)⟩
          (birth.before.trans_le sN) l l' h' kept.1
        exact ⟨n,h.trans birth.before.le,room⟩
      refine ⟨0,by simpa using aw.le,?_⟩
      exact g.clear.2.2 l out u close (birth.before.le.trans (st.trans date.2))
    obtain ⟨v,step⟩ := run.read_switch later le_rfl sw
    obtain ⟨c,cs,next,prev⟩ := prior j.ground.regular.finite (zero_le.trans_lt later) sw
    have wc : w ≤ c := prev w later birth.started
    have cv : c ≤ v := le_of_not_gt fun h => step.stable c h next.1 cs
    have wide := run.separated_calls wc next.1 le_rfl cs sw
    have hold : j.A.h y v = j.A.h y c := throughout j.ground.regular.right next cv step.before
    have mc := run.live c ⟨wc,next.1.le⟩
    obtain ⟨n,h,room⟩ := ih c ⟨aw.le.trans wc,next.1.le.trans (st.trans date.2)⟩
      (next.1.trans_le sN) k lo hi mc
    refine ⟨n+1,?_,?_⟩
    · calc a+((n+1:ℕ):Time)*j.s.low = a+(n:Time)*j.s.low+j.s.low := by push_cast; ring
        _ ≤ c+j.s.low := add_le_add_left h _
        _ ≤ s := wide
    have old : (j.readControl y v).center.2.kind.live := by
      change (j.A.F (j.A.h y v)).kind.live
      rw [hold,show (j.A.F (j.A.h y c)).kind = .member from mc]; trivial
    have new : (j.cell (j.A.h y s)).2.kind.live := by
      change (j.A.F (j.A.h y s)).kind.live
      rw [show (j.A.F (j.A.h y s)).kind = .member from run.live s ⟨ws,le_rfl⟩]; trivial
    have cost := tail_paid (j.physical (atTime j.h v) y _ step.called) old new
    change tailRoom (j.A.F (j.A.h y v)).toCell ≤ tailRoom (atCell j.A ⟨y,s⟩)+1 at cost
    rw [hold] at cost
    change tailRoom (atCell j.A ⟨y,c⟩) ≤ _ at cost
    change j.s.Q ≤ tailRoom (atCell j.A ⟨y,c⟩)+150002+n at room
    omega

/-- **No refilled member is marked in the last 2Q ages.** -/
theorem StripOn.dry (g : StripOn j x r a b) (lo : r.L ≤ k) (hi : k < r.R) (f : funded j.s) (start : a ≤ t)
    (stop : t ≤ b) (live : member j.A (Seventeen.baseAt j.A x k) t)
    (mark : (stateRow j.r j.h x t k).doomed = true) :
    (stateRow j.r j.h x t k).age.val+2*j.s.Q < j.s.U := by
  obtain ⟨N,hN⟩ := exists_nat_gt t
  obtain ⟨n,time,room⟩ := g.room f N t ⟨start,stop⟩ hN k lo hi live
  have size := g.clear.1
  have few : n ≤ 150000 := by
    have q : (n:Time)*j.s.low ≤ 100000*j.s.high :=
      le_of_add_le_add_left (time.trans (stop.trans g.clear.2.1))
    have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
    have pos : 0 < j.s.low := j.M.P.pos
    by_contra! more
    have more' : (150001:Time) ≤ n := by exact_mod_cast more
    simp only [←NNReal.coe_le_coe,←NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,
      NNReal.coe_zero] at q ratio pos more'
    nlinarith
  exact tail_dry (n:=150002+n) (by rw [←Nat.add_assoc]; exact room)
    (show 150002+n < j.s.Q by omega) mark

end Chain
end Stage
end
end Gacs.Paper.Frontier
