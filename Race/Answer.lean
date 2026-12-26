module

public import Race.Attempt
public import Race.Tally
public import Race.Crest

/-! §21.11. The bit of a whole home in a stage is the answer to the call with which the stage began, and in the first
stage it is 0. So whoever knows the answers in a window knows the bits there. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal}

section
variable {e : Round g} {c : ℤ} {i : Address e.j.s} {t : Time}

/-- The center has the bit 0 during its whole first stage. -/
theorem firstBit (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (on : here e c i t) (zero : dist e.j i = 0)
    (young : (face e c i t).start = 0) : (face e c i t).bit = false := by
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ e.stop → here e c i t → (face e c i t).start = 0 →
      (face e c i t).bit = false from this _ t rfl cap on young
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date cap on young
    by_cases few : (face e c i t).age < 100000000
    · exact (novice seed home cap on zero few).2.2.2
    obtain ⟨u,v,older,_,vt,_,_,_,step,_⟩ := lastCall (seed g e.j) (home i).inside cap on.1
    have less := older.trans_le (Nat.floor_mono vt)
    have ut : u ≤ t := by
      by_contra! no
      exact absurd (Nat.floor_mono no.le) (not_le.mpr less)
    change Follows (atCol e.j c i.val u) (col e.j c i.val t) at step
    by_cases was : (col e.j c i.val u).kind = .germ
    · obtain ⟨addr,_,_⟩ := captured step was on.1
      have hu : here e c i u := ⟨was,(congrArg Subtype.val addr).symm.trans on.2⟩
      have f := turns hu step on
      have high := f.high
      have start : (face e c i u).start = 0 := by
        by_cases eq : (face e c i u).age = (face e c i u).stop
        · have := (f.roll eq).1
          omega
        · rw [←(f.keep eq).1]; exact young
      have was0 := ih _ (less.trans_eq date) u rfl (ut.trans cap) hu start
      rcases f.bit with x|x|⟨_,⟨k,near',_,rfl⟩,_,_,x⟩
      · exact x.trans was0
      · rw [start] at x; exact (x.2 x.1).elim
      · obtain rfl : k = i := Subtype.ext (by unfold dist at zero near'; omega)
        exact x.trans was0
    · have lat : (col e.j c i.val u).kind = .latent := by
        by_contra no
        by_cases vac : (col e.j c i.val u).kind = .vac
        · exact step.vacant vac (by rw [show (col e.j c i.val t).kind = .germ from on.1]; decide)
        · exact was (noMembers seed g e _ (home.roomy i) u (ut.trans cap) ⟨vac,no⟩)
      exact (madeNovice seed home.roomy cap on ut step lat zero).2.2.2
end

namespace Spot
variable {p : Spot g} {w : Sample (installed g).base} {hw : w ∈ p.waits} {s : Time} {c : ℤ} {κ κ' l : ℕ}

/-- The number of digits of a record. -/
def rank (ρ : ℕ) : ℕ → Stamp → Prop := fun _ z => sizeRank z.width = ρ

/-- All that is seen of one center at one date belongs to one record. -/
theorem sees.both {P P' : ℕ → Stamp → Prop} (h : p.sees w hw c P s) (h' : p.sees w hw c P' s) :
    p.sees w hw c (fun a z => P a z ∧ P' a z) s := by
  obtain ⟨L,rfl,lo,ok,a⟩ := h
  obtain ⟨M,eq,lo',ok',a'⟩ := h'
  refine ⟨L,rfl,lo,ok,a,?_⟩
  have m : M.m = L.m := Subtype.ext (M.born.mid.trans L.born.mid.symm)
  have e1 : M.age s = L.age s := by unfold Life.age; rw [eq,m]
  have e2 : M.tag s = L.tag s := by unfold Life.tag; rw [eq,m]
  rw [←e1,←e2]; exact a'

theorem sees.weaken {P P' : ℕ → Stamp → Prop} (h : p.sees w hw c P s) (le : ∀ a z, P a z → P' a z) : p.sees w hw c P' s := by
  obtain ⟨L,a,b,d,f⟩ := h
  exact ⟨L,a,b,d,le _ _ f⟩

/-- A call has one size. -/
theorem call.rank_eq (h : p.call w hw κ c l) (h' : p.call w hw κ' c l) : κ = κ' := by
  obtain ⟨_,⟨s,hs,a⟩,_⟩ := h
  obtain ⟨_,⟨s',hs',a'⟩,_⟩ := h'
  obtain rfl : s = s' := by omega
  obtain ⟨_,_,_,_,x,y⟩ := a.both a'
  exact x.2.2.symm.trans y.2.2

/-- What a call shows of the home some time before. -/
theorem call.shown (h : p.call w hw κ c l) : ∃ s : ℕ, s + 9100*p.hi = l ∧ p.sees w hw c (rank κ) s := by
  obtain ⟨_,⟨s,hs,a⟩,_⟩ := h
  exact ⟨s,hs,a.weaken fun _ _ h => h.2.2⟩

end Spot

namespace Life
variable {p : Spot g} {w : Sample (installed g).base} {hw : w ∈ p.waits} {L : Life (p.round w hw)} {t s : Time} {v ρ : ℕ}

/-- The longest stage of a home with ρ digits, in steps. -/
def stage (p : Spot g) (ρ : ℕ) : ℕ := 133*((installed g).plan.R*4^ρ)*p.hi

/-- The call before a stage which is under way. -/
theorem rings (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ p.stop) (ok : L.sound t) (pos : 0 < (L.tag t).start)
    (young : (L.tag t).start < L.age t) :
    ∃ n κ : ℕ, L.b+2 ≤ n ∧ n + 80*((p.hi:ℕ):Time) ≤ t ∧ t ≤ n + (stage p (sizeRank (L.tag t).width):ℕ) ∧ L.age n = (L.tag t).start ∧
      (κ = sizeRank (L.tag t).width ∨ κ+1 = sizeRank (L.tag t).width) ∧ κ = sizeRank (L.tag n).width ∧
      p.call w hw κ L.c (n + delay (installed g).plan p.n) ∧
      ((SelfOrg.start (installed g).plan p.n:Time) ≤ (n + delay (installed g).plan p.n:ℕ) →
        ((n + delay (installed g).plan p.n:ℕ):Time) ≤ byFinish (installed g).plan p.n → ∀ bit,
          Lift21.reading p.n p.tr (installed g).orbit w (bit,L.c,((n + delay (installed g).plan p.n:ℕ):Time)) ∨
            (face (p.round w hw) L.c L.m t).bit = !bit) := by
  have big : 10^30 ≤ (installed g).plan.R := vast' g
  obtain ⟨_,_,f,v,book,tg₀,ph,phs⟩ := L.view seed lo cap ok
  have tg : L.tag t = Stamp.series (installed g).plan.R f (L.age t) := tg₀
  have ph' : Phase (installed g).plan.R (L.age t) (L.tag t) v := by rw [tg₀]; exact ph
  obtain ⟨n,n1,n2,n3,call,ans⟩ := L.asks seed lo cap ok pos young ph'
  have nt : (n:Time) ≤ t := le_self_add.trans n2
  have lon : (↑(L.b+1):Time) ≤ n := Nat.cast_le.mpr (by omega)
  have okn := ok.earlier nt
  have v1 := ph'.pos
  have near' := digits_between ph'.lo ph'.hi v1
  -- the size at the start of the stage
  have tagn : L.tag n = Stamp.series (installed g).plan.R f (L.age n) := book n nt L.m (L.core seed lon (nt.trans cap) okn)
  have wide : (L.tag n).width = v := by
    obtain ⟨o1,o2,o3⟩ := Stamp.opens (R:=(installed g).plan.R) (f:=f) (L.age t)
    rw [tagn,n3]
    rw [←tg] at o1 o2 o3
    obtain ⟨u,q₀⟩ := phs (L.tag t).start o1
    have q : Phase (installed g).plan.R (L.tag t).start (Stamp.series (installed g).plan.R f (L.tag t).start) u := q₀
    have s1 := q.span
    have s2 := ph'.span
    rw [o2,o3] at s1
    have uv : u = v := Nat.eq_of_mul_eq_mul_left (by omega : 0 < (installed g).plan.R) (by omega)
    subst uv
    have Rv : 10^30*u ≤ (installed g).plan.R*u := Nat.mul_le_mul_right u big
    exact q.early (by rw [q.span_gate,o2]; omega)
  refine ⟨n,sizeRank v,n1,n2,?_,n3,by omega,by rw [wide],call,ans⟩
  -- the length of the stage
  have sl := L.slow seed lon nt cap ok
  have w4 : (L.tag t).width < 4^sizeRank (L.tag t).width := sizeRank_le.mp le_rfl
  have en := ph'.before
  have sp := ph'.span
  have r1 : (installed g).plan.R*v ≤ (installed g).plan.R*(L.tag t).width := Nat.mul_le_mul_left _ ph'.lo
  have r1' : (installed g).plan.R*(L.tag t).width ≤ (installed g).plan.R*4^sizeRank (L.tag t).width := Nat.mul_le_mul_left _ w4.le
  have r2 : 10^30*4^sizeRank (L.tag t).width ≤ (installed g).plan.R*4^sizeRank (L.tag t).width := Nat.mul_le_mul_right _ big
  have r3 : 1 ≤ 4^sizeRank (L.tag t).width := Nat.one_le_pow _ _ (by norm_num)
  refine sl.trans (add_le_add_right ?_ _)
  have key : 132*(L.age t-L.age n+2*(L.tag t).width+4)*p.hi ≤ stage p (sizeRank (L.tag t).width) := by
    refine Nat.mul_le_mul_right _ ?_
    rw [n3]
    omega
  change ((132*(L.age t-L.age n+2*(L.tag t).width+4):ℕ):Time)*((p.hi:ℕ):Time) ≤ _
  rw [←Nat.cast_mul]
  exact Nat.cast_le.mpr key

/-- Without a stage under way later than the first the bit is 0. -/
theorem bitFirst (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ p.stop) (ok : L.sound t) (zero : (L.tag t).start = 0)
    (young : 0 < L.age t) : (face (p.round w hw) L.c L.m t).bit = false := by
  have st := L.core seed lo cap ok
  refine firstBit seed L.home cap ⟨st.1,st.2.1⟩ L.zero ?_
  obtain ⟨_,_,f,v,_,tg,ph,_⟩ := L.view seed lo cap ok
  rw [←tg] at ph
  have large : 0 < (installed g).plan.R := lt_of_lt_of_le (by norm_num) (huge g)
  have span := ph.span
  have := ph.before
  -- the record is rolled only at the end of a stage
  by_contra ne
  change (col (p.round w hw).j L.c L.m.val t).core.val.stageStart.val ≠ 0 at ne
  have z : (stamp (col (p.round w hw).j L.c L.m.val t).core.val).start = 0 := zero
  unfold stamp Stamp.roll at z
  split at z
  · change (col (p.round w hw).j L.c L.m.val t).core.val.age.val = 0 at z
    exact young.ne' z
  · exact ne z

end Life
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.firstBit
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.rings
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.bitFirst
