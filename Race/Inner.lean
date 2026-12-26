module

public import Race.Support

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l : Address e.j.s} {r q : Bool} {a b t u v w : Time}

theorem inward.unique (h : inward i k r) (d : inward i l q) : l = k ∧ q = r := by
  obtain ⟨p,m⟩ := h
  obtain ⟨p',m'⟩ := d
  unfold dist at m m'
  have : q = r := by
    cases q <;> cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at p p' ⊢ <;> omega
  subst this
  exact ⟨Subtype.ext (p'.trans p.symm),rfl⟩

/-- A cell at distance d is at least 3R d/20 ages old, in any home whose place is in the known region. -/
theorem hereOld (seed : Seeded) (room : roomy e c) (cap : t ≤ e.stop) (on : here e c i t) :
    3*(e.j.s.plan.R*dist e.j i) ≤ 20*(col e.j c i.val t).core.val.age.val := by
  suffices ∀ n, ∀ t : Time, ⌊t⌋₊ = n → t ≤ e.stop → here e c i t →
      3*(e.j.s.plan.R*dist e.j i) ≤ 20*(col e.j c i.val t).core.val.age.val from this _ t rfl cap on
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date cap on
    obtain ⟨u,less,lag,_,step⟩ := priorHere (seed g e.j) (room i) cap (by rw [on.1]; decide)
    have before : u ≤ t := le_self_add.trans lag
    by_cases was : (e.j.data (body e.j c i.val) u).kind = .germ
    · have addr := (captured step was on.1).1
      have old := ih _ (date ▸ less) u rfl (before.trans cap) ⟨was,(congrArg Subtype.val addr).symm.trans on.2⟩
      have older : (col e.j c i.val u).core.val.age.val ≤ (col e.j c i.val t).core.val.age.val := by
        change (e.j.data (body e.j c i.val) u).core.val.age.val ≤ (e.j.data (body e.j c i.val) t).core.val.age.val
        rw [(readout step was on.1).2.1]; exact advances (i:=sight e.j (body e.j c i.val) u) was
      omega
    rcases madeBy seed room cap on before step was with ⟨mid,_⟩|⟨k,r,inw,there,wish,age⟩
    · have : dist e.j i = 0 := by unfold dist; omega
      rw [this]; simp
    have due := (wishDue seed (room k) (before.trans cap) there.1 wish).1
    have far : (centerDist (e.j.data (body e.j c k.val) u).sprout.toCell).toNat = dist e.j k := by
      change (|(e.j.data (body e.j c k.val) u).core.val.addr.val - center e.j.s|).toNat = _
      rw [there.2]
      unfold dist
      exact congrArg Int.toNat (Int.abs_eq_natAbs _)
    rw [far,inw.2] at due
    rw [age]
    exact due

theorem hereLate (seed : Seeded) (room : roomy e c) (cap : t ≤ e.stop) (on : here e c i t) (off : dist e.j i ≠ 0) :
    0 < (col e.j c i.val t).core.val.age.val := by
  have old := hereOld seed room cap on
  have : 0 < e.j.s.plan.R*dist e.j i := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (huge g)) (Nat.pos_of_ne_zero off)
  omega

theorem hereYoung (seed : Seeded) (space : near (installed g).plan e.j.n e.x (body e.j c i.val)) (cap : t ≤ e.stop)
    (on : here e c i t) : (col e.j c i.val t).core.val.age.val < e.j.s.compute :=
  beforeCompute g e (seed g e.j) (room1024 e) _ space t cap on.1

/-- An aligned germ in sight is the next cell of the same home. -/
theorem seenBeside (on : here e c i t) (h : alignedGerm (atCol e.j c i.val t) r) :
    ∃ k : Address e.j.s, k.val = i.val + sign r ∧ here e c k t ∧
      ((atCol e.j c i.val t).side r).2 = col e.j c k.val t := by
  have place : ((atCol e.j c i.val t).side r).2.core.val.addr.val = i.val + sign r :=
    h.2.2.trans (congrArg (·+sign r) on.2)
  have side := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=t) h.1 place
  refine ⟨((atCol e.j c i.val t).side r).2.core.val.addr,place,⟨?_,?_⟩,side.symm⟩
  · change (col e.j c _ t).kind = .germ
    rw [side]; exact h.2.1
  · change (col e.j c _ t).core.val.addr.val = _
    rw [side]

theorem never0 (init : e.j.startBirth) {y p : ℤ} (space : inner (installed g).plan e.j.n e.x y)
    (h : markedAt e y p 0) : False := by
  obtain ⟨u,v,less,_,small,_⟩ := lastCall init space zero_le h.1
  have := Nat.floor_mono small
  rw [Nat.floor_zero] at this
  omega

/-- The time within which a cell without its support is gone. -/
def slack (s : Level) : Time := drain s + 2*s.high

/-- §13.3. The inner neighbour of a standing cell was there within one timer before. -/
theorem supported (seed : Seeded) (room : roomy e c) (space : near (installed g).plan e.j.n e.x (body e.j c i.val))
    (cap : t ≤ e.stop) (on : here e c i t) (inw : inward i k r) :
    ∃ w ≤ t, t ≤ w + slack e.j.s ∧ here e c k w := by
  by_contra! none
  have total : slack e.j.s = drain e.j.s + e.j.s.high + e.j.s.high := by unfold slack; ring
  let a : Time := t - (drain e.j.s + e.j.s.high)
  have at' : t ≤ a + (drain e.j.s + e.j.s.high) := le_tsub_add
  have early : a ≤ t := tsub_le_self
  rcases stretch (seed g e.j) (room i).home cap on early with all|⟨u,v,av,vt,_,uv,up,was,step,tail⟩
  · by_cases small : t < drain e.j.s + e.j.s.high
    · have zero : a = 0 := tsub_eq_zero_of_le small.le
      exact never0 (seed g e.j) (room i).home (zero ▸ all a ⟨le_rfl,early⟩)
    have exact' : a + (drain e.j.s + e.j.s.high) = t := tsub_add_cancel_of_le (not_lt.mp small)
    obtain ⟨z,hz,no⟩ := drained (a:=a) (b:=t) e.waiting.1 (room i).home ((cap.trans e.time).trans le_self_add)
      ((add_le_add_right le_self_add _).trans exact'.le) (fun u au ut _ => by
        have st : here e c i u := all u ⟨au.le,ut.le⟩
        have capU := ut.le.trans cap
        have young := hereYoung seed space capU st
        have late := hereLate seed room capU st inw.off
        have ages := stages e.j.s
        have label : (col e.j c i.val u).core.val.addr.val = i.val := st.2
        refine ⟨lone_charged (r:=r) st.1 ?_ ?_ late ?_ ?_,fun k => ?_⟩
        · change ¬outward (col e.j c i.val u).core.val r
          unfold outward
          rw [label]
          obtain ⟨p,m⟩ := inw
          unfold dist at m
          have eq : center ((installed g).lev e.j.n) = center e.j.s := rfl
          cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at p ⊢ <;> omega
        · change (col e.j c i.val u).core.val.addr.val ≠ _
          rw [label]
          have := inw.off
          unfold dist at this
          have eq : center ((installed g).lev e.j.n) = center e.j.s := rfl
          omega
        · change (col e.j c i.val u).core.val.age.val < e.j.s.U-1
          omega
        · intro seen
          obtain ⟨l,pos,there,_⟩ := seenBeside st seen
          obtain rfl : l = k := Subtype.ext (pos.trans inw.1.symm)
          refine none u ut.le ?_ there
          rw [total]
          refine at'.trans ?_
          rw [←add_assoc,←add_assoc,←add_assoc]
          exact (add_le_add_left (add_le_add_left au.le _) _).trans le_self_add
        · have top : (col e.j c i.val u).core.val.age.val = e.j.s.U-1 := k
          omega)
    exact no (all z hz).1
  · have born : here e c i v := tail v ⟨le_rfl,vt⟩
    rcases madeBy seed room (vt.trans cap) born uv.le step was with ⟨mid,_⟩|⟨l,q,h,there,_⟩
    · exact inw.off (by unfold dist; omega)
    obtain ⟨rfl,rfl⟩ := inw.unique h
    refine none u (uv.le.trans vt) ?_ there
    rw [total]
    refine at'.trans ?_
    calc a + (drain e.j.s + e.j.s.high) ≤ (u + e.j.s.high) + (drain e.j.s + e.j.s.high) :=
          add_le_add_left (av.trans up).le _
      _ = _ := by ring

/-- There is a next cell toward the center from every other cell. -/
theorem inwardOf (off : dist e.j i ≠ 0) : ∃ k r, inward i k r := by
  have lo := i.property
  have ages := stages e.j.s
  unfold dist at off
  have mid : center e.j.s ∈ Set.Ico (-2*(e.j.s.Q:ℤ)) (3*(e.j.s.Q:ℤ)) := by
    unfold center; rw [Set.mem_Ico]; omega
  rw [Set.mem_Ico] at mid lo
  rcases lt_or_gt_of_ne (show i.val ≠ center e.j.s by omega) with h|h
  · refine ⟨⟨i.val+1,by rw [Set.mem_Ico]; omega⟩,true,by simp [sign],?_⟩
    unfold dist; dsimp only; omega
  · refine ⟨⟨i.val-1,by rw [Set.mem_Ico]; omega⟩,false,by simp [sign]; ring,?_⟩
    unfold dist; dsimp only; omega

/-- The place of the home lies in the window. -/
def housed (e : Round g) (c : ℤ) := ∀ i : Address e.j.s, near (installed g).plan e.j.n e.x (body e.j c i.val)

theorem housed.roomy (h : housed e c) : roomy e c := fun i => nearGuard (h i)

/-- §21.9. When a cell at distance d stands, its center stood at most d timers before. -/
theorem rooted (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (on : here e c i t) :
    ∃ w ≤ t, t ≤ w + (dist e.j i:Time)*slack e.j.s ∧ ∃ k : Address e.j.s, k.val = center e.j.s ∧ here e c k w := by
  suffices ∀ n, ∀ (i : Address e.j.s) (t : Time), dist e.j i = n → t ≤ e.stop → here e c i t →
      ∃ w ≤ t, t ≤ w + (n:Time)*slack e.j.s ∧ ∃ k : Address e.j.s, k.val = center e.j.s ∧ here e c k w from
    this _ i t rfl cap on
  intro n
  induction n with
  | zero =>
    intro i t d _ on
    exact ⟨t,le_rfl,le_self_add,i,by unfold dist at d; omega,on⟩
  | succ n ih =>
    intro i t d cap on
    obtain ⟨k,r,inw⟩ := inwardOf (i:=i) (e:=e) (by omega)
    obtain ⟨w,wt,late,there⟩ := supported seed home.roomy (home i) cap on inw
    obtain ⟨v,vw,later,mid⟩ := ih k w (by have := inw.2; omega) (wt.trans cap) there
    refine ⟨v,vw.trans wt,late.trans ?_,mid⟩
    calc w + slack e.j.s ≤ v + (n:Time)*slack e.j.s + slack e.j.s := add_le_add_left later _
      _ = _ := by push_cast; ring

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.supported
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.rooted
