module

public import Race.Inner

/-! §21.9 as corrected. A home which has lost a cell of its arm decays wholly. The cells between the center and
the hole have a record that their arm went on, so they post no order there and nothing fills the hole. The cell beside
the hole is charged on every call and is gone after one timer, then the next one, down to the center. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l : Address e.j.s} {r q : Bool} {a b t u v w T : Time} {n : ℕ}

/-- k is the center or lies on side r of it. -/
def onArm (r : Bool) (k : Address e.j.s) := if r then center e.j.s ≤ k.val else k.val ≤ center e.j.s

theorem inward.arm (h : inward i k q) (on : onArm r i) : (!q) = r ∧ onArm r k := by
  obtain ⟨p,m⟩ := h
  unfold dist at m
  unfold onArm at on ⊢
  cases r <;> cases q <;> simp [sign] at p on ⊢ <;> omega

theorem next_arm (h : l.val = k.val + sign r) (on : onArm r k) : onArm r l ∧ dist e.j l = dist e.j k + 1 := by
  unfold dist
  unfold onArm at on ⊢
  cases r <;> simp [sign] at h on ⊢ <;> omega

/-- The record says that the arm goes on beyond the cell, and the cell posts no order there. -/
def capped (e : Round g) (c : ℤ) (k : Address e.j.s) (r : Bool) (t : Time) :=
  (col e.j c k.val t).ends r ≠ (col e.j c k.val t).core.val.addr ∧ (col e.j c k.val t).sprout.wish r ≠ .germ

/-- One call of a standing cell whose arm goes on leaves the record of that. -/
theorem beyond_call (seed : Seeded) (home : roomy e c) (cap : u ≤ e.stop) (was : here e c k u)
    (h : (col e.j c k.val u).ends r ≠ (col e.j c k.val u).core.val.addr)
    (step : Follows (atCol e.j c k.val u) (col e.j c k.val t)) (on : (col e.j c k.val t).kind = .germ) :
    (col e.j c k.val t).ends r ≠ (col e.j c k.val t).core.val.addr := by
  obtain ⟨addr,_,_⟩ := captured step was.1 on
  rw [addr,(readout step was.1 on).1]
  by_cases seen : alignedGerm (atCol e.j c k.val u) r
  · obtain ⟨l,pos,there,side⟩ := seenBeside was seen
    have good := strictStage seed g e _ (home l) u cap there.1
    have new : endsStep (atCol e.j c k.val u) r = (col e.j c l.val u).ends r := by
      rw [←side]
      exact ite_eq_left ⟨was.1,seen.1,seen.2.1,seen.2.2⟩
    rw [new]
    intro same
    have same : ((col e.j c l.val u).ends r).val = k.val := (congrArg Subtype.val same).trans was.2
    have low := good.2.2.2.1
    have high := good.2.2.2.2
    have label : (col e.j c l.val u).core.val.addr.val = l.val := there.2
    change (col e.j c l.val u).core.val.addr.val ≤ _ at high
    change ((col e.j c l.val u).ends false).val ≤ (col e.j c l.val u).core.val.addr.val at low
    change _ ≤ ((col e.j c l.val u).ends true).val at high
    rw [label] at low high
    cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at pos <;> omega
  · have new : endsStep (atCol e.j c k.val u) r = (col e.j c k.val u).ends r :=
      ite_eq_right fun h => seen ⟨h.2.1,h.2.2.1,h.2.2.2⟩
    rw [new]
    exact h

/-- One call of a capped cell which stands leaves it capped. -/
theorem capped.call (seed : Seeded) (home : housed e c) (cap : u ≤ e.stop) (was : here e c k u) (h : capped e c k r u)
    (step : Follows (atCol e.j c k.val u) (col e.j c k.val t)) (on : here e c k t) : capped e c k r t := by
  refine ⟨beyond_call seed home.roomy cap was h.1 step on.1,fun wish => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,own,_⟩ := step.germWants on.1 r wish
  exact h.1 own

/-- While a cell stands, its record that the arm goes on is kept. -/
theorem beyond_kept (seed : Seeded) (home : roomy e c) (cap : b ≤ e.stop) (early : a ≤ b)
    (stay : ∀ s ∈ Set.Icc a b, here e c k s)
    (h : (col e.j c k.val a).ends r ≠ (col e.j c k.val a).core.val.addr) :
    (col e.j c k.val b).ends r ≠ (col e.j c k.val b).core.val.addr := by
  let y := body e.j c k.val
  let P (_ : ℕ) (d : D e.j.s) := (d.kind = .germ ∧ d.core.val.addr.val = k.val) ∧ d.ends r ≠ d.core.val.addr
  have run : e.j.fundedAt y a b P := by
    apply Stage.pay_calls_from P early _ ⟨stay a ⟨le_rfl,early⟩,h⟩
      (fun _ _ h => h.1.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro w newer prior _ u before _ _ step _ n _ h
      have on := stay w ⟨newer.le,prior⟩
      exact ⟨on,beyond_call seed home ((before.le.trans prior).trans cap) h.1 h.2 step on.1⟩
    · exact fun _ _ k' => dayGuard e.waiting.1 (home k).home (((k'.trans cap).trans e.time).trans le_self_add)
  obtain ⟨_,_,h,_⟩ := run
  exact h.2

theorem capped.same (h : capped e c k r u) (eq : e.j.h (body e.j c k.val) t = e.j.h (body e.j c k.val) u) :
    capped e c k r t := by
  unfold capped col Stage.data at *
  rwa [eq]

/-- The cut home: all cells of side r nearer than n are capped, and the cell at distance n is gone. -/
structure Cut (e : Round g) (c : ℤ) (r : Bool) (n : ℕ) (a T : Time) : Prop where
  room : a + e.j.s.high ≤ T
  prior : ∀ t ∈ Set.Icc a T, ∀ k : Address e.j.s, onArm r k → dist e.j k < n → here e c k t → capped e c k r t
  gone : ∀ k : Address e.j.s, onArm r k → dist e.j k = n → ¬here e c k T

/-- While its center stands, no cell of a cut home is made on that side, up to the hole. -/
theorem Cut.stays (h : Cut e c r n a T) (seed : Seeded) (home : housed e c) (cap : b ≤ e.stop)
    (core : ∀ t ∈ Set.Icc a b, ∀ k : Address e.j.s, dist e.j k = 0 → here e c k t) :
    ∀ t ∈ Set.Icc a b, (∀ k : Address e.j.s, onArm r k → dist e.j k < n → here e c k t → capped e c k r t) ∧
      (T ≤ t → ∀ k : Address e.j.s, onArm r k → dist e.j k = n → ¬here e c k t) := by
  suffices ∀ m, ∀ t : Time, ⌊t⌋₊ = m → t ∈ Set.Icc a b →
      (∀ k : Address e.j.s, onArm r k → dist e.j k < n → here e c k t → capped e c k r t) ∧
      (T ≤ t → ∀ k : Address e.j.s, onArm r k → dist e.j k = n → ¬here e c k t) from
    fun t ht => this _ t rfl ht
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t date ht
    have capT := ht.2.trans cap
    refine ⟨fun k side near on => ?_,fun late k side far on => ?_⟩
    · by_cases early : t ≤ T
      · exact h.prior t ⟨ht.1,early⟩ k side near on
      obtain ⟨u,v,less,lag,vt,up,after,_,step,_⟩ := lastCall (seed g e.j) (home k).inside capT on.1
      by_cases old : v ≤ T
      · have eq := after T ⟨old,(not_le.mp early).le⟩
        exact (h.prior T ⟨le_self_add.trans h.room,le_rfl⟩ k side near (on.same eq)).same eq.symm
      have au : a ≤ u := le_of_add_le_add_right (h.room.trans ((not_le.mp old).trans up).le)
      have ut : u ≤ t := (le_self_add.trans lag).trans vt
      have before := ih _ (date ▸ less.trans_le (Nat.floor_mono vt)) u rfl ⟨au,ut.trans ht.2⟩
      by_cases was : (col e.j c k.val u).kind = .germ
      · have prev : here e c k u := ⟨was,(congrArg Subtype.val (captured step was on.1).1).symm.trans on.2⟩
        exact (before.1 k side near prev).call seed home (ut.trans capT) prev step on
      rcases madeBy seed home.roomy capT on ut step was with ⟨mid,_⟩|⟨l,q,inw,there,wish,_⟩
      · exact (was (core u ⟨au,ut.trans ht.2⟩ k (by unfold dist; omega)).1).elim
      obtain ⟨way,arm⟩ := inw.arm side
      rw [way] at wish
      exact ((before.1 l arm (by have := inw.2; omega) there).2 wish).elim
    · rcases stretch (seed g e.j) (home k).inside capT on late with all|⟨u,v,av,vt,less,uv,up,was,step,tail⟩
      · exact h.gone k side far (all T ⟨le_rfl,late⟩)
      have au : a ≤ u := le_of_add_le_add_right (h.room.trans (av.trans up).le)
      have before := ih _ (date ▸ less.trans_le (Nat.floor_mono vt)) u rfl ⟨au,(uv.le.trans vt).trans ht.2⟩
      rcases madeBy seed home.roomy (vt.trans capT) (tail v ⟨le_rfl,vt⟩) uv.le step was with ⟨mid,_⟩|⟨l,q,inw,there,wish,_⟩
      · exact was (core u ⟨au,(uv.le.trans vt).trans ht.2⟩ k (by unfold dist; omega)).1
      obtain ⟨way,arm⟩ := inw.arm side
      rw [way] at wish
      exact (before.1 l arm (by have := inw.2; omega) there).2 wish

/-- §21.9. The center of a cut home is gone within one timer for each cell up to the hole. -/
theorem Cut.collapse (h : Cut e c r n a T) (seed : Seeded) (home : housed e c) (cap : b ≤ e.stop)
    (core : ∀ t ∈ Set.Icc a b, ∀ k : Address e.j.s, dist e.j k = 0 → here e c k t)
    (late : ∀ t ∈ Set.Icc T b, ∀ k : Address e.j.s, dist e.j k = 0 → 0 < (col e.j c k.val t).core.val.age.val) :
    b < T + (n:Time)*drain e.j.s := by
  have aT : a ≤ T := le_self_add.trans h.room
  have stays := h.stays seed home cap core
  have fall : ∀ m ≤ n, ∀ k : Address e.j.s, onArm r k → dist e.j k + m = n →
      ∀ t, T + (m:Time)*drain e.j.s ≤ t → t ≤ b → ¬here e c k t := by
    intro m
    induction m with
    | zero =>
      intro _ k side far t Tt tb
      rw [Nat.cast_zero,zero_mul,add_zero] at Tt
      exact (stays t ⟨aT.trans Tt,tb⟩).2 Tt k side (by omega)
    | succ m ih =>
      intro mn k side far t Tt tb on
      have split : T + ((m+1:ℕ):Time)*drain e.j.s = T + (m:Time)*drain e.j.s + drain e.j.s := by push_cast; ring
      rw [split] at Tt
      have from' : T + (m:Time)*drain e.j.s ≤ t := le_self_add.trans Tt
      have capT := tb.trans cap
      rcases stretch (seed g e.j) (home k).inside capT on from' with all|⟨u,v,av,vt,less,uv,up,was,step,tail⟩
      · obtain ⟨z,hz,no⟩ := drained e.waiting.1 (home k).inside ((capT.trans e.time).trans le_self_add) Tt
          fun u au ut _ => by
            have st : here e c k u := all u ⟨au.le,ut.le⟩
            have Tu : T ≤ u := le_self_add.trans au.le
            have hu : u ∈ Set.Icc a b := ⟨aT.trans Tu,ut.le.trans tb⟩
            have young := hereYoung seed (home k) (ut.le.trans capT) st
            have ages := stages e.j.s
            have ready := (Gap15.affordable (s:=e.j.s) (huge g)).fit
            have aged : 0 < (col e.j c k.val u).core.val.age.val := by
              by_cases mid : dist e.j k = 0
              · exact late u ⟨Tu,hu.2⟩ k mid
              · exact hereLate seed home.roomy (ut.le.trans capT) st mid
            refine ⟨severed_charged (q:=r) ⟨st.1,?_,((stays u hu).1 k side (by omega) st).1,fun seen => ?_⟩ aged,
              fun top => ?_⟩
            · change (col e.j c k.val u).core.val.age.val < Gap15.stopAt e.j.s
              omega
            · obtain ⟨l,pos,there,_⟩ := seenBeside st seen
              obtain ⟨arm,out⟩ := next_arm pos side
              exact ih (by omega) l arm (by omega) u au.le hu.2 there
            · have top : (col e.j c k.val u).core.val.age.val = e.j.s.U-1 := top
              omega
        exact no (all z hz).1
      · have Tv : T < v := lt_of_le_of_lt le_self_add av
        have au : a ≤ u := le_of_add_le_add_right (h.room.trans (Tv.trans up).le)
        have hu : u ∈ Set.Icc a b := ⟨au,(uv.le.trans vt).trans tb⟩
        rcases madeBy seed home.roomy (vt.trans capT) (tail v ⟨le_rfl,vt⟩) uv.le step was with ⟨mid,_⟩|⟨l,q,inw,there,wish,_⟩
        · exact was (core u hu k (by unfold dist; omega)).1
        obtain ⟨way,arm⟩ := inw.arm side
        rw [way] at wish
        exact ((stays u hu).1 l arm (by have := inw.2; omega) there).2 wish
  by_contra! over
  have ages := stages e.j.s
  let m : Address e.j.s := ⟨center e.j.s,by unfold center; rw [Set.mem_Ico]; omega⟩
  have mid : dist e.j m = 0 := by simp [dist,m]
  exact fall n le_rfl m (by unfold onArm; cases r <;> simp [m]) (by omega) b over le_rfl
    (core b ⟨aT.trans (le_self_add.trans over),le_rfl⟩ m mid)

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Cut.collapse
