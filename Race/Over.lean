module

public import Race.Close

/-! §§15.6, 21.11. A home which is whole with its full size for one call before its stop ends in a contradiction with the
pending round: it grows to its last age, turns into a colony, and gives the arrival. -/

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
namespace Ripe
variable {g : Goal} {e : Round g} {c x : ℤ} {d : Bool} {β : Option Bool} {p n N m v : ℕ} {G : ℕ → Prop} {β₁ β₀ : Bool}

/-- What a call of a cell of the whole home keeps. -/
theorem Known.keeps (K : Known e c G m) (X : spot e x) (act : Follows (atCol e.j c (center e.j.s + x) m) (at' e c x v))
    (on : (at' e c x v).kind = .germ) : (at' e c x v).core.val.addr.val = center e.j.s + x ∧
      (at' e c x v).core.val.color = (at' e c x m).core.val.color ∧ (at' e c x v).core.val.size.val = 5*e.j.s.Q ∧
      (∀ r, ((at' e c x v).ends r).val = germEnd e.j.s r) ∧ (at' e c x v).core.val.frozen.val = 0 := by
  have M := K.shape
  refine ⟨(congrArg Subtype.val (captured act (M.germ x X) on).1).trans (M.addr x X),act.live_hue (M.live X) (on.trans_ne (by decide)),?_,fun r => ?_,
    thaw_old act (M.live X) (by rw [show (atCol e.j c (center e.j.s + x) m).center.2.kind = .germ from M.germ x X]; decide)⟩
  · rw [(readout act (M.germ x X) on).2.2.1]
    unfold sizeStep
    dsimp only
    split_ifs
    · exact fullReport _ fun r => M.ends x r X
    · exact M.size x X
  · rw [(readout act (M.germ x X) on).1]
    unfold endsStep
    dsimp only
    split_ifs with al
    · have Y := (K.aligned X (r:=r)).mp al.2
      rw [(K.sees X Y).1]; exact M.ends _ r Y
    · exact M.ends x r X

/-- A stage so young that no growth is due in it stays so. -/
theorem lateNext (old : settled none (at' e c x m).core.val) (late : (at' e c x m).core.val.age.val = e.j.s.U-2) (germ : (at' e c x m).kind = .germ)
    (_size : (at' e c x m).core.val.size.val = 5*e.j.s.Q)
    (act : Follows (atCol e.j c (center e.j.s + x) m) (at' e c x v)) (on : (at' e c x v).kind = .germ) : settled none (at' e c x v).core.val := by
  obtain ⟨_,t1,t2⟩ := captured act germ on
  change (at' e c x v).core.val.stageStart = (stageUpdate (at' e c x m).core.val).stageStart at t1
  change (at' e c x v).core.val.stageEnd = (stageUpdate (at' e c x m).core.val).stageEnd at t2
  have old : _ ∨ _ := old
  refine (?_ : _ ∨ _)
  have U' : ((installed g).lev e.j.n).U = e.j.s.U := rfl
  by_cases turn : (at' e c x m).core.val.age.val = (at' e c x m).core.val.stageEnd.val
  · left
    rw [t1,(Fourteen.duration (at' e c x m).core.val germ turn).1,←turn]
    have : 400000000*e.j.s.Q ≤ e.j.s.plan.R*e.j.s.Q := Nat.mul_le_mul_right _ (huge g)
    have eq : (e.j.s).plan.R*(5*e.j.s.Q) = 5*(e.j.s.plan.R*e.j.s.Q) := by ring
    have eq' : ((installed g).lev e.j.n).plan.R*(5*((installed g).lev e.j.n).Q) = 5*(e.j.s.plan.R*e.j.s.Q) := eq
    have := (stages e.j.s).1
    rw [eq']; omega
  · left
    have : stageUpdate (at' e c x m).core.val = (at' e c x m).core.val := ite_eq_right fun h => turn h.2
    rw [t1,this]
    exact old.resolve_right fun h => turn h.symm

/-- **No start in a pending round.** -/
theorem Start.over (S : Start e c G p β₁ β₀) (seed : Seeded) (soon : ((p+hi e.j:ℕ):Time) ≤ e.stop) (paid : 2*e.j.s.high ≤ e.stop)
    (wide : 160000000000000000 ≤ e.j.s.Q) : False := by
  have pos := hiPos e
  have q := (stages e.j.s).1
  have U := deepU e
  have u : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale; ring
  have k : 1024*scale e.j.s ≤ e.j.s.compute := by
    rw [Level.compute,mul_assoc e.j.s.plan.K,mul_assoc e.j.s.plan.K]
    exact Nat.mul_le_mul_right _ (room1024 e)
  have sc : 400000000*e.j.s.Q ≤ scale e.j.s := by
    have p : 1 ≤ e.j.s.next.P := (Eleven.lengths e.j.s.plan (e.j.s.n+1)).2.2.1
    exact Nat.mul_le_mul_right _ ((huge g).trans (Nat.le_mul_of_pos_right _ p))
  have hh : e.j.s.high = ((hi e.j:ℕ):Time) := rfl
  obtain ⟨n,n1,n2,F,flat,w0,ends,bits⟩ := S.ends seed
  have calls : ripeCalls e.j.s + 3000*e.j.s.Q = duskCalls e.j.s := by unfold ripeCalls duskCalls; omega
  have dusk' : ((n+7*(e.j.s.Q+1)*hi e.j:ℕ):Time) ≤ dusk e := by
    have a : n+7*(e.j.s.Q+1)*hi e.j ≤ p+duskCalls e.j.s*hi e.j := by
      have : ripeCalls e.j.s*hi e.j + 7*(e.j.s.Q+1)*hi e.j ≤ duskCalls e.j.s*hi e.j := by
        rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine (Nat.cast_le.mpr a).trans ?_
    unfold dusk
    rw [Nat.cast_add,Nat.cast_mul]
    exact add_le_add_left S.before _
  have capN : (n:Time) ≤ dusk e := (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans dusk'
  have fine : ((n+(7*(e.j.s.Q+1)+900000000001)*hi e.j:ℕ):Time) ≤ byFinish (installed g).plan e.j.n := by
    refine le_trans (le_of_eq ?_) ((add_le_add_left dusk' (900000000001*e.j.s.high)).trans (duskBudget e).1)
    rw [hh]; push_cast; ring
  have ok := F.ok seed S.home S.before capN
  have Sn := F.shape n (by omega) le_rfl
  have age : ∀ x, spot e x → (at' e c x n).core.val.age.val = e.j.s.U-2 := fun x X => (ends x X).1
  -- the home is young at `stop`
  have f1 : p+hi e.j ≤ ⌊e.stop⌋₊ := Nat.le_floor soon
  have f0 : (⌊e.stop⌋₊:Time) ≤ e.stop := Nat.floor_le zero_le
  have young : ∀ v : ℕ, p ≤ v → v ≤ n → (v:Time) ≤ e.stop → (at' e c 0 v).core.val.age.val < e.j.s.compute := fun v a b l =>
    beforeCompute g e (seed g e.j) (room1024 e) _ (homeNear S.home (spot0 e)) v l ((F.shape v a b).germ 0 (spot0 e))
  have before : ⌊e.stop⌋₊ < n := by
    by_contra! l
    have := young n (by omega) le_rfl ((Nat.cast_le.mpr l).trans f0)
    have := age 0 (spot0 e)
    omega
  obtain ⟨k',k1,k2⟩ := Row.climb ok (fun u a b => (flat u a b).1) (spot0 e) f1 n before.le le_rfl
  have a1 := young _ (by omega) before.le f0
  change (at' e c 0 n).core.val.age.val ≤ (at' e c 0 ⌊e.stop⌋₊).core.val.age.val + k' at k1
  rw [age 0 (spot0 e)] at k1
  have many : 3000*e.j.s.Q+4 ≤ k' := by omega
  obtain ⟨w,_,w2,_,w4⟩ := k2.resolve_left (by omega)
  change ⌊e.stop⌋₊ + (k'-1)*⌈e.j.s.low⌉₊ ≤ w at w4
  have r := ratio e
  have b1 : (3000*e.j.s.Q+3)*⌈e.j.s.low⌉₊ ≤ (k'-1)*⌈e.j.s.low⌉₊ := Nat.mul_le_mul_right _ (by omega)
  have b2 : (1000*e.j.s.Q+1)*(2*hi e.j) ≤ (1000*e.j.s.Q+1)*(3*⌈e.j.s.low⌉₊) := Nat.mul_le_mul_left _ r
  have b3 : (1000*e.j.s.Q+1)*(2*hi e.j) = 2000*e.j.s.Q*hi e.j + 2*hi e.j := by ring
  have b4 : (1000*e.j.s.Q+1)*(3*⌈e.j.s.low⌉₊) = (3000*e.j.s.Q+3)*⌈e.j.s.low⌉₊ := by ring
  have away : ⌊e.stop⌋₊ + 1 + 2000*e.j.s.Q*hi e.j ≤ n := by omega
  have two : 2*hi e.j ≤ 2000*e.j.s.Q*hi e.j := Nat.mul_le_mul_right _ (by omega)
  -- the last toss is far, or it is so near that no growth follows
  obtain ⟨β,some',none'⟩ : ∃ β : Option Bool, (∀ b, β = some b → ∀ v, p+hi e.j ≤ v → n ≤ v+hi e.j → v ≤ n → ∀ x, spot e x → (at' e c x v).core.val.dominant = b) ∧
      ∀ x, spot e x → settled β (at' e c x n).core.val := by
    by_cases far : ∀ a, G a → a ≤ e.j.s.U-2 → a+(9*e.j.s.Q+4) ≤ e.j.s.U-2
    · obtain ⟨b,h⟩ := bits far
      exact ⟨some b,fun b' eq => by obtain rfl := Option.some.inj eq; exact h,fun x X => h n n1 (by omega) le_rfl x X⟩
    · push Not at far
      obtain ⟨a,a1,a2,a3⟩ := far
      refine ⟨none,fun _ h => by simp at h,fun x X => ?_⟩
      obtain ⟨s1,s2,_,s4⟩ := F.stage x n X (by omega) le_rfl
      have A := age x X
      refine (?_ : _ ∨ _)
      by_cases same : (at' e c x n).core.val.stageEnd.val = (at' e c x n).core.val.age.val
      · exact .inr same
      left
      have w := S.wide a _ a1 s2 (by omega)
      have : 400000000*e.j.s.Q ≤ e.j.s.plan.R*e.j.s.Q := Nat.mul_le_mul_right _ (huge g)
      have eq : (e.j.s).plan.R*(5*e.j.s.Q) = 5*(e.j.s.plan.R*e.j.s.Q) := by ring
      have eq' : ((installed g).lev e.j.n).plan.R*(5*((installed g).lev e.j.n).Q) = 5*(e.j.s.plan.R*e.j.s.Q) := eq
      have U' : ((installed g).lev e.j.n).U = e.j.s.U := rfl
      rw [eq']; omega
  obtain ⟨d,hd⟩ : ∃ d, d = (at' e c 0 n).core.val.color := ⟨_,rfl⟩
  have start : ∀ x, spot e x → Good e c d β x n := fun x X =>
    ⟨Sn.germ x X,Sn.addr x X,(Sn.ink x 0 X (spot0 e)).trans hd.symm,Sn.size x X,fun r => Sn.ends x r X,Sn.cold x X,none' x X⟩
  refine never (E := (⟨seed,S.home,S.before,n1,F.shape,start,fun x X z => ⟨start x X,(ends x X).1,(ends x X).2.1 z,?_⟩,?_,⟨(ends 0 (spot0 e)).1,w0,?_⟩,
    fun m a b eq => ?_,fine,dusk',by exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _,wide,paid,?_⟩ : Eve e c d β p n _)) rfl
  · exact (by omega : 255 ≤ 256).trans (ends x X).2.2
  · intro x m v X z pm mn near' same cap act
    have fm : (m:Time) ≤ byFinish (installed g).plan e.j.n := (Nat.cast_le.mpr mn.le).trans ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans fine)
    have K : Known e c G m := ⟨F.shape m pm mn.le,(flat m pm mn.le).1,fun _ X => homeSafe S.home X,fm⟩
    have gm := (F.shape m pm mn.le).germ x X
    have am : (at' e c x m).core.val.age.val = e.j.s.U-2 := by rw [same]; exact age x X
    have wm : (at' e c x m).marchWait.val = 2 := by rw [same]; exact (ends x X).2.1 z
    have tm : 256 ≤ Fourteen.left (at' e c x m).death := by rw [same]; exact (ends x X).2.2
    have on : (at' e c x v).kind = .germ := standStep act gm (fun h => by
      have : (at' e c x m).core.val.age.val = e.j.s.U-1 := h
      omega) ((by omega : 2 ≤ 256).trans tm)
    have A := K.act X (F.ports seed S.home S.before capN X pm mn.le) (F.young seed S.home S.before capN X pm mn.le) act on
      (fun _ h => by change (at' e c x m).marchWait.val = 1 at h; omega) (fun h => absurd h z)
    obtain ⟨a1,a2,a3,a4,a5⟩ := K.keeps X act on
    have old : settled β (at' e c x m).core.val := by rw [same]; exact none' x X
    refine ⟨⟨on,a1,a2.trans (by rw [same]; exact (start x X).ink),a3,a4,a5,?_⟩,?_,(A.peak am).2.2 wm |>.1 z,?_⟩
    · cases β with
      | none => exact lateNext old am gm ((F.shape m pm mn.le).size x X) act on
      | some b =>
        have Y := ok.inner x X z
        exact (A.bit z).trans (some' b rfl m (by omega) (by omega) mn.le _ Y)
    · have := A.age
      change (at' e c x v).core.val.age.val = (at' e c x m).core.val.age.val ∨ (at' e c x v).core.val.age.val = _ + 1 ∧ _ ∧ _ ∧
        (at' e c x m).core.val.age.val < e.j.s.U-2 ∧ _ at this
      omega
    · have := A.drop
      change Fourteen.left (at' e c x v).death = 264 ∨ Fourteen.left (at' e c x v).death + 1 = Fourteen.left (at' e c x m).death at this
      omega
  · exact (by omega : 255 ≤ 256).trans (ends 0 (spot0 e)).2.2
  · refine F.last 0 m (spot0 e) a b ?_ ?_
    · change (at' e c 0 m).core.val.age.val = _
      rw [eq]; exact age 0 (spot0 e)
    · change (at' e c 0 m).marchWait.val = _
      rw [eq]; exact w0
  · refine le_trans (add_le_add_left (Nat.lt_floor_add_one e.stop).le _) ?_
    exact_mod_cast away

#print axioms Start.over

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
