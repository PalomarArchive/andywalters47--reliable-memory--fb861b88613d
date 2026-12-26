module

public import Race.Anew
public import Gacs.Paper.Time19.PressureSurface

/-! §§14.3, 21.9. A lost cell had stood for many calls. So its arm was complete down to the center for that time, and
all cells on the way had a record of the arm. That is the cut home of `Cut`. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r q : Bool} {a b t u v w T : Time}

/-- A cell which is lost at its next commitment has stood for six calls and more. -/
theorem seasoned (seed : Seeded) (guard : coreGuard (installed g).plan e.j.n e.x (body e.j c i.val)) (cap : t ≤ e.stop)
    (on : here e c i t) (exit : timerOut (atCol e.j c i.val t) = none) :
    ∃ a, a + 6*e.j.s.high = t ∧ ∀ s ∈ Set.Icc a t, here e c i s := by
  have space := guard.home
  let a : Time := t - 6*e.j.s.high
  have early : a ≤ t := tsub_le_self
  have at' : t ≤ a + 6*e.j.s.high := le_tsub_add
  rcases stretch (seed g e.j) space cap on early with all|⟨u,v,av,vt,_,uv,_,was,step,tail⟩
  · by_cases small : t < 6*e.j.s.high
    · have zero : a = 0 := tsub_eq_zero_of_le small.le
      exact (never0 (seed g e.j) space (zero ▸ all a ⟨le_rfl,early⟩)).elim
    exact ⟨a,tsub_add_cancel_of_le (not_lt.mp small),all⟩
  exfalso
  have lat : (e.j.data (body e.j c i.val) u).kind = .latent := by
    by_contra no
    by_cases vac : (e.j.data (body e.j c i.val) u).kind = .vac
    · exact step.vacant vac (by rw [(tail v ⟨le_rfl,vt⟩).1]; decide)
    · exact was (noMembers seed g e _ guard u ((uv.le.trans vt).trans cap) ⟨vac,no⟩)
  have born := (latentBoth step lat (tail v ⟨le_rfl,vt⟩).1).1
  let P (n : ℕ) (d : D e.j.s) := d.kind = .germ ∧ 2*p₁ ≤ Fourteen.left d.death + n
  have run : e.j.fundedAt (body e.j c i.val) v t P := by
    apply Stage.pay_calls P vt _ ⟨(tail v ⟨le_rfl,vt⟩).1,?_⟩
      (fun _ _ h => h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro w newer prior _ u _ _ _ step n _ h
      have germ := (tail w ⟨newer.le,prior⟩).1
      have pay := Fourteen.charged (by decide) (step.served
        (show (e.j.data (body e.j c i.val) u).kind.live by rw [h.1]; decide) (by rw [germ]; decide))
      exact ⟨germ,by have := h.2; change Fourteen.left (e.j.data (body e.j c i.val) u).death ≤
        Fourteen.left (e.j.data (body e.j c i.val) w).death + 1 at pay; omega⟩
    · exact fun _ _ k' => dayGuard e.waiting.1 space (((k'.trans cap).trans e.time).trans le_self_add)
    · rw [born]; decide
  obtain ⟨n,spent,h,_⟩ := run
  have ratio : 2*e.j.M.P.upper ≤ 3*e.j.M.P.lower := (limits e.j.s).2.2.2.2
  have pos : 0 < e.j.M.P.lower := (limits e.j.s).2.2.1
  have calls : n ≤ 10 := by
    rw [←Nat.cast_le (α:=Time)]
    refine le_of_mul_le_mul_right ?_ pos
    change t ≤ a + 6*e.j.M.P.upper at at'
    rify at av spent at' ratio pos ⊢
    linarith
  have last := (timerDue exit).2
  change Fourteen.left (e.j.data (body e.j c i.val) t).death = 1 at last
  have := h.2
  rw [last] at this
  simp only [show p₁ = 132 by rfl] at this
  omega

/-- The next cell of the arm is read as such. -/
theorem seesNext (space : inner (installed g).plan e.j.n e.x (body e.j c k.val)) (cap : t ≤ e.stop)
    (on : here e c k t) (there : here e c l t) (pos : l.val = k.val + sign r)
    (hue : (col e.j c k.val t).core.val.color = (col e.j c l.val t).core.val.color) :
    alignedGerm (atCol e.j c k.val t) r ∧ ((atCol e.j c k.val t).side r).2 = col e.j c l.val t := by
  have old : e.j.present (body e.j c k.val) t := ((installed g).present _ _).mpr
    (on.1.trans_ne (by decide : Kind.germ ≠ .vac))
  have live : (e.j.data (donor e.j (body e.j c k.val) r) t).kind.live := by
    rw [donorBody,←pos,there.1]; decide
  have seen := livePort_raw e.waiting.1 space ((cap.trans e.time).trans le_self_add) (r:=r) live old
  have side : ((atCol e.j c k.val t).side r).2 = col e.j c l.val t := by
    have := seen.1
    rw [donorBody,←pos] at this
    exact this
  refine ⟨⟨seen.2 ?_,?_,?_⟩,side⟩
  · refine ((installed g).fits_iff e.j.n old ?_).mpr (.inr ?_)
    · rw [donorBody,←pos]
      exact ((installed g).present _ _).mpr (there.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · rw [donorBody,←pos]; exact hue
  · rw [side]; exact there.1
  · change ((atCol e.j c k.val t).side r).2.core.val.addr.val = (col e.j c k.val t).core.val.addr.val + sign r
    rw [side]
    exact there.2.trans (pos.trans (congrArg (·+sign r) on.2.symm))

/-- When a cell and the next one of its arm have stood for four calls, the cell is capped. -/
theorem pairCapped (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (span : a + 4*e.j.s.high ≤ t)
    (pos : l.val = k.val + sign r)
    (both : ∀ s ∈ Set.Icc a t, here e c k s ∧ here e c l s ∧
      (col e.j c k.val s).core.val.color = (col e.j c l.val s).core.val.color) : capped e c k r t := by
  have one (t : Time) (cap : t ≤ e.stop) (span : a + 2*e.j.s.high ≤ t)
      (both : ∀ s ∈ Set.Icc a t, here e c k s ∧ here e c l s ∧
        (col e.j c k.val s).core.val.color = (col e.j c l.val s).core.val.color) :
      ∃ u, u ≤ t ∧ t ≤ u + 2*e.j.s.high ∧ Follows (atCol e.j c k.val u) (col e.j c k.val t) ∧
        (col e.j c k.val t).ends r ≠ (col e.j c k.val t).core.val.addr := by
    have low : a ≤ t := le_self_add.trans span
    have on := (both t ⟨low,le_rfl⟩).1
    obtain ⟨u,v,_,lag,vt,up,_,_,step,soon⟩ := lastCall (seed g e.j) (home k).inside cap on.1
    change Follows (atCol e.j c k.val u) (col e.j c k.val t) at step
    have near' : t ≤ u + 2*e.j.s.high := by
      refine (soon.trans (add_le_add_left up.le _)).trans_eq ?_
      ring
    have au : a ≤ u := le_of_add_le_add_right (span.trans near')
    have ut : u ≤ t := (le_self_add.trans lag).trans vt
    obtain ⟨was,there,hue⟩ := both u ⟨au,ut⟩
    obtain ⟨seen,side⟩ := seesNext (home k).inside (ut.trans cap) was there pos hue
    refine ⟨u,ut,near',step,?_⟩
    obtain ⟨addr,_,_⟩ := captured step was.1 on.1
    rw [addr,(readout step was.1 on.1).1]
    have good := strictStage seed g e _ (home.roomy l) u (ut.trans cap) there.1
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
  have four : a + 4*e.j.s.high = a + 2*e.j.s.high + 2*e.j.s.high := by ring
  obtain ⟨u,ut,late,step,far⟩ := one t cap (le_self_add.trans (four.symm.trans_le span)) both
  refine ⟨far,fun wish => ?_⟩
  have on := (both t ⟨le_self_add.trans span,le_rfl⟩).1
  obtain ⟨_,_,_,_,_,_,_,_,_,own,_⟩ := step.germWants on.1 r wish
  have au : a + 2*e.j.s.high ≤ u := le_of_add_le_add_right ((four.symm.trans_le span).trans late)
  obtain ⟨_,_,_,_,no⟩ := one u (ut.trans cap) au fun s h => both s ⟨h.1,h.2.trans ut⟩
  exact no own

theorem hereGrid (h : here e c i t) (eq : ⌊u⌋₊ = ⌊t⌋₊) : here e c i u := by
  refine (markedAt.grid e _ _ _).mpr ?_
  rw [eq]
  exact (markedAt.grid e _ _ _).mp h

theorem sameGrid (y : ℤ) (eq : ⌊u⌋₊ = ⌊t⌋₊) : e.j.h y u = e.j.h y t := by
  have a : e.j.h y u = e.j.h y ⌊u⌋₊ := Nineteen.grid (installed g).qread e.j.w e.j.n y u
  have b : e.j.h y t = e.j.h y ⌊t⌋₊ := Nineteen.grid (installed g).qread e.j.w e.j.n y t
  rw [a,b,eq]

/-- In a whole home all cells from the center to a standing one stand, in one color. -/
theorem filled (seed : Seeded) (cap : t ≤ e.stop) (clear : steady e c t) (st : stands e c i t) (arm : onArm r i)
    (side : onArm r k) (near' : dist e.j k ≤ dist e.j i) : stands e c k t := by
  have ok := ordered seed cap clear
  obtain ⟨z,label,core,_⟩ := centerAge seed cap clear (ok.paired _ le_rfl) st
  by_cases a : k = i
  · rwa [a]
  by_cases b : k = z
  · rwa [b]
  have a : k.val ≠ i.val := fun h => a (Subtype.ext h)
  have b : k.val ≠ z.val := fun h => b (Subtype.ext h)
  have within : interiorAddr i.val z.val k.val := by
    unfold interiorAddr
    unfold dist at near'
    unfold onArm at arm side
    cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm side <;> omega
  obtain ⟨m,st,p⟩ := ok.inside seed st core within
  obtain rfl : m = k := Subtype.ext p
  exact st

theorem oneHue (seed : Seeded) (cap : t ≤ e.stop) (clear : steady e c t) (st : stands e c l t)
    (side : onArm r k) (pos : l.val = k.val + sign r) :
    (col e.j c k.val t).core.val.color = (col e.j c l.val t).core.val.color := by
  obtain ⟨arm,far⟩ := next_arm pos side
  have off : l.val ≠ center e.j.s := by unfold dist at far; omega
  obtain ⟨z,q,face,place,_,hue⟩ := lineage seed g e c t cap clear l st off
  have eq : center ((installed g).lev e.j.n) = center e.j.s := rfl
  obtain rfl : z = k := by
    apply Subtype.ext
    unfold outward at face
    rw [st.addr] at face
    unfold onArm at arm
    cases r <;> cases q <;> simp [sign] at face place pos arm ⊢ <;> omega
  exact hue.symm

/-- A cell whose timer has run out is taken away. -/
theorem takenAway {s : Level} {v : Input (Control.S s)} {d : D s} (step : Follows v d) (old : v.center.2.kind = .germ)
    (exit : timerOut v = none) : d.kind = .latent := by
  rw [step.kind,change,ite_eq_right (fun h => Kind.noConfusion (old.symm.trans h)),
    ite_eq_right (fun h => Kind.noConfusion (old.symm.trans h)),living,exit]; rfl

/-- A home which is steady up to a date is steady until the next one. -/
theorem steady.until {n : ℕ} (clear : steady e c n) (before : u < (↑(n+1):Time)) : steady e c u := by
  have low : ⌊u⌋₊ ≤ n := Nat.lt_succ_iff.mp ((Nat.floor_lt zero_le).mpr before)
  have back (t : Time) (h : t ≤ u) : (⌊t⌋₊:Time) ≤ n := Nat.cast_le.mpr ((Nat.floor_mono h).trans low)
  intro i t tu st
  have st' : stands e c i (⌊t⌋₊:Time) := by
    have h := hereGrid (u:=(⌊t⌋₊:Time)) ⟨st.1,st.2.1⟩ (Nat.floor_natCast _)
    exact ⟨h.1,h.2,Nat.cast_le.mpr (Nat.le_floor st.2.2)⟩
  obtain ⟨space,no⟩ := clear i _ (back t tu) st'
  refine ⟨space,?_⟩
  rintro ⟨k,q,lo,hi,last,rest⟩
  exact no ⟨k,q,lo,hi,Nat.cast_le.mpr ((Nat.le_floor last).trans low),rest⟩

/-- A cell which stands for the round and was there without a break before has counted for the round all along. -/
theorem countedBack (on : ∀ s ∈ Set.Icc a t, here e c i s) (st : stands e c i t) :
    ∀ s ∈ Set.Icc a t, stands e c i s := by
  have early : (onset e c i:Time) ≤ a ∨ (onset e c i:Time) = 0 := by
    by_contra! no
    obtain ⟨late,pos⟩ := no
    have there := on _ ⟨late.le,st.2.2⟩
    unfold onset at there pos
    split_ifs at there pos with root
    · have born : e.born ≠ 0 := by
        intro zero
        apply pos
        rw [zero]
        unfold wave
        simp
      subst root
      exact (e.fresh born).off i there
    · exact pos Nat.cast_zero
  intro s hs
  refine ⟨(on s hs).1,(on s hs).2,?_⟩
  rcases early with h|h
  · exact h.trans hs.1
  · rw [h]; exact zero_le

/-- §21.9. The first loss of a home, at distance d on side r, leaves a cut home. -/
theorem StartLoss.cuts {n : ℕ} (s : StartLoss e c i t n) (seed : Seeded) (home : housed e c)
    (cap : (↑(n+1):Time) ≤ e.stop) (arm : onArm r i) :
    ∃ a, a + 2*e.j.s.high ≤ (↑(n+1):Time) ∧ (∀ s, a ≤ s → s < (↑(n+1):Time) → stands e c i s) ∧
      Cut e c r (dist e.j i) a (↑(n+1)) := by
  have capT := s.before.le.trans cap
  obtain ⟨z,span,all⟩ := seasoned seed (home.roomy i) capT s.old.mark s.exit
  have all := countedBack all s.old
  have zt : z ≤ t := le_self_add.trans span.le
  have clear (u : Time) (h : u < (↑(n+1):Time)) : steady e c u := s.first.until h
  -- the lost cell stands up to the date of its loss
  have still (u : Time) (lo : z ≤ u) (hi : u < (↑(n+1):Time)) : stands e c i u := by
    rcases le_total u t with ut|tu
    · exact all u ⟨lo,ut⟩
    · exact (clear u hi).stay seed (hi.le.trans cap) s.old tu le_rfl
  have six : z + 6*e.j.s.high = z + 4*e.j.s.high + 2*e.j.s.high := by ring
  have room : z + 4*e.j.s.high + 2*e.j.s.high ≤ (↑(n+1):Time) := (six.symm.trans span).le.trans s.before.le
  -- before that date all nearer cells of the arm are capped
  have prior (u : Time) (lo : z + 4*e.j.s.high ≤ u) (hi : u < (↑(n+1):Time)) (k : Address e.j.s)
      (side : onArm r k) (near' : dist e.j k < dist e.j i) : here e c k u ∧ capped e c k r u := by
    have next : ∃ l : Address e.j.s, l.val = k.val + sign r := by
      have hi := i.property
      have hk := k.property
      rw [Set.mem_Ico] at hi hk
      refine ⟨⟨k.val+sign r,?_⟩,rfl⟩
      rw [Set.mem_Ico]
      unfold dist at near'
      unfold onArm at arm side
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at arm side ⊢ <;> omega
    obtain ⟨l,pos⟩ := next
    obtain ⟨armL,far⟩ := next_arm pos side
    have pair (w : Time) (hw : w ∈ Set.Icc z u) : stands e c k w ∧ stands e c l w := by
      have wT := hw.2.trans_lt hi
      have st := still w hw.1 wT
      exact ⟨filled seed (wT.le.trans cap) (clear w wT) st arm side near'.le,
        filled seed (wT.le.trans cap) (clear w wT) st arm armL (by omega)⟩
    refine ⟨(pair u ⟨le_self_add.trans lo,le_rfl⟩).1.mark,
      pairCapped seed home (hi.le.trans cap) lo pos fun w hw => ?_⟩
    have wT := hw.2.trans_lt hi
    obtain ⟨p,q⟩ := pair w hw
    exact ⟨p.mark,q.mark,oneHue seed (wT.le.trans cap) (clear w wT) q side pos⟩
  refine ⟨z+4*e.j.s.high,room,fun u lo hi => still u (le_self_add.trans lo) hi,?_,?_,?_⟩
  · refine le_trans (add_le_add_right ?_ _) room
    exact le_mul_of_one_le_left' (by norm_num)
  · intro u hu k side near' on
    rcases lt_or_eq_of_le hu.2 with before|rfl
    · exact (prior u hu.1 before k side near').2
    obtain ⟨u,v,_,lag,vt,up,_,_,step,soon⟩ := lastCall (seed g e.j) (home k).inside cap on.1
    have H : (0:Time) < e.j.s.low/4 := by
      have : 0 < e.j.s.low := e.j.M.P.pos
      positivity
    have uv : u < v := (lt_add_of_pos_right _ H).trans_le lag
    have late : z + 4*e.j.s.high ≤ u := by
      refine le_of_add_le_add_right (room.trans ((soon.trans (add_le_add_left up.le _)).trans_eq ?_))
      ring
    obtain ⟨was,cap'⟩ := prior u late (uv.trans_le vt) k side near'
    exact cap'.call seed home ((uv.le.trans vt).trans cap) was step on
  · intro k side same on
    obtain rfl : k = i := by
      apply Subtype.ext
      unfold dist at same
      unfold onArm at arm side
      cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm side <;> omega
    exact Kind.noConfusion (on.1.symm.trans (takenAway s.step s.old.1 s.exit))

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.seasoned
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.pairCapped
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.StartLoss.cuts
