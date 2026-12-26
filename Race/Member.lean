module

public import Race.Turn

/-! §§13.2, 14.23, 15.6, 15.12. The call which ends the growth of a germ, and the calls of a new member. The ages of the new
colony rise only with its own march, since nobody in it has a paid correction. -/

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
variable {g : Goal} {e : Round g} {c x y : ℤ} {d r : Bool} {β : Option Bool} {m n v : ℕ} {t : Time}

section
variable {s : Level} {i : Input (Control.S s)} {z : D s}

theorem wishOf (act : Follows i z) (l : z.kind ≠ .vac) (r : Bool) : z.wish r = wishStep i r := by
  obtain ⟨w,eq⟩ := act.on l
  rw [eq]; unfold put; split <;> rfl

theorem meterOf (z : D s) (h : 0 < (Control.meter z).val) : z.kind = .member ∧ z.syncWait ≠ 0 := by
  by_cases k : z.kind = .member
  · refine ⟨k,fun q => ?_⟩
    rw [show Control.meter z = z.syncWait from ite_eq_left k,q] at h
    exact absurd h (by decide)
  · rw [show Control.meter z = 0 from ite_eq_right k] at h
    exact absurd h (by decide)

/-- A member asks for a member only at a bare side. -/
theorem noWish (act : Follows i z) (l : z.kind ≠ .vac) (r : Bool)
    (h : i.center.2.kind ≠ .member ∨ paired (cells i) r) : z.wish r ≠ .member := by
  rw [wishOf act l]
  intro w
  have a := (wish_member i r).mp w
  rcases h with h|h
  · exact h a.1.2.1
  · exact a.1.1.2.1 h

/-- The new record of a member which does not end its period. -/
theorem memberData (act : Follows i z) (old : i.center.2.kind = .member) (l : z.kind.live) (go : ¬ending i) :
    z.core.val.age = ageOut i ∧ z.core.val.addr = i.center.2.core.val.addr ∧ z.core.val.color = i.center.2.core.val.color ∧
      z.marchWait = marchClock i ∧ z.syncWait = syncClock i := by
  have live : i.center.2.kind.live := by rw [old]; decide
  have h := ((act.survivor live l).2.resolve_right (fun q => go q.1)).2
  obtain ⟨w,eq⟩ := act.on l.1
  have fixed : continuing i (change i) := ⟨live,act.kind ▸ l⟩
  have on : i.center.2.kind = .member ∧ (change i).kind = .member := ⟨old,by rw [h]; exact old⟩
  rw [eq,put_core]
  refine ⟨by rw [h]; rfl,by rw [h]; rfl,by rw [h]; rfl,?_,?_⟩
  · unfold put; split <;> simp only [Control.assembled,ite_eq_left fixed,ite_eq_right go]
  · unfold put; split <;> simp only [Control.assembled] <;> exact ite_eq_left on

/-- The first record of a member. -/
theorem freshData (act : Follows i z) (old : i.center.2.kind = .germ) (l : z.kind.live) (go : ending i) :
    z.kind = .member ∧ z.core.val.age.val = 0 ∧ z.core.val.addr.val = index (cells i).center.toHead ∧
      z.core.val.color = i.center.2.core.val.color ∧ z.marchWait = loaded _ ∧ z.syncWait = 0 := by
  have live : i.center.2.kind.live := by rw [old]; decide
  have h := ((act.survivor live l).2.resolve_left (fun q => q.1 go)).2.2
  obtain ⟨w,eq⟩ := act.on l.1
  have fixed : continuing i (change i) := ⟨live,act.kind ▸ l⟩
  have kind : (change i).kind = .member := by rw [h]; rfl
  refine ⟨act.kind.trans kind,?_⟩
  rw [eq,put_core]
  refine ⟨by rw [h]; rfl,by rw [h]; rfl,by rw [h]; rfl,?_,?_⟩
  · unfold put; split <;> simp only [Control.assembled,ite_eq_left fixed,ite_eq_left go]
  · unfold put
    split <;> simp only [Control.assembled] <;>
      exact (ite_eq_right fun q => Kind.noConfusion (old.symm.trans q.1)).trans
        (ite_eq_right fun q => by rw [kind] at q; exact absurd q.2 (by decide))
end

section
variable (S : Good e c d β x m) (I : within e x) (safe : place e c x) (cap : (m:Time) ≤ byFinish (installed g).plan e.j.n)
  (act : Follows (atCol e.j c (center e.j.s + x) m) (at' e c x v)) (top : (at' e c x m).core.val.age.val = e.j.s.U-1)
include S I safe cap act top

/-- At the last age a germ of the colony becomes a member, unless the member beside it still asks for its place. -/
theorem topCall (rest : 2 ≤ Fourteen.left (at' e c x m).death) (sane : (at' e c x m).core.val.doomed = false)
    (nb : ∀ r, spot e (x+sign r) → Good e c d β (x+sign r) m ∨ Body e c d (x+sign r) m)
    (zero : x = 0 → ∀ r, Good e c d β (x+sign r) m) :
    Fourteen.left (at' e c x m).death ≤ Fourteen.left (at' e c x v).death + 1 ∧
    (Good e c d β x v ∧ (at' e c x v).core.val.age.val = e.j.s.U-1 ∧ (∃ r, Body e c d (x+sign r) m ∧ (at' e c (x+sign r) m).wish (!r) = .member) ∨
     Body e c d x v ∧ (at' e c x v).core.val.age.val = 0 ∧ (at' e c x v).marchWait.val = 132 ∧ ∀ r, (at' e c x v).wish r ≠ .member) := by
  have U := deepU e
  have germ : (atCol e.j c (center e.j.s + x) m).center.2.kind = .germ := S.germ
  have X := I.spot
  have p : p₁ = 132 := rfl
  have drop (l : (at' e c x v).kind.live) : Fourteen.left (at' e c x m).death ≤ Fourteen.left (at' e c x v).death + 1 := by
    have h := (timed act S.live l).2
    change _ ∨ Fourteen.left (at' e c x v).death + 1 = Fourteen.left (at' e c x m).death at h
    have := (Fourteen.range (at' e c x m).death (by decide)).2
    rcases h with h|h
    · rw [h]; omega
    · exact h.ge
  by_cases go : ending (atCol e.j c (center e.j.s + x) m)
  · have idx : index (cells (atCol e.j c (center e.j.s + x) m)).center.toHead = center e.j.s + x := by
      change (at' e c x m).core.val.addr.val % (e.j.s.Q:ℤ) = _
      rw [S.addr]; exact Int.emod_eq_of_lt I.1 I.2
    have calm : ¬terminal (atCol e.j c (center e.j.s + x) m) := by
      rintro (h|h)
      · have : (at' e c x m).core.val.doomed = true := h
        rw [sane] at this; exact Bool.false_ne_true this
      · refine h.2 ?_
        change innerAddr e.j.s (at' e c x m).core.val.addr.val
        rw [S.addr]; exact I
    have on : (at' e c x v).kind = .member := by
      have shape : change (atCol e.j c (center e.j.s + x) m) = living (atCol e.j c (center e.j.s + x) m) := by
        have l : (atCol e.j c (center e.j.s + x) m).center.2.kind.live := S.live
        rw [change,ite_eq_right l.1,ite_eq_right l.2]
      rw [act.kind,shape]
      cases h : timerOut (atCol e.j c (center e.j.s + x) m) with
      | none =>
        by_cases ch : charged (atCol e.j c (center e.j.s + x) m)
        · rw [timerOut,ite_eq_left ch] at h
          have : Fourteen.left (at' e c x m).death = 1 := (Fourteen.last (at' e c x m).death (by decide)).1.mp h
          omega
        · rw [timerOut,ite_eq_right ch] at h; exact absurd h (by simp)
      | some y =>
        rw [living,h]
        dsimp only
        rw [ite_eq_left go,Control.finish,ite_eq_right calm]; rfl
    have l : (at' e c x v).kind.live := by rw [on]; decide
    obtain ⟨_,a,b,k,w,q⟩ := freshData act germ l go
    refine ⟨drop l,.inr ⟨⟨on,b.trans idx,k.trans S.ink,q⟩,a,by rw [w]; rfl,fun r => noWish act l.1 r (.inl (by rw [germ]; decide))⟩⟩
  · have on : (at' e c x v).kind = .germ := (remainKind act S.live rest go).trans germ
    have l : (at' e c x v).kind.live := by rw [on]; decide
    have push : pressure (atCol e.j c (center e.j.s + x) m) := by
      by_contra no
      exact go ⟨top,no,fun ⟨j,k⟩ => Kind.noConfusion (germ.symm.trans k),.inl S.cold,fun k => Kind.noConfusion (germ.symm.trans k),
        fun k => Kind.noConfusion (germ.symm.trans k),fun k => Kind.noConfusion (germ.symm.trans k)⟩
    have who : ∃ r, Body e c d (x+sign r) m ∧ (at' e c (x+sign r) m).wish (!r) = .member := by
      rcases push.2 with ⟨r,o⟩|w
      · refine ⟨r,?_⟩
        have Y := I.next r
        obtain ⟨a,_⟩ := S.see safe cap nb Y
        have k : ((atCol e.j c (center e.j.s + x) m).side r).2.kind = .member := o.1.1
        have w := ((((atCol e.j c (center e.j.s + x) m).side r).2.member_iff (!r)).mp o.2.1).1
        rw [a] at k w
        exact ⟨(nb r Y).resolve_left fun N => Kind.noConfusion (N.germ.symm.trans k),w⟩
      · obtain ⟨D,k⟩ := armWait_arm _ w
        exact Kind.noConfusion (germ.symm.trans k)
    refine ⟨drop l,.inl ⟨S.next safe cap X nb (by omega) act on (fun h => ?_),?_,who⟩⟩
    · obtain ⟨r,B,_⟩ := who
      exact Kind.noConfusion ((zero h r).germ.symm.trans B.member)
    · have age := (marchData act germ on).1
      have := (not_congr (Thirteen.moves (cells (atCol e.j c (center e.j.s + x) m)) (at' e c x m).marchWait)).mpr (fun h => by
        have : (at' e c x m).core.val.age.val < e.j.s.U-1 := h.2.2.1
        omega)
      rw [not_not] at this
      rw [age]
      exact (congrArg (fun z => z.age.val) this).trans top
end
#print axioms topCall

/-- The place of a member beside a cell of the colony. -/
theorem besideIn (B : Body e c d x t) (I : within e x) {b : Cell e.j.s} (legal : Twelve.legal b.toHead) (mem : b.kind = .member)
    (sib : siblings (at' e c x t).core.val b r) : within e (x+sign r) := by
  have lb : 0 ≤ b.addr.val ∧ b.addr.val < e.j.s.Q := by
    unfold Twelve.legal at legal
    rw [show b.toHead.kind = .member from mem] at legal
    exact legal
  have Q0 : (0:ℤ) < e.j.s.Q := by have := (stages e.j.s).1; omega
  unfold within at I ⊢
  rcases sib.2.2.1 with h|h
  · have := h.2.1
    rw [B.addr] at this; omega
  · have k := h.address
    have i1 : index (at' e c x t).core.val.toHead = center e.j.s + x := by
      change (at' e c x t).core.val.addr.val % (e.j.s.Q:ℤ) = _
      rw [B.addr]; exact Int.emod_eq_of_lt I.1 I.2
    have i2 : index b.toHead = b.addr.val := Int.emod_eq_of_lt lb.1 lb.2
    rw [i1,i2] at k; omega

section
variable (B : Body e c d x m) (I : within e x) (safe : place e c x) (cap : (m:Time) ≤ byFinish (installed g).plan e.j.n)
  (act : Follows (atCol e.j c (center e.j.s + x) m) (at' e c x v)) (low : (at' e c x m).core.val.age.val < e.j.s.U-1)
include B I safe cap act low

/-- One call of a member of the new colony. -/
theorem memberCall (rest : 2 ≤ Fourteen.left (at' e c x m).death) (tick : 1 ≤ (at' e c x m).marchWait.val)
    (nb : ∀ r, within e (x+sign r) → Good e c d β (x+sign r) m ∨
      Body e c d (x+sign r) m ∧ siblings (at' e c x m).core.val (at' e c (x+sign r) m).core.val r) :
    Body e c d x v ∧ 1 ≤ (at' e c x v).marchWait.val ∧
      131*(at' e c x v).core.val.age.val + 132 + (at' e c x m).marchWait.val ≤
        131*(at' e c x m).core.val.age.val + 133 + (at' e c x v).marchWait.val ∧
      Fourteen.left (at' e c x m).death ≤ Fourteen.left (at' e c x v).death + 1 ∧
      ((∀ r, within e (x+sign r) → Body e c d (x+sign r) m ∧ siblings (at' e c x m).core.val (at' e c (x+sign r) m).core.val r ∧
        (at' e c (x+sign r) m).core.val.age.val < e.j.s.U-1) → Fourteen.left (at' e c x v).death = 264) ∧
      (∀ r, within e (x+sign r) → siblings (at' e c x m).core.val (at' e c (x+sign r) m).core.val r → (at' e c x v).wish r ≠ .member) := by
  have U := deepU e
  have mem : (atCol e.j c (center e.j.s + x) m).center.2.kind = .member := B.member
  have p : p₁ = 132 := rfl
  have go : ¬ending (atCol e.j c (center e.j.s + x) m) := fun h => by
    have : (at' e c x m).core.val.age.val = e.j.s.U-1 := h.1
    omega
  have on : (at' e c x v).kind = .member := (remainKind act B.live rest go).trans mem
  have l : (at' e c x v).kind.live := by rw [on]; decide
  have see : ∀ r, within e (x+sign r) → ((atCol e.j c (center e.j.s + x) m).side r).2 = at' e c (x+sign r) m ∧
      (atCol e.j c (center e.j.s + x) m).adjacent r = true := by
    intro r Y
    rcases nb r Y with N|⟨N,_⟩
    · exact sees₁ safe cap B.live N.live (B.ink.trans N.ink.symm)
    · exact sees₁ safe cap B.live N.live (B.ink.trans N.ink.symm)
  have idle : ¬Gate.eligible (atCol e.j c (center e.j.s + x) m) (slots (atCol e.j c (center e.j.s + x) m)) := by
    rintro ⟨_,_,_,r,_,h|h⟩
    · obtain ⟨_,disc,fit,_⟩ := h.2.2
      have a1 := fit.that.2
      have a2 := fit.next
      change 0 ≤ ((atCol e.j c (center e.j.s + x) m).side r).2.core.val.addr.val ∧
        ((atCol e.j c (center e.j.s + x) m).side r).2.core.val.addr.val < e.j.s.Q at a1
      change ((atCol e.j c (center e.j.s + x) m).side r).2.core.val.addr.val = (at' e c x m).core.val.addr.val + sign r at a2
      have Y : within e (x+sign r) := by unfold within; rw [B.addr] at a2; omega
      have k : ((atCol e.j c (center e.j.s + x) m).side r).2.kind = .member := fit.that.1
      have a := (see r Y).1
      rw [a] at k
      rcases nb r Y with N|⟨_,sib⟩
      · exact Kind.noConfusion (N.germ.symm.trans k)
      · refine disc.2 ?_
        change consistentTime (at' e c x m).core.val ((atCol e.j c (center e.j.s + x) m).side r).2.core.val
        rw [a]; exact (link_facts _ _ _ sib).1
    · obtain ⟨⟨⟨_,sib⟩,_⟩,_,_,pos⟩ := h
      change siblings (at' e c x m).core.val ((atCol e.j c (center e.j.s + x) m).side r).2.core.val r at sib
      change 0 < (Control.meter ((atCol e.j c (center e.j.s + x) m).side r).2).val at pos
      obtain ⟨k,pos⟩ := meterOf _ pos
      have Y := besideIn B I ((atCol e.j c (center e.j.s + x) m).side r).2.core.property k sib
      rw [(see r Y).1] at k pos
      rcases nb r Y with N|⟨N,_⟩
      · exact Kind.noConfusion (N.germ.symm.trans k)
      · exact pos N.sync
  obtain ⟨age,addr,ink,clock,sync⟩ := memberData act mem l go
  have sync' : (at' e c x v).syncWait = 0 := by
    refine sync.trans ?_
    unfold syncClock Gate.clock Gate.charge
    rw [decide_eq_false idle]; rfl
  have unpaid : ¬permitted (atCol e.j c (center e.j.s + x) m) := fun h => idle h.1
  have still : ¬paidCut (atCol e.j c (center e.j.s + x) m) := fun h => by
    have : (at' e c x m).core.val.age.val = e.j.s.U-1 := h.1
    omega
  rw [march_member _ mem,ite_eq_right still] at clock
  have w1 : (at' e c x m).marchWait.val ≤ 132 := by have := (at' e c x m).marchWait.isLt; omega
  have tk := ticked (at' e c x m).marchWait tick
  have pz : Seventeen.pause = 65 := by decide
  have pa := plus_age (x:=(at' e c x m).core.val) low
  have wait : (at' e c x v).marchWait.val = if (at' e c x m).marchWait.val ≤ 65 ∧ ¬mayMarch (cells (atCol e.j c (center e.j.s + x) m)) then 65
      else if (at' e c x m).marchWait.val = 1 then 132 else (at' e c x m).marchWait.val-1 := by
    rw [clock]
    unfold movement marchStep
    dsimp only
    by_cases h : (at' e c x m).marchWait.val ≤ 65 ∧ ¬mayMarch (cells (atCol e.j c (center e.j.s + x) m))
    · rw [ite_eq_left h]
      exact congrArg Fin.val (ite_eq_left (show 0 < (atCol e.j c (center e.j.s + x) m).center.2.marchWait.val ∧ _ from
        ⟨tick,by rw [pz]; exact h.1,h.2⟩))
    · rw [ite_eq_right h]
      exact (congrArg Fin.val (ite_eq_right fun q => h ⟨by rw [pz] at q; exact q.2.1,q.2.2⟩)).trans tk
  have moved : (at' e c x v).core.val.age.val = (at' e c x m).core.val.age.val ∨
      (at' e c x v).core.val.age.val = (at' e c x m).core.val.age.val+1 ∧ (at' e c x m).marchWait.val = 1 ∧
        mayMarch (cells (atCol e.j c (center e.j.s + x) m)) := by
    rw [age]
    unfold ageOut
    split_ifs with fr
    · left
      unfold rephase
      split_ifs <;> rfl
    · unfold movement marchStep
      dsimp only
      split_ifs with q
      · right; exact ⟨pa.1,(Twelve.fires _).mp q.1,q.2⟩
      · left; rfl
  refine ⟨⟨on,(congrArg Subtype.val addr).trans B.addr,ink.trans B.ink,sync'⟩,?_,?_,?_,?_,?_⟩
  · rw [wait]; split_ifs <;> omega
  · rcases moved with h|⟨h,one,q⟩
    · rw [h,wait]; split_ifs <;> omega
    · rw [h,wait,ite_eq_right (fun k => k.2 q),ite_eq_left one]; omega
  · have h := (timed act B.live l).2
    change _ ∨ Fourteen.left (at' e c x v).death + 1 = Fourteen.left (at' e c x m).death at h
    have := (Fourteen.range (at' e c x m).death (by decide)).2
    rcases h with h|h
    · rw [h]; omega
    · exact h.ge
  · intro all
    refine (timed act B.live l).1 (Stage.covered_call mem fun r => ?_)
    by_cases Y : within e (x+sign r)
    · right
      obtain ⟨N,sib,young⟩ := all r Y
      obtain ⟨a,b⟩ := see r Y
      refine ⟨⟨b,?_⟩,by rw [a]; exact N.member,?_⟩
      · change siblings (at' e c x m).core.val ((atCol e.j c (center e.j.s + x) m).side r).2.core.val r
        rw [a]; exact sib
      · change Thirteen.common (at' e c x m).core.val ((atCol e.j c (center e.j.s + x) m).side r).2.core.val
        rw [a]
        rcases (link_facts _ _ _ sib).1 with h|h
        · exact h
        · have U' : ((installed g).lev e.j.n).U = e.j.s.U := rfl
          simp only [straddle,cutPair] at h
          omega
    · left
      change index (at' e c x m).core.val.toHead = endAddr e.j.s r
      have i1 : index (at' e c x m).core.val.toHead = center e.j.s + x := by
        change (at' e c x m).core.val.addr.val % (e.j.s.Q:ℤ) = _
        rw [B.addr]; exact Int.emod_eq_of_lt I.1 I.2
      rw [i1]
      unfold within at I Y
      unfold endAddr
      cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at Y ⊢ <;> omega
  · intro r Y sib
    obtain ⟨a,b⟩ := see r Y
    refine noWish act l.1 r (.inr ⟨b,?_⟩)
    change siblings (at' e c x m).core.val ((atCol e.j c (center e.j.s + x) m).side r).2.core.val r
    rw [a]; exact sib
end
#print axioms memberCall

/-- A new member and the germ beside it at the last age are joined over the cut. -/
theorem cutJoint (B : Body e c d x t) (I : within e x) (N : Good e c d β (x+sign r) t) (J : within e (x+sign r))
    (far : x.natAbs+1 = (x+sign r).natAbs) (a : (at' e c x t).core.val.age.val = 0) (b : (at' e c (x+sign r) t).core.val.age.val = e.j.s.U-1) :
    siblings (at' e c x t).core.val (at' e c (x+sign r) t).core.val r := by
  have U := deepU e
  have i1 : index (at' e c x t).core.val.toHead = center e.j.s + x := by
    change (at' e c x t).core.val.addr.val % (e.j.s.Q:ℤ) = _
    rw [B.addr]; exact Int.emod_eq_of_lt I.1 I.2
  have i2 : index (at' e c (x+sign r) t).core.val.toHead = center e.j.s + (x+sign r) := by
    change (at' e c (x+sign r) t).core.val.addr.val % (e.j.s.Q:ℤ) = _
    rw [N.addr]; exact Int.emod_eq_of_lt J.1 J.2
  refine ⟨B.live,N.live,.inr ⟨by rw [i1,i2]; ring,.inl ⟨?_,a,b⟩,?_,?_⟩,B.ink.trans N.ink.symm,fun h => Kind.noConfusion (B.member.symm.trans h)⟩
  · unfold Thirteen.ahead
    rw [distAt B.addr,distAt N.addr]; omega
  · exact fun h => Kind.noConfusion (B.member.symm.trans h.1)
  · intro h
    have : (at' e c (x+sign r) t).core.val.age.val = 0 := h.2.2.1
    omega

/-- Two next members at the age 0 are joined. -/
theorem freshJoint (B : Body e c d x t) (N : Body e c d (x+sign r) t) (a : (at' e c x t).core.val.age.val = 0)
    (b : (at' e c (x+sign r) t).core.val.age.val = 0) : siblings (at' e c x t).core.val (at' e c (x+sign r) t).core.val r := by
  have off {k : Kind} (h : k = .member) : ¬along k := by rw [h]; exact member_off_arm
  refine ⟨B.live,N.live,.inl ⟨?_,by rw [B.addr,N.addr]; ring,?_,?_,?_⟩,B.ink.trans N.ink.symm,fun h => Kind.noConfusion (B.member.symm.trans h)⟩
  · unfold Thirteen.common Thirteen.ahead Thirteen.layer
    rw [distAt B.addr,distAt N.addr,a,b]
    rcases sideways x r with ⟨_,_,f⟩|⟨_,_,f⟩ <;> omega
  · exact iff_of_false (fun h => Kind.noConfusion (B.member.symm.trans h)) fun h => Kind.noConfusion (N.member.symm.trans h)
  · exact ⟨fun _ h => Kind.noConfusion (N.member.symm.trans h),fun h => (off B.member h).elim⟩
  · exact ⟨fun _ h => Kind.noConfusion (B.member.symm.trans h),fun h => (off N.member h).elim⟩
#print axioms cutJoint
#print axioms freshJoint

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
