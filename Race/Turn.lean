module

public import Race.Finish

/-! §§13.2, 15.6, 15.12. The calls by which a whole home turns into a colony. A germ at the last age but one waits for the next cell
toward the center. When that cell is a member, the germ ends its wait, takes the last age, and finishes. A new member keeps its
place, its color and an empty correction clock. -/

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

/-- With `some b` the bit is b. With `none` the stage is so young that no growth is due in it. -/
def settled (β : Option Bool) {s : Level} (x : Cell s) : Prop :=
  match β with
  | some b => x.dominant = b
  | none => s.U ≤ x.stageStart.val + s.plan.R*(5*s.Q)/10 ∨ x.stageEnd.val = x.age.val

theorem settled.agree {s : Level} {x y : Cell s} (hx : ∀ b, β = some b → x.dominant = b) (hy : settled β y) (sx : x.size.val = 5*s.Q)
    (sy : y.size.val = 5*s.Q) : gAgree x y := by
  intro _ _ _ gy
  refine ⟨Fin.ext (sx.trans sy.symm),?_⟩
  cases β with
  | some b => exact Eq.trans (b:=b) (hx b rfl) (Eq.symm hy)
  | none =>
    exfalso
    have := y.age.isLt
    obtain ⟨a,b⟩ := gy
    rw [sy] at a
    rcases hy with h|h <;> omega

theorem settled.known {s : Level} {x : Cell s} (h : settled β x) : ∀ b, β = some b → x.dominant = b := by
  rintro b rfl; exact h

/-- A germ of the home in its place, with the common color and the full size, and with a settled bit. -/
structure Good (e : Round g) (c : ℤ) (d : Bool) (β : Option Bool) (x : ℤ) (t : Time) : Prop where
  germ : (at' e c x t).kind = .germ
  addr : (at' e c x t).core.val.addr.val = center e.j.s + x
  ink : (at' e c x t).core.val.color = d
  size : (at' e c x t).core.val.size.val = 5*e.j.s.Q
  ends : ∀ r, ((at' e c x t).ends r).val = germEnd e.j.s r
  cold : (at' e c x t).core.val.frozen.val = 0
  bit : settled β (at' e c x t).core.val

/-- A member in its place, with an empty correction clock. -/
structure Body (e : Round g) (c : ℤ) (d : Bool) (x : ℤ) (t : Time) : Prop where
  member : (at' e c x t).kind = .member
  addr : (at' e c x t).core.val.addr.val = center e.j.s + x
  ink : (at' e c x t).core.val.color = d
  sync : (at' e c x t).syncWait = 0

/-- The place belongs to the colony. -/
def within (e : Round g) (x : ℤ) : Prop := 0 ≤ center e.j.s + x ∧ center e.j.s + x < e.j.s.Q

theorem within.spot (I : within e x) : spot e x := by
  unfold within at I; unfold Ripe.spot; rw [Set.mem_Ico]; omega

theorem within.next (I : within e x) (r : Bool) : Ripe.spot e (x+sign r) := by
  have := (stages e.j.s).1
  unfold within at I; unfold Ripe.spot; rw [Set.mem_Ico]
  cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem pairs' {s : Level} {a b : Cell s} (ga : a.kind = .germ) (gb : b.kind = .germ) (place : b.addr.val = a.addr.val + sign r) (ink : a.color = b.color)
    (ag : gAgree a b) (time : Thirteen.common a b) : siblings a b r := by
  refine ⟨by rw [ga]; decide,by rw [gb]; decide,.inl ⟨time,place,iff_of_true ga gb,?_,?_⟩,ink,ag⟩
  · exact ⟨fun h => Kind.noConfusion (ga.symm.trans h),fun h => (germ_off_arm (ga ▸ h)).elim⟩
  · exact ⟨fun h => Kind.noConfusion (gb.symm.trans h),fun h => (germ_off_arm (gb ▸ h)).elim⟩

theorem Good.live (S : Good e c d β x t) : (at' e c x t).kind.live := by rw [S.germ]; decide
theorem Body.live (S : Body e c d x t) : (at' e c x t).kind.live := by rw [S.member]; decide

abbrev place (e : Round g) (c x : ℤ) : Prop := inner (installed g).plan e.j.n e.x (body e.j c (center e.j.s + x))

/-- A live next cell of the same color is in sight. -/
theorem sees₁ (safe : place e c x) (cap : t ≤ byFinish (installed g).plan e.j.n) (lx : (at' e c x t).kind.live)
    (ly : (at' e c (x+sign r) t).kind.live) (ink : (at' e c x t).core.val.color = (at' e c (x+sign r) t).core.val.color) :
    ((atCol e.j c (center e.j.s + x) t).side r).2 = at' e c (x+sign r) t ∧ (atCol e.j c (center e.j.s + x) t).adjacent r = true := by
  have there : e.j.data (donor e.j (body e.j c (center e.j.s + x)) r) t = at' e c (x+sign r) t := by
    unfold at' col; rw [donorBody,add_assoc]
  obtain ⟨side,link⟩ := livePort_raw (r:=r) e.waiting.1 safe (cap.trans le_self_add) (by rw [there]; exact ly)
    (((installed g).present _ _).mpr lx.1)
  refine ⟨side.trans there,link ((installed g).fits_ink e.j.n ?_)⟩
  change (at' e c x t).core.val.color = (e.j.data (donor e.j (body e.j c (center e.j.s + x)) r) t).core.val.color
  rw [there]; exact ink

/-- The timer of a survivor. -/
theorem timed {s : Level} {i : Input (Control.S s)} {z : D s} (act : Follows i z) (l : i.center.2.kind.live) (k : z.kind.live) :
    (¬charged i → Fourteen.left z.death = 264) ∧ (Fourteen.left z.death = 264 ∨ Fourteen.left z.death + 1 = Fourteen.left i.center.2.death) := by
  have h := (act.survivor l k).1
  have free : ¬charged i → Fourteen.left z.death = 264 := fun ch => by
    rw [timerOut,ite_eq_right ch] at h
    rw [←Option.some.inj h]; decide
  refine ⟨free,?_⟩
  by_cases ch : charged i
  · right
    rw [timerOut,ite_eq_left ch] at h
    exact (Fourteen.drops _ (by decide) h).symm
  · exact .inl (free ch)

/-- A live cell which has calls left and does not end its period keeps its kind. -/
theorem remainKind {s : Level} {i : Input (Control.S s)} {z : D s} (act : Follows i z) (l : i.center.2.kind.live)
    (rest : 2 ≤ Fourteen.left i.center.2.death) (go : ¬ending i) : z.kind = i.center.2.kind := by
  have shape : change i = living i := by rw [change,ite_eq_right l.1,ite_eq_right l.2]
  rw [act.kind,shape]
  cases h : timerOut i with
  | none =>
    by_cases ch : charged i
    · rw [timerOut,ite_eq_left ch] at h
      have := (Fourteen.last i.center.2.death (by decide)).1.mp h; omega
    · rw [timerOut,ite_eq_right ch] at h; exact absurd h (by simp)
  | some y =>
    have : living i = proceed i y := by rw [living,h]; exact ite_eq_right go
    rw [this]; rfl

section
variable (S : Good e c d β x m) (safe : place e c x) (cap : (m:Time) ≤ byFinish (installed g).plan e.j.n) (X : spot e x)
  (nb : ∀ r, spot e (x+sign r) → Good e c d β (x+sign r) m ∨ Body e c d (x+sign r) m)
include S safe cap nb

theorem Good.see (Y : spot e (x+sign r)) : ((atCol e.j c (center e.j.s + x) m).side r).2 = at' e c (x+sign r) m ∧
    (atCol e.j c (center e.j.s + x) m).adjacent r = true := by
  rcases nb r Y with N|N
  · exact sees₁ safe cap S.live N.live (S.ink.trans N.ink.symm)
  · exact sees₁ safe cap S.live N.live (S.ink.trans N.ink.symm)

include X
/-- Each aligned germ is a cell of the home. -/
theorem Good.aligned (h : alignedGerm (atCol e.j c (center e.j.s + x) m) r) :
    spot e (x+sign r) ∧ Good e c d β (x+sign r) m ∧ ((atCol e.j c (center e.j.s + x) m).side r).2 = at' e c (x+sign r) m := by
  have Y : spot e (x+sign r) := by
    by_contra Y
    refine noAddr X Y _ (h.2.2.trans ?_)
    change (at' e c x m).core.val.addr.val + _ = _
    rw [S.addr]
  obtain ⟨a,b⟩ := S.see safe cap nb Y
  refine ⟨Y,(nb r Y).resolve_right fun N => ?_,a⟩
  have := h.2.1
  rw [a] at this
  exact Kind.noConfusion (this.symm.trans N.member)

/-- A germ which stays a germ keeps what the home shares. -/
theorem Good.next (late : e.j.s.U-2 ≤ (at' e c x m).core.val.age.val) (act : Follows (atCol e.j c (center e.j.s + x) m) (at' e c x v)) (on : (at' e c x v).kind = .germ)
    (toss : x = 0 → (at' e c x m).marchWait.val ≠ 129) : Good e c d β x v := by
  have germ : (atCol e.j c (center e.j.s + x) m).center.2.kind = .germ := S.germ
  have out := readout act germ on
  constructor
  · exact on
  · exact (congrArg Subtype.val (captured act germ on).1).trans S.addr
  · exact (act.live_hue S.live (on.trans_ne (by decide))).trans S.ink
  · rw [out.2.2.1]
    unfold sizeStep
    dsimp only
    split_ifs
    · exact fullReport _ S.ends
    · exact S.size
  · intro r
    rw [out.1]
    unfold endsStep
    dsimp only
    split_ifs with al
    · obtain ⟨_,N,a⟩ := S.aligned safe cap X nb (r:=r) al.2
      rw [a]; exact N.ends r
    · exact S.ends r
  · exact thaw_old act S.live (by rw [germ]; decide)
  · cases β with
    | none =>
      obtain ⟨_,t1,t2⟩ := captured act germ on
      change (at' e c x v).core.val.stageStart = (stageUpdate (at' e c x m).core.val).stageStart at t1
      change (at' e c x v).core.val.stageEnd = (stageUpdate (at' e c x m).core.val).stageEnd at t2
      have old : _ ∨ _ := S.bit
      refine (?_ : _ ∨ _)
      by_cases turn : (at' e c x m).core.val.age.val = (at' e c x m).core.val.stageEnd.val
      · left
        rw [t1,(Fourteen.duration (at' e c x m).core.val S.germ turn).1,←turn]
        have : 400000000*e.j.s.Q ≤ e.j.s.plan.R*e.j.s.Q := Nat.mul_le_mul_right _ (huge g)
        have eq : (e.j.s).plan.R*(5*e.j.s.Q) = 5*(e.j.s.plan.R*e.j.s.Q) := by ring
        have eq' : ((installed g).lev e.j.n).plan.R*(5*((installed g).lev e.j.n).Q) = 5*(e.j.s.plan.R*e.j.s.Q) := eq
        have U' : ((installed g).lev e.j.n).U = e.j.s.U := rfl
        have := (stages e.j.s).1
        rw [eq']; omega
      · left
        have : stageUpdate (at' e c x m).core.val = (at' e c x m).core.val := ite_eq_right fun h => turn h.2
        rw [t1,this]
        exact old.resolve_right fun h => turn h.symm
    | some β =>
      refine (?_ : _ = β)
      have bit := out.2.2.2
      have sk : (atCol e.j c (center e.j.s + x) m).center.2.sprout.kind = .germ := germ
      have ad : (atCol e.j c (center e.j.s + x) m).center.2.sprout.addr.val = center e.j.s + x := S.addr
      have mid : center ((installed g).lev e.j.n) = center e.j.s := rfl
      unfold dominantStep at bit
      simp only [] at bit
      rw [ite_eq_right (not_not.mpr sk)] at bit
      by_cases z : x = 0
      · rw [ite_eq_left (by rw [ad]; omega),ite_eq_right (fun h => toss z h.2.1)] at bit
        rw [bit]; exact (show _ = β from S.bit)
      · rw [ite_eq_right (by rw [ad]; omega)] at bit
        split_ifs at bit with h
        · obtain ⟨_,N,a⟩ := S.aligned safe cap X nb h.1
          rw [bit,a]; exact (show _ = β from N.bit)
        · rw [bit]; exact (show _ = β from S.bit)
end

/-- The ages of two next cells of the home fit. -/
def fitting (e : Round g) (c x y : ℤ) (t : Time) : Prop :=
  y.natAbs+1 = x.natAbs ∧ (at' e c x t).core.val.age.val ≤ (at' e c y t).core.val.age.val ∧
    (at' e c y t).core.val.age.val ≤ (at' e c x t).core.val.age.val+1 ∨
  x.natAbs+1 = y.natAbs ∧ (at' e c y t).core.val.age.val ≤ (at' e c x t).core.val.age.val ∧
    (at' e c x t).core.val.age.val ≤ (at' e c y t).core.val.age.val+1

theorem distAt (h : (at' e c x t).core.val.addr.val = center e.j.s + x) : centerDist (at' e c x t).core.val = (x.natAbs:ℤ) := by
  unfold centerDist
  rw [h,add_sub_cancel_left]
  exact Int.abs_eq_natAbs x

theorem Good.pair (S : Good e c d β x t) (N : Good e c d β (x+sign r) t) (f : fitting e c x (x+sign r) t) :
    siblings (at' e c x t).core.val (at' e c (x+sign r) t).core.val r := by
  refine pairs' S.germ N.germ ?_ (S.ink.trans N.ink.symm) (settled.agree S.bit.known N.bit S.size N.size) ?_
  · rw [S.addr,N.addr]; ring
  · unfold Thirteen.common Thirteen.ahead Thirteen.layer
    rw [distAt S.addr,distAt N.addr]
    rcases f with ⟨a,b⟩|⟨a,b⟩
    · exact .inr ⟨by omega,b⟩
    · exact .inl ⟨by omega,b⟩

section
variable (S : Good e c d β x m) (safe : place e c x) (cap : (m:Time) ≤ byFinish (installed g).plan e.j.n) (X : spot e x)
  (act : Follows (atCol e.j c (center e.j.s + x) m) (at' e c x v)) (top : (at' e c x m).core.val.age.val = e.j.s.U-2)
include S safe cap X act top

/-- A waiting germ, with its next cells in the home. -/
theorem restCall (wait : (at' e c x m).marchWait.val = 2) (z : x ≠ 0)
    (nb : ∀ r, spot e (x+sign r) → Good e c d β (x+sign r) m ∧ fitting e c x (x+sign r) m)
    (ports : quietPorts (atCol e.j c (center e.j.s + x) m)) (young : ¬(at' e c x m).expired) :
    Good e c d β x v ∧ (at' e c x v).core.val.age.val = e.j.s.U-2 ∧ (at' e c x v).marchWait.val = 2 ∧
      Fourteen.left (at' e c x v).death = 264 := by
  have U := deepU e
  have germ : (atCol e.j c (center e.j.s + x) m).center.2.kind = .germ := S.germ
  have nb' : ∀ r, spot e (x+sign r) → Good e c d β (x+sign r) m ∨ Body e c d (x+sign r) m := fun r Y => .inl (nb r Y).1
  have see : ∀ r, spot e (x+sign r) → _ := fun r Y => S.see (r:=r) safe cap nb' Y
  have free : ¬charged (atCol e.j c (center e.j.s + x) m) := by
    intro bad
    have edge : edged (atCol e.j c (center e.j.s + x) m) := by
      intro r
      by_cases Y : spot e (x+sign r)
      · left
        obtain ⟨a,b⟩ := see r Y
        obtain ⟨N,f⟩ := nb r Y
        refine ⟨⟨b,?_⟩,fun cut => ?_⟩
        · change siblings (at' e c x m).core.val ((atCol e.j c (center e.j.s + x) m).side r).2.core.val r
          rw [a]; exact S.pair N f
        · exfalso
          have : ((atCol e.j c (center e.j.s + x) m).side r).2.core.val.age.val = 0 := cut.1
          rw [a] at this
          rcases f with f|f <;> omega
      · right
        have at'' := endAt X Y
        have adr : (at' e c x m).core.val.addr.val = germEnd e.j.s r := S.addr.trans at''
        refine ⟨.inr (.inr (.inr ⟨germ,?_,.inr adr⟩)),fun k => k.2.2.1 (Subtype.ext ((S.ends r).trans adr.symm))⟩
        left
        change outward (at' e c x m).core.val r
        have := (stages e.j.s).1
        have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
        have mid : center ((installed g).lev e.j.n) = center e.j.s := rfl
        unfold outward
        rw [adr]
        unfold germEnd
        cases r <;> simp <;> omega
    obtain ⟨j,q,_⟩ := charged_rival germ edge ports young bad
    have := q.2.2.2.2.2.2.1.1.1
    exact this.ne S.size
  obtain ⟨on,death⟩ := calmStep act germ free (fun h => by
    have : (at' e c x m).core.val.age.val = e.j.s.U-1 := h
    omega)
  obtain ⟨age,clock⟩ := marchData act germ on
  refine ⟨S.next safe cap X nb' (by omega) act on (fun h => absurd h z),?_,?_,by rw [death]; decide⟩
  · rw [age]
    have := (not_congr (Thirteen.moves (cells (atCol e.j c (center e.j.s + x) m)) (at' e c x m).marchWait)).mpr (fun h => by omega)
    rw [not_not] at this
    exact (congrArg (fun z => z.age.val) this).trans top
  · have held : onHold (atCol e.j c (center e.j.s + x) m) := by
      refine .inr ⟨wait,fun h => ?_⟩
      obtain ⟨r,eq,_⟩ := inr_side z
      have Y := inSpot X z eq
      obtain ⟨a,b⟩ := see r Y
      obtain ⟨N,_⟩ := nb r Y
      refine h r ⟨b,by rw [a]; exact N.germ,?_⟩ ?_
      · change ((atCol e.j c (center e.j.s + x) m).side r).2.core.val.addr.val = (at' e c x m).core.val.addr.val + sign r
        rw [a,S.addr,N.addr]; ring
      · change centerDist ((atCol e.j c (center e.j.s + x) m).side r).2.core.val < centerDist (at' e c x m).core.val
        rw [a,distAt S.addr,distAt N.addr,eq]
        have := Row.inr_abs z; omega
    rw [clock,marchClock,ite_eq_right (fun q : paidCut _ => Kind.noConfusion (germ.symm.trans q.2.1)),ite_eq_left ⟨germ,top⟩,ite_eq_left held]
    exact wait

/-- The next cell toward the center is a member: the wait goes on. -/
theorem passCall (wait : (at' e c x m).marchWait.val = 2) (z : x ≠ 0) (rest : 2 ≤ Fourteen.left (at' e c x m).death)
    (nb : ∀ r, spot e (x+sign r) → Good e c d β (x+sign r) m ∨ Body e c d (x+sign r) m)
    (gone : Body e c d (Row.inr x) m) :
    Good e c d β x v ∧ (at' e c x v).core.val.age.val = e.j.s.U-2 ∧ (at' e c x v).marchWait.val = 1 ∧
      Fourteen.left (at' e c x m).death ≤ Fourteen.left (at' e c x v).death + 1 := by
  have U := deepU e
  have germ : (atCol e.j c (center e.j.s + x) m).center.2.kind = .germ := S.germ
  have on := standStep act germ (fun h => by
    have : (at' e c x m).core.val.age.val = e.j.s.U-1 := h
    omega) rest
  obtain ⟨age,clock⟩ := marchData act germ on
  refine ⟨S.next safe cap X nb (by omega) act on (fun h => absurd h z),?_,?_,?_⟩
  · rw [age]
    have := (not_congr (Thirteen.moves (cells (atCol e.j c (center e.j.s + x) m)) (at' e c x m).marchWait)).mpr (fun h => by omega)
    rw [not_not] at this
    exact (congrArg (fun z => z.age.val) this).trans top
  · have loose : ¬onHold (atCol e.j c (center e.j.s + x) m) := by
      rintro (h|h)
      · have : (at' e c x m).marchWait.val = 3 := h.1
        omega
      · refine h.2 fun r al far => ?_
        obtain ⟨Y,N,a⟩ := S.aligned safe cap X nb al
        change centerDist ((atCol e.j c (center e.j.s + x) m).side r).2.core.val < centerDist (at' e c x m).core.val at far
        rw [a,distAt S.addr,distAt N.addr] at far
        rcases sideways x r with ⟨_,eq,_⟩|⟨_,_,f⟩
        · rw [eq] at N
          exact Kind.noConfusion (N.germ.symm.trans gone.member)
        · omega
    rw [clock,marchClock,ite_eq_right (fun q : paidCut _ => Kind.noConfusion (germ.symm.trans q.2.1)),ite_eq_left ⟨germ,top⟩,ite_eq_right loose]
    refine (ticked (at' e c x m).marchWait (by omega)).trans ?_
    rw [wait]; rfl
  · have h := (timed act S.live (by rw [on]; decide)).2
    change _ ∨ Fourteen.left (at' e c x v).death + 1 = Fourteen.left (at' e c x m).death at h
    have := (Fourteen.range (at' e c x m).death (by decide)).2
    have p : p₁ = 132 := rfl
    rcases h with h|h
    · rw [h]; omega
    · exact h.ge

/-- The last wait is over: the germ takes the last age. -/
theorem fireCall (wait : (at' e c x m).marchWait.val = 1) (rest : 2 ≤ Fourteen.left (at' e c x m).death)
    (nb : ∀ r, spot e (x+sign r) → Good e c d β (x+sign r) m ∧ x.natAbs+1 = (x+sign r).natAbs ∧
      (at' e c (x+sign r) m).core.val.age.val = e.j.s.U-2 ∨ Body e c d (x+sign r) m ∧ (at' e c (x+sign r) m).core.val.age.val = 0) :
    Good e c d β x v ∧ (at' e c x v).core.val.age.val = e.j.s.U-1 ∧ (at' e c x v).marchWait.val = 132 ∧
      Fourteen.left (at' e c x m).death ≤ Fourteen.left (at' e c x v).death + 1 := by
  have U := deepU e
  have germ : (atCol e.j c (center e.j.s + x) m).center.2.kind = .germ := S.germ
  have nb' : ∀ r, spot e (x+sign r) → Good e c d β (x+sign r) m ∨ Body e c d (x+sign r) m := fun r Y => (nb r Y).imp And.left And.left
  have on := standStep act germ (fun h => by
    have : (at' e c x m).core.val.age.val = e.j.s.U-1 := h
    omega) rest
  obtain ⟨age,clock⟩ := marchData act germ on
  have pa := plus_age (x:=(at' e c x m).core.val) (by change _ < e.j.s.U-1; omega)
  have go : mayMarch (cells (atCol e.j c (center e.j.s + x) m)) := by
    refine ⟨S.cold,by change (at' e c x m).core.val.age.val < e.j.s.U-1; omega,fun r adj sib => .inl ?_⟩
    change siblings (at' e c x m).core.val ((atCol e.j c (center e.j.s + x) m).side r).2.core.val r at sib
    change siblings (plus (at' e c x m).core.val) ((atCol e.j c (center e.j.s + x) m).side r).2.core.val r
    by_cases Y : spot e (x+sign r)
    · rw [(S.see safe cap nb' Y).1] at sib ⊢
      rcases nb r Y with ⟨N,far,a⟩|⟨N,a⟩
      · refine pairs' (a:=plus (at' e c x m).core.val) S.germ N.germ ?_ (S.ink.trans N.ink.symm) (settled.agree (x:=plus (at' e c x m).core.val) S.bit.known N.bit S.size N.size) ?_
        · rw [pa.2.1,S.addr,N.addr]; ring
        · have pd : centerDist (plus (at' e c x m).core.val) = (x.natAbs:ℤ) := by
            unfold centerDist; rw [pa.2.1]; exact distAt S.addr
          unfold Thirteen.common Thirteen.ahead Thirteen.layer
          rw [pd,distAt N.addr,pa.1]
          exact .inl ⟨by omega,by omega,by omega⟩
      · exfalso
        have time := (link_facts _ _ _ sib).1
        have U' : ((installed g).lev e.j.n).U = e.j.s.U := rfl
        simp only [consistentTime,Thirteen.common,straddle,Thirteen.layer,cutPair] at time
        omega
    · exfalso
      rcases sib.2.2.1 with same|split
      · exact noAddr X Y _ (same.2.1.trans (by rw [S.addr]))
      · have U' : ((installed g).lev e.j.n).U = e.j.s.U := rfl
        rcases split.crossing with k|k
        · have := k.2.1; omega
        · have := k.2.2; omega
  refine ⟨S.next safe cap X nb' (by omega) act on (fun _ => by omega),?_,?_,?_⟩
  · rw [age]
    unfold march
    rw [ite_eq_left ⟨(Twelve.fires _).mpr wait,go⟩]
    refine pa.1.trans ?_
    omega
  · rw [clock,march_fires _ wait go]; rfl
  · have h := (timed act S.live (by rw [on]; decide)).2
    change _ ∨ Fourteen.left (at' e c x v).death + 1 = Fourteen.left (at' e c x m).death at h
    have := (Fourteen.range (at' e c x m).death (by decide)).2
    have p : p₁ = 132 := rfl
    rcases h with h|h
    · rw [h]; omega
    · exact h.ge
end
#print axioms restCall
#print axioms passCall
#print axioms fireCall

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
