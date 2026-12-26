module

public import Race.Clock
public import Race.Calls

/-! §§13.2, 14.6, 14.16. One call of a cell of a whole home. The home has all its cells, one color, the full size and its
ends at the ends of the row. Then the call acts as `Row.Act` says. -/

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

section
variable {s : Level} {a b : Cell s} {r : Bool}

theorem pairs (ga : a.kind = .germ) (gb : b.kind = .germ) (place : b.addr.val = a.addr.val + sign r) (ink : a.color = b.color)
    (size : a.size = b.size) (bit : a.dominant = b.dominant) (time : Thirteen.common a b) : siblings a b r := by
  refine ⟨by rw [ga]; decide,by rw [gb]; decide,.inl ⟨time,place,iff_of_true ga gb,?_,?_⟩,ink,fun _ _ _ _ => ⟨size,bit⟩⟩
  · exact ⟨fun h => Kind.noConfusion (ga.symm.trans h),fun h => (germ_off_arm (ga ▸ h)).elim⟩
  · exact ⟨fun h => Kind.noConfusion (gb.symm.trans h),fun h => (germ_off_arm (gb ▸ h)).elim⟩

/-- The next cell to one side is nearer to the center or farther from it. -/
theorem sideways (x : ℤ) (r : Bool) : x ≠ 0 ∧ x + sign r = Row.inr x ∧ (x + sign r).natAbs + 1 = x.natAbs ∨
    x + sign r ≠ 0 ∧ Row.inr (x + sign r) = x ∧ x.natAbs + 1 = (x + sign r).natAbs := by
  unfold Row.inr
  cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true]
  · rcases lt_or_ge 0 x with h|h
    · left; rw [Int.sign_eq_one_of_pos h]; omega
    · right; rw [Int.sign_eq_neg_one_of_neg (show x + -1 < 0 by omega)]; omega
  · rcases lt_or_ge x 0 with h|h
    · left; rw [Int.sign_eq_neg_one_of_neg h]; omega
    · right; rw [Int.sign_eq_one_of_pos (show 0 < x + 1 by omega)]; omega

theorem inr_side {x : ℤ} (h : x ≠ 0) : ∃ r, x + sign r = Row.inr x ∧ r = decide (x < 0) := by
  refine ⟨_,?_,rfl⟩
  unfold Row.inr
  rcases lt_or_gt_of_ne h with h|h
  · rw [Int.sign_eq_neg_one_of_neg h,decide_eq_true h]; simp [sign]
  · rw [Int.sign_eq_one_of_pos h,decide_eq_false (by omega)]; simp [sign]; ring
end

variable {g : Goal} {e : Round g} {c x y : ℤ} {r : Bool} {m n v : ℕ} {t : Time}

/-- The cell x steps right of the center. -/
abbrev at' (e : Round g) (c x : ℤ) (t : Time) := col e.j c (center e.j.s + x) t
def spot (e : Round g) (x : ℤ) : Prop := center e.j.s + x ∈ Set.Ico (-2*(e.j.s.Q:ℤ)) (3*(e.j.s.Q:ℤ))

/-- The home as a row. -/
def home (e : Round g) (c : ℤ) (G : ℕ → Prop) : Row where
  h := hi e.j
  lo := ⌈e.j.s.low⌉₊
  K := e.j.s.U-2
  L := 3*e.j.s.Q
  X := spot e
  A := fun x m => (at' e c x m).core.val.age.val
  W := fun x m => (at' e c x m).marchWait.val
  T := fun x m => Fourteen.left (at' e c x m).death
  B := fun x m => (at' e c x m).core.val.dominant
  G := G
  Wr := fun x v => e.j.h (body e.j c (center e.j.s + x)) (↑(v+1:ℕ)) ≠ e.j.h (body e.j c (center e.j.s + x)) v

/-- The home is whole, with one color, the full size and its ends in their places. -/
structure Shape (e : Round g) (c : ℤ) (t : Time) : Prop where
  germ : ∀ x, spot e x → (at' e c x t).kind = .germ
  addr : ∀ x, spot e x → (at' e c x t).core.val.addr.val = center e.j.s + x
  ink : ∀ x y, spot e x → spot e y → (at' e c x t).core.val.color = (at' e c y t).core.val.color
  size : ∀ x, spot e x → (at' e c x t).core.val.size.val = 5*e.j.s.Q
  ends : ∀ x r, spot e x → ((at' e c x t).ends r).val = germEnd e.j.s r
  cold : ∀ x, spot e x → (at' e c x t).core.val.frozen.val = 0
  old : ∀ x, spot e x → 1 ≤ (at' e c x t).core.val.age.val
  low : ∀ x, spot e x → (at' e c x t).core.val.age.val ≤ e.j.s.U-2
  wait : ∀ x, spot e x → 1 ≤ (at' e c x t).marchWait.val

theorem Shape.live (S : Shape e c t) (X : spot e x) : (at' e c x t).kind.live := by rw [S.germ x X]; decide

/-- A next cell of the home is in sight. -/
theorem Shape.sees (S : Shape e c t) (safe : inner (installed g).plan e.j.n e.x (body e.j c (center e.j.s + x)))
    (cap : t ≤ byFinish (installed g).plan e.j.n) (X : spot e x) (Y : spot e (x+sign r)) :
    ((atCol e.j c (center e.j.s + x) t).side r).2 = at' e c (x+sign r) t ∧ (atCol e.j c (center e.j.s + x) t).adjacent r = true := by
  have there : e.j.data (donor e.j (body e.j c (center e.j.s + x)) r) t = at' e c (x+sign r) t := by
    unfold at' col; rw [donorBody,add_assoc]
  obtain ⟨side,link⟩ := livePort_raw (r:=r) e.waiting.1 safe (cap.trans le_self_add) (by rw [there]; exact S.live Y)
    (((installed g).present _ _).mpr (S.live X).1)
  refine ⟨side.trans there,link ((installed g).fits_ink e.j.n ?_)⟩
  change (at' e c x t).core.val.color = (e.j.data (donor e.j (body e.j c (center e.j.s + x)) r) t).core.val.color
  rw [there]
  exact S.ink _ _ X Y

theorem Shape.dist (S : Shape e c t) (X : spot e x) : centerDist (at' e c x t).core.val = (x.natAbs:ℤ) := by
  unfold centerDist
  rw [S.addr x X,add_sub_cancel_left]
  exact Int.abs_eq_natAbs x

/-- At the end of the row there is no next cell. -/
theorem endAt (X : spot e x) (Y : ¬spot e (x+sign r)) : center e.j.s + x = germEnd e.j.s r := by
  have := (stages e.j.s).1
  have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
  unfold spot at X Y
  rw [Set.mem_Ico] at X Y
  unfold germEnd
  cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at Y ⊢ <;> omega

theorem noAddr (_X : spot e x) (Y : ¬spot e (x+sign r)) (a : Address e.j.s) : a.val ≠ center e.j.s + x + sign r := by
  intro h
  apply Y
  unfold spot
  rw [←add_assoc,←h]
  exact a.2

/-- No strange cell is a sibling at the end of the row. -/
theorem Shape.edge (S : Shape e c t) (X : spot e x) (Y : ¬spot e (x+sign r)) {b : Cell e.j.s}
    (h : siblings (at' e c x t).core.val b r) : False := by
  have lo := S.old x X
  have hi := S.low x X
  rcases h.2.2.1 with same|split
  · exact noAddr X Y b.addr (same.2.1.trans (by rw [S.addr x X]))
  · rcases split.crossing with k|k
    · have := k.2.1; omega
    · have : (at' e c x t).core.val.age.val = e.j.s.U-1 := k.2.2
      have := (stages e.j.s).1
      have : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
        unfold Level.U Level.stop Level.growing Level.process Level.compute scale
        ring
      omega

theorem inSpot (X : spot e x) (z : x ≠ 0) (eq : x + sign r = Row.inr x) : spot e (x+sign r) := by
  unfold spot at X ⊢
  rw [Set.mem_Ico] at X ⊢
  have := (stages e.j.s).1
  have := Row.inr_abs z
  rw [←eq] at this
  have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
  cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at this ⊢ <;> omega

/-- A charged call which leaves the germ alive takes one from its timer. -/
theorem chargedStep {s : Level} {i : Input (Control.S s)} {d : D s} (step : Follows i d) (old : i.center.2.kind = .germ)
    (on : d.kind = .germ) (ch : charged i) : Fourteen.next i.center.2.death = some d.death := by
  have alive : i.center.2.kind.live := by simp [old,Kind.live]
  have live : d.kind.live := by simp [on,Kind.live]
  have keep : change i = proceed i d.death := by
    rcases (step.survivor alive live).2 with e|⟨_,_,e⟩
    · exact e.2
    have new := step.kind.symm.trans on
    rw [e] at new
    exact (Kind.noConfusion new)
  have prev : ¬ending i := ((step.survivor alive live).2.resolve_right
    (fun q => by have wrong := step.kind.symm.trans on; rw [q.2.2] at wrong; exact Kind.noConfusion wrong)).1
  have timer : timerOut i = Fourteen.next i.center.2.death := by rw [timerOut,ite_eq_left ch]
  have death : d.death = (change i).death := by
    obtain ⟨_,eq⟩ := step.on live.1
    rw [eq,put_death]; rfl
  have kind := step.kind.symm.trans on
  have shape : change i = living i := by rw [change,ite_eq_right alive.1,ite_eq_right alive.2]
  rw [shape] at death kind
  cases h : Fourteen.next i.center.2.death with
  | none =>
    have : living i = retired i i.center.2.death := by rw [living,timer,h]
    rw [this] at kind
    exact Kind.noConfusion kind
  | some y =>
    have : living i = proceed i y := by rw [living,timer,h]; exact ite_eq_right prev
    rw [this] at death
    rw [death]; rfl

/-- What is known of the home and its row at a date of a read. -/
structure Known (e : Round g) (c : ℤ) (G : ℕ → Prop) (m : ℕ) : Prop where
  shape : Shape e c m
  lay : (home e c G).lay m
  safe : ∀ x, spot e x → inner (installed g).plan e.j.n e.x (body e.j c (center e.j.s + x))
  cap : (m:Time) ≤ byFinish (installed g).plan e.j.n

variable {G : ℕ → Prop}

theorem deepU (e : Round g) : 1000 ≤ e.j.s.U := by
  have := (stages e.j.s).1
  have : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale
    ring
  omega

section
variable (N : Known e c G m) (X : spot e x)
include N X

/-- Two next cells of the home fit when their ages do, and their bits. -/
theorem Known.paired (Y : spot e (x+sign r)) (bit : (home e c G).B (x+sign r) m = (home e c G).B x m) :
    siblings (at' e c x m).core.val (at' e c (x+sign r) m).core.val r := by
  have S := N.shape
  refine pairs (S.germ _ X) (S.germ _ Y) ?_ (S.ink _ _ X Y) (Fin.ext ((S.size _ X).trans (S.size _ Y).symm)) bit.symm ?_
  · rw [S.addr _ X,S.addr _ Y]; ring
  · unfold Thirteen.common Thirteen.ahead Thirteen.layer
    rw [S.dist X,S.dist Y]
    rcases sideways x r with ⟨z,eq,far⟩|⟨z,eq,far⟩
    · have l := N.lay x X z
      rw [←eq] at l
      right
      exact ⟨by omega,l⟩
    · have l := N.lay _ Y z
      rw [eq] at l
      left
      exact ⟨by omega,l⟩

/-- With the bits equal the cell may go on when the ages allow it. -/
theorem Known.may (calm : (home e c G).calm x m) (young : (home e c G).A x m < e.j.s.U-2) :
    mayMarch (cells (atCol e.j c (center e.j.s + x) m)) ↔ (home e c G).clear x m := by
  have S := N.shape
  have U := deepU e
  have y0 := S.old x X
  change (at' e c x m).core.val.age.val < _ at young
  have own : (cells (atCol e.j c (center e.j.s + x) m)).center = (at' e c x m).core.val := rfl
  have sees : ∀ r, spot e (x+sign r) → (cells (atCol e.j c (center e.j.s + x) m)).side r = (at' e c (x+sign r) m).core.val ∧
      (cells (atCol e.j c (center e.j.s + x) m)).adjacent r = true := by
    intro r Y
    obtain ⟨a,b⟩ := S.sees (N.safe x X) N.cap X Y
    exact ⟨congrArg (fun d => d.core.val) a,b⟩
  have bits : ∀ r, spot e (x+sign r) → (home e c G).B (x+sign r) m = (home e c G).B x m := by
    intro r Y
    rcases sideways x r with ⟨z,eq,_⟩|⟨z,eq,_⟩
    · rw [eq]; exact calm.1 z
    · exact calm.2 _ Y z eq
  have pa := plus_age (x:=(at' e c x m).core.val) (by change _ < e.j.s.U-1; omega)
  have key : ∀ r, spot e (x+sign r) → (siblings (plus (at' e c x m).core.val) (at' e c (x+sign r) m).core.val r ↔
      (x+sign r).natAbs + 1 = x.natAbs ∧ (home e c G).A x m + 1 ≤ (home e c G).A (x+sign r) m ∨
      x.natAbs + 1 = (x+sign r).natAbs ∧ (home e c G).A x m ≤ (home e c G).A (x+sign r) m) := by
    intro r Y
    change _ ↔ _ ∧ (at' e c x m).core.val.age.val + 1 ≤ (at' e c (x+sign r) m).core.val.age.val ∨
      _ ∧ (at' e c x m).core.val.age.val ≤ (at' e c (x+sign r) m).core.val.age.val
    have pd : centerDist (plus (at' e c x m).core.val) = (x.natAbs:ℤ) := by
      unfold centerDist; rw [pa.2.1]; exact S.dist X
    have yd := S.dist Y
    have ylo := S.old _ Y
    have yhi := S.low _ Y
    have lays : (x+sign r).natAbs + 1 = x.natAbs ∧ (at' e c x m).core.val.age.val ≤ (at' e c (x+sign r) m).core.val.age.val ∧
          (at' e c (x+sign r) m).core.val.age.val ≤ (at' e c x m).core.val.age.val + 1 ∨
        x.natAbs + 1 = (x+sign r).natAbs ∧ (at' e c (x+sign r) m).core.val.age.val ≤ (at' e c x m).core.val.age.val ∧
          (at' e c x m).core.val.age.val ≤ (at' e c (x+sign r) m).core.val.age.val + 1 := by
      rcases sideways x r with ⟨z,eq,far⟩|⟨z,eq,far⟩
      · have l := N.lay x X z; rw [←eq] at l; exact .inl ⟨far,l⟩
      · have l := N.lay _ Y z; rw [eq] at l; exact .inr ⟨far,l⟩
    constructor
    · intro h
      have time := (link_facts _ _ _ h).1
      simp only [consistentTime,Thirteen.common,straddle,Thirteen.ahead,Thirteen.layer,cutPair,pd,yd,pa.1] at time
      omega
    · intro h
      refine pairs (S.germ _ X) (S.germ _ Y) ?_ (S.ink _ _ X Y) (Fin.ext ((S.size _ X).trans (S.size _ Y).symm)) (bits r Y).symm ?_
      · rw [pa.2.1,S.addr _ X,S.addr _ Y]; ring
      · unfold Thirteen.common Thirteen.ahead Thirteen.layer
        rw [pd,yd,pa.1]
        omega
  constructor
  · intro h
    have use : ∀ r, spot e (x+sign r) → siblings (plus (at' e c x m).core.val) (at' e c (x+sign r) m).core.val r := by
      intro r Y
      obtain ⟨a,b⟩ := sees r Y
      have := h.2.2 r b (by rw [a,own]; exact N.paired X Y (bits r Y))
      rw [a,own] at this
      exact this.resolve_right fun p => Kind.noConfusion ((S.germ _ X).symm.trans p.1)
    refine ⟨fun z => ?_,fun y Y z eq => ?_⟩
    · obtain ⟨r,eq,_⟩ := inr_side z
      have Y : spot e (x+sign r) := by
        have li := X; unfold spot at li ⊢; rw [Set.mem_Ico] at li ⊢
        have := (stages e.j.s).1
        have := Row.inr_abs z; rw [←eq] at this
        have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
        cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at this ⊢ <;> omega
      have := (key r Y).mp (use r Y)
      have far := Row.inr_abs z
      rw [←eq] at far ⊢
      omega
    · obtain ⟨r,eq',_⟩ := inr_side z
      have back : x + sign (!r) = y := by rw [reverse_sign,←eq,←eq']; ring
      have Y' : spot e (x+sign (!r)) := by rw [back]; exact Y
      have := (key _ Y').mp (use _ Y')
      have far := Row.inr_abs z
      rw [back] at this
      rw [eq] at far
      omega
  · intro h
    refine ⟨S.cold x X,by rw [own]; omega,fun r adj sib => .inl ?_⟩
    by_cases Y : spot e (x+sign r)
    · rw [own,(sees r Y).1]
      refine (key r Y).mpr ?_
      rcases sideways x r with ⟨z,eq,far⟩|⟨z,eq,far⟩
      · exact .inl ⟨far,by have := h.1 z; rwa [←eq] at this⟩
      · exact .inr ⟨far,h.2 _ Y z eq⟩
    · exfalso
      rw [own] at sib
      exact S.edge X Y sib
end

theorem ticked (w : Counter p₁) (h : 1 ≤ w.val) : (waitStep true w).2.val = if w.val = 1 then 132 else w.val-1 := by
  unfold waitStep
  rw [ite_eq_right (by intro h; simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq] at h; omega)]
  split_ifs <;> rfl

section
variable (N : Known e c G m) (X : spot e x)
include N X

theorem Known.sees (Y : spot e (x+sign r)) : ((atCol e.j c (center e.j.s + x) m).side r).2 = at' e c (x+sign r) m ∧
    (atCol e.j c (center e.j.s + x) m).adjacent r = true := N.shape.sees (N.safe x X) N.cap X Y

theorem Known.aligned : alignedGerm (atCol e.j c (center e.j.s + x) m) r ↔ spot e (x+sign r) := by
  constructor
  · intro h
    by_contra Y
    refine noAddr X Y _ (h.2.2.trans ?_)
    change (at' e c x m).core.val.addr.val + _ = _
    rw [N.shape.addr x X]
  · intro Y
    obtain ⟨a,b⟩ := N.sees X Y
    refine ⟨b,by rw [a]; exact N.shape.germ _ Y,?_⟩
    change ((atCol e.j c (center e.j.s + x) m).side r).2.core.val.addr.val = (at' e c x m).core.val.addr.val + sign r
    rw [a,N.shape.addr _ X,N.shape.addr _ Y]; ring

/-- With the bits equal no call is charged. -/
theorem Known.free (calm : (home e c G).calm x m) (ports : quietPorts (atCol e.j c (center e.j.s + x) m))
    (young : ¬(at' e c x m).expired) : ¬charged (atCol e.j c (center e.j.s + x) m) := by
  intro bad
  have S := N.shape
  have germ : (atCol e.j c (center e.j.s + x) m).center.2.kind = .germ := S.germ x X
  have edge : edged (atCol e.j c (center e.j.s + x) m) := by
    intro r
    by_cases Y : spot e (x+sign r)
    · left
      obtain ⟨a,b⟩ := N.sees X Y
      have bit : (home e c G).B (x+sign r) m = (home e c G).B x m := by
        rcases sideways x r with ⟨z,eq,_⟩|⟨z,eq,_⟩
        · rw [eq]; exact calm.1 z
        · exact calm.2 _ Y z eq
      refine ⟨⟨b,?_⟩,fun cut => ?_⟩
      · change siblings (at' e c x m).core.val ((atCol e.j c (center e.j.s + x) m).side r).2.core.val r
        rw [a]; exact N.paired X Y bit
      · exfalso
        have : ((atCol e.j c (center e.j.s + x) m).side r).2.core.val.age.val = 0 := cut.1
        rw [a] at this
        have := S.old _ Y
        omega
    · right
      have at'' := endAt X Y
      have adr : (at' e c x m).core.val.addr.val = germEnd e.j.s r := (S.addr x X).trans at''
      refine ⟨.inr (.inr (.inr ⟨germ,?_,.inr adr⟩)),fun k => k.2.2.1 (Subtype.ext ((S.ends x r X).trans adr.symm))⟩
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
  exact this.ne (S.size x X)

/-- The call acts as the row says. -/
theorem Known.act (ports : quietPorts (atCol e.j c (center e.j.s + x) m)) (young : ¬(at' e c x m).expired)
    (step : Follows (atCol e.j c (center e.j.s + x) m) (at' e c x v)) (on : (at' e c x v).kind = .germ)
    (last : (home e c G).A x m = e.j.s.U-2 → (home e c G).W x m ≠ 1)
    (stage : x = 0 → (at' e c x m).core.val.stageStart = (at' e c x m).core.val.age → G ((home e c G).A x m)) :
    (home e c G).Act x m v := by
  have S := N.shape
  have U := deepU e
  have mid : center ((installed g).lev e.j.n) = center e.j.s := rfl
  have germ : (atCol e.j c (center e.j.s + x) m).center.2.kind = .germ := S.germ x X
  have w0 : 1 ≤ (at' e c x m).marchWait.val := S.wait x X
  have w1 : (at' e c x m).marchWait.val ≤ 132 := by have := (at' e c x m).marchWait.isLt; have : p₁ = 132 := rfl; omega
  have a1 := S.low x X
  have tk := ticked (at' e c x m).marchWait w0
  obtain ⟨age,wait⟩ := marchData step germ on
  have moves := Thirteen.moves (cells (atCol e.j c (center e.j.s + x) m)) (at' e c x m).marchWait
  have same : (at' e c x v).core.val.age.val = (at' e c x m).core.val.age.val ∧
        ¬((at' e c x m).marchWait.val = 1 ∧ mayMarch (cells (atCol e.j c (center e.j.s + x) m))) ∨
      (at' e c x v).core.val.age.val = (at' e c x m).core.val.age.val+1 ∧
        ((at' e c x m).marchWait.val = 1 ∧ mayMarch (cells (atCol e.j c (center e.j.s + x) m))) := by
    by_cases h : (at' e c x m).marchWait.val = 1 ∧ mayMarch (cells (atCol e.j c (center e.j.s + x) m))
    · right
      refine ⟨?_,h⟩
      rw [age]
      unfold march
      rw [ite_eq_left ⟨(Twelve.fires _).mpr h.1,h.2⟩]
      exact (plus_age (x:=(at' e c x m).core.val) (by change _ < e.j.s.U-1; omega)).1
    · left
      refine ⟨?_,h⟩
      rw [age]
      have := (not_congr moves).mpr h
      rw [not_not] at this
      exact congrArg (fun z => z.age.val) this
  have young' : (at' e c x m).core.val.age.val < e.j.s.U-2 →
      (at' e c x v).marchWait.val = if (at' e c x m).marchWait.val ≤ 65 ∧ ¬mayMarch (cells (atCol e.j c (center e.j.s + x) m)) then 65
        else if (at' e c x m).marchWait.val = 1 then 132 else (at' e c x m).marchWait.val-1 := by
    intro lt
    rw [wait,marchRegular germ (.inl lt)]
    unfold Seventeen.resumed
    have pz : Seventeen.pause = 65 := by decide
    by_cases h : (at' e c x m).marchWait.val ≤ 65 ∧ ¬mayMarch (cells (atCol e.j c (center e.j.s + x) m))
    · rw [ite_eq_left h]
      exact congrArg Fin.val (ite_eq_left (show 0 < (atCol e.j c (center e.j.s + x) m).center.2.marchWait.val ∧ _ from
        ⟨w0,by rw [pz]; exact h.1,h.2⟩))
    · rw [ite_eq_right h]
      exact (congrArg Fin.val (ite_eq_right fun q => h ⟨by rw [pz] at q; exact q.2.1,q.2.2⟩)).trans tk
  have calmMay : (home e c G).calm x m → (at' e c x m).core.val.age.val < e.j.s.U-2 →
      (mayMarch (cells (atCol e.j c (center e.j.s + x) m)) ↔ (home e c G).clear x m) := fun q y => N.may X q y
  -- the waits at the last age but one
  have peak : (at' e c x m).core.val.age.val = e.j.s.U-2 →
      (at' e c x v).marchWait.val = if (at' e c x m).marchWait.val = 3 ∧ ¬(home e c G).ready x m ∨ (at' e c x m).marchWait.val = 2 ∧ x ≠ 0
        then (at' e c x m).marchWait.val else if (at' e c x m).marchWait.val = 1 then 132 else (at' e c x m).marchWait.val-1 := by
    intro top
    have pre : preparatory (atCol e.j c (center e.j.s + x) m) := ⟨germ,top⟩
    have unpaid : ¬paidCut (atCol e.j c (center e.j.s + x) m) := fun q => Kind.noConfusion (germ.symm.trans q.2.1)
    have before : beforeWave (atCol e.j c (center e.j.s + x) m) ↔ (home e c G).ready x m := by
      constructor
      · intro h y Y z eq
        obtain ⟨r,eq',_⟩ := inr_side z
        have back : x + sign (!r) = y := by rw [reverse_sign,←eq,←eq']; ring
        have Y' : spot e (x+sign (!r)) := by rw [back]; exact Y
        obtain ⟨a,_⟩ := N.sees X Y'
        have far := Row.inr_abs z
        rw [eq] at far
        have := h _ ((N.aligned X).mpr Y') (by
          change centerDist (at' e c x m).core.val < centerDist ((atCol e.j c (center e.j.s + x) m).side (!r)).2.core.val
          rw [a,S.dist X,S.dist Y',back]; omega)
        change ((atCol e.j c (center e.j.s + x) m).side (!r)).2.core.val.age.val = _ ∧ _ at this
        rw [a,back] at this
        exact this
      · intro h r al far
        have Y := (N.aligned X).mp al
        obtain ⟨a,_⟩ := N.sees X Y
        change centerDist (at' e c x m).core.val < centerDist ((atCol e.j c (center e.j.s + x) m).side r).2.core.val at far
        change ((atCol e.j c (center e.j.s + x) m).side r).2.core.val.age.val = _ ∧ _
        rw [a,S.dist X,S.dist Y] at far
        rw [a]
        rcases sideways x r with ⟨z,eq,f⟩|⟨z,eq,f⟩
        · omega
        · exact h _ Y z eq
    have after : afterWave (atCol e.j c (center e.j.s + x) m) ↔ x = 0 := by
      constructor
      · intro h
        by_contra z
        obtain ⟨r,eq,_⟩ := inr_side z
        have Y : spot e (x+sign r) := inSpot X z eq
        obtain ⟨a,_⟩ := N.sees X Y
        refine h r ((N.aligned X).mpr Y) ?_
        change centerDist ((atCol e.j c (center e.j.s + x) m).side r).2.core.val < centerDist (at' e c x m).core.val
        rw [a,S.dist X,S.dist Y,eq]
        have := Row.inr_abs z; omega
      · intro z r al near'
        have Y := (N.aligned X).mp al
        obtain ⟨a,_⟩ := N.sees X Y
        change centerDist ((atCol e.j c (center e.j.s + x) m).side r).2.core.val < centerDist (at' e c x m).core.val at near'
        rw [a,S.dist X,S.dist Y,z] at near'
        simp only [Int.natAbs_zero,Nat.cast_zero] at near'
        omega
    have held : onHold (atCol e.j c (center e.j.s + x) m) ↔ (at' e c x m).marchWait.val = 3 ∧ ¬(home e c G).ready x m ∨
        (at' e c x m).marchWait.val = 2 ∧ x ≠ 0 := by
      unfold onHold; rw [before,after]; rfl
    rw [wait,marchClock,ite_eq_right unpaid,ite_eq_left pre]
    by_cases h : onHold (atCol e.j c (center e.j.s + x) m)
    · rw [ite_eq_left h,ite_eq_left (held.mp h)]; rfl
    · rw [ite_eq_right h,ite_eq_right (fun q => h (held.mpr q))]
      exact tk
  change (home e c G).A x m = _ → (at' e c x m).marchWait.val ≠ 1 at last
  have A0 : (home e c G).A x m = (at' e c x m).core.val.age.val := rfl
  have A1 : (home e c G).A x v = (at' e c x v).core.val.age.val := rfl
  have W0 : (home e c G).W x m = (at' e c x m).marchWait.val := rfl
  have W1 : (home e c G).W x v = (at' e c x v).marchWait.val := rfl
  have K0 : (home e c G).K = e.j.s.U-2 := rfl
  have calmFree : (home e c G).calm x m → ¬charged (atCol e.j c (center e.j.s + x) m) := fun q => N.free X q ports young
  have early : ¬atCut (atCol e.j c (center e.j.s + x) m) := fun h => by
    have : (at' e c x m).core.val.age.val = e.j.s.U-1 := h
    omega
  constructor
  · rw [A0,A1,W0,W1,K0]
    rcases same with h|⟨h,one,go⟩
    · exact .inl h.1
    · have lt : (at' e c x m).core.val.age.val < e.j.s.U-2 := by
        rcases Nat.lt_or_ge (at' e c x m).core.val.age.val (e.j.s.U-2) with k|k
        · exact k
        · exact (last (by omega) one).elim
      refine .inr ⟨h,one,?_,lt,fun q => (calmMay q lt).mp go⟩
      rw [young' lt,ite_eq_right (fun q => q.2 go),ite_eq_left one]
  · rw [A0,A1,W0,K0]
    intro lt one q cl
    rcases same with h|h
    · exact (h.2 ⟨one,(calmMay q lt).mpr cl⟩).elim
    · exact h.1
  · rw [W0,W1]
    intro big
    rcases Nat.lt_or_ge (at' e c x m).core.val.age.val (e.j.s.U-2) with k|k
    · rw [young' k]; split_ifs <;> omega
    · rw [peak (by omega)]; split_ifs <;> omega
  · rw [A0,W0,W1,K0]
    intro big small lt
    rw [young' lt]
    by_cases go : mayMarch (cells (atCol e.j c (center e.j.s + x) m))
    · left; rw [ite_eq_right (fun q => q.2 go)]; split_ifs <;> omega
    · right
      exact ⟨ite_eq_left ⟨small,go⟩,fun q => go ((calmMay q.1 lt).mpr q.2)⟩
  · rw [A0,A1,W0,W1,K0]
    intro one lt
    rw [young' lt]
    by_cases go : mayMarch (cells (atCol e.j c (center e.j.s + x) m))
    · left
      exact ⟨by rw [ite_eq_right (fun q => q.2 go),ite_eq_left one],(same.resolve_left fun h => h.2 ⟨one,go⟩).1⟩
    · right
      exact ⟨ite_eq_left ⟨by omega,go⟩,(same.resolve_right fun h => go h.2.2).1⟩
  · rw [A0,A1,W0,W1,K0]
    intro q cl small lt
    have go : ¬mayMarch (cells (atCol e.j c (center e.j.s + x) m)) := fun h => cl ((calmMay q lt).mp h)
    rw [young' lt]
    exact ⟨ite_eq_left ⟨small,go⟩,(same.resolve_right fun h => go h.2.2).1⟩
  · rw [A0,W0,W1,K0]
    intro top
    have := last top
    rw [peak top]; split_ifs <;> omega
  · rw [W0,W1]
    rcases Nat.lt_or_ge (at' e c x m).core.val.age.val (e.j.s.U-2) with k|k
    · rw [young' k]; split_ifs <;> omega
    · rw [peak (by omega)]; split_ifs <;> omega
  · rw [A0,W0,W1,K0]
    intro top
    rw [peak top]
    refine ⟨fun h => by split_ifs <;> omega,fun h => ?_,fun h => ⟨fun z => ?_,fun z => ?_⟩⟩
    · by_cases rd : (home e c G).ready x m
      · left; refine ⟨?_,rd⟩
        rw [ite_eq_right (fun q => q.elim (fun k => k.2 rd) fun k => by omega)]; split_ifs <;> omega
      · right; exact ⟨by rw [ite_eq_left (.inl ⟨h,rd⟩)]; exact h,rd⟩
    · rw [ite_eq_left (.inr ⟨h,z⟩)]; exact h
    · rw [ite_eq_right (fun q => q.elim (fun k => by omega) fun k => k.2 z)]; split_ifs <;> omega
  · intro q
    obtain ⟨_,d⟩ := calmStep step germ (calmFree q) early
    change Fourteen.left (at' e c x v).death = _
    rw [d]; decide
  · by_cases ch : charged (atCol e.j c (center e.j.s + x) m)
    · right
      have nx := chargedStep step germ on ch
      exact (Fourteen.drops _ (by decide) nx).symm
    · left
      obtain ⟨_,d⟩ := calmStep step germ ch early
      change Fourteen.left (at' e c x v).death = _
      rw [d]; decide
  · intro z
    have bit := (readout step germ on).2.2.2
    have sk : (atCol e.j c (center e.j.s + x) m).center.2.sprout.kind = .germ := germ
    have ad : (atCol e.j c (center e.j.s + x) m).center.2.sprout.addr.val = center e.j.s := (S.addr x X).trans (by rw [z,add_zero])
    unfold dominantStep at bit
    simp only [] at bit
    rw [ite_eq_right (not_not.mpr sk),ite_eq_left ad] at bit
    by_cases h : (atCol e.j c (center e.j.s + x) m).center.2.sprout.age = (atCol e.j c (center e.j.s + x) m).center.2.sprout.stageStart ∧
        (atCol e.j c (center e.j.s + x) m).center.2.marchWait.val = p₁-3 ∧ (atCol e.j c (center e.j.s + x) m).center.2.sprout.age.val ≠ 0
    · right
      exact ⟨h.2.1,stage z h.1.symm⟩
    · left
      rw [ite_eq_right h] at bit
      exact bit
  · intro z
    have bit := (readout step germ on).2.2.2
    have sk : (atCol e.j c (center e.j.s + x) m).center.2.sprout.kind = .germ := germ
    have ad : (atCol e.j c (center e.j.s + x) m).center.2.sprout.addr.val = center e.j.s + x := S.addr x X
    obtain ⟨r,eq,hr⟩ := inr_side z
    have Y : spot e (x+sign r) := inSpot X z eq
    obtain ⟨a,b⟩ := N.sees X Y
    have al := (N.aligned X).mpr Y
    unfold dominantStep at bit
    simp only [] at bit
    rw [ite_eq_right (not_not.mpr sk),ite_eq_right (by rw [ad]; omega),
      show decide ((atCol e.j c (center e.j.s + x) m).center.2.sprout.addr.val < center e.j.s) = r by
        rw [hr,decide_eq_decide,ad]; omega] at bit
    have l := N.lay x X z
    rw [←eq] at l
    rw [ite_eq_left ⟨al,by
      change layer ((atCol e.j c (center e.j.s + x) m).side r).2.core.val (at' e c x m).core.val
      rw [a]; exact l⟩] at bit
    change (at' e c x v).core.val.dominant = (at' e c (Row.inr x) m).core.val.dominant
    rw [bit,←eq,←a]; rfl
end
#print axioms Known.act

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe.Shape.sees
