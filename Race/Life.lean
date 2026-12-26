module

public import Race.Trail

/-! §21.11. One life of a home: its center is born at a date b, and the home is followed from there. While it is whole,
every cell shows the record of the center at its own age. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k m : Address e.j.s} {r : Bool} {b t u w : Time}

theorem drift_dist (i : Address e.j.s) : drift e.j.s i = dist e.j i := congrArg Int.toNat (Int.abs_eq_natAbs _)

/-- Where a stage begins the one before it ends, with the size which the new one keeps. -/
theorem Stamp.turned {R : ℕ} {f : ℕ → ℕ} : ∀ a, 0 < (Stamp.series R f a).start →
    (Stamp.series R f ((Stamp.series R f a).start-1)).limit = (Stamp.series R f a).start ∧ (Stamp.series R f a).start ≤ a ∧
      Stamp.series R f (Stamp.series R f a).start = ((Stamp.series R f ((Stamp.series R f a).start-1)).later R
        ((Stamp.series R f a).start-1) f) ∧ (Stamp.series R f (Stamp.series R f a).start).start = (Stamp.series R f a).start ∧
        (Stamp.series R f (Stamp.series R f a).start).limit = (Stamp.series R f a).limit := by
  intro a
  induction a with
  | zero => intro h; exact (lt_irrefl 0 h).elim
  | succ a ih =>
    intro pos
    let w := if a+2 = (Stamp.series R f a).gate then (Stamp.series R f a).changed (f a) else Stamp.series R f a
    have eq : Stamp.series R f (a+1) = w.roll R (a+1) := rfl
    have lim : w.limit = (Stamp.series R f a).limit := by unfold w; split <;> rfl
    have sta : w.start = (Stamp.series R f a).start := by unfold w; split <;> rfl
    by_cases turn : a+1 = w.limit
    · have now : (Stamp.series R f (a+1)).start = a+1 := by rw [eq,Stamp.roll,ite_eq_left turn]
      rw [now,Nat.add_sub_cancel]
      exact ⟨lim.symm.trans turn.symm,le_rfl,rfl,now,rfl⟩
    · have now : Stamp.series R f (a+1) = w := by rw [eq,Stamp.roll,ite_eq_right turn]
      rw [now,sta] at pos ⊢
      obtain ⟨x,y,z,s,l⟩ := ih pos
      exact ⟨x,y.trans (Nat.le_succ _),z,s,l.trans lim.symm⟩

/-- One life of a home. -/
structure Life (e : Round g) where
  c : ℤ
  m : Address e.j.s
  b : ℕ
  born : Newborn e c m b
  home : housed e c
  fresh : b ≠ 0 → Fresh e.j c b

namespace Life
variable (L : Life e)

/-- The same window, followed from the birth of this center. -/
def round : Round g := {e with root := L.c, born := L.b, fresh := L.fresh}

def sound (t : Time) : Prop := steady L.round L.c t
def age (t : Time) : ℕ := ageAt e L.c L.m t
def tag (t : Time) : Stamp := stamp (col e.j L.c L.m.val t).core.val

theorem zero : dist e.j L.m = 0 := L.born.dist0

theorem onset_le (i : Address e.j.s) : (onset L.round L.c i : Time) ≤ L.b + 4096*(dist e.j i:Time)*e.j.s.high := by
  have : onset L.round L.c i = wave e.j L.b (dist e.j i) := ite_eq_left rfl
  rw [this,wave]
  split
  · simp
  · have hh : e.j.s.high = ((upper (installed g).plan.R e.j.n:ℕ):Time) := rfl
    rw [hh]; push_cast; exact le_rfl

theorem stand (i : Address e.j.s) (on : here e L.c i t) (late : (L.b:Time) + 4096*(dist e.j i:Time)*e.j.s.high ≤ t) :
    stands L.round L.c i t := ⟨on.1,on.2,(L.onset_le i).trans late⟩

variable {L}

theorem core (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) : stands L.round L.c L.m t := by
  have H := high_one e
  have first : (↑(L.b+1):Time) ≤ L.b + 9000*e.j.s.high := by
    push_cast
    exact add_le_add_right (H.trans (le_mul_of_one_le_left zero_le (by norm_num))) _
  have at₀ := L.born.stand _ le_rfl first
  refine ok.stay (e:=L.round) seed cap (L.stand L.m at₀ ?_) lo le_rfl
  rw [L.zero]; push_cast; simp

theorem age_eq (t : Time) : L.age t = datedAge L.round L.c L.m t := rfl

/-- The view of a whole home. -/
theorem view (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) :
    Ordered L.round L.c t ∧ stands L.round L.c L.m t ∧ ∃ f v, records L.round L.c t f ∧
      L.tag t = Stamp.series e.j.s.plan.R f (L.age t) ∧
      Phase e.j.s.plan.R (L.age t) (Stamp.series e.j.s.plan.R f (L.age t)) v ∧
      ∀ a ≤ L.age t, ∃ v, Phase e.j.s.plan.R a (Stamp.series e.j.s.plan.R f a) v := by
  have st := core seed lo cap ok
  have O := ordered (e:=L.round) seed cap ok
  obtain ⟨f,book,ph⟩ := phases (e:=L.round) seed O st L.born.mid
  obtain ⟨v,p⟩ := ph _ le_rfl
  exact ⟨O,st,f,v,book,book t le_rfl L.m st,p,ph⟩

/-- The ages of the cells are those of the center, less at most the distance. -/
theorem ages (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c i t) :
    ageAt e L.c i t ≤ L.age t ∧ L.age t ≤ ageAt e L.c i t + dist e.j i ∧ dist e.j i ≤ (L.tag t).width := by
  obtain ⟨O,now,f,v,book,tag,p,_⟩ := view seed lo cap ok
  obtain ⟨z,label,_,below,above⟩ := centerAge (e:=L.round) seed cap ok (O.paired t le_rfl) st
  obtain rfl : z = L.m := Subtype.ext (label.trans L.born.mid.symm)
  refine ⟨below,above.trans_eq (congrArg (_+·) (drift_dist (e:=e) i)),?_⟩
  have := O.bound seed L.born.mid st
  rw [show dist e.j i = drift e.j.s i from (drift_dist (e:=e) i).symm]
  exact this.trans_eq (stampWidth _).symm

/-- A cell which has entered the stage of the center. -/
theorem entered (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c i t)
    {v : ℕ} (p : Phase e.j.s.plan.R (L.age t) (L.tag t) v) (after : (L.tag t).start < ageAt e L.c i t) :
    (face e L.c i t).start = (L.tag t).start ∧ (face e L.c i t).stop = (L.tag t).limit ∧
      (ageAt e L.c i t + 1 < (L.tag t).gate → (face e L.c i t).size = v) ∧
      ((L.tag t).gate ≤ ageAt e L.c i t + 1 → (face e L.c i t).size = (L.tag t).width) := by
  obtain ⟨O,now,f,_,book,tag,_,ph⟩ := view seed lo cap ok
  obtain ⟨below,_,_⟩ := ages seed lo cap ok st
  have mine : stamp (col e.j L.c i.val t).core.val = Stamp.series e.j.s.plan.R f (ageAt e L.c i t) := book t le_rfl i st
  rw [tag] at p after ⊢
  obtain ⟨x,y⟩ := Stamp.back below after
  have rough : rawStamp (col e.j L.c i.val t).core.val = Stamp.series e.j.s.plan.R f (ageAt e L.c i t) := by
    rw [←mine]
    refine (Pressure.raw ?_).symm
    rw [mine,x]; exact after
  have width : (face e L.c i t).size = (Stamp.series e.j.s.plan.R f (ageAt e L.c i t)).width := congrArg Stamp.width rough
  refine ⟨(congrArg Stamp.start rough).trans x,(congrArg Stamp.limit rough).trans y,fun early => ?_,fun late => ?_⟩
  · obtain ⟨w,q⟩ := ph _ below
    have a := q.span
    have b := p.span
    rw [x,y] at a
    have same : w = v := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) (huge g) : 0 < e.j.s.plan.R) (by omega)
    rw [width,q.early (by unfold Stamp.gate at early ⊢; rwa [x,y]),same]
  · rw [width]
    refine congrArg Stamp.width (Stamp.persist below ?_ ?_).symm
    · rw [y]; exact p.before
    · unfold Stamp.gate at late ⊢; rwa [x,y]

/-- And its bit is that of the center, when the center is far enough into its stage. -/
theorem bit (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c i t)
    (after : (L.tag t).start + dist e.j i < L.age t) :
    (face e L.c i t).bit = (face e L.c L.m t).bit := by
  obtain ⟨O,now,_⟩ := view seed lo cap ok
  refine flagNow (e:=L.round) seed O L.born.mid now st ?_
  rw [show drift L.round.j.s i = dist e.j i from drift_dist (e:=e) i]
  exact after

/-- The record of a standing cell is a legal one. -/
theorem legal (seed : Seeded) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c i t) :
    (face e L.c i t).start + e.j.s.plan.R ≤ (face e L.c i t).stop ∧ (face e L.c i t).start ≤ (face e L.c i t).age ∧
      (face e L.c i t).age ≤ (face e L.c i t).stop := st.valid seed cap ok

/-- A cell which has not entered the stage of the center has the size at which that stage began, and is at its end. -/
theorem behind (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) (st : stands L.round L.c i t)
    {v : ℕ} (p : Phase e.j.s.plan.R (L.age t) (L.tag t) v) (after : ageAt e L.c i t ≤ (L.tag t).start)
    (pos : 0 < (L.tag t).start) (close : (L.tag t).start ≤ ageAt e L.c i t + 100000000*v) :
    (face e L.c i t).size = v ∧
      ((face e L.c i t).age = (L.tag t).start ∧ ((face e L.c i t).stop = (L.tag t).start ∨
          (face e L.c i t).start = (L.tag t).start ∧ (face e L.c i t).stop = (L.tag t).start + e.j.s.plan.R*v) ∨
        (face e L.c i t).age < (L.tag t).start ∧ (face e L.c i t).stop = (L.tag t).start ∧
          ∃ w, (face e L.c i t).stop = (face e L.c i t).start + e.j.s.plan.R*w ∧ v ≤ 2*w+1 ∧ 1 ≤ w) := by
  obtain ⟨O,now,f,_,book,tag,_,ph⟩ := view seed lo cap ok
  obtain ⟨below,_,_⟩ := ages seed lo cap ok st
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have mine : stamp (col e.j L.c i.val t).core.val = Stamp.series e.j.s.plan.R f (ageAt e L.c i t) := book t le_rfl i st
  rw [tag] at p after pos close ⊢
  obtain ⟨lim,sa,step,s₀,l₀⟩ := Stamp.turned _ pos
  generalize hσ : (Stamp.series e.j.s.plan.R f (L.age t)).start = σ at *
  obtain ⟨w,q⟩ := ph (σ-1) (by omega)
  obtain ⟨w₀,q₀⟩ := ph σ sa
  have wide : 400000000*w ≤ e.j.s.plan.R*w := Nat.mul_le_mul_right w large
  have wpos := q.pos
  have span := q.span
  rw [lim] at span
  have width : (Stamp.series e.j.s.plan.R f (σ-1)).width = v ∧ Stamp.series e.j.s.plan.R f σ = ⟨σ,σ+e.j.s.plan.R*v,v⟩ := by
    have far : σ-1+2 ≠ (Stamp.series e.j.s.plan.R f (σ-1)).gate := by
      unfold Stamp.gate; rw [lim]; omega
    rw [Stamp.later,ite_eq_right far,Stamp.roll,ite_eq_left (by omega),show σ-1+1 = σ by omega] at step
    have a : (Stamp.series e.j.s.plan.R f σ).limit = σ + e.j.s.plan.R*(Stamp.series e.j.s.plan.R f (σ-1)).width := by rw [step]
    have b := p.span
    rw [hσ,←l₀,a] at b
    have same : (Stamp.series e.j.s.plan.R f (σ-1)).width = v :=
      Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by omega)
    rw [same] at step
    exact ⟨same,step⟩
  have hi := q.hi
  rw [width.1] at hi
  rcases after.lt_or_eq with less|eq
  · have before : ageAt e L.c i t ≤ σ-1 := by omega
    obtain ⟨x,y⟩ := Stamp.back (a:=σ-1) (d:=ageAt e L.c i t) (R:=e.j.s.plan.R) (f:=f) before (by omega)
    have rough : rawStamp (col e.j L.c i.val t).core.val = Stamp.series e.j.s.plan.R f (ageAt e L.c i t) := by
      rw [←mine]
      refine (Pressure.raw ?_).symm
      rw [mine,x]
      change _ < ageAt e L.c i t
      omega
    have persist : Stamp.series e.j.s.plan.R f (σ-1) = Stamp.series e.j.s.plan.R f (ageAt e L.c i t) := by
      refine Stamp.persist before ?_ ?_
      · rw [y,lim]; omega
      · unfold Stamp.gate; rw [x,y,lim]; omega
    refine ⟨(congrArg Stamp.width rough).trans ((congrArg Stamp.width persist).symm.trans width.1),.inr ⟨less,?_,w,?_,hi,wpos⟩⟩
    · exact (congrArg Stamp.limit rough).trans (y.trans lim)
    · have a : (face e L.c i t).stop = σ := (congrArg Stamp.limit rough).trans (y.trans lim)
      have b : (face e L.c i t).start = _ := (congrArg Stamp.start rough).trans x
      rw [a,b]; exact span
  · rw [eq,width.2] at mine
    refine ⟨(stampWidth _).symm.trans (congrArg Stamp.width mine),.inl ⟨eq,?_⟩⟩
    by_cases turn : (col e.j L.c i.val t).core.val.age.val = (col e.j L.c i.val t).core.val.stageEnd.val
    · exact .inl (turn.symm.trans eq)
    · right
      have rough : stamp (col e.j L.c i.val t).core.val = rawStamp (col e.j L.c i.val t).core.val := ite_eq_right turn
      rw [rough] at mine
      exact ⟨congrArg Stamp.start mine,congrArg Stamp.limit mine⟩

end Life
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.entered
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.bit
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.behind
