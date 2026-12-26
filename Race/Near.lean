module

public import Race.Whole

/-! §21.9. A whole home over a few calls: what its cells show against the record of the center at the first date. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time}

/-- The age of a standing cell does not go down. -/
theorem older (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (at' : a ≤ t) (stay : ∀ s ∈ Set.Icc a t, here e c i s) :
    ageAt e c i a ≤ ageAt e c i t := by
  suffices ∀ n, ∀ t : Time, ⌊t⌋₊ = n → t ≤ e.stop → a ≤ t → (∀ s ∈ Set.Icc a t, here e c i s) →
      ageAt e c i a ≤ ageAt e c i t from this _ t rfl cap at' stay
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date cap at' stay
    have on := stay t ⟨at',le_rfl⟩
    obtain ⟨u,v,less,lag,vt,up,same,rest,step,soon⟩ := lastCall (seed g e.j) (home i).inside cap on.1
    change Follows (atCol e.j c i.val u) (col e.j c i.val t) at step
    have uv : u ≤ v := le_self_add.trans lag
    have eq {x y : Time} (h : e.j.h (body e.j c i.val) x = e.j.h (body e.j c i.val) y) : ageAt e c i x = ageAt e c i y :=
      congrArg (fun z => (e.j.cell z).2.core.val.age.val) h
    have grow (was : (col e.j c i.val u).kind = .germ) : ageAt e c i u ≤ ageAt e c i t := by
      change (col e.j c i.val u).core.val.age.val ≤ (col e.j c i.val t).core.val.age.val
      rw [(readout step was on.1).2.1]
      exact advances (i:=atCol e.j c i.val u) was
    by_cases early : a ≤ u
    · have was := stay u ⟨early,uv.trans vt⟩
      exact (ih _ (date ▸ less.trans_le (Nat.floor_mono vt)) u rfl ((uv.trans vt).trans cap) early
        fun s hs => stay s ⟨hs.1,hs.2.trans (uv.trans vt)⟩).trans (grow was.1)
    by_cases late : v ≤ a
    · exact (eq (same a ⟨late,at'⟩)).le
    have hold := rest a (not_le.mp early).le (not_le.mp late)
    have was : (col e.j c i.val u).kind = .germ := by
      have := (stay a ⟨le_rfl,at'⟩).1
      change (e.j.cell (e.j.h (body e.j c i.val) a)).2.kind = .germ at this
      rw [hold] at this
      exact this
    exact (eq hold).trans_le (grow was)

/-- A standing cell takes at most five ages in each slack. -/
theorem hereSlows (home : inner (installed g).plan e.j.n e.x (body e.j c i.val)) (n : ℕ) : ∀ t : Time, t ≤ e.stop → a ≤ t →
    (∀ s ∈ Set.Icc a t, here e c i s) → t ≤ a + (n:Time)*slack e.j.s → ageAt e c i t ≤ ageAt e c i a + 5*n := by
  induction n with
  | zero =>
    intro t _ at' _ span
    rw [Nat.cast_zero,zero_mul,add_zero] at span
    rw [le_antisymm at' span]
    exact Nat.le_add_right _ _
  | succ n ih =>
    intro t cap at' stay span
    rcases le_total t (a + (n:Time)*slack e.j.s) with h|h
    · have := ih t cap at' stay h; omega
    have one := hereSlow home cap h (fun s hs => stay s ⟨le_self_add.trans hs.1,hs.2⟩)
      (span.trans_eq (by push_cast; ring))
    have := ih _ (h.trans cap) le_self_add (fun s hs => stay s ⟨hs.1,hs.2.trans h⟩) le_rfl
    omega

namespace Life
variable {L : Life e}

/-- Over a few calls the center takes at most one age. Either it stays in its stage, or it opens the next one. -/
theorem few (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (at' : a ≤ t) (cap : t ≤ e.stop) (ok : L.sound t)
    (span : t ≤ a + 5*e.j.s.high) {v : ℕ} (p : Phase e.j.s.plan.R (L.age a) (L.tag a) v) :
    (L.age t = L.age a ∨ L.age t = L.age a + 1) ∧
      (L.age t < (L.tag a).limit ∧ (L.tag t).start = (L.tag a).start ∧ (L.tag t).limit = (L.tag a).limit ∧
          Phase e.j.s.plan.R (L.age t) (L.tag t) v ∧ ((L.tag a).gate ≤ L.age a + 1 → (L.tag t).width = (L.tag a).width) ∧
          ((L.tag a).start < L.age a → (face e L.c L.m t).bit = (face e L.c L.m a).bit) ∨
        L.age t = L.age a + 1 ∧ L.age t = (L.tag a).limit ∧ (L.tag t).start = L.age t ∧ (L.tag t).width = (L.tag a).width ∧
          (L.tag t).limit = L.age t + e.j.s.plan.R*(L.tag a).width ∧
          Phase e.j.s.plan.R (L.age t) (L.tag t) (L.tag a).width) := by
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have oka := ok.earlier at'
  have sta := L.core seed lo (at'.trans cap) oka
  obtain ⟨O,st,f,v',book,tag,p',ph⟩ := L.view seed (lo.trans at') cap ok
  have tagA : L.tag a = Stamp.series e.j.s.plan.R f (L.age a) := book a at' L.m sta
  have up := Run.agesTo seed L lo at' cap ok
  have one : L.age t ≤ L.age a + 1 := spanMarch (e:=L.round) seed cap ok sta at' 1 (span.trans (add_le_add_right (by
    change 5*e.j.s.high ≤ ((1:ℕ):Time)*(25*e.j.s.high)
    rw [Nat.cast_one,one_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  refine ⟨by omega,?_⟩
  have before := p.before
  have pos := p.pos
  have pspan := p.span
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  by_cases less : L.age t < (L.tag a).limit
  · left
    have less' := less
    rw [tagA] at less'
    obtain ⟨x,y⟩ := Stamp.forward up less'
    rw [←tag] at p' x y
    rw [←tagA] at x y
    have sp := p'.span
    have vv : v' = v := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by omega)
    subst vv
    refine ⟨less,x,y,p',fun gate => ?_,fun after => ?_⟩
    · rw [tag,tagA]
      rw [tagA] at gate
      exact congrArg Stamp.width (Stamp.persist up less' gate)
    · exact tally.bit (e:=L.round) O seed L.born.mid sta at' after less
  · right
    have eq : L.age t = L.age a + 1 := by omega
    have lim : L.age t = (L.tag a).limit := by omega
    have now : L.tag t = ⟨L.age t,L.age t + e.j.s.plan.R*(L.tag a).width,(L.tag a).width⟩ := by
      rw [tag,eq,tagA,Stamp.series,Stamp.later,ite_eq_right,Stamp.roll,ite_eq_left]
      · rw [←tagA]; omega
      · rw [←tagA]; unfold Stamp.gate; omega
    rw [←tag] at p'
    have sp := p'.span
    rw [now] at sp
    have vv : v' = (L.tag a).width := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by
      change L.age t + _ = L.age t + _ at sp; omega)
    subst vv
    exact ⟨eq,lim,by rw [now],by rw [now],by rw [now],p'⟩

/-- The first stage has the length R. -/
theorem firstStage (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) {v : ℕ}
    (p : Phase e.j.s.plan.R (L.age t) (L.tag t) v) : (L.tag t).start = 0 → v = 1 := by
  intro zero
  obtain ⟨_,_,f,_,_,tag,_⟩ := L.view seed lo cap ok
  have op := (Stamp.opens (R:=e.j.s.plan.R) (f:=f) (L.age t)).2.2
  rw [←tag,zero] at op
  have sp := p.span
  rw [zero,←op] at sp
  change e.j.s.plan.R = 0 + e.j.s.plan.R*v at sp
  have large : 0 < e.j.s.plan.R := lt_of_lt_of_le (by norm_num) (huge g)
  exact (Nat.eq_of_mul_eq_mul_left large (by omega : e.j.s.plan.R*1 = e.j.s.plan.R*v)).symm

end Life
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.older
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.hereSlows
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.few
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.firstStage
