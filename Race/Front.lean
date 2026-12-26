module

public import Race.Bump
public import Race.Weak

/-! §§14.16, 21.11. One whole step of a bidder at one place, whatever stands there first: a weaker cell at the place, a
weaker cell off the grid which covers it, or nothing. The place is taken after a bounded number of periods. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {w x y z : ℤ} {T a b d q t u v : Time} {r : Bool} {L m : ℕ}

namespace Press
variable (P : Press e (pitch e z r) z r L a b T) (seed : Seeded)
include P seed

/-- A weaker cell at the place reads a bidder which backs it. -/
theorem backs (day : q ∈ Set.Icc a b) (on : e.j.present (pitch e z r) q) : Backed (sight e.j (pitch e z r) q) r L := by
  have p := P.posts q day
  obtain ⟨s,adj⟩ := P.donor seed day on
  have paid := day.2.trans P.cap
  have B := unitB e
  have W := P.loose q day on
  have tint : (e.j.data (pitch e z r) q).core.val.color = (e.j.data z q).core.val.color :=
    P.dyed.hue _ _ ((P.close4 seed day on).trans (by omega)) (by rw [sub_self,abs_zero];omega) q paid q paid on
      (((installed g).present _ _).mpr (p.germ.trans_ne (by decide : Kind.germ ≠ .vac)))
  have belt := nearGuard (P.dyed.nearby (y:=z) (by rw [sub_self,abs_zero];omega))
  have room : germEnd e.j.s false < (e.j.data z q).sprout.addr.val ∧ (e.j.data z q).sprout.addr.val < germEnd e.j.s true := p.room
  constructor
  · rw [s]; exact p.reserve
  · rw [s]; exact p.germ
  · rw [s]; exact p.large
  · rw [s]; exact p.bit
  · rw [s]; exact p.grows
  · rw [s]; exact room
  · exact adj.mpr rfl
  · rw [s]; exact p.wish
  · rw [s]; exact p.make
  · rw [s]; exact p.clean
  · rw [s]; exact calmInk seed belt (paid.trans P.dyed.cap) p.germ
  · rw [s]; exact tint
  · rcases actualSide e.j (pitch e z r) q (!r) with empty|⟨w,near,live,eq⟩
    · rw [empty]; left; change Kind.vac.strength < _; decide
    · rw [eq]; exact (W.behind w near live).lower _
  · intro u
    exact orders seed (P.dyed.nearby ((P.close4 seed day on).trans (by omega))) (paid.trans P.dyed.cap) u (!u)
  · intro old
    obtain ⟨age,due,small,off⟩ := W.dates old
    refine ⟨age,due,⟨⟨by rw [s]; exact tint,small⟩,?_⟩,W.here.lower _⟩
    rw [s]; exact off

/-- What stands at the place is taken before the price is spent. -/
theorem grid (from₀ : a ≤ t) (room : t+(2*p₁+3:ℕ)*e.j.s.high ≤ b) (sw : switch e.j.h (pitch e z r) t)
    (on : e.j.present (pitch e z r) t) :
    ∃ u v, t < u ∧ u < v ∧ v ≤ b ∧ Taking e.j (pitch e z r) r L u v := by
  have press : ∀ fuel : ℕ, ∀ t, a ≤ t → t+(fuel+1:ℕ)*e.j.s.high ≤ b → switch e.j.h (pitch e z r) t →
      e.j.present (pitch e z r) t → ((e.j.data (pitch e z r) t).kind = .germ → Fourteen.left (e.j.data (pitch e z r) t).death ≤ fuel) →
      ∃ u v, t < u ∧ u < v ∧ v ≤ b ∧ Taking e.j (pitch e z r) r L u v := by
    intro fuel
    induction fuel with
    | zero =>
      intro t from₀ room sw on left
      rw [zero_add,Nat.cast_one,one_mul] at room
      obtain ⟨q,v,tq,qv,vt,_,day,eq,here,_,_,step⟩ := P.turn seed from₀ room on sw
      rcases (P.loose q day here).here with old|⟨old,_⟩
      · exact ⟨q,v,tq,qv,vt.trans room,old,P.backs seed day here,step⟩
      · have := (Fourteen.range (e.j.data (pitch e z r) t).death (by decide)).1
        have := left (eq ▸ old)
        omega
    | succ n ih =>
      intro t from₀ room sw on left
      have sum : t+(n+1+1:ℕ)*e.j.s.high = t+e.j.s.high+(n+1:ℕ)*e.j.s.high := by push_cast; ring
      have one : t+e.j.s.high ≤ b := (le_self_add.trans_eq sum.symm).trans room
      obtain ⟨q,v,tq,qv,vt,swv,day,eq,here,_,_,step⟩ := P.turn seed from₀ one on sw
      rcases (P.loose q day here).here with old|⟨old,_⟩
      · exact ⟨q,v,tq,qv,vt.trans one,old,P.backs seed day here,step⟩
      have c := (P.backs seed day here).death step old
      change match Fourteen.next (e.j.data (pitch e z r) q).death with
        | none => _ | some w => _ at c
      have av : a ≤ v := day.1.trans qv.le
      have rest : v+(n+1:ℕ)*e.j.s.high ≤ b := ((add_le_add_left vt _).trans_eq sum.symm).trans room
      have go (onv : e.j.present (pitch e z r) v) (l : (e.j.data (pitch e z r) v).kind = .germ → Fourteen.left (e.j.data (pitch e z r) v).death ≤ n) :
          ∃ u v, t < u ∧ u < v ∧ v ≤ b ∧ Taking e.j (pitch e z r) r L u v := by
        obtain ⟨u,v',h⟩ := ih v av rest swv onv l
        exact ⟨u,v',(tq.trans qv).trans h.1,h.2⟩
      cases h : Fourteen.next (e.j.data (pitch e z r) q).death with
      | none =>
        rw [h] at c
        exact go (((installed g).present _ _).mpr (Eq.trans_ne c (by decide : Kind.latent ≠ .vac)))
          fun k => Kind.noConfusion (k.symm.trans c)
      | some w =>
        rw [h] at c
        have less := Fourteen.drops _ (by decide) h
        have := left (eq ▸ old)
        rw [eq] at less
        exact go (((installed g).present _ _).mpr (c.1.trans_ne (by decide : Kind.germ ≠ .vac))) fun _ => by rw [c.2]; omega
  exact press (2*p₁+2) t from₀ room sw on fun _ => (Fourteen.range _ (by decide)).2.trans (by omega)

end Press

/-- The bidder z of size L stands during [a,b], and all that can stand in its way loses to it. -/
structure Front (e : Round g) (z : ℤ) (r : Bool) (L : ℕ) (a b T : Time) : Prop where
  dyed : Dyed e z T
  cap : b ≤ T
  late : 2*e.j.s.high ≤ a
  posts : ∀ t ∈ Set.Icc a b, Posts (e.j.data z t) r L
  loose : ∀ t ∈ Set.Icc a b, ∀ y, Seventeen.site (pitch e z r) e.j.s.B (!r) y → e.j.present y t → Loose e y z r L t

/-- Periods for one step. -/
def stride : ℕ := 6*p₁+635

theorem Front.takes (F : Front e z r L a b T) (seed : Seeded) (span : a+(stride:Time)*e.j.s.high ≤ b) :
    ∃ u v, a < u ∧ u < v ∧ v ≤ b ∧ Taking e.j (pitch e z r) r L u v := by
  have B := unitB e
  have sum : a+(stride:Time)*e.j.s.high = a+e.j.s.high+(4*p₁+631:ℕ)*e.j.s.high+(2*p₁+3:ℕ)*e.j.s.high := by
    unfold stride; push_cast; ring
  have one : a+e.j.s.high+(4*p₁+631:ℕ)*e.j.s.high ≤ b := (le_self_add.trans_eq sum.symm).trans span
  have ab : a ≤ b := le_self_add.trans span
  have P : Press e (pitch e z r) z r L a b T := ⟨F.dyed,F.cap,by
    cases r <;> simp [pitch,Ten.shift,Ten.nearSide] <;> omega,F.posts,fun t ht on => F.loose t ht _ (.inl rfl) on⟩
  have regular := e.j.ground.regular
  -- from an empty place on
  have empty (s : Time) (as : a ≤ s) (sa : s ≤ a+e.j.s.high) (no : ¬e.j.present (pitch e z r) s) :
      ∃ u v, a < u ∧ u < v ∧ v ≤ b ∧ Taking e.j (pitch e z r) r L u v := by
    have cap' : s+(4*p₁+631:ℕ)*e.j.s.high ≤ b := (add_le_add_left sa _).trans one
    by_cases h : ∃ t ∈ Set.Icc s (s+(4*p₁+631:ℕ)*e.j.s.high), e.j.present (pitch e z r) t
    · obtain ⟨t,ht,on⟩ := h
      obtain ⟨c,sc,ct,birth,sw,_⟩ := Seventeen.last_birth regular ht.1 no on
      have room : c+(2*p₁+3:ℕ)*e.j.s.high ≤ b :=
        ((add_le_add_left ((ct.trans ht.2).trans (add_le_add_left sa _)) _).trans_eq sum.symm).trans span
      obtain ⟨u,v,cu,h⟩ := P.grid seed (as.trans sc.le) room sw birth.1
      exact ⟨u,v,(as.trans_lt sc).trans cu,h⟩
    · push Not at h
      exact (Queue.ends ⟨F.dyed,cap'.trans F.cap,F.late.trans as,
        fun t ht => F.posts t ⟨as.trans ht.1,ht.2.trans cap'⟩,h,
        fun t ht y hy on => F.loose t ⟨as.trans ht.1,ht.2.trans cap'⟩ y (.inr hy) on⟩ seed le_rfl).elim
  by_cases on : e.j.present (pitch e z r) a
  swap
  · exact empty a le_rfl le_self_add on
  obtain ⟨s,next,up⟩ := nextAt (j:=e.j) on (dayGuard e.waiting.1 (P.dyed.nearby ((aside P.side).trans (by omega))).inside
    ((((ab.trans P.cap).trans P.dyed.cap).trans e.time).trans le_self_add))
  by_cases on' : e.j.present (pitch e z r) s
  swap
  · exact empty s next.1.le up on'
  have room : s+(2*p₁+3:ℕ)*e.j.s.high ≤ b :=
    ((add_le_add_left (up.trans le_self_add) _).trans_eq sum.symm).trans span
  obtain ⟨u,v,cu,h⟩ := P.grid seed next.1.le room next.2.1 on'
  exact ⟨u,v,next.1.trans cu,h⟩

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Front.takes
