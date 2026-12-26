module

public import Race.Kin

/-! §§13.3, 14.12. A germ cell off the center needs the next cell toward the center. Its inner edge is never
protected, so without that cell it is charged on every call, and it is gone when its timer has run down. A new one is
made only by that cell. So a germ cell which is seen had its inner neighbour within one timer before. -/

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
variable {g : Goal} {e : Round g} {y w : ℤ} {c : ℤ} {i k : Address e.j.s} {r : Bool} {a b q t u v : Time}

/-- The last commitment of a germ before the date q, and the read which it answers. -/
theorem lastCall (init : e.j.startBirth) (space : inner (installed g).plan e.j.n e.x y)
    (cap : q ≤ e.stop) (live : (e.j.data y q).kind = .germ) :
    ∃ u v, ⌊u⌋₊ < ⌊v⌋₊ ∧ u+e.j.s.low/4 ≤ v ∧ v ≤ q ∧ v < u+e.j.s.high ∧
      (∀ t ∈ Set.Icc v q, e.j.h y t = e.j.h y q) ∧ (∀ t, u ≤ t → t < v → e.j.h y t = e.j.h y u) ∧
      Follows (sight e.j y u) (e.j.data y q) ∧ q ≤ v+e.j.s.high := by
  let j := e.j
  have r := j.ground.regular.right
  have f := j.ground.regular.finite
  obtain ⟨v,early,sw,eq,last⟩ := Thirteen.latest r f y q
  change j.h y q = j.h y v at eq
  have checked := dayGuard e.waiting.1 space (((early.trans cap).trans e.time).trans le_self_add)
  change (j.cell (j.h y q)).2.kind = .germ at live
  rw [eq] at live
  have old : ¬Control.firstRead (j.data y v) :=
    fun h => Kind.noConfusion (h.1.symm.trans live)
  have on : j.present y v := ((installed g).present _ _).mpr
    (live.trans_ne (by decide : Kind.germ ≠ .vac))
  obtain ⟨l,stamp,next,present,_,_⟩ := Stage.trace_old init checked sw on old
  obtain ⟨u,start,lag,upper,seen,act⟩ := Fourteen.observation j.ok.2 r f stamp next present checked
  have lower : u+j.s.low/4 ≤ v := lag
  have uv : u < v := (lt_add_of_pos_right _ (by have := (limits j.s).2.2.1;positivity :
    (0:Time) < j.s.low/4)).trans_le lower
  refine ⟨u,v,?_,lower,early,upper,fun t ht => ?_,fun t ut small => ?_,?_,?_⟩
  · obtain ⟨m,date⟩ := switches_integer (Nineteen.grid (installed g).qread j.w j.n) sw
    rw [date] at uv ⊢
    rw [Nat.floor_natCast]
    exact (Nat.floor_lt zero_le).mpr uv
  · by_contra diff
    obtain ⟨a,x,z,b⟩ := Thirteen.change_between r ht.2 (Ne.symm diff)
    exact (ht.1.trans_lt x).not_ge (last a z b)
  · by_contra diff
    obtain ⟨a,x,z,b⟩ := Thirteen.change_between r ut diff
    exact small.not_ge ((next.2.2 a (start.trans x) b).trans z)
  · change Follows _ (j.cell (j.h y q)).2
    rw [eq];exact j.physical _ _ _ act
  · obtain ⟨z,after,soon⟩ := nextAt (j:=j) on checked
    by_contra! late
    exact after.1.not_ge (last z (soon.trans late.le) after.2.1)

theorem markedAt.same {p : ℤ} (h : markedAt e y p t) (eq : e.j.h y q = e.j.h y t) : markedAt e y p q := by
  unfold markedAt Stage.data at *
  rwa [eq]

/-- A germ which is seen at t has stood since a, or it was made after a and has stood since then. -/
theorem stretch (init : e.j.startBirth) (space : inner (installed g).plan e.j.n e.x y) {p : ℤ}
    (cap : t ≤ e.stop) (live : markedAt e y p t) (early : a ≤ t) :
    (∀ s ∈ Set.Icc a t, markedAt e y p s) ∨
    ∃ u v, a < v ∧ v ≤ t ∧ ⌊u⌋₊ < ⌊v⌋₊ ∧ u < v ∧ v < u+e.j.s.high ∧ (e.j.data y u).kind ≠ .germ ∧
      Follows (sight e.j y u) (e.j.data y v) ∧ ∀ s ∈ Set.Icc v t, markedAt e y p s := by
  suffices ∀ n, ∀ t : Time, ⌊t⌋₊ = n → t ≤ e.stop → markedAt e y p t → a ≤ t →
      (∀ s ∈ Set.Icc a t, markedAt e y p s) ∨
      ∃ u v, a < v ∧ v ≤ t ∧ ⌊u⌋₊ < ⌊v⌋₊ ∧ u < v ∧ v < u+e.j.s.high ∧ (e.j.data y u).kind ≠ .germ ∧
        Follows (sight e.j y u) (e.j.data y v) ∧ ∀ s ∈ Set.Icc v t, markedAt e y p s from
    this _ t rfl cap live early
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date cap live early
    obtain ⟨u,v,less,lag,vt,up,after,before,step,_⟩ := lastCall init space cap live.1
    have uv : u < v := (lt_add_of_pos_right _ (by have := (limits e.j.s).2.2.1;positivity :
      (0:Time) < e.j.s.low/4)).trans_le lag
    by_cases late : v ≤ a
    · exact .inl fun s h => live.same (after s ⟨late.trans h.1,h.2⟩)
    have late := not_le.mp late
    have tail : ∀ s ∈ Set.Icc v t, markedAt e y p s := fun s h => live.same (after s h)
    have atV : e.j.data y v = e.j.data y t := congrArg (fun h => (e.j.cell h).2) (after v ⟨le_rfl,vt⟩)
    by_cases was : (e.j.data y u).kind = .germ
    swap
    · exact .inr ⟨u,v,late,vt,less,uv,up,was,by rw [atV]; exact step,tail⟩
    have old : markedAt e y p u :=
      ⟨was,(congrArg Subtype.val (captured step was live.1).1).symm.trans live.2⟩
    have join (s : Time) (us : u ≤ s) (st : s ≤ t) : markedAt e y p s := by
      rcases lt_or_ge s v with h|h
      · exact old.same (before s us h)
      · exact tail s ⟨h,st⟩
    rcases le_total u a with ua|au
    · exact .inl fun s h => join s (ua.trans h.1) h.2
    rcases ih _ (date ▸ less.trans_le (Nat.floor_mono vt)) u rfl ((uv.le.trans vt).trans cap) old au with all|⟨x,z,az,zu,xl,xz,zx,no,call,rest⟩
    · exact .inl fun s h => (le_total s u).elim (fun k => all s ⟨h.1,k⟩) fun k => join s k h.2
    · exact .inr ⟨x,z,az,zu.trans (uv.le.trans vt),xl,xz,zx,no,call,
        fun s h => (le_total s u).elim (fun k => rest s ⟨h.1,k⟩) fun k => join s k h.2⟩

/-- Without its inner neighbour a germ cell is charged. -/
theorem lone_charged {s : Level} {i : Input (Control.S s)} (germ : i.center.2.kind = .germ)
    (inside : ¬outward (cells i).center r) (off : (cells i).center.addr.val ≠ center s)
    (late : 0 < (cells i).center.age.val) (small : (cells i).center.age.val < s.U-1)
    (lone : ¬alignedGerm i r) : charged i := by
  refine .inr (.inr (.inl ⟨r,?_,.inl ?_,.inr (.inl (by rw [germ]; decide))⟩))
  · rintro ⟨⟨seen,_,_,same|split,_⟩,_⟩
    · exact lone ⟨seen,same.2.2.1.mp germ,same.2.1⟩
    · rcases split.crossing with k|k
      · exact late.ne' k.2.1
      · have top : (cells i).center.age.val = s.U-1 := k.2.2
        omega
  · rintro (h|h|h|h)
    · exact Kind.noConfusion (germ.symm.trans h.1)
    · have := h.1
      change i.center.2.kind.extension r at this
      rw [germ] at this
      simp [Kind.extension] at this
    · obtain ⟨⟨D,k⟩,_⟩ := h
      exact Kind.noConfusion (germ.symm.trans k)
    · exact h.2.1.elim inside off

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.stretch
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.lone_charged
