module

public import Race.Elder

/-! §21.9. A place can be used again. When the center of a home is born anew at a place, what is left of the
older home there has gone, cell after cell, long before the new home gets so large, and the new center
has no record of the older arms. If it had one it would be charged on every call and would not stand. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r q : Bool} {a t u v w : Time} {b : ℕ}

/-- A cell in sight beside a cell of the home is not at its last age, so it is no sibling across the cut. -/
theorem severed_near (seed : Seeded) (home : housed e c) (st : here e c i u)
    (h : severed (atCol e.j c i.val u) r) (cap : u ≤ e.stop) (space : ∃ l : Address e.j.s, l.val = i.val + sign r) :
    charged (atCol e.j c i.val u) := by
  refine .inr (.inr (.inl ⟨r,?_,.inr h,.inr (.inl ?_)⟩))
  swap
  · change (e.j.data (body e.j c i.val) u).kind ≠ .member
    rw [st.1]; decide
  rintro ⟨⟨seen,_,live,same|split,_⟩,_⟩
  · exact h.2.2.2 ⟨seen,same.2.2.1.mp st.1,same.2.1⟩
  have ages := stages e.j.s
  obtain ⟨l,pos⟩ := space
  obtain ⟨-,side⟩ := Stage.nearby (j:=e.j) (x:=body e.j c i.val) (t:=u) seen
  change ((atCol e.j c i.val u).side r).2 = e.j.data (donor e.j (body e.j c i.val) r) u at side
  rw [donorBody,←pos] at side
  have young := hereYoung seed (home i) cap st
  rcases split.crossing with k|k
  · have top : ((atCol e.j c i.val u).side r).2.core.val.age.val = e.j.s.U-1 := k.2.2
    have live : ((atCol e.j c i.val u).side r).2.kind.live := live
    rw [side] at top live
    have germ : (e.j.data (body e.j c l.val) u).kind = .germ := by
      by_contra no
      exact no (noMembers seed g e _ (home.roomy l) u cap live)
    have small := beforeCompute g e (seed g e.j) (room1024 e) _ (home l) u cap germ
    change _ < e.j.s.compute at small
    omega
  · have top : (col e.j c i.val u).core.val.age.val = e.j.s.U-1 := k.2.2
    omega

/-- The center m of a home is born between the dates b and b+1 and stands for 9000 calls. -/
structure Newborn (e : Round g) (c : ℤ) (m : Address e.j.s) (b : ℕ) : Prop where
  mid : m.val = center e.j.s
  gone : ¬here e c m b
  stand : ∀ t : Time, (↑(b+1):Time) ≤ t → t ≤ b+9000*e.j.s.high → here e c m t
  cap : (b:Time)+9000*e.j.s.high ≤ e.stop
  wide : (b:Time)+12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop

theorem high_one (e : Round g) : (1:Time) ≤ e.j.s.high := by
  have : 1 ≤ upper e.j.s.plan.R e.j.n := Nat.one_le_iff_ne_zero.mpr fun h => by
    have pos := (limits e.j.s).2.2.1.trans_le (limits e.j.s).2.2.2.1
    have : e.j.s.high = ((upper e.j.s.plan.R e.j.n:ℕ):Time) := rfl
    rw [this,h] at pos
    simp at pos
  change (1:Time) ≤ ((upper e.j.s.plan.R e.j.n:ℕ):Time)
  exact_mod_cast this

theorem beside (mid : m.val = center e.j.s) : ∃ l : Address e.j.s, l.val = m.val + sign r := by
  have ages := stages e.j.s
  have lo : center e.j.s + 1 < 3*(e.j.s.Q:ℤ) ∧ -(2*(e.j.s.Q:ℤ)) ≤ center e.j.s - 1 := by unfold center; omega
  rw [mid]
  cases r
  · exact ⟨⟨center e.j.s-1,by rw [Set.mem_Ico]; omega⟩,by simp [sign]; ring⟩
  · exact ⟨⟨center e.j.s+1,by rw [Set.mem_Ico]; omega⟩,by simp [sign]⟩

/-- A center which was not there at b is young for a while. -/
theorem center_young (seed : Seeded) (home : housed e c) (zero : dist e.j m = 0) (gone : ¬here e c m b) {N : ℕ} (lo : (b:Time) ≤ w) (hi : w ≤ b+(N:Time)*e.j.s.high) (cap : w ≤ e.stop) (on : here e c m w) :
    132*ageAt e c m w ≤ 2*N+134 := by
  have room := home.roomy
  rcases stretch (seed g e.j) (home m).inside cap on lo with all|⟨u,v,av,vt,_,uv,_,was,step,tail⟩
  · exact (gone (all b ⟨le_rfl,lo⟩)).elim
  have born : ageAt e c m v = 0 := by
    rcases madeBy seed room (vt.trans cap) (tail v ⟨le_rfl,vt⟩) uv.le step was with ⟨_,zero⟩|⟨k,r,inw,_⟩
    · exact zero
    · exact (inw.off zero).elim
  obtain ⟨n,spent,bill⟩ := paced e.waiting.1 (home m).inside vt ((cap.trans e.time).trans le_self_add)
    fun s hs => (tail s hs).1
  have ratio : 2*e.j.M.P.upper ≤ 3*e.j.M.P.lower := (limits e.j.s).2.2.2.2
  have pos : 0 < e.j.M.P.lower := (limits e.j.s).2.2.1
  have calls : n ≤ 2*N+1 := by
    rw [←Nat.cast_le (α:=Time)]
    refine le_of_mul_le_mul_right ?_ pos
    change w ≤ b+(N:Time)*e.j.M.P.upper at hi
    have scaled := mul_le_mul_of_nonneg_left ratio (zero_le (a:=(N:Time)))
    have extra : (0:Time) ≤ (N:Time)*e.j.M.P.lower := zero_le
    push_cast
    rify at av spent hi ratio pos scaled extra ⊢
    nlinarith
  simp only [show p₁ = 132 by rfl] at bill
  change (e.j.data (body e.j c m.val) v).core.val.age.val = 0 at born
  change 132*(e.j.data (body e.j c m.val) w).core.val.age.val ≤ _
  omega

namespace Newborn
variable (h : Newborn e c m b) (seed : Seeded) (home : housed e c)
include h

theorem dist0 : dist e.j m = 0 := by unfold dist; rw [h.mid]; simp

include seed home

/-- A center which was not there at b is young for a while. -/
theorem fledgling {N : ℕ} (lo : (b:Time) ≤ w) (hi : w ≤ b+(N:Time)*e.j.s.high) (cap : w ≤ e.stop) (on : here e c m w) :
    132*ageAt e c m w ≤ 2*N+134 := center_young seed home h.dist0 h.gone lo hi cap on

/-- Cells of the older home at distance d are gone after d timers, and there is no new one there for long. -/
theorem cleared (off : dist e.j i ≠ 0) (lo : (b:Time) + 270*(dist e.j i:Time)*e.j.s.high ≤ t)
    (hi : t ≤ b+9000*(dist e.j i:Time)*e.j.s.high) (cap : t ≤ e.stop) : ¬here e c i t := by
  intro on
  have H := high_one e
  obtain ⟨w,wt,late,k,mid,core,old⟩ := rootedElder seed home cap on
  obtain rfl : k = m := Subtype.ext (mid.trans h.mid.symm)
  have older := hereOld seed home.roomy cap on
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have R := Nat.mul_le_mul_right (dist e.j i) large
  have pos : 1 ≤ dist e.j i := Nat.one_le_iff_ne_zero.mpr off
  change 3*(e.j.s.plan.R*dist e.j i) ≤ 20*ageAt e c i t at older
  have after : (b:Time) ≤ w := by
    have all : slack e.j.s = 269*e.j.s.high := by
      unfold slack drain
      norm_num [p₁,p₀]; ring
    have pos' : (0:Time) ≤ (dist e.j i:Time)*e.j.s.high := zero_le
    rw [all] at late
    rify at lo late pos' ⊢
    nlinarith
  have := h.fledgling seed home (N:=9000*dist e.j i) after ((wt.trans hi).trans_eq (by push_cast; ring)) (wt.trans cap) core
  omega

/-- The new center has no record of an arm. -/
theorem bare (lo : (b:Time) ≤ t) (hi : t ≤ b+8192*e.j.s.high) (on : here e c m t) :
    (col e.j c m.val t).ends r = (col e.j c m.val t).core.val.addr := by
  by_contra far
  have H := high_one e
  have room := home.roomy
  have after : (↑(b+1):Time) ≤ t := by
    by_contra! early
    refine h.gone ((markedAt.grid e _ _ _).mpr ?_)
    have := (markedAt.grid e _ _ _).mp on
    have eq : ⌊t⌋₊ = b := (Nat.floor_eq_iff zero_le).mpr ⟨lo,by rwa [Nat.cast_succ] at early⟩
    rw [Nat.floor_natCast]
    rwa [eq] at this
  let s := max t (b+270*e.j.s.high)
  have ts : t ≤ s := le_max_left _ _
  have sb : (b:Time)+270*e.j.s.high ≤ s := le_max_right _ _
  have s8 : s ≤ b+8192*e.j.s.high :=
    max_le hi (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have full : drain e.j.s = 267*e.j.s.high := by unfold drain; norm_num [p₁,p₀]
  have fin : s + drain e.j.s ≤ b+9000*e.j.s.high := by
    rw [full]
    rify at s8 H ⊢
    linarith
  have span (x : Time) (tx : t ≤ x) (xs : x ≤ s + drain e.j.s) : here e c m x :=
    h.stand x (after.trans tx) (xs.trans fin)
  have capE := fin.trans h.cap
  obtain ⟨z,hz,no⟩ := drained (a:=s) (b:=s+drain e.j.s) e.waiting.1 (home m).inside
    ((capE.trans e.time).trans le_self_add) le_rfl fun u au ut _ => by
      have tu := ts.trans au.le
      have st := span u tu ut.le
      have capU := ut.le.trans capE
      have young := hereYoung seed (home m) capU st
      have ages := stages e.j.s
      have ready := (Gap15.affordable (s:=e.j.s) (huge g)).fit
      have kept := beyond_kept seed room capU tu (fun x hx => span x hx.1 (hx.2.trans ut.le)) far
      have lone : ¬alignedGerm (atCol e.j c m.val u) r := by
        intro seen
        obtain ⟨l,pos,there,_⟩ := seenBeside st seen
        have one : dist e.j l = 1 := by
          have := h.mid
          unfold dist
          cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at pos <;> omega
        refine h.cleared seed home (by omega) ?_ ?_ capU there
        · rw [one,Nat.cast_one,mul_one]
          exact sb.trans au.le
        · rw [one,Nat.cast_one,mul_one]
          exact ut.le.trans fin
      refine ⟨severed_near seed home st ⟨st.1,?_,kept,lone⟩ capU (beside h.mid),fun top => ?_⟩
      · change (col e.j c m.val u).core.val.age.val < Gap15.stopAt e.j.s
        omega
      · have top : (col e.j c m.val u).core.val.age.val = e.j.s.U-1 := top
        omega
  exact no (span z (ts.trans hz.1) hz.2).1

/-- §21.9. The place is clean enough: a home whose center is born anew is followed as from the start. -/
theorem clean (pos : b ≠ 0) : Fresh e.j c b := by
  have H := high_one e
  have at' (d : ℕ) : ((wave e.j b d:ℕ):Time) = b+4096*(d:Time)*e.j.s.high := by
    have hh : e.j.s.high = ((upper (installed g).plan.R e.j.n:ℕ):Time) := rfl
    rw [wave,ite_eq_right pos,hh]; push_cast; ring
  have mids (i : Address e.j.s) (z : dist e.j i = 0) : i = m := Subtype.ext (by have := h.mid; unfold dist at z; omega)
  have inTime (i : Address e.j.s) : ((wave e.j b (dist e.j i):ℕ):Time) ≤ e.stop := by
    refine le_trans ?_ h.wide
    rw [at']
    have far : dist e.j i ≤ 3*e.j.s.Q := by
      have := i.property
      rw [Set.mem_Ico] at this
      unfold dist center; omega
    have far : (dist e.j i:Time) ≤ 3*(e.j.s.Q:Time) := by exact_mod_cast far
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    calc 4096*(dist e.j i:Time) ≤ 4096*(3*(e.j.s.Q:Time)) := mul_le_mul_of_nonneg_left far zero_le
      _ = _ := by ring
  have quiet (i : Address e.j.s) (off : dist e.j i ≠ 0) (t : Time)
      (lo : (b:Time) + 270*(dist e.j i:Time)*e.j.s.high ≤ t) (hi : t ≤ wave e.j b (dist e.j i)) : ¬here e c i t := by
    refine h.cleared seed home off lo ?_ (hi.trans (inTime i))
    refine hi.trans ?_
    rw [at']
    exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le) _
  refine ⟨fun i on => ?_,fun i two t lo hi on => ?_,fun i zero t lo hi on => ?_,fun i one t lo hi on => ?_⟩
  · by_cases zero : dist e.j i = 0
    · obtain rfl := mids i zero
      rw [zero,at',Nat.cast_zero,mul_zero,zero_mul,add_zero] at on
      exact h.gone on
    · refine quiet i zero _ ?_ le_rfl on
      rw [at']
      exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le) _
  · refine quiet i (by omega) t ?_ hi on
    have cast : ((dist e.j i-1:ℕ):Time) + 1 = (dist e.j i:Time) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ dist e.j i)
    rw [at'] at lo
    change (b:Time)+4096*((dist e.j i-1:ℕ):Time)*e.j.s.high ≤ t+2048*e.j.s.high at lo
    generalize ((dist e.j i-1:ℕ):Time) = d at lo cast
    have two' : (2:Time) ≤ (dist e.j i:Time) := by exact_mod_cast two
    have := mul_le_mul_of_nonneg_right two' (zero_le (a:=e.j.s.high))
    rify at lo this cast H ⊢
    rw [←cast] at this ⊢
    nlinarith
  · obtain rfl := mids i zero
    rw [at'] at hi
    have hi : t ≤ b+8192*e.j.s.high := hi.trans_eq (by push_cast; ring)
    refine ⟨fun r => (congrArg Subtype.val (h.bare seed home lo hi on)).trans on.2,?_⟩
    have big : t ≤ b+9000*e.j.s.high :=
      hi.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    rcases lt_or_ge t (↑(b+1):Time) with early|late
    · refine (h.gone ((markedAt.grid e _ _ _).mpr ?_)).elim
      have on := (markedAt.grid e _ _ _).mp on
      have eq : ⌊t⌋₊ = b := (Nat.floor_eq_iff zero_le).mpr ⟨lo,by rwa [Nat.cast_succ] at early⟩
      rw [Nat.floor_natCast]
      rwa [eq] at on
    · exact (by
        have := h.fledgling seed home (N:=9000) lo (by exact_mod_cast big) (big.trans h.cap) on
        change ageAt e c i t ≤ 100000
        omega)
  · rw [at'] at hi
    have capT : t ≤ e.stop := by
      refine (hi.trans ?_).trans h.cap
      rw [Nat.cast_one,mul_one]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    have old := hereOld seed home.roomy capT on
    have large : 400000000 ≤ e.j.s.plan.R := huge g
    rw [one,mul_one] at old
    change 200000 ≤ (col e.j c i.val t).core.val.age.val
    omega

end Newborn
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Newborn.bare
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Newborn.clean
