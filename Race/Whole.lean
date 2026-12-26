module

public import Race.Place

/-! §21.11. A cell which bids, in a home which is whole: it shows the size and the bit of the last run of the stage. -/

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

/-- A cell k which bids at the date t stands for the run j: it has two digits less at most, or no more, and its bit. -/
structure Speaks (j : Run e) (c : ℤ) (k : Address e.j.s) (t : Time) : Prop where
  place : j.L.c = c
  early : (j.n:Time) ≤ t
  room : 2*(t+10*e.j.s.high) + (e.j.s.plan.R*j.size:ℕ)*e.j.s.high ≤ 2*(j.stop:Time)
  passed : (face e c k t).start + ((face e c k t).stop-(face e c k t).start)/10 ≤ (face e c k t).age + 1
  shows : 4*(face e c k t).size ≤ j.size ∨ (face e c k t).size ≤ j.size ∧ j.part ≠ .wait ∧
    ∀ l, dist e.j l ≤ dist e.j k → here e c l t → ageAt e c k t ≤ ageAt e c l t → (face e c l t).bit = j.bit

variable {L : Life e}

theorem Life.speaks (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t) (cap : t ≤ e.stop) (ok : L.sound t) (on : here e L.c k t)
    (late : (L.b:Time) + 4096*(dist e.j k:Time)*e.j.s.high ≤ t) (b : Bids e.j.s.plan.R (face e L.c k t) (dist e.j k)) :
    ∃ j : Run e, Speaks j L.c k t := by
  have st := L.stand k on late
  obtain ⟨O,core,f,v,book,tag,p,ph⟩ := L.view seed lo cap ok
  rw [←tag] at p
  obtain ⟨below,above,near'⟩ := L.ages seed lo cap ok st
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have wide : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v large
  have pos := p.pos
  have span := p.span
  have hi := p.hi
  have before := p.before
  have after := p.after
  have far := b.far
  have due := b.late
  have soon := b.soon
  have wideX : 400000000*(face e L.c k t).size ≤ e.j.s.plan.R*(face e L.c k t).size := Nat.mul_le_mul_right _ large
  have hage : ageAt e L.c k t = (face e L.c k t).age := rfl
  rw [hage] at below above
  -- the cell has entered the stage
  have entered : (L.tag t).start < (face e L.c k t).age := by
    by_contra! no
    have pos' : 0 < (L.tag t).start := by omega
    obtain ⟨z,q⟩ := L.behind seed lo cap ok st p no pos' (by rw [hage]; omega)
    rcases q with ⟨eq,q|⟨q,q'⟩⟩|⟨less,q,_⟩ <;> omega
  obtain ⟨s,τ,young,old⟩ := L.entered seed lo cap ok st p entered
  rw [hage] at young old
  have gate : (L.tag t).gate = (L.tag t).start + e.j.s.plan.R*v/10 := by
    unfold Stamp.gate; rw [span,Nat.add_sub_cancel_left]
  have past : (L.tag t).gate ≤ (face e L.c k t).age + 1 := by
    by_contra! no
    rw [young no] at due
    omega
  have size := old past
  have grown : e.j.s.plan.R*v ≤ e.j.s.plan.R*(face e L.c k t).size := by
    rw [size]; exact Nat.mul_le_mul_left _ p.lo
  -- the run
  have fl : (⌊t⌋₊:Time) ≤ t := Nat.floor_le zero_le
  have same : L.age ⌊t⌋₊ = L.age t := Run.ageGrid L (Nat.floor_natCast _)
  have data : e.j.h (body e.j L.c L.m.val) ⌊t⌋₊ = e.j.h (body e.j L.c L.m.val) t := sameGrid _ (Nat.floor_natCast _)
  have tagSame : L.tag ⌊t⌋₊ = L.tag t := congrArg (fun x => stamp (e.j.cell x).2.core.val) data
  have bitSame : (face e L.c L.m ⌊t⌋₊).bit = (face e L.c L.m t).bit := congrArg (fun x => (e.j.cell x).2.core.val.dominant) data
  obtain ⟨j,rfl,jn,upto,v',p',cases,bit⟩ := L.partAt seed (Nat.le_floor lo) (fl.trans cap) (ok.earlier fl)
  rw [same,tagSame] at p' cases
  rw [same] at upto
  have vv : v' = v := by
    have := p'.span
    exact Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large : 0 < e.j.s.plan.R) (by omega)
  subst vv
  obtain ⟨part,js⟩ : j.part = .last ∧ j.size = (j.L.tag t).width := by
    rcases cases with ⟨_,_,q⟩|⟨_,_,q⟩|⟨a,b,_⟩
    · omega
    · omega
    · exact ⟨a,b⟩
  have jt : (j.n:Time) ≤ t := (Nat.cast_le.mpr jn).trans fl
  have limit : j.part.upto j.tag = (j.L.tag t).limit := by
    have x : j.tag.start < j.L.age j.n ∧ j.tag.gate = j.L.age j.n + 1 := by
      have age := j.age
      rw [part] at age
      change j.L.age j.n = j.tag.gate - 1 at age
      obtain ⟨w,q,_⟩ := j.seen seed
      have := q.span
      have := q.pos
      have : 400000000*w ≤ e.j.s.plan.R*w := Nat.mul_le_mul_right w large
      unfold Stamp.gate at age ⊢
      omega
    rw [part] at upto ⊢
    change j.L.age t < j.tag.limit at upto
    change j.tag.limit = _
    have first := Run.agesTo seed j.L (by exact_mod_cast j.lo) jt cap ok
    have was : j.tag = Stamp.series e.j.s.plan.R f (j.L.age j.n) :=
      book j.n jt j.L.m (j.L.core seed (by exact_mod_cast j.lo) j.cap j.ok)
    rw [tag]
    rw [was] at upto ⊢
    exact (Stamp.forward first upto).2.symm
  refine ⟨j,rfl,jt,j.roomy seed jt cap ok ?_,by rw [s,τ]; exact past,.inr ⟨(size.trans js.symm).le,by rw [part]; simp,fun l near'' onl age => ?_⟩⟩
  · rw [limit,js,←size]
    omega
  · have stl := j.L.stand l onl (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr near'') zero_le) zero_le) _) late)
    rw [bit (by rw [part]; simp),bitSame]
    refine j.L.bit seed lo cap ok stl ?_
    omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.speaks
