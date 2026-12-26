module

public import Cont.Marked

/-! **The clock of a frozen member moves only between its two neighbours.** A frozen member of a row changes its age by one only if both
neighbours are matched members and stand on the side to which it moves. So, if the ages of a row are LOW (at most B) or HIGH (the last R),
with B and R small, a move down leaves the cell low or high. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- The shortest age difference. -/
theorem offset_cases (x y : Age s) : (Fourteen.offset x y = (y.val:ℤ)-x.val ∨ Fourteen.offset x y = (y.val:ℤ)-x.val+s.U ∨
    Fourteen.offset x y = (y.val:ℤ)-x.val-s.U) ∧ -(s.U:ℤ) < 2*Fourteen.offset x y ∧ 2*Fourteen.offset x y ≤ s.U := by
  have ne : NeZero s.U := ⟨by have := stages s; omega⟩
  unfold Fourteen.offset Eight.amod
  have e := ZMod.coe_valMinAbs ((y.val:ZMod s.U)-(x.val:ZMod s.U))
  have b := ZMod.valMinAbs_mem_Ioc ((y.val:ZMod s.U)-(x.val:ZMod s.U))
  generalize ZMod.valMinAbs ((y.val:ZMod s.U)-(x.val:ZMod s.U)) = v at e b
  have d : ((v:ℤ):ZMod s.U) = (((y.val:ℤ)-x.val:ℤ):ZMod s.U) := by rw [e]; push_cast; rfl
  obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp d
  have hx := x.isLt
  have hy := y.isLt
  obtain ⟨b1,b2⟩ := b
  have hv : v = (y.val:ℤ)-x.val-(s.U:ℤ)*q := by omega
  have q1 : -2 < q := by by_contra h; push Not at h; nlinarith
  have q2 : q < 2 := by by_contra h; push Not at h; nlinarith
  refine ⟨?_,by omega,by omega⟩
  obtain h|h|h : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  all_goals subst h; omega

/-- One step of a modular age. -/
theorem adjust_cases (x : Age s) (r : Bool) : if r then ((Fourteen.adjust x (sign r)).val = x.val+1 ∨ (x.val+1 = s.U ∧ (Fourteen.adjust x (sign r)).val = 0))
    else ((Fourteen.adjust x (sign r)).val+1 = x.val ∨ (x.val = 0 ∧ (Fourteen.adjust x (sign r)).val+1 = s.U)) := by
  have ne : NeZero s.U := ⟨by have := stages s; omega⟩
  have hx := x.isLt
  have big : 2 < s.U := by have := stages s; unfold Level.U; omega
  cases r
  · simp only [Bool.false_eq_true,ite_false]
    have e : (Fourteen.adjust x (sign false)).val = ((x.val:ZMod s.U)+((-1:ℤ):ZMod s.U)).val := by unfold Fourteen.adjust sign; simp
    rw [e]
    rcases Nat.eq_zero_or_pos x.val with h|h
    · right
      refine ⟨h,?_⟩
      have : (x.val:ZMod s.U)+((-1:ℤ):ZMod s.U) = ((s.U-1:ℕ):ZMod s.U) := by
        rw [h,Nat.cast_sub (by omega)]; push_cast; simp
      rw [this,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]; omega
    · left
      have : (x.val:ZMod s.U)+((-1:ℤ):ZMod s.U) = ((x.val-1:ℕ):ZMod s.U) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [ite_true]
    have e : (Fourteen.adjust x (sign true)).val = ((x.val+1:ℕ):ZMod s.U).val := by unfold Fourteen.adjust sign; simp
    rw [e,ZMod.val_natCast]
    rcases Nat.lt_or_ge (x.val+1) s.U with h|h
    · left; exact Nat.mod_eq_of_lt h
    · right; exact ⟨by omega,by rw [show x.val+1 = s.U by omega]; exact Nat.mod_self _⟩

/-- **A frozen call.** The age stays, or both neighbours are matched members and the move is between them. A cell which goes
one up may be the centre, above both neighbours; a cell which goes down stays above its outer neighbour or crosses down. -/
theorem frozen_step (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member) (ice : (cells i).center.frozen.val ≠ 0)
    {B R : ℕ} (fit : 2*B+2*R+4 < s.U) (R1 : 1 ≤ R)
    (nb : ∀ r, i.adjacent r → Matched (cells i).center ((cells i).side r) r →
      ((cells i).side r).age.val ≤ B ∨ s.U ≤ ((cells i).side r).age.val+R)
    (own : (cells i).center.age.val ≤ B ∨ s.U ≤ (cells i).center.age.val+R) :
    z.core.val.age.val = (cells i).center.age.val ∨ z.core.val.age.val = (cells i).center.age.val+1 ∨ z.core.val.age.val ≤ B ∨ s.U ≤ z.core.val.age.val+R := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨fin,nt,_⟩
  swap
  · exact (ice (fin.2.2.2.1.resolve_right fun h => nt (.inl h.2.1))).elim
  rw [e] at eq
  have aa : z.core.val.age = ageOut i := congrArg Head.age eq
  rw [aa,ageOut,ite_eq_left ⟨m,ice⟩]
  unfold rephase
  split_ifs with mv
  rotate_left
  · exact .inl rfl
  · exact .inl rfl
  right
  have jp := fun r => Seventeen.Locus.both_positive mv r
  obtain ⟨_,_,_,_,mt,_⟩ := mv
  have a := adjust_cases (cells i).center.age i.center.2.raise
  have Q3 := (stages s).1
  have key : ∀ r, ((cells i).side r).age.val ≤ B ∨ s.U ≤ ((cells i).side r).age.val+R := fun r => nb r (mt r).1 (mt r).2
  have jj : ∀ r, 0 < signed i.center.2.raise (2*Fourteen.offset (cells i).center.age ((cells i).side r).age+
      centerDist ((cells i).side r)-centerDist (cells i).center) := jp
  have ad : ∀ r, ((cells i).side r).addr.val = (cells i).center.addr.val+sign r := fun r => (mt r).2.next
  have o1 := offset_cases (cells i).center.age ((cells i).side true).age
  have o2 := offset_cases (cells i).center.age ((cells i).side false).age
  have k1 := key true
  have k2 := key false
  have j1 := jj true
  have j2 := jj false
  have t := (cells i).center.age.isLt
  unfold centerDist signed at j1 j2
  rw [ad] at j1 j2
  simp only [sign,ite_true,Bool.false_eq_true,ite_false] at j1 j2
  have c0 := abs_cases ((cells i).center.addr.val-center s)
  have c1 := abs_cases ((cells i).center.addr.val+1-center s)
  have c2 := abs_cases ((cells i).center.addr.val+-1-center s)
  cases h : i.center.2.raise <;> rw [h] at a j1 j2 <;> simp only [Bool.false_eq_true,ite_true,ite_false] at a j1 j2 <;> omega

end
end Gacs.Paper.SteadyBirth
