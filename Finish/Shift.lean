module

public import Gacs.Paper.S13.Domain
public import Gacs.Paper.S15.Cut
public import Gacs.Paper.Control.Fields

/-! CLAUDE_1, 23 December 2026. §§13.6, 17.2. The origin from which a recovery window reads the clocks. With
origin zero a reading is the stored age itself. For a strike near the turnover the origin is moved so that the
readings end at the date of the decision. Then the last age and age zero are two ordinary consecutive readings,
and a reading below the end is never the date of the decision. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Thirteen Fourteen Fifteen
set_option linter.concreteInstances false

/-- The origin of the clocks in the present recovery window. -/
class Shift where
  back : ℕ

/-- The stored clock itself, read by every consumer of a finished period. -/
abbrev Shift.stored : Shift := ⟨0⟩

/-- The age read in the present window. -/
def _root_.Fin.shown [z : Shift] {U : ℕ} (a : Fin U) : Fin U :=
  match z.back with
  | 0 => a
  | c+1 => ⟨(a.val+(c+1)) % U,Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- The same reading as a number. -/
def _root_.Fin.on [Shift] {U : ℕ} (a : Fin U) : ℕ := a.shown.val

variable {s : Level}

/-- A cell with its clock read in the present window. -/
def cellOn [Shift] (z : Cell s) : Cell s := {z with age := z.age.shown}

def layerOn [Shift] (x y : Cell s) := y.age.on ≤ x.age.on ∧ x.age.on ≤ y.age.on+1
def commonOn [Shift] (x y : Cell s) := (ahead x y ∧ layerOn x y) ∨ (ahead y x ∧ layerOn y x)
def onePeriodOn [Shift] (j : Bool) (c : ℕ → Cell s) (n : ℕ) :=
  domain j c n ∧ ∀ i, i+1 < n → commonOn (c i) (c (i+1))

/-- The late window: its readings end at the decision. -/
def Shift.late [z : Shift] (s : Level) : Prop := z.back = s.U-1-s.process

/-- What a reading needs from the marks: nothing with the stored clock, no mark in a late window. -/
def serene [z : Shift] (x : Cell s) : Prop := z.back = 0 ∨ (Shift.late s ∧ x.doomed = false)

theorem plain_on {U : ℕ} (a : Fin U) : @Fin.on ⟨0⟩ U a = a.val := rfl
theorem plain_common (x y : Cell s) : @commonOn s ⟨0⟩ x y = common x y := rfl
theorem plain_calm (x : Cell s) : @serene s ⟨0⟩ x := .inl rfl

variable [z : Shift]

theorem on_lt {U : ℕ} (a : Fin U) : a.on < U := a.shown.isLt

theorem on_mod {U : ℕ} (a : Fin U) : a.on = (a.val+z.back) % U := by
  unfold Fin.on Fin.shown
  split
  · rename_i h; rw [h]; exact (Nat.mod_eq_of_lt a.isLt).symm
  rename_i c h; rw [h]

theorem shown_offset (x y : Age s) : Fourteen.offset x.shown y.shown = Fourteen.offset x y := by
  have e (a : Age s) : ((a.shown.val:ℕ):ZMod s.U) = (a.val:ZMod s.U)+(z.back:ZMod s.U) := by
    change ((a.on:ℕ):ZMod s.U) = _
    rw [on_mod,ZMod.natCast_mod,Nat.cast_add]
  unfold Fourteen.offset
  congr 1
  rw [e,e]
  ring

/-- With no shift the reading is the stored age. -/
theorem on_still (h : z.back = 0) {U : ℕ} (a : Fin U) : a.on = a.val := by
  rw [on_mod,h,Nat.add_zero,Nat.mod_eq_of_lt a.isLt]

theorem on_injective {x y : Age s} (h : x.on = y.on) : x = y := by
  have e : x.shown = y.shown := Fin.ext h
  apply (offset_zero x y).mp
  rw [←shown_offset,e]
  exact (offset_zero _ _).mpr rfl

/-- One step of any clock raises its reading by at most one, unless the reading turns backward. -/
theorem on_upper {x y : Age s} (h : |Fourteen.offset x y| ≤ 1) :
    y.on ≤ x.on+1 ∨ (x.on = 0 ∧ y.on = s.U-1) := by
  rcases ordinary_upper (x:=x.shown) (y:=y.shown) (by rwa [shown_offset]) with q|q
  · exact .inl q
  exact .inr ⟨q.1,q.2⟩

/-- A link is an ordinary one as soon as one of its two readings lies strictly between the ends. -/
theorem common_inner {x y : Cell s} (h : consistentTime x y)
    (low : 0 < x.age.on) (high : x.age.on < s.U-1) : commonOn x y := by
  have big := long_age s
  have ha := x.age.isLt
  have hb := y.age.isLt
  rw [on_mod] at low high
  have one : 1 % s.U = 1 := Nat.mod_eq_of_lt (by omega)
  have up (n : ℕ) (l : n % s.U < s.U-1) : (n+1) % s.U = n % s.U+1 := by
    rw [Nat.add_mod,one]; exact Nat.mod_eq_of_lt (by omega)
  have fall (m n : ℕ) (e : m % s.U = (n+1) % s.U) (l : 0 < m % s.U) : m % s.U = n % s.U+1 := by
    by_cases t : n % s.U < s.U-1
    · rw [e]; exact up n t
    have lt := Nat.mod_lt n (show 0 < s.U by omega)
    rw [e,Nat.add_mod,one,show n % s.U+1 = s.U by omega,Nat.mod_self] at l
    exact absurd l (lt_irrefl _)
  have first (q : layer x y ∨ cutPair x y) : layerOn x y := by
    have e : x.age.val = y.age.val ∨ (x.age.val+z.back) % s.U = (y.age.val+z.back+1) % s.U := by
      rcases q with q|q
      · unfold layer at q
        rcases (show x.age.val = y.age.val ∨ x.age.val = y.age.val+1 by omega) with e|e
        · exact .inl e
        exact .inr (by rw [e]; congr 1; omega)
      unfold cutPair at q
      exact .inr (by rw [show y.age.val+z.back+1 = x.age.val+z.back+s.U by omega,Nat.add_mod_right])
    unfold layerOn
    rw [on_mod,on_mod]
    rcases e with e|e
    · rw [e]; omega
    have := fall _ _ e low
    omega
  have second (q : layer y x ∨ cutPair y x) : layerOn y x := by
    have e : y.age.val = x.age.val ∨ (y.age.val+z.back) % s.U = (x.age.val+z.back+1) % s.U := by
      rcases q with q|q
      · unfold layer at q
        rcases (show y.age.val = x.age.val ∨ y.age.val = x.age.val+1 by omega) with e|e
        · exact .inl e
        exact .inr (by rw [e]; congr 1; omega)
      unfold cutPair at q
      exact .inr (by rw [show x.age.val+z.back+1 = y.age.val+z.back+s.U by omega,Nat.add_mod_right])
    unfold layerOn
    rw [on_mod,on_mod]
    rcases e with e|e
    · rw [e]; omega
    rw [e,up _ high]; omega
  rcases h with (⟨a,l⟩|⟨a,l⟩)|(⟨a,l⟩|⟨a,l⟩)
  · exact .inl ⟨a,first (.inl l)⟩
  · exact .inr ⟨a,second (.inl l)⟩
  · exact .inl ⟨a,first (.inr l)⟩
  exact .inr ⟨a,second (.inr l)⟩

/-- **The turnover is an ordinary link** for readings below the end. -/
theorem common_on {x y : Cell s} (h : consistentTime x y)
    (xl : x.age.on < s.U-1) (yl : y.age.on < s.U-1) : commonOn x y := by
  have big := long_age s
  have step {a b : Cell s} (la : a.age.on < s.U-1) (lb : b.age.on < s.U-1)
      (q : layer a b ∨ cutPair a b) : layerOn a b := by
    unfold layerOn
    rw [on_mod,on_mod] at *
    have ha := a.age.isLt
    have hb := b.age.isLt
    have one : 1 % s.U = 1 := Nat.mod_eq_of_lt (by omega)
    have up (n : ℕ) (l : n % s.U < s.U-1) : (n+1) % s.U = n % s.U+1 := by
      rw [Nat.add_mod,one]; exact Nat.mod_eq_of_lt (by omega)
    have e : a.age.val = b.age.val ∨ a.age.val = b.age.val+1 ∨ (a.age.val = 0 ∧ b.age.val+1 = s.U) := by
      rcases q with q|q
      · unfold layer at q; omega
      unfold cutPair at q; omega
    have g : a.age.val = b.age.val ∨ (a.age.val+z.back) % s.U = (b.age.val+z.back) % s.U+1 := by
      rcases e with e|e|⟨e,f⟩
      · exact .inl e
      · right
        rw [←up _ lb,show b.age.val+z.back+1 = a.age.val+z.back by omega]
      right
      rw [←up _ lb,show b.age.val+z.back+1 = a.age.val+z.back+s.U by omega,Nat.add_mod_right]
    rcases g with g|g
    · rw [g]; omega
    omega
  rcases h with (⟨o,l⟩|⟨o,l⟩)|(⟨o,l⟩|⟨o,l⟩)
  · exact .inl ⟨o,step xl yl (.inl l)⟩
  · exact .inr ⟨o,step yl xl (.inl l)⟩
  · exact .inl ⟨o,step xl yl (.inr l)⟩
  exact .inr ⟨o,step yl xl (.inr l)⟩

/-- Going inward a reading rises by at most one, at every age. -/
theorem inward_on {x y : Cell s} (h : consistentTime x y) (nearer : ahead y x) : y.age.on ≤ x.age.on+1 := by
  have big := long_age s
  have e : y.age.val = x.age.val ∨ y.age.val = x.age.val+1 ∨ (y.age.val = 0 ∧ x.age.val+1 = s.U) := by
    rcases h with (⟨o,_⟩|⟨_,l⟩)|(⟨o,_⟩|⟨_,l⟩)
    · exact (lt_asymm o nearer).elim
    · unfold layer at l; omega
    · exact (lt_asymm o nearer).elim
    unfold cutPair at l; omega
  have up : y.age.on = x.age.on ∨ y.age.on = (x.age.on+1) % s.U := by
    rw [on_mod,on_mod]
    rcases e with e|e|⟨e,f⟩
    · exact .inl (by rw [e])
    · right; rw [Nat.mod_add_mod,e]; congr 1; omega
    right
    rw [Nat.mod_add_mod,show x.age.val+z.back+1 = y.age.val+z.back+s.U by omega,Nat.add_mod_right]
  rcases up with up|up
  · omega
  rw [up]
  exact Nat.mod_le _ _

/-- The readings 0 and U-1 belong to linked clocks. -/
theorem turn_link {x y : Cell s} (o : ahead x y) (h : x.age.on = 0) (g : y.age.on = s.U-1) :
    consistentTime x y := by
  have big := long_age s
  have hb := y.age.isLt
  have ha := x.age.isLt
  rw [on_mod] at h g
  have one : 1 % s.U = 1 := Nat.mod_eq_of_lt (by omega)
  have next : (y.age.val+1+z.back) % s.U = 0 := by
    rw [show y.age.val+1+z.back = y.age.val+z.back+1 by omega,Nat.add_mod,g,one,
      show s.U-1+1 = s.U by omega,Nat.mod_self]
  by_cases top : y.age.val+1 < s.U
  · have e : x.age = ⟨y.age.val+1,top⟩ := on_injective (by rw [on_mod,on_mod,h]; exact next.symm)
    have v : x.age.val = y.age.val+1 := congrArg Fin.val e
    exact .inl (.inl ⟨o,by unfold layer; omega⟩)
  have last : (0+z.back) % s.U = 0 := by
    rw [show y.age.val+1+z.back = 0+z.back+s.U by omega,Nat.add_mod_right] at next
    exact next
  have e : x.age = ⟨0,by omega⟩ := on_injective (by rw [on_mod,on_mod,h]; exact last.symm)
  have v : x.age.val = 0 := congrArg Fin.val e
  exact .inr (.inl ⟨o,by unfold cutPair; omega⟩)

/-- In a late window a reading below the end is not the decision. -/
theorem late_open (l : Shift.late s) {a : Age s} (p : s.process < s.U) (h : a.on < s.U-1) :
    a.val ≠ s.process := by
  intro e
  rw [on_mod,e,l,show s.process+(s.U-1-s.process) = s.U-1 by omega,Nat.mod_eq_of_lt (by omega)] at h
  omega

end Gacs.Paper.Frontier
