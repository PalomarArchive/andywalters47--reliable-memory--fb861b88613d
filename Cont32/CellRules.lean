module

public import Cont32.Cell

/-! From a clean start only a flag breaks a rule of the medium. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper
open Gacs.Strong (Word Triple)
open Seven (Paths MarkedRule timeMark region covers Det)
open scoped Classical ENNReal
noncomputable section
namespace Cell
variable {C : Cell} {q : ℕ} {Tr : MarkedRule q} {w v : Paths (C.raw q)} {n u : ℕ} {x : ℤ}

variable (C) in
theorem up_pos : (0:Time) < C.up := by
  have c := C.pos; have d := C.ordered
  exact_mod_cast (show 0 < C.up by omega)

theorem active_floor {a t : Time} (l : a ≤ t) (b : t ≤ a+3*C.up) : Ten.active C.up a ⌊t⌋₊ := by
  refine ⟨l.trans_lt ((Nat.lt_floor_add_one t).trans_le ?_),(Nat.floor_le zero_le).trans b⟩
  have c := C.pos; have d := C.ordered
  have : (1:Time) ≤ 2*C.up := by exact_mod_cast (show 1 ≤ 2*C.up by omega)
  gcongr

theorem edges (x : ℤ) {y : ℤ} (h : |y-x| ≤ ((1:ℕ):ℤ)) : y ∈ Ten.I 1 x true := by
  obtain ⟨a,b⟩ := abs_le.mp h
  rw [Ten.in_I]
  simp only [ite_true]
  push_cast at a b ⊢
  constructor <;> linarith

theorem dates {a u v : Time} (d : Ten.dates12 (Ten.base q) (dwell C.lo C.up (by have := C.pos; omega) C.ordered) (mark C Tr w) x a u v) :
    a ≤ u ∧ switch (mark C Tr w) x u ∧ Seven.nextSwitch (mark C Tr w) x u v ∧ v ≤ a+3*C.up := by
  obtain ⟨f,_,s,b⟩ := d
  have e : v ≤ a+3*C.up := b.trans (add_le_add_right (mul_le_mul_left (by norm_num) _) a)
  split at f
  · rename_i z
    subst f
    exact ⟨z.1.le,Or.inl rfl,s,e⟩
  · exact ⟨f.1.le,f.2.1,s,e⟩

theorem prohibited {a : Word (q+1)} (st : w 0 = fun _ => C.init a) {i : Ten.Computation} (no : ∀ j, i ≠ .rand j)
    (x : ℤ) (t : Time) :
    ¬Ten.violation (Ten.base q) (Ten.baseTr Tr) 1 (dwell C.lo C.up (by have := C.pos; omega) C.ordered) (mark C Tr w) x t i := by
  rintro ⟨cl,f⟩
  have good (y) : ∃ b, w 0 y = C.init b := ⟨a,congrFun st y⟩
  have all (y) (p : y ∈ Ten.I 1 x (Ten.wide i)) : quiet C Tr w y t := quiet_of_clear cl p
  have hx := all x (Ten.center_in (by decide) x _)
  have z := up_pos C
  have pres {s : Time} (l : t ≤ s) (b : s ≤ t+3*C.up) := hx.present (active_floor l b)
  have no0 (v) : ¬Ten.date0 (Ten.base q) (dwell C.lo C.up (by have := C.pos; omega) C.ordered) (mark C Tr w) x t v :=
    fun d => d.1 (pres le_self_add (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) t))
  cases i with
  | rand j => exact no j rfl
  | dwell =>
    obtain ⟨u,v,d,s⟩ := f
    obtain ⟨l,su,sv,b⟩ := dates d
    obtain ⟨m,n,rfl,rfl,si,u',su',late,_⟩ := hx.last (good x) l su sv b
    obtain rfl := si.unique su'
    exact absurd (by exact_mod_cast late : (m:Time)+C.lo ≤ n) (not_le.mpr s)
  | legalComp =>
    obtain ⟨u,v,d,s⟩ := f
    obtain ⟨l,su,sv,b⟩ := dates d
    obtain ⟨m,n,rfl,rfl,si,u',su',late,k,uk,kl,e⟩ := hx.last (good x) l su sv b
    obtain rfl := si.unique su'
    have c := C.pos
    obtain ⟨p,rfl⟩ : ∃ p, n = p+1 := ⟨n-1,by omega⟩
    have mp : m ≤ p := by omega
    have hp : Ten.active C.up t p := by
      have := active_floor (C := C) (l.trans (by exact_mod_cast mp : (m:Time) ≤ p)) (le_trans (by exact_mod_cast p.le_succ) b)
      rwa [Nat.floor_natCast] at this
    have hn : Ten.active C.up t (p+1:ℕ) := by
      have := active_floor (C := C) (l.trans (by exact_mod_cast mp.trans p.le_succ : (m:Time) ≤ (p+1:ℕ))) b
      rwa [Nat.floor_natCast] at this
    refine s ⟨C.rows Tr w p x,?_,seen w k x,?_,seen_produced (m := m) e (hx _ hn) (by omega)⟩
    · rw [Nat.cast_succ]; exact predecessor _ x p
    · rw [rows,decide_eq_false (hx _ hp)]
      exact congrArg (·,false) (si.2.1 k uk (by omega))
  | newborn => obtain ⟨v,d,_⟩ := f; exact no0 v d
  | legalBirth => obtain ⟨v,d,_⟩ := f; exact no0 v d
  | trans =>
    rcases f with ⟨u,v,d,s⟩ | ⟨y,yx,u,v,l,au,av,_,far,still⟩
    · obtain ⟨l,su,sv,b⟩ := dates d
      obtain ⟨m,n,rfl,rfl,si,fa⟩ := hx.last (good x) l su sv b
      obtain ⟨v,mv,vm,late,p⟩ := quiet.reads all l b si fa
      refine s ⟨v,mv,?_,p⟩
      refine le_trans ?_ (by exact_mod_cast late : (m:Time)+C.lo ≤ n)
      apply NNReal.coe_le_coe.mp
      have := NNReal.coe_le_coe.mpr vm
      simp only [dwell] at *
      push_cast at this ⊢
      have : (0:ℝ) ≤ C.lo := Nat.cast_nonneg _
      linarith
    · have hy := all y (edges x yx)
      have e : ⌊u⌋₊+C.up ≤ ⌊v⌋₊ := by
        have := Nat.floor_mono far
        rwa [show (dwell C.lo C.up _ C.ordered).upper = (C.up:Time) from rfl,Nat.floor_add_natCast zero_le] at this
      refine hy.moves (u := u) (good y) (l.trans_lt (lt_add_one _)) ((Nat.floor_le zero_le).trans av.2) e fun s a b c => ?_
      exact still ⟨s,a,b.trans (Nat.floor_le zero_le),c⟩
  | noBirth =>
    exact f.2.1 t le_rfl le_self_add (pres le_rfl le_self_add)

theorem quick {a : Word (q+1)} (st : w 0 = fun _ => C.init a) (x : ℤ) (u t : Time)
    (su : switch (mark C Tr w) x u) (sv : Seven.nextSwitch (mark C Tr w) x u t)
    (cl : ∀ b, b ≤ t → t ≤ b+2*(C.up:Time) → Ten.clear (Ten.base q) 1 C.up (mark C Tr w) x b true) :
    ∃ v, u < v ∧ v ≤ u+(C.lo:Time)/16 ∧
      Ten.produced (Ten.base q) (Ten.baseTr Tr) (Ten.neighborhood (Ten.base q) 1 (atTime (mark C Tr w) v) x) (mark C Tr w x t) := by
  have good (y) : ∃ b, w 0 y = C.init b := ⟨a,congrFun st y⟩
  have c := C.pos; have d := C.ordered
  have f := cl (t-2*C.up) tsub_le_self le_tsub_add
  have all (y) (p : y ∈ Ten.I 1 x true) : quiet C Tr w y (t-2*C.up) := quiet_of_clear f p
  have hx := all x (Ten.center_in (by decide) x _)
  have top : t ≤ t-2*C.up+3*C.up :=
    le_tsub_add.trans (add_le_add_right (mul_le_mul_left (by norm_num) _) _)
  obtain ⟨m,rfl⟩ := switches_integer (held_discrete _) su
  obtain ⟨n,rfl⟩ := switches_integer (held_discrete _) sv.2.1
  have mn : m < n := by exact_mod_cast sv.1
  have cast : (n:Time)-2*C.up = ((n-2*C.up:ℕ):Time) := by push_cast; rfl
  have l : (n:Time)-2*C.up ≤ m := by
    by_contra ne
    rw [cast] at ne top hx
    have ne' : m < n-2*C.up := by exact_mod_cast not_le.mp ne
    refine hx.moves (n := n-2*C.up+C.up) (u := ((n-2*C.up:ℕ):Time)) (good x) (lt_add_one _) ?_ ?_ fun s a b z => ?_
    · push_cast; gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)
    · rw [Nat.floor_natCast]
    · have := sv.2.2 s ((by exact_mod_cast ne' : (m:Time) < (n-2*C.up:ℕ)).trans a) z
      have := this.trans b
      have : n ≤ n-2*C.up+C.up := by exact_mod_cast this
      omega
  obtain ⟨m',n',em,en,si,fa⟩ := hx.last (good x) l su sv top
  obtain rfl : m = m' := by exact_mod_cast em
  obtain rfl : n = n' := by exact_mod_cast en
  obtain ⟨v,mv,vm,_,p⟩ := quiet.reads all l top si fa
  exact ⟨v,mv,vm,p⟩

/-! ### The two prices, and the ground -/

/-- The noise P plays the rule Tr on the clock cell with error ε: a flag in a window of one
period costs at most 4ε, and a coin at most 1/2+ε. -/
structure Priced (C : Cell) (Tr : MarkedRule q) (P : Seven.Wide.Noise (C.raw q)) (ε : ℝ) : Prop where
  exact : P.rate = 0
  flags : Ten.restores P ⟨1,C.up,Nat.one_pos,by exact_mod_cast up_pos C⟩
    (fun w => Ten.damage (Ten.base q).bad (mark C Tr w)) (ENNReal.ofReal (4*ε))
  coin : ∀ (a : Word (q+1)) (j : Bool) (x : ℤ) (t : Time),
    tossed P {z | z.1 = x ∧ t < z.2 ∧ z.2 ≤ t+3*C.up} (ENNReal.ofReal (1/2+ε)) (ENNReal.ofReal (1/2+ε))
      {w | (w 0 = fun _ => C.init a) ∧
        Ten.violation (Ten.base q) (Ten.baseTr Tr) 1 (dwell C.lo C.up (by have := C.pos; omega) C.ordered) (mark C Tr w) x t (.rand j)}

variable (C) in
def ground : Ground where
  lo := C.lo
  up := C.up
  pos := by have := C.pos; omega
  ordered := C.ordered
  close := C.close
  raw := C.raw
  init := C.init
  out := C.out
  back := C.back
  mark Tr w := mark C Tr w
  grid _ _ := held_discrete _
  regular _ _ := ordinary _ _
  shows _ _ _ _ := rfl
  early Tr w x t h := by
    refine decide_eq_false fun f => ?_
    have := (Nat.floor_le (zero_le : (0:Time) ≤ t)).trans_lt h
    have : ⌊t⌋₊ < C.up := by exact_mod_cast this
    exact absurd f.2.1 (not_le.mpr this)
  look Tr w v x t h := by
    have e : C.shown w ⌊t⌋₊ x = C.shown v ⌊t⌋₊ x := by rw [shown,shown,h _ le_rfl x (by omega) (by omega)]
    change (_,_) = (_,_)
    rw [e,decide_eq_decide.mpr (flag_congr fun k l y a b => h k l y a b)]
  near Tr P ε := Priced C Tr P ε
  near_mono h l := ⟨h.exact,fun c => Seven.covers_le _ (h.flags c) (ENNReal.ofReal_le_ofReal (by linarith)),
    fun a j x t => (h.coin a j x t).raise h.exact (ENNReal.ofReal_le_ofReal (by linarith)) _⟩
  exact h := h.exact
  restores h _ := h.flags
  prohibited _ := fun {_} {_} st {_} no x t => prohibited st no x t
  coin h _ _ := h.coin
  quick _ := fun {_} {_} st x u t su sv _ cl => quick st x u t su sv cl

#print axioms ground
end Cell
end
end Cont32
