module

public import Gacs.Paper.S10.Computation

/-! Example 10.17, p.106, on a time-marked PCA. Use the
violation convention p.97 on every grid attempt and hold
the resulting bit until the next row, as reported in #4045.
The original letters are unchanged. The primitive alphabet
has no actual empty sites. Flagged letters are vacant and Bad. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths MarkedRule Det Rand attach timeMark fair)
open Gacs.Strong (Word Triple Table line localRow)
variable {q : ℕ}


abbrev Base (q : ℕ) := Word (q+1) × Bool

def base (q : ℕ) : Alphabet (Base q) (Word q × Bool) where
  vacancy := ⟨{s | s.2 = true},(fun _ => false,true),rfl⟩
  bad := {s | s.2 = true}
  holes := Set.Subset.rfl
  latent := ∅
  sleeping _ h := False.elim h
  fields := {
    toFun s := (Rand s.1,Det s.1,s.2)
    invFun s := (attach s.2.1 s.1,s.2.2)
    left_inv := by rintro ⟨w,b⟩; simp only [Seven.attach_back]
    right_inv := by rintro ⟨j,d,b⟩; simp only [Seven.det_attach,Seven.rand_attach] }

def one : Period := ⟨1,1,by norm_num,le_rfl⟩
def bottomSize : Size := ⟨1,1,by norm_num,by norm_num⟩

variable (Tr : MarkedRule q)

def baseTr (u : Input (Base q)) :=
  (Tr ((u.side false).1,u.center.1,(u.side true).1),false)

/-- The robust transition is time-marked, ignores all
adjacency bits and cannot erase or create a cell on its
clean domain. There are no latent letters on this level. -/
theorem base_rules (m : timeMark Tr) : Rules (base q) (baseTr Tr) := by
  constructor
  · intro u v _ _ a b _
    rw [baseTr,baseTr,a,b]
  · intro u _ _
    exact fun e => m _ (congrArg Prod.fst e)
  · intro u _ out absent _
    exact False.elim (absent out.1.1)
  · intro u v j _ _ _ _ _ f
    exact False.elim f
  · intro u _ h _ e
    subst_vars
    exact False.elim (Bool.noConfusion (congrArg Prod.snd h.2))

def rows (w : Paths (q+1)) : Rows ℤ (Base q)
  | 0, x => (w 0 x,false)
  | n+1, x => (w (n+1) x,decide (Det (w (n+1) x) ≠ Tr (localRow line w n x)))

def mark (w : Paths (q+1)) := hold (rows Tr w)
def marks (w : Paths (q+1)) := damage (base q).bad (mark Tr w)

/-- This is a regular history, even on exceptional paths
with failed switches or arbitrarily many wrong rows. -/
theorem regular (w : Paths (q+1)) : Regular (base q).vacancy 1 (mark Tr w) :=
  ordinary _ _

/-- The added bit does not affect the letter read out. -/
theorem keep (w : Paths (q+1)) (n : ℕ) (x : ℤ) : (rows Tr w n x).1 = w n x := by
  cases n <;> rfl

/-- Every original coordinate remains available at all real
times, even when the bit is on. -/
theorem keep_time (w : Paths (q+1)) (x : ℤ) (t : Time) :
    (mark Tr w x t).1 = hold w x t := keep Tr w _ _

/-- Initially every site is occupied. -/
theorem base_initial (w : Paths (q+1)) (x : ℤ) : (base q).present (mark Tr w x 0) := by
  change (rows Tr w ⌊(0:Time)⌋₊ x).2 ≠ true
  rw [Nat.floor_zero]
  exact Bool.false_ne_true

/-- All bottom marks occur at strictly positive dates. -/
theorem base_positive (w : Paths (q+1)) : positive (marks Tr w) := by
  rintro _ ⟨x,t,rfl,f⟩
  have pos : 0 < t := lt_of_le_of_ne zero_le (by
    rintro rfl
    exact base_initial Tr w x f)
  exact neg_neg_of_pos (NNReal.coe_pos.mpr pos)

/-- At each positive row the only reason to flag a site is
failure of the deterministic field of its actual update. -/
theorem row_bad (w : Paths (q+1)) (n : ℕ) (x : ℤ) :
    rows Tr w (n+1) x ∈ (base q).bad ↔ Det (w (n+1) x) ≠ Tr (localRow line w n x) := by
  change decide _ = true ↔ _
  exact decide_eq_true_iff

/-- The marked letter is a measurable function of the true
path. Its only extra inputs are those in the previous triple. -/
theorem mark_meas (x : ℤ) (t : Time) :
    Measurable (fun w : Paths (q+1) => mark Tr w x t) := by
  change Measurable (fun w => rows Tr w ⌊t⌋₊ x)
  cases ⌊t⌋₊ with
  | zero => exact (Strong.read_point 0 x).prodMk measurable_const
  | succ n =>
    let f := fun z : Word (q+1) × Triple (q+1) => decide (Det z.1 ≠ Tr z.2)
    exact (Strong.read_point (n+1) x).prodMk ((measurable_of_finite f).comp
      ((Strong.read_point (n+1) x).prodMk (Strong.read_local line n x)))

/-- The lowest damage field is causal and has spatial
radius one. It uses no future observation. -/
theorem base_view : View (marks Tr) 1 0 := by
  intro w w' x h eq
  by_cases pos : 0 ≤ h
  · let t : Time := ⟨h,pos⟩
    have bound : (↑⌊t⌋₊ : ℝ) ≤ h :=
      by exact_mod_cast NNReal.coe_le_coe.mpr (Nat.floor_le (zero_le : 0 ≤ t))
    change point x t ∈ damage _ _ ↔ point x t ∈ damage _ _
    rw [damage_iff,damage_iff,mark,mark,hold,hold]
    cases f : ⌊t⌋₊ with
    | zero => simp only [rows,base,Set.mem_ofPred_eq]
    | succ n =>
      rw [f,Nat.cast_succ] at bound
      have k := eq n (by linarith)
      rw [row_bad,row_bad,localRow,localRow,line,eq (n+1) (by push_cast; linarith)
        x (by omega) (by omega)]
      simp only [k (x-1) (by omega) (by omega),k x (by omega) (by omega),
        k (x+1) (by omega) (by omega)]
  · constructor
    · intro u
      have a := base_positive Tr w _ u
      dsimp only at a
      linarith
    · intro u
      have a := base_positive Tr w' _ u
      dsimp only at a
      linarith

end
end Gacs.Paper.Ten
