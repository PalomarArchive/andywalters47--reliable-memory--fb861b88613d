module

public import Gacs.Paper.Frontier.ReceiptCoilLateRear

/-! §16.4. Each exceptional lip only leaves the low-age class once, hence one of three intervals sees neither lip leave. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 800000

def stays (j : Stage p e) (o : ℤ) (k : ℕ) (l u : Time) :=
  ∀ d, j.thin o (lip j.s o d) l k → j.thin o (lip j.s o d) u k

structure SpanRear (j : Stage p e) (o : ℤ) (a b : Time) (i n : ℕ) (w : Time)
    (k : ℕ) (l u : Time) : Prop extends j.Rear o a b i n w k where
  lag : w+j.s.high ≤ l
  last : u ≤ b
  steady : j.stays o k l u

theorem Rear.choose {l : Time} (r : Rear j o a b i n w k)
    (first : w+j.s.high ≤ l) (lu : l ≤ u) (uv : u ≤ v) (vt : v ≤ t) (last : t ≤ b) :
    j.SpanRear o a b i n w k l u ∨ j.SpanRear o a b i n w k u v ∨
    j.SpanRear o a b i n w k v t := by
  by_cases z : j.stays o k l u
  · exact .inl ⟨r,first,uv.trans (vt.trans last),z⟩
  by_cases m : j.stays o k u v
  · exact .inr (.inl ⟨r,first.trans lu,vt.trans last,m⟩)
  refine .inr (.inr ⟨r,first.trans (lu.trans uv),last,?_⟩)
  unfold stays at z m
  push Not at z m
  obtain ⟨d,_,neg⟩ := z
  obtain ⟨e,yes,no⟩ := m
  intro f now
  have df : d ≠ f := by
    rintro rfl
    exact neg (r.closed (first.trans lu) uv (vt.trans last) now)
  have ef : e ≠ f := by rintro rfl; exact no now
  have de : d ≠ e := by rintro rfl; exact neg yes
  cases d <;> cases e <;> cases f <;> contradiction

end
end Gacs.Paper.Frontier.Stage
