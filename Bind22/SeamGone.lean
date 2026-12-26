module

public import Bind22.Trim
public import Bind22.WideOne

/-! CLAUDE_1, 23 December 2026. §17.2. In an opening that reaches an end of the row, a full constant stretch of 4000
dwells ends with every pair joined. One open pair is all that can be left after 349 dwells (`SeatHeld.single`), and it
cannot stay open for the 3590 dwells after that (`trim_bind`). Nothing is asked about the ages in the opening, so this
holds as well while the row passes age U-2Q. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b c g v T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- No struck pitch stands beyond the first 21 of the opening, seen from its inner edge. -/
def endClear (e : j.RecoveryWindow) (r : Rims j.s) : Prop :=
  (r.L = 0 ∧ r.R+22 ≤ j.s.Q ∧ ∀ n, n+22 ≤ r.R → ¬e.scar n) ∨
    (r.R = j.s.Q ∧ 22 ≤ r.L ∧ ∀ n, r.L+21 ≤ n → n < j.s.Q → ¬e.scar n)

theorem Urgent.seam_gone (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (clear : e.nearClear r) (long : r.L+23 ≤ r.R) (size : r.R ≤ r.L+42) (ends : e.endClear r)
    (seen : e.heldFlanks r a T) (cap : T ≤ v+60000000*j.s.high) (as : a ≤ c) (base : v+23*j.s.high ≤ c)
    (h : Support.Fixed j e.y r c g) (room : c+4000*j.s.high ≤ g) (gT : g ≤ T)
    (full : ∀ n < j.s.Q, member j.A (Seventeen.baseAt j.A e.y n) c) (on : k+1 < j.s.Q) : joint j.A e.y g k := by
  have occ : e.occupied c g := fun n hn => h.run hn ⟨le_rfl,h.order⟩ (full n hn)
  have held : e.SeatHeld c g := ⟨h.stay,occ⟩
  by_contra cut
  have size₀ := q.core.size
  have small : c+349*j.s.high ≤ g :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans room
  have never : ∀ t ∈ Set.Icc (c+41*j.s.high) g, ¬joint j.A e.y t k :=
    fun t ht meet => cut (occ.lock f on ht.1 ht.2 le_rfl meet)
  have early : ∀ w ∈ Set.Icc (c+41*j.s.high) (c+349*j.s.high), ¬joint j.A e.y w k :=
    fun w hw => never w ⟨hw.1,hw.2.trans small⟩
  have outer {n : ℕ} (hn : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) {t : Time} (ht : t ∈ Set.Icc c g) :
      joint j.A e.y t n :=
    q.held_joint f clear hn out ⟨as.trans ht.1,((ht.2.trans gT).trans cap).trans q.room.le⟩
      (fun n o w hw => seen n o w ⟨hw.1,(hw.2.trans ht.2).trans gT⟩)
  have within : ¬(k+1 < r.L ∨ r.R ≤ k) := fun out => cut (outer on out ⟨h.order,le_rfl⟩)
  have deep : 21 ≤ k ∧ k+23 ≤ j.s.Q := by
    by_contra near
    obtain ⟨w,hw,yes⟩ := held.meets h.safe small on (by omega)
    exact early w hw yes
  have s₀ : c+41*j.s.high ≤ c+349*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have cs : c ≤ c+349*j.s.high := le_self_add
  have stop : c+349*j.s.high+3590*j.s.high ≤ g := by
    refine le_trans ?_ room
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine q.trim_bind (k:=k) (s:=c+349*j.s.high) f init big (seat_writes j) (bound_wish j) clear long size ends
    deep.1 deep.2 (by omega) (by omega) (as.trans cs) (base.trans cs) ((stop.trans gT).trans cap)
    (fun n o w hw => seen n o w ⟨hw.1,(hw.2.trans stop).trans gT⟩)
    (fun n hn => (occ n hn).during cs le_self_add stop)
    (fun w hw n hn => (held.placed ⟨cs.trans hw.1,hw.2.trans stop⟩ hn).2) (fun w hw n hn ne => ?_)
    (fun t ht => never t ⟨s₀.trans ht.1,ht.2.trans stop⟩)
  by_cases out : n+1 < r.L ∨ r.R ≤ n
  · exact outer hn out ⟨cs.trans hw.1,hw.2.trans stop⟩
  exact held.single (r:=r) f h.safe small (by omega) (by omega) (by omega) deep early hn (by omega) (by omega) ne w
    ⟨hw.1,hw.2.trans stop⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
