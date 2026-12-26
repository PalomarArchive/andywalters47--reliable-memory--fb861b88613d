module

public import Gacs.Paper.S17.EarlierOrigin
public import Gacs.Paper.S17.LineEdge
public import Gacs.Paper.S17.RoomEdge
public import Gacs.Paper.S17.RowTarget
public import Gacs.Paper.S17.DryMember

/-! G → 16.1 step 3. Test the actual member path at an interior date, keeping the identities and clocks of any exceptional precursor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- A paid backward search around a single disputed address.
The opening date a and the stamp date b are real lower clocks. -/
structure Search (s : Level) (L : Layer) (h : History ℤ L.S) (y : ℤ)
    (a b : Time) : Prop where
  dry : deepPast s L h y b
  old : 2*s.high ≤ a
  span : b ≤ a+reachSpan s

/-- An internal date has time for the backward and forward
opening and for the observation of each relevant lower state. -/
structure Internal (s : Level) (a t b : Time) : Prop where
  first : a+s.high < t
  room : a+Gap15.splitDuration s ≤ t
  before : t+Gap15.splitDuration s ≤ b

/-- A real observed member and the exact edge from which the
direct inspection toward a disputed pitch had to stop. -/
def Exposure {S D : Type} (A : Scene s S D) (o y : ℤ) (t : Time) (m : ℕ) (fromX : ℤ) (steps : ℕ) :=
  ∃ z j, CoveredStart A o z t j ∧ away (atCell A ⟨z,t⟩) m ∧
    ∃ n ≤ steps, 25*n ≤ s.Q ∧ 0 < n ∧ RunTo A o z y t j n ∧
      Bond A o y z t j n fromX steps

/-- A site at most n pitches from the disputed pitch lies
in the four-percent inspection band for every paid n. -/
theorem inspect {n : ℕ} (cost : 25*n ≤ s.Q)
    (dist : |x-y| ≤ (n:ℤ)*s.B) : 25*|x-y| ≤ (s.next.B:ℤ) := by
  refine (mul_le_mul_of_nonneg_left dist (by decide : (0:ℤ) ≤ 25)).trans ?_
  rw [←mul_assoc,(limits s).1]
  exact_mod_cast Nat.mul_le_mul_right s.B cost

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {m : ℕ}

/-- Delivery of the actual tests to a held letter. -/
theorem see (g : Search j.s j.L j.h y a b)
    (near : 25*|x-y| ≤ (j.s.next.B:ℤ)) (warm : a ≤ t) (done : t ≤ b) :
    Gap15.viewed j.A x t := by
  intro v k l
  exact strip_test (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl g.dry g.old g.span
    near (by simp) (warm.trans_lt l) (k.trans done)

/-- The whole walk is licensed by the lower tests, and the
failing site if any has its backward and forward areas. -/
theorem inspect_run (f : Gap15.funded j.s)
    {o : ℤ} {n : ℕ} {dir : Bool}
    (g : Search j.s j.L j.h y a b) (e : Internal j.s a t b)
    (cost : 25*n ≤ j.s.Q) (row : RunTo j.A o x y t dir n)
    (age : away (atCell j.A ⟨x,t⟩) (m+n)) :
    Gap15.belonging j.A o y t ∨ Exposure j.A o y t m x n := by
  have start : a ≤ t := le_self_add.trans e.room
  have early : t ≤ b := le_self_add.trans e.before
  have old : 2*j.s.high ≤ t := g.old.trans start
  have legal : ∀ z, |z-y| ≤ (n:ℤ)*j.s.B → (atCell j.A ⟨z,t⟩).kind.live →
      Twelve.legal (atCell j.A ⟨z,t⟩).toHead := by
    intro z dist l
    have k := inspect cost dist
    have col := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
      rfl rfl rfl rfl j.ground g.dry g.old g.span z k
    exact col.legal (j.protocol f).table e.first l (j.see g k start early)
  have paid := row.find rfl old age legal (fun _ dist =>
    room_edge (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl g.dry g.span start e.before
      (inspect cost dist))
  rcases paid with found|⟨z,dist,w,margin,h,hn,pos,path,bond⟩
  · exact Or.inl found
  have before : a ≤ t-Gap15.splitDuration j.s :=
    le_tsub_of_add_le_right e.room
  refine Or.inr ⟨z,dir,⟨w,?_,?_⟩,margin,h,hn,le_trans (by omega) cost,pos,path,bond⟩
  · exact (add_le_add_left g.old _).trans e.room
  · exact room_edge (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl g.dry g.span before e.before
      (inspect cost dist)

end Stage

end
end Gacs.Paper.Frontier
