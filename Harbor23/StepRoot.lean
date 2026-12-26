module

public import Harbor23.WingDescent23
public import Centre22.Result
public import Gacs.Paper.Gap15.TwoInspections
public import Gacs.Paper.Gap15.TwoCollars

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}

open Stage.WingLine
variable {x : ℤ} {u w : Time} {hue : Bool}

theorem carried (h : Holding j.A x u w)
    (old : (atCell j.A ⟨x,w⟩).kind = .growth d) :
    (atCell j.A ⟨x,u⟩).kind = .growth d ∧
    (atCell j.A ⟨x,u⟩).addr = (atCell j.A ⟨x,w⟩).addr ∧
    (atCell j.A ⟨x,u⟩).color = (atCell j.A ⟨x,w⟩).color := by
  let cell (n) := (j.A.F (h.letters n)).toCell
  have follow (k : ℕ) (hk : k ≤ h.n) (germ : (cell k).kind = .growth d) :
      (cell 0).kind = .growth d ∧ (cell 0).addr = (cell k).addr ∧
        (cell 0).color = (cell k).color := by
    induction k with
    | zero => exact ⟨germ,rfl,rfl⟩
    | succ m ih =>
      have step := h.move m hk
      obtain ⟨_,_,call⟩ := j.side step.1
      have out : (cell (m+1)).kind ≠ .member := by simp [germ]
      have back : badge d (cell (m+1)).color (cell m) :=
        WingLine.older call step.2.1 ⟨rfl,.inl germ⟩ out
      rcases (call.survivor step.2.1 step.2.2).2 with ⟨_,go⟩|⟨_,_,cut⟩
      · have raw := call.head step.2.2.1
        rw [go] at raw
        have prev : (cell m).kind = (cell (m+1)).kind := (congrArg Head.kind raw).symm
        have eq : (cell m).addr = (cell (m+1)).addr := (congrArg Head.addr raw).symm
        obtain ⟨k,addr,ink⟩ := ih (by omega) (prev.trans germ)
        exact ⟨k,addr.trans eq,ink.trans back.1⟩
      exact (out (call.kind.trans (by rw [cut];rfl))).elim
  have fin : cell h.n = atCell j.A ⟨x,w⟩ := by unfold cell;rw [h.last];rfl
  have start : cell 0 = atCell j.A ⟨x,u⟩ := by unfold cell;rw [h.first];rfl
  rw [←start,←fin]
  exact follow _ le_rfl (fin.symm ▸ old)

theorem prePay (qt : Quiet j.s j.L j.h x a w) (ready : 2*j.s.high ≤ a)
    (past : a+j.s.high < u) (before : u+267*j.s.high = w)
    (span : w ≤ a+reachSpan j.s)
    (stock : Mature (atCell j.A ⟨x,w⟩) (15000000*j.s.Q))
    (arm : (atCell j.A ⟨x,w⟩).kind = .growth d) :
    let c := atCell j.A ⟨x,u⟩
    Mature c (15000000*j.s.Q+801) ∧ c.age.val < j.s.U-1 ∧ c.kind = .growth d ∧
      c.addr = (atCell j.A ⟨x,w⟩).addr ∧ c.color = (atCell j.A ⟨x,w⟩).color := by
  have C := j.quiet_column qt ready
  have law := j.table (Ridge.Sprout.funds j)
  have late : w ≤ u+533*j.s.high := before.ge.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  have le : u ≤ w := le_self_add.trans before.le
  have seen : ∀ v ∈ Set.Icc u w, viewed j.A x v :=
    fun _ k => j.quiet_see qt ready (le_self_add.trans (past.le.trans k.1)) k.2
  have limit : 15000000*j.s.Q ≤ lossJ j.s := by
    exact (Nat.mul_le_mul_right j.s.Q (by decide : 15000000 ≤ 6*attribUnits)).trans
      (le_self_add.trans le_self_add)
  have before₀ : a+j.A.M.P.upper < u := past
  have cut := C.precut law j.orders (realClock j) span stock limit before₀ before.le late seen
  have y := C.earlier law j.orders span stock limit before₀ le late (seen u ⟨le_rfl,le⟩)
  have intact := C.old_unbroken law j.orders span stock limit
  obtain ⟨h⟩ := C.lifetime (z':=⟨x,w⟩) le
    (fun v z => C.old_live intact (before₀.trans_le z.1) z.2 law stock.live)
    before₀ le_rfl (seen u ⟨le_rfl,le⟩) span
  have c₀ : (atCell j.A ⟨x,u⟩).age.val < j.s.U := Fin.isLt _
  exact ⟨y.1,lt_of_le_of_ne (Nat.le_sub_one_of_lt c₀) cut,carried (g:=g) (j:=j) h arm⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
