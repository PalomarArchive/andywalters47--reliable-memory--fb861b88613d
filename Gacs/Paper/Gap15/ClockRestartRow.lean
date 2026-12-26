module

public import Gacs.Paper.Gap15.ClockReserves

/-! G · §16.4 → §20.2. After one interruption, an earlier clock path and a single age comparison on the interior fund the entire new trace. The first part covers every member after thaw. Later times also cover arms and their new births. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {i : ℕ}

namespace BodyStrip
variable {j : Stage p e} (s₀ : j.BodyStrip o a b i)

include s₀

theorem clear_start (ready : depthTime j.s a (2*j.s.Q)+2*j.s.high ≤ b) :
    j.EarlyStrip o (depthTime j.s a (2*j.s.Q)) b i := by
  have start : a ≤ depthTime j.s a (2*j.s.Q) := by rw [depth_eq]; exact le_self_add
  exact ⟨s₀.fund,s₀.inside,fun z r t l u => s₀.dry z r t (start.trans_lt l) u,
    fun k q t l => s₀.safe k q t ⟨start.trans l.1,l.2⟩,
    fun t l _ => s₀.rows t ⟨start.trans l.1,l.2⟩,
    fun t l => s₀.low t ⟨start.trans l.1,l.2⟩,
    j.zero_clear s₀.fund s₀.dry (le_self_add.trans le_self_add) ready⟩

theorem first_row (path : Timed j.r j.h u q k d) (before : q.t ≤ a)
    (near : a ≤ q.t+(bridgeLimit j.s:Time)*j.s.high)
    (rad : radius j.r j.h q ≤ 2*j.s.Q)
    (compare : age j.r j.h q k ≤
      (stateRow j.r j.h o (EarlyStrip.margin j a) i).age.val + l*j.s.U + bridgeLimit j.s) :
    EarlyStrip.first j o (depthTime j.s a (2*j.s.Q)) b u l (d + joinCost j.s) := by
  intro x v lo cut hi now
  have floor := s₀.margin_lower lo hi now.1
  have start : a ≤ v := by
    rw [depth_eq] at lo
    exact le_self_add.trans lo
  apply path.bridge (before.trans start) (j.restart_time near cut x) _ (rad.trans le_add_self)
  change _ ≤ (headAt j.r j.h ⟨x,v⟩).age.val + l*j.s.U + lostAges j.s
  unfold lostAges
  omega

theorem resume (path : Timed j.r j.h u q k d) (before : q.t ≤ a)
    (near : a ≤ q.t+(bridgeLimit j.s:Time)*j.s.high)
    (rad : radius j.r j.h q ≤ 2*j.s.Q)
    (compare : age j.r j.h q k ≤
      (stateRow j.r j.h o (EarlyStrip.margin j a) i).age.val + l*j.s.U + bridgeLimit j.s)
    (late : EarlyStrip.margin j a ≤ v) (hi : v ≤ b)
    (now : j.beforeCut o x v)
    (body : (headAt j.r j.h ⟨x,v⟩).kind = .member) :
    Timed j.r j.h u ⟨x,v⟩ l (d + joinCost j.s) := by
  by_cases cut : v ≤ EarlyStrip.margin j (depthTime j.s a (2*j.s.Q))
  · have h := s₀.body_lower le_rfl late hi now.1 body
    have start := before.trans (le_self_add.trans late)
    have g : Reserved j.r j.h u ⟨x,v⟩ l (d + joinCost j.s) (j.calls x v) := by
      apply path.bridge start (j.restart_time near cut x) _ (rad.trans le_add_self)
      change _ ≤ (headAt j.r j.h ⟨x,v⟩).age.val + l*j.s.U + lostAges j.s
      unfold lostAges Gap15.shrinkAges
      omega
    exact Reserved.at_time g rfl rfl rfl le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)) (march_range _).1
  have first := s₀.first_row path before near rad compare
  have lt := le_of_not_ge (EarlyStrip.deep (lt_of_not_ge cut))
  exact (s₀.clear_start (lt.trans hi)).run first (le_self_add.trans lt) hi now

end BodyStrip

end Stage

end
end Gacs.Paper.Frontier
