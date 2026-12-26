module

public import Gacs.Paper.S17.SignalDebt
public import Gacs.Paper.S17.SupportView
public import Gacs.Paper.S17.Forward
public import Gacs.Paper.S17.ClockContact

/-! §§13.1, 16.4. A member with an intact line of 43 pitches on one side, or a shorter one up
to its own end, is not short of support on that side after 86 dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}

/-- One call of a continuing member transfers the support seen at the read. -/
theorem _root_.Gacs.Paper.Control.Follows.holds {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
    {j : Bool} {n : ℕ} (a : Control.Follows i z) (here : i.center.2.kind = .member)
    (now : z.kind = .member)
    (near : endCell j (Control.cells i).center.toHead ∨
      (paired (Control.cells i) j ∧ (i.side j).2.kind = .member ∧
        (i.side j).2.death.dying = false ∧ Control.holds n (i.side j).2 j)) :
    Control.holds (n+1) z j := by
  have live : z.kind.live := by rw [now]; trivial
  have old : i.center.2.kind.live := by rw [here]; trivial
  have grown := Control.depth_grows i here near
  have depth : z.depth j = Control.depthStep i j := by
    obtain ⟨x,rfl⟩ := a.on live.1
    unfold Control.put
    split <;> rfl
  have legal : 0 ≤ i.center.2.core.val.addr.val ∧ i.center.2.core.val.addr.val < s.Q := by
    have law : Twelve.legal i.center.2.core.val.toHead := i.center.2.core.property
    have k : i.center.2.core.val.kind = .member := here
    simpa only [Twelve.legal,k,innerAddr] using law
  have addr : z.core.val.addr.val = i.center.2.core.val.addr.val := by
    have head := congrArg (fun h : Head s => h.addr.val) (a.head live.1)
    refine head.trans ?_
    rcases (a.survivor old live).2 with ⟨_,e⟩|⟨_,_,e⟩
    · rw [e]; rfl
    rw [e]
    change (i.center.2.core.val.addr.val) % (s.Q:ℤ) = _
    exact Int.emod_eq_of_lt legal.1 legal.2
  unfold Control.holds
  rw [depth,addr]
  exact grown

namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a b t : Time}

/-- The control input read at this column. -/
abbrev takenAt (x : ℤ) (a : Time) :=
  j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h a) x))

/-- A family of member columns, each with its neighbor in the family one level lower
unless the column is an end cell. -/
def Backed (P : ℕ → ℤ → Prop) (r : Bool) (a b : Time) : Prop :=
  ∀ n x, P (n+1) x → MemberRun j.A x a b ∧ ∀ u ∈ Set.Icc a b,
    endCell r (j.A.F (j.h x u)).toHead ∨
      (Gap15.neighborsAt j.A x r u ∧ member j.A (Gap15.near j.A x r) u ∧ P n (Gap15.near j.A x r))

variable {j}

/-- The address residue of a continuing member is the same at every date of its run. -/
theorem index_fixed {y : ℤ} {u v : Time} (run : MemberRun j.A y a b)
    (du : u ∈ Set.Icc a b) (dv : v ∈ Set.Icc a b) :
    index (j.A.F (j.h y u)).toHead = index (j.A.F (j.h y v)).toHead := by
  have sw : Fifteen.switchTable j.A := by
    rintro v w ⟨a,l,m⟩
    obtain ⟨_,_,k⟩ := j.side a
    exact k.switch l m
  have part (w : Time) (dw : w ∈ Set.Icc a b) :
      index (j.A.F (j.h y w)).toHead = index (j.A.F (j.h y a)).toHead :=
    MemberRun.fixed_of_switch ⟨run.ground,dw.1,fun c h => run.live c ⟨h.1,h.2.trans dw.2⟩,
      fun c h => run.tests c ⟨h.1,h.2.trans dw.2⟩⟩ sw
  exact (part u du).trans (part v dv).symm

theorem Backed.holds {P : ℕ → ℤ → Prop} (c : j.Backed P r a b) (on : P n x)
    (late : a+(n:Time)*(2*j.M.P.upper) ≤ t) (hi : t ≤ b) :
    Control.holds n (j.cell (j.h x t)).2 r := by
  induction n generalizing x t with
  | zero => exact Control.holds_one (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · exact Control.holds_one (by omega)
    obtain ⟨run,next⟩ := c n x on
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at late
    obtain ⟨u,lo,ub,near,call⟩ := face_read run.run (le_trans (add_le_add_left le_self_add _) late) hi
    have date : u ∈ Set.Icc a b := ⟨lo,ub.trans hi⟩
    have start : a+(n:Time)*(2*j.M.P.upper) ≤ u := le_of_add_le_add_right (late.trans near.le)
    have follow := j.physical (atTime j.h u) x _ call
    refine Control.Follows.holds follow (run.live u date) (run.live t ⟨le_self_add.trans (le_self_add.trans late),hi⟩) ?_
    by_cases atEnd : endCell r (j.A.F (j.h x u)).toHead
    · exact .inl atEnd
    obtain ⟨link,other,more⟩ := (next u date).resolve_left atEnd
    obtain ⟨edge,read⟩ := actual_pair (portal:=j.portal) (fun _ => rfl)
      j.ground (run.tests u date) link
    obtain ⟨_,seen⟩ := j.contact_at (run.live u date) other (run.tests u date)
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    obtain ⟨run₁,next₁⟩ := c m _ more
    have back : Gap15.near j.A (Gap15.near j.A x r) (!r) = x := Gap15.back_site j.A x r
    have firm : ∀ w, a ≤ w → w ≤ b → member j.A (Gap15.near j.A x r) w ∧
        guard j.A.M j.A.h (Gap15.near j.A x r) w true ∧
        braced (neighborsAt j.A (Gap15.near j.A x r) w) := by
      intro w lw hw
      have dw : w ∈ Set.Icc a b := ⟨lw,hw⟩
      refine ⟨run₁.live w dw,run₁.tests w dw,braced_of_links j.ground (run₁.tests w dw) ?_⟩
      intro k
      by_cases dir : k = r
      · rw [dir]
        exact (next₁ w dw).elim .inr (fun h => .inl ⟨h.1,h.2.1⟩)
      have dir' : k = !r := by cases k <;> cases r <;> simp_all
      rw [dir']
      left
      have inner : ¬endCell r (j.A.F (j.h x w)).toHead := by
        intro e
        apply atEnd
        unfold endCell at e ⊢
        rw [index_fixed run date dw]
        exact e
      obtain ⟨l₂,_,_⟩ := (next w dw).resolve_left inner
      refine ⟨?_,by rw [back]; exact run.live w dw⟩
      unfold Gap15.neighborsAt
      rw [back]
      exact Thirteen.swap _ _ _ l₂
    have one : (1:Time) ≤ ((m+1:ℕ):Time) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have awake := awake_of_braced (actualLives j) j.ground firm
      ((add_le_add_right (le_mul_of_one_le_left zero_le one) a).trans start) date.2
    refine .inr ⟨edge,?_,?_,?_⟩
    · change ((j.takenAt x u).side r).2.kind = _
      rw [seen]
      exact other
    · change ((j.takenAt x u).side r).2.death.dying = false
      rw [seen]
      exact awake
    change Control.holds (m+1) ((j.takenAt x u).side r).2 r
    rw [seen]
    exact ih more start date.2

/-- After 86 dwells no such column is short of support on that side. -/
theorem Backed.enough {P : ℕ → ℤ → Prop} (c : j.Backed P r a b) (on : P healSpan x)
    (late : a+86*j.M.P.upper ≤ t) (hi : t ≤ b) :
    Control.lackSide (j.takenAt x t) ≠ some r := by
  intro bad
  refine Control.holds.enough (j.takenAt x t) (c.holds on ?_ hi) le_rfl (Control.lackSide_some _ bad)
  rw [show (healSpan:Time)*(2*j.M.P.upper) = 86*j.M.P.upper by norm_num [healSpan,delta]; ring]
  exact late

end Stage
end
end Gacs.Paper.Frontier
