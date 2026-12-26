module

public import Gacs.Paper.Gap15.ClockTerminal
public import Gacs.Paper.Gap15.ClockForward
public import Gacs.Paper.Gap15.ClockDebit

/-! G · §16.4 → §20.2. Actual switch induction with a variable reserve. A changed address may select a different ancestor. Only a genuine wrap is excluded. Delay charges use the earlier physical read. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {f : Time → ℕ}

def ordinary (x : ℤ) (w t : Time) :=
  j.openWait x w t ∨ still (headAt j.r j.h ⟨x,w⟩) (headAt j.r j.h ⟨x,t⟩)

def budgeted (o : ℤ) (a b : Time) (f : Time → ℕ) :=
  ∀ x t, ¬ j.fresh a t → t ≤ b → switch j.h x t → resident j.r j.h o ⟨x,t⟩ →
    calm (headAt j.r j.h ⟨x,t⟩) → ∀ w, switch j.h x w → Seven.nextSwitch j.h x w t →
      j.ordinary x w t ∨
        (¬ j.crosses x w t ∧ j.tame x w t ∧ ∀ u : Time, u+j.M.P.lower/4 ≤ t → f u+jumpFee ≤ f t)


variable {r₀ : Time}

def boundary (o : ℤ) (r₀ a b : Time) (k : ℕ) (f : Time → ℕ) :=
  ∀ x t, a ≤ t → j.fresh a t → t ≤ b → resident j.r j.h o ⟨x,t⟩ →
    calm (headAt j.r j.h ⟨x,t⟩) → j.bank r₀ k (f t) x t

theorem at_read (window : j.watched o a b) (order : Monotone f) (root : j.boundary o r₀ a b k f)
    (beginAt : a ≤ v) (tv : v ≤ b) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) (paid : ∀ t, a ≤ t → t ≤ v → switch j.h x t → resident j.r j.h o ⟨x,t⟩ →
      calm (headAt j.r j.h ⟨x,t⟩) → j.bank r₀ k (f t) x t) :
    Timed j.r j.h r₀ ⟨x,v⟩ k (f v) := by
  by_cases small : j.fresh a v
  · exact Reserved.at_time (root _ _ beginAt small tv now soft) rfl rfl rfl le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)) (march_range _).1
  have deep : a+2*j.s.high < v := lt_of_not_ge small
  rw [two_mul,← add_assoc] at deep
  have hi : j.A.M.P.upper ≤ v := le_add_self.trans deep.le
  obtain ⟨w,lt,rem,stamp⟩ := Gap15.recent_live j.ground (window _ _ small tv now) now.1 hi
  obtain ⟨t,low,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < t+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have within : a ≤ t := le_self_add.trans (le_of_add_le_add_right (deep.le.trans near.le))
  obtain ⟨same,_,age,rad⟩ := j.data_eq eq k
  have bank := paid _ within low sw (by simpa only [resident,same] using now) (same ▸ soft)
  exact (Reserved.at_time (q:=⟨x,v⟩) bank rfl age rad low near (march_range _).1).weaken (order low)

theorem after_switch (window : j.watched o a b) (charge : j.budgeted o a b f)
    (order : Monotone f) (root : j.boundary o r₀ a b k f) (av : a ≤ v)
    (tv : v ≤ b) (sw : switch j.h x v) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) :
    j.bank r₀ k (f v) x v := by
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases init : j.fresh a n
    · exact root _ _ av init tv now soft
    have pos : (0:Time) < n := zero_le.trans_lt (lt_of_not_ge init)
    obtain ⟨w,stamp,follows,_⟩ := Thirteen.prior j.ground.regular.finite pos sw
    obtain ⟨tested,g⟩ := window x _ init tv now n le_rfl (lt_add_of_pos_right _
      (j.M.P.pos.trans_le j.M.P.ordered))
    have live : j.M.L.present (j.h x w) := by
      rcases prior_live j.A j.ground tested now.1 with ⟨z,_⟩|⟨x₀,d₀,h₀⟩
      · exact False.elim (pos.ne' z)
      have t' : leftValue j.h x n (j.h x w) :=
        ⟨w,follows.1,fun _ l₀ u₀ => throughout j.ground.regular.right follows l₀.le u₀⟩
      rwa [left_unique t' d₀]
    obtain ⟨u,wu,un,pay,eq,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp follows live g
    have early : u < n := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le un
    have cap := Fourteen.upper j.ground.tests follows live (arm_self _ g) j.ground.regular.right
    have start : a ≤ w := by
      have g : a+2*j.s.high < n := lt_of_not_ge init
      have c : (n:Time) ≤ w+j.s.high := cap
      rw [two_mul,← add_assoc] at g
      exact le_self_add.trans (le_of_add_le_add_right (g.le.trans c))
    have prev (z : ℤ) (i : Time) (low : a ≤ i) (l : i < n) (st : switch j.h z i)
        (old : resident j.r j.h o ⟨z,i⟩) (still : calm (headAt j.r j.h ⟨z,i⟩)) : j.bank r₀ k (f i) z i := by
      obtain ⟨m,rfl⟩ := switches_integer j.gridline st
      exact ih m (by exact_mod_cast l) low (l.le.trans tv) st old still
    have near (y : ℤ) (r : resident j.r j.h o ⟨y,u⟩) (still : calm (headAt j.r j.h ⟨y,u⟩)) :
        Timed j.r j.h r₀ ⟨y,u⟩ k (f u) :=
      j.at_read window order root (start.trans wu.le) (early.le.trans tv) r still
        (fun t low lo => prev _ t low (lo.trans_lt early))
    have act := j.physical _ _ _ hit
    rcases charge x _ init tv sw now soft w stamp follows with field|⟨nowrap,past,fee⟩
    · have calmed : calm (headAt j.r j.h ⟨x,w⟩) :=
        field.elim (fun q => q.2.2.2.2) (fun q => .inr q.1)
      have own (r : resident j.r j.h o ⟨x,w⟩) : j.bank r₀ k (f n) x w :=
        Reserved.weaken (prev x w start follows.1 stamp r calmed) (order follows.1.le)
      have seen (y : ℤ) (r : resident j.r j.h o ⟨y,u⟩) (still : calm (headAt j.r j.h ⟨y,u⟩)) :
          Timed j.r j.h r₀ ⟨y,u⟩ k (f n) := (near y r still).weaken (order early.le)
      rcases field with moving|last
      · exact j.charge_one follows cap wu.le early pay act moving now own seen
      exact j.terminal_step follows cap wu.le early pay act last now own seen
    change j.h x u = j.h x w at eq
    have pt : (j.data x u).kind ≠ .vac := by
      apply (p.present j.n _).mp
      change j.M.L.present (j.h x u)
      rw [eq]
      exact live
    have here := (j.data_eq eq k).1
    rcases j.jumped k act pt now soft (by simpa only [tame,here] using past) with
      wrap|⟨y,r,still,loss,dist⟩
    · have head := (j.data_eq eq k).1
      exact False.elim (nowrap (by simpa only [crosses,head] using wrap))
    exact Reserved.weaken ((near y r still).restart (j:=⟨x,(n:Time)⟩) early.le pay loss dist
      (march_range _).2) (fee _ un)

theorem after_read (window : j.watched o a b) (charge : j.budgeted o a b f)
    (order : Monotone f) (root : j.boundary o r₀ a b k f)
    (av : a ≤ v) (tv : v ≤ b) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) :
    Timed j.r j.h r₀ ⟨x,v⟩ k (f v) :=
  j.at_read window order root av tv now soft
    (fun _ lo t => j.after_switch window charge order root lo (t.trans tv))

theorem priced_read (window : j.watched o a b) (charge : j.budgeted o a b f)
    (base : ∀ t, initialFee ≤ f t) (order : Monotone f)
    (k : ℕ) (tv : v ≤ b) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) :
    Timed j.r j.h a ⟨x,v⟩ k (f v) := by
  rcases le_total a v with av|av
  · exact j.after_read window charge order
      (fun _ t _ h _ _ _ => j.initial_bank h (base t)) av tv now soft
  exact j.initial_read (av.trans le_self_add) (base _)

theorem ordinary_read (window : j.watched o a b) (regular : j.uninterrupted o a b)
    (price : initialFee ≤ d) (k : ℕ) (tv : v ≤ b) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) :
    Timed j.r j.h a ⟨x,v⟩ k d :=
  j.priced_read (f:=fun _ => d) window
    (fun x t a h _ r g w c b => .inl (.inl (j.open_of_interior (regular x t a h r g w c b))))
    (fun _ => price) monotone_const k tv now soft


end Stage

end
end Gacs.Paper.Frontier
