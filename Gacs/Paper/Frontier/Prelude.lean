module

public import Gacs.Paper.Frontier.Sender
public import Gacs.Paper.Frontier.Initial

/-! G → §21.3. Price the pending correction. A marked latent victim had at least two earlier occupied switches. This excludes a stale aligned member on the sender's only dangerous read. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}


/-- The date0 test in §10.16 starts strictly after one upper
period. At earlier clean births only the fresh activation
fields are needed. The initial row itself is proved, above. -/
def startBirth (j : Stage p d) :=
  ∀ x t, t ≤ j.M.P.upper → guard j.M j.h x t true →
    Ten.birth j.M.L j.h x t → Control.firstRead (j.data x t)

variable {x : ℤ} {a v : Time}

theorem late_valid (late : j.M.P.upper < v) (g : guard j.M j.h x v true)
    (h : Ten.birth j.M.L j.h x v) :
    Ten.validStep j.M.L j.M.Tr j.h x v :=
  Fifteen.valid_birth j.A j.ok.2 (p := ⟨x,v⟩)
    ⟨fun _ y => (late.not_ge y).elim,fun _ => g⟩ h

/-- Trace any occupied switch without fresh birth fields one
step further back. The transition and the lower dwell are both
on the same physical word. -/
theorem trace_old (init : j.startBirth) (g : guard j.M j.h x v true) (sw : switch j.h x v)
    (o : j.present x v) (old : ¬Control.firstRead (j.data x v)) :
    ∃ r, switch j.h x r ∧ Seven.nextSwitch j.h x r v ∧ j.present x r ∧
      r+j.M.P.lower ≤ v ∧
      ((j.data x v).kind = .latent → ¬Control.firstRead (j.data x r)) := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  have pos : 0 < v := lt_of_le_of_ne zero_le (fun h => by
    subst v; exact old (dormant_zero o))
  obtain ⟨r,s,n,_⟩ := prior reg.finite pos sw
  have before : j.present x r := by
    by_contra empty
    have born : Ten.birth j.M.L j.h x v :=
      ⟨o,j.h x r,⟨r,n.1,fun _ a b => throughout reg.right n a.le b⟩,empty⟩
    apply old
    rcases le_or_gt v j.M.P.upper with k|k
    · exact init x v k g born
    exact initialized (late_valid k g born) born
  refine ⟨r,s,n,before,Fourteen.lower j.ok.2 s n before (own_guard _ g),?_⟩
  intro lat fresh
  obtain ⟨u,_,_,_,eq,act⟩ := observation j.ok.2 reg.right reg.finite s n before g
  have first : Control.firstRead (j.inputAt x u).center.2 := by
    change Control.firstRead (j.cell (j.h x u)).2
    change j.h x u = j.h x r at eq
    rw [eq]
    exact fresh
  have germ : (j.data x v).kind = .germ :=
    (j.physical _ _ _ act).kind.trans (Control.instant first)
  exact Kind.noConfusion (lat.symm.trans germ)

namespace Raid
variable {f : Drop j} (c : Raid f)

theorem source_guard : c.sourceChecks := by
  intro b l h
  have k : f.v ≤ b+2*j.M.P.upper :=
    c.r.time.2.2.le.trans (add_le_add l.le (by rw [two_mul]; exact le_self_add))
  refine pre_guard f.recent k h f.intact ?_
  rw [←SelfOrg.offset_abs c.r.aim]
  change |c.r.head| ≤ _
  have e := c.r.reach
  rw [abs_le]; omega

theorem victim_guard (k : f.v ≤ v+2*j.M.P.upper) (h : v ≤ f.v) :
    guard j.M j.h c.loss.y v true :=
  pre_guard f.recent k (h.trans f.gap.1) f.intact (by have := c.loss.near; omega)

theorem old_victim :
    (j.data c.loss.y c.loss.prior).kind = .latent ∧
    ¬Control.firstRead (j.data c.loss.y c.loss.prior) := by
  have r : j.h c.loss.y c.r.when = j.h c.loss.y c.loss.prior :=
    throughout j.ground.regular.right c.loss.event c.r.time.1.le c.before_loss
  unfold data
  rw [←r]
  exact ⟨c.r.latent,fun q => Bool.noConfusion (q.2.1.symm.trans c.r.marked)⟩

/-- A genuine erasure comes at least two upper periods after
the start of occupancy. Two preceding occupied updates and
the last occupied dwell cost 3L ≥ 2H. A recorded earlier birth
cannot be an old latent letter on either of those first reads. -/
theorem since (init : j.startBirth) :
    ∃ a, a+2*j.M.P.upper ≤ f.v ∧ ∀ u, a ≤ u → u < f.v → j.present c.loss.y u := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  have p := c.loss.event.1
  have present (u : Time) (l : c.loss.prior ≤ u) (h : u < f.v) : j.present c.loss.y u := by
    unfold Stage.present
    rw [throughout reg.right c.loss.event l h]
    exact c.loss.old
  rcases le_total (c.loss.prior+2*j.M.P.upper) f.v with enough|g
  · exact ⟨_,enough,present⟩
  obtain ⟨r,s,b,y,d,w⟩ := trace_old init (c.victim_guard g p.le) c.loss.stamp
    c.loss.old c.old_victim.2
  have e (u : Time) (k : r ≤ u) (h : u < f.v) : j.present c.loss.y u := by
    rcases le_or_gt c.loss.prior u with l|l
    · exact present _ l h
    unfold Stage.present
    rw [throughout reg.right b k l]
    exact y
  rcases le_total (r+2*j.M.P.upper) f.v with enough|g₁
  · exact ⟨r,enough,e⟩
  obtain ⟨a,_,ab,o,i,_⟩ := trace_old init (c.victim_guard g₁ (b.1.le.trans p.le))
    s y (w c.old_victim.1)
  have z : c.loss.prior+j.M.P.lower ≤ f.v :=
    Fourteen.lower j.ok.2 c.loss.stamp c.loss.event c.loss.old
      (own_guard _ (c.victim_guard le_self_add le_rfl))
  have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  refine ⟨a,?_,?_⟩
  · calc
      _ ≤ a+3*j.M.P.lower := add_le_add_right ratio _
      _ = a+j.M.P.lower+j.M.P.lower+j.M.P.lower := by ring
      _ ≤ _ := (add_le_add_left ((add_le_add_left i _).trans d) _).trans z
  intro u k h
  rcases le_or_gt r u with l|l
  · exact e u l h
  unfold Stage.present
  rw [throughout reg.right ab k l]
  exact o

include c in
/-- A loss comes at least two upper periods into the history. -/
theorem after_two (init : j.startBirth) : 2*j.M.P.upper ≤ f.v := by
  obtain ⟨a,k,_⟩ := c.since init
  exact le_add_self.trans k

include c in
/-- The printed newborn test applies at every possible
contact, including one simultaneous with this loss. -/
theorem after_start (init : j.startBirth) : j.M.P.upper < f.v := by
  obtain ⟨a,k,_⟩ := c.since init
  have pos := j.M.P.pos.trans_le j.M.P.ordered
  rw [two_mul] at k
  exact (lt_add_of_pos_right _ pos).trans_le (le_add_self.trans k)

theorem paid_birth (init : j.startBirth) : c.legalFront :=
  fun _ l h => late_valid ((c.after_start init).trans_le l)
    (safe_guard f.recent l h f.intact c.front_in)

theorem after_early (init : j.startBirth) : c.early :=
  fun _ _ _ l k => ((c.after_start init).not_ge (l.trans k)).elim

/-- If a correction already in flight at erasure had read
the aligned front, it would have overlapped the victim.
The source-facing side is genuinely nonadjacent. -/
theorem pending (init : j.startBirth) : c.clearBefore := by
  obtain ⟨a,k,stay⟩ := c.since init
  refine ⟨c.after_start init,fun u i e hue => Bool.eq_false_iff.mpr fun ad => ?_⟩
  have active : j.present c.front u := (nearby ad).1
  have o := stay u (le_of_add_le_add_right (k.trans e.le)) i
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  have x := reg.legal _ _ _ active o
  have y := reg.legal _ _ _ o active
  have crowd := abs_lt.mp (c.crowded (Or.inl rfl))
  have diff : c.front ≠ c.loss.y := by
    intro q
    refine c.r.missed ⟨by rw [←q,front,Removal.aim]; cases c.r.dir <;> simp [Ten.shift],?_⟩
    by_cases up : j.s.n = 0
    · exact .inl up
    right
    have one := nearby_hue up ad
    rw [show Ten.shift c.r.source c.r.aim j.M.B = c.loss.y from q] at one
    -- the victim keeps its color between the two dates
    have run {b t : Time} (bt : b ≤ t) (ab : a ≤ b) (soon : f.v ≤ b+2*j.M.P.upper) (tv : t < f.v) :=
      keep_hue up bt (x := c.loss.y) (fun w bw wt => c.victim_guard (soon.trans (add_le_add_left bw.le _)) (wt.trans tv.le))
        (fun w bw wt => stay w (ab.trans bw) (wt.trans_lt tv))
    have early : f.v < c.r.when+2*j.M.P.upper :=
      c.r.time.2.2.trans_le (add_le_add_right (by rw [two_mul]; exact le_self_add) _)
    have a₀ : a ≤ u := le_of_add_le_add_right (k.trans e.le)
    have a₁ : a ≤ c.r.when := le_of_add_le_add_right (k.trans early.le)
    have same : (j.data c.loss.y u).core.val.color = (j.data c.loss.y c.r.when).core.val.color := by
      rcases le_total u c.r.when with o|o
      · exact (run o a₀ e.le c.before_loss).symm
      exact run o a₁ early.le i
    exact hue.symm.trans (one.trans same)
  omega

end Raid
end Stage
end
end Gacs.Paper.Frontier
