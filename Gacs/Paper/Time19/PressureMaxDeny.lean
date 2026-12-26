module

public import Gacs.Paper.Time19.PressureStillMax

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}
variable {m : ℕ}

theorem recentDeath (seed : Seeded) (price : (↑(m+1:ℕ):Time) ≤ e.stop)
    (space : near (installed g).plan e.j.n e.x (body e.j c i.val)) (old : stands e c i m)
    (gone : ¬stands e c i (↑(m+1:ℕ))) :
    ∃ v, v < (↑(m+1:ℕ):Time) ∧ (↑(m+1:ℕ):Time) < v+e.j.s.high ∧
      stands e c i v ∧ timerOut (atCol e.j c i.val v) = none := by
  let y := body e.j c i.val
  have step₁ : (m:Time) ≤ (↑(m+1:ℕ):Time) := Nat.cast_le.mpr (Nat.le_succ m)
  have diff : e.j.h y (↑(m+1:ℕ)) ≠ e.j.h y m := fun same => gone (old.move same (.inl step₁))
  have on : e.j.present y m := ((installed g).present _ _).mpr
    (old.on.trans_ne (by decide : Kind.germ ≠ .vac))
  obtain ⟨v,lo,late,const,eq,step⟩ := beforeSwitch' e.waiting.1 space.inside
    ((price.trans e.time).trans le_self_add) (switchAt (j:=e.j) diff) on
  have was : stands e c i v := by
    rcases le_total (m:Time) v with first|early
    · exact old.move eq
    refine old.back ?_ early fun t ht => .inr (const t ht.1 ht.2)
    unfold markedAt Stage.data
    rw [eq]; exact old.mark
  refine ⟨v,lo,late,was,?_⟩
  by_contra timer
  have young := beforeCompute g e (seed g e.j) (room1024 e) _ space v (lo.le.trans price) was.1
  have no : ¬ending (sight e.j y v) := by
    intro cut
    have atEnd : (e.j.data (body e.j c i.val) v).core.val.age.val = e.j.s.U-1 := cut.1
    have := stages e.j.s
    omega
  have live := carry step was.1 timer no
  exact gone ⟨live,(congrArg Subtype.val (captured step was.1 live).1).trans was.addr,old.from₀.trans step₁⟩

/-- At the count all cells of the home carry the same size. -/
theorem Counting.sameSize (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c u)
    (st : stands e c i u) : sizeAt e c i u = sizeAt e c k u := by
  obtain ⟨first,last⟩ := h.sameStage seed ok st
  have a := (st.ready seed ok.clear ok.cap le_rfl).2.1 (h.before seed ok st).2
  have b := (h.read.1.ready seed ok.clear ok.cap le_rfl).2.1 h.read.before.2
  rw [first,last,b] at a
  have large := huge g
  exact Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large) (Nat.add_left_cancel a).symm

theorem Counting.calmSize (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c u)
    (st : stands e c i u) (early : t ≤ u) (near : u ≤ t+backSpan e.j.s (radius e c k u)) :
    sizeAt e c i t = sizeAt e c k u := by
  have width : 0 < radius e c k u := (h.read.1.ready seed ok.clear ok.cap le_rfl).2.2.1
  have price := near.trans (add_le_add_right (backSpan.reserve width) _)
  have phase : 1000*radius e c k u+2 ≤ agePhase (col e.j c i.val u) := by
    have span := h.read.mature seed ok
    have hi := (h.range seed ok st).2
    unfold agePhase radius
    rw [(h.sameStage seed ok st).1]
    unfold datedAge at hi span
    omega
  have calm := ageSpan seed (ok.clear i u le_rfl st).1 ok.cap (h.before seed ok st) early price phase
  exact (congrArg Fin.val calm.2.2.2.1).trans (h.sameSize seed ok st)

theorem Counting.calmDates (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c u)
    (st : stands e c i u) (early : t ≤ u) (near : u ≤ t+backSpan e.j.s (radius e c k u)) :
    (col e.j c i.val t).core.val.stageStart.val = (col e.j c k.val u).core.val.stageStart.val ∧
      (col e.j c i.val t).core.val.stageEnd.val = (col e.j c k.val u).core.val.stageEnd.val := by
  have width : 0 < radius e c k u := (h.read.1.ready seed ok.clear ok.cap le_rfl).2.2.1
  have price := near.trans (add_le_add_right (backSpan.reserve width) _)
  have phase : 1000*radius e c k u+2 ≤ agePhase (col e.j c i.val u) := by
    have span := h.read.mature seed ok
    have hi := (h.range seed ok st).2
    unfold agePhase radius
    rw [(h.sameStage seed ok st).1]
    unfold datedAge at hi span
    omega
  have calm := ageSpan seed (ok.clear i u le_rfl st).1 ok.cap (h.before seed ok st) early price phase
  obtain ⟨first,last⟩ := h.sameStage seed ok st
  exact ⟨congrArg Fin.val (calm.2.2.2.2.1.trans first),congrArg Fin.val (calm.2.2.2.2.2.trans last)⟩

/-- A cell which has not passed the age of the count is still in the same stage, and before its own count. -/
theorem Counting.sameDates (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c b)
    (before : u ≤ b) (old : stands e c i u) (small : datedAge e c i b ≤ datedAge e c k u) :
    sizeAt e c k u = sizeAt e c i b ∧
      (col e.j c i.val b).core.val.stageStart.val = (col e.j c k.val u).core.val.stageStart.val ∧
      (col e.j c i.val b).core.val.stageEnd.val = (col e.j c k.val u).core.val.stageEnd.val := by
  have st := ok.clear.stay seed ok.cap old before le_rfl
  obtain ⟨f,book⟩ := ok.rules
  have prior := ok.before before
  have gate := h.sameGate seed ok before old small
  have hi := (h.range seed prior old).2
  have span := h.read.mature seed prior
  have after := agesForward seed ok.cap ok.clear old before
  have start : (Stamp.series e.j.s.plan.R f (datedAge e c k u)).start < datedAge e c i b := by
    rw [←book _ before k h.read.1,h.read.raw seed prior]
    change (col e.j c k.val u).core.val.stageStart.val < _
    omega
  obtain ⟨a,d⟩ := Stamp.back small start
  have sharp := a.trans_lt start
  rw [←book _ le_rfl i st] at sharp
  rw [←book _ le_rfl i st,←book _ before k h.read.1,Pressure.raw sharp,h.read.raw seed prior] at a d
  change (col e.j c i.val b).core.val.stageStart.val = (col e.j c k.val u).core.val.stageStart.val at a
  change (col e.j c i.val b).core.val.stageEnd.val = (col e.j c k.val u).core.val.stageEnd.val at d
  refine ⟨?_,a,d⟩
  have x := (st.ready seed ok.clear ok.cap le_rfl).2.1 gate.2
  have y := (h.read.1.ready seed ok.clear ok.cap before).2.1 h.read.before.2
  have large := huge g
  rw [a,d,y] at x
  exact Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) large) (Nat.add_left_cancel x)

/-- After a count no cell of the home shows a smaller size than the one before it. -/
theorem Counting.sizeFloor (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c b)
    (before : u ≤ b) (old : stands e c i u) : sizeAt e c k u ≤ sizeAt e c i b := by
  have st := ok.clear.stay seed ok.cap old before le_rfl
  obtain ⟨f,book⟩ := ok.rules
  by_cases small : datedAge e c i b ≤ datedAge e c k u
  · exact (h.sameDates seed ok before old small).1.le
  obtain ⟨z,label,core,high,_⟩ := centerAge seed ok.cap ok.clear (ok.paired _ le_rfl) st
  obtain rfl : z = k := Subtype.ext (label.trans h.mid.symm)
  obtain ⟨q,hi,past,eq⟩ := witnessed seed ok.cap ok.clear core label _ high
  have start := le_of_not_gt (fun early => ((not_le.mp small).trans_eq eq.symm).not_ge
    (agesForward seed (before.trans ok.cap) (ok.clear.earlier before) past early.le))
  have more := centerMonotone seed (hi.trans ok.cap) (ok.clear.earlier hi) (book.before hi) label h.read.1 start
  refine more.trans_eq ((book.width hi past).trans ?_)
  rw [eq]; exact (book.width le_rfl st).symm

theorem MaxCount.half (h : MaxCount e c k u) (seed : Seeded) (ok : Ordered e c u) :
    5*e.j.s.Q ≤ 2*sizeAt e c k u+1 := by
  have pos : 0 < e.j.s.Q := by have := (stages e.j.s).1; omega
  have l := ok.bound seed h.mid (everyPitch seed g e c u ok k h ⟨-2*(e.j.s.Q:ℤ),by rw [Set.mem_Ico]; omega⟩).1
  have a := ok.bound seed h.mid (everyPitch seed g e c u ok k h ⟨3*(e.j.s.Q:ℤ)-1,by rw [Set.mem_Ico]; omega⟩).1
  unfold drift at l a
  have l := Int.toNat_le.mp l
  have a := Int.toNat_le.mp a
  rw [abs_le] at l a
  dsimp only at l a
  omega

theorem clog_double {m n : ℕ} (h : n ≤ 2*m) : Nat.clog 2 n ≤ Nat.clog 2 m + 1 := by
  apply Nat.clog_le_of_le_pow
  have := Nat.le_pow_clog (b:=2) (by norm_num) m
  rw [pow_succ]
  omega

/-- A home which counts the full width is never small enough to be open in every phase. -/
theorem notDwarfed {s : Level} {x y : Sprout s} (half : 5*s.Q ≤ 2*x.size.val+1) : ¬dwarfed x y := by
  rintro ⟨_,less⟩
  have cap := y.size.isLt
  have := clog_double (m:=x.size.val+1) (n:=y.size.val+1) (by omega)
  unfold sizeRank at less
  omega

/-- Close to its count a cell is not open to a home of its own class. -/
theorem unsettled {d : D s} (fine : d.core.val.stageStart.val ≤ d.core.val.stageEnd.val) (pos : 0 < d.core.val.size.val)
    (lo : threshold d ≤ d.core.val.age.val + d.core.val.size.val + 3) (hi : d.core.val.age.val + 1 < threshold d) :
    ¬offCount d.sprout := by
  change ¬(10*d.core.val.age.val + 40960*d.core.val.size.val ≤ 9*d.core.val.stageStart.val + d.core.val.stageEnd.val ∨
    9*d.core.val.stageStart.val + d.core.val.stageEnd.val + 40960*d.core.val.size.val ≤ 10*d.core.val.age.val)
  unfold threshold at lo hi
  omega

theorem MaxCount.deny (h : MaxCount e c k u) (seed : Seeded) (ok : Ordered e c u)
    (late : u ≤ q+e.j.s.high) (past : Ordered e c q) (old : stands e c i q) :
    timerOut (atCol e.j c i.val q) ≠ none := by
  intro loss
  obtain ⟨t,dt,small,r,pressure⟩ := surface seed g e c q past.cap past.clear i old loss
  have st := (everyPitch seed g e c u ok k h i).1
  have wide := h.half seed ok
  have phase : offCount (col e.j c i.val t).sprout ∨ dwarfed (sprouts (atCol e.j c i.val t)).center
    ((sprouts (atCol e.j c i.val t)).side r) := pressure.call.2.2.2.2.1
  have k0 := h.read.1.ready seed ok.clear ok.cap le_rfl
  have span := (h.range seed ok st).2
  have gate := h.read.2
  rcases le_total u t with early|before
  · have ok' := past.before dt
    have now := ok'.clear.stay seed ok'.cap st early le_rfl
    have open' := phase.resolve_right (notDwarfed (wide.trans (by
      have := h.toCounting.sizeFloor seed ok' early st
      change _ ≤ 2*sizeAt e c i t+1
      omega)))
    have lesser : sizeAt e c i t < 5*e.j.s.Q := pressure.call.2.2.2.2.2.2.1.1.1
    by_cases small : datedAge e c i t ≤ datedAge e c k u
    · obtain ⟨size,first,last⟩ := h.toCounting.sameDates seed ok' early st small
      have good := now.ready seed ok'.clear ok'.cap le_rfl
      have dull := h.toCounting.sameGate seed ok' early st small
      have after := agesForward seed ok'.cap ok'.clear st early
      refine unsettled good.1 good.2.2.1 ?_ dull.2 open'
      unfold threshold at gate ⊢
      rw [first,last]
      unfold sizeAt at size span
      unfold datedAge at after span gate
      omega
    · exact lesser.ne (h.wide seed ok' early now (not_le.mp small))
  have budget : u ≤ t+backSpan e.j.s (radius e c k u) := by
    apply late.trans
    refine (add_le_add_left small.le _).trans ?_
    rw [add_assoc]
    apply add_le_add_right
    rw [show 4*e.j.s.high + e.j.s.high = 5*e.j.s.high by ring,backSpan,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact le_trans (by norm_num : (5:Time) ≤ 4*2) (mul_le_mul_of_nonneg_right le_add_self zero_le)
  have open' := phase.resolve_right (notDwarfed (wide.trans (by
    have := h.toCounting.calmSize seed ok st before budget
    change _ ≤ 2*sizeAt e c i t+1
    omega)))
  obtain ⟨then',dull,_⟩ := calmAt_proof seed g e c u ok k h.toCounting i st t before budget
  have ok' := ok.before before
  have good := then'.ready seed ok'.clear ok'.cap le_rfl
  have brief : u ≤ t+25*e.j.s.high := by
    refine (late.trans (add_le_add_left small.le _)).trans ?_
    rw [add_assoc,show 4*e.j.s.high + e.j.s.high = 5*e.j.s.high by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have step := shortMarch seed g e c u ok.cap ok.clear i t before then' brief
  have size := h.toCounting.calmSize seed ok st before budget
  obtain ⟨first,last⟩ := h.toCounting.calmDates seed ok st before budget
  refine unsettled good.1 good.2.2.1 ?_ dull.2 open'
  unfold threshold at gate ⊢
  rw [first,last]
  unfold sizeAt at size span
  unfold datedAge at step span gate
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
