module

public import Loss21.Linked
public import Loss21.Body

/-! At an actual New, classify the last strict capture within two
upper periods, or keep the true structural anchor and the absence
of any such strict capture. Equality at expiry is included. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1200000

variable {g : Goal} {j : MachineStage g} {e : j.New} {o : ℤ} {p c v z : Time}

theorem LastStamp.classify (init : j.startBirth) (wide : j.flanked e.x e.a)
    (current : captures j.r j.h e.x e.v) (last : LastStamp j e.x c e.v) :
    StampClass j e.x c e.v := by
  by_cases link : linkedDates j.r j.h e.x c e.v
  · exact .inr ⟨link,last.vacant init link,
      another_capture j.gridline last.stamp current last.strict link⟩
  obtain ⟨r,cr,dates⟩ := last.gap current link
  exact .inl ⟨r,cr,dates.loss wide⟩

theorem anchor_gap (short : v ≤ z+j.s.next.high) (endAt : z ≤ v)
    (empty : vacantBefore j.r j.h o z) (late : (Nineteen.lookback j.s:Time) ≤ z) :
    GapDates j o (z-Nineteen.lookback j.s) v := by
  have eq := tsub_add_cancel_of_le late
  have bound : (Nineteen.lookback j.s:Time) ≤ j.s.next.high :=
    le_self_add.trans (loss_room j)
  refine ⟨short.trans ?_,eq.le.trans endAt,?_⟩
  · rw [two_mul,←add_assoc]
    exact add_le_add_left (eq.ge.trans (add_le_add_right bound _)) _
  intro t start finish stamp
  exact empty ⟨t,finish.trans_eq eq,eq.ge.trans (add_le_add_left start.le _),stamp⟩

theorem first_class (wide : j.flanked e.x e.a)
    (current : captures j.r j.h e.x e.v) : FirstClass j e.x e.a e.v := by
  obtain ⟨z,early,short,candidate₀,kind,first⟩ := current.2.2
  have after : e.a < z := lt_of_add_lt_add_right (e.late.trans_le short)
  refine ⟨z,after,early,short,candidate₀,first.1,?_⟩
  rcases kind with empty|high
  · right
    refine ⟨empty,?_⟩
    rcases le_or_gt (Nineteen.lookback j.s:Time) z with late|young
    · exact .inl ⟨late,(anchor_gap short early empty late).loss wide⟩
    exact .inr young
  have strict : z < e.v :=
    early.lt_of_ne (fun eq => current.2.1.now.2.not_high (eq ▸ high.2))
  exact .inl ⟨strict,short,candidate₀,high⟩

theorem loss_window : WindowCheck := by
  intro g j init e wide
  have current := e.cap
  by_cases recent : ∃ p, RecentStamp j e.x p e.v
  · obtain ⟨p,prior⟩ := recent
    obtain ⟨c,pc,early,stamp,final⟩ := j.latest_before prior.stamp prior.strict
    have last : LastStamp j e.x c e.v :=
      ⟨⟨stamp,early,prior.recent.trans (add_le_add_left pc _)⟩,final⟩
    exact .inl ⟨c,last,last.classify init wide current⟩
  exact .inr ⟨recent,first_class wide current⟩

theorem LossWindow.after (h : LossWindow j e) (old : RecentStamp j e.x p e.v) :
    ∃ c, p ≤ c ∧ LastStamp j e.x c e.v ∧ StampClass j e.x c e.v := by
  rcases h with ⟨c,last,kind⟩|⟨no,_⟩
  · exact ⟨c,le_of_not_gt (fun pc => last.final p pc old.strict old.stamp),last,kind⟩
  exact (no ⟨p,old⟩).elim

theorem LastStamp.window (last : LastStamp j e.x c e.v) (h : LossWindow j e) :
    StampClass j e.x c e.v := by
  obtain ⟨b,cb,latest,kind⟩ := h.after last.toRecentStamp
  have eq : c = b := cb.eq_of_not_lt (fun earlier =>
    last.final b earlier latest.strict latest.stamp)
  exact eq.symm ▸ kind

/-- Occupancy refers to the physical content of the maximal stamp.
The decoded state at that earlier date can have been obstructed. -/
theorem LastStamp.occupied_loss (last : LastStamp j e.x c e.v) (h : LossWindow j e)
    (occupied : j.U.L.present (RawPrint j e.x c)) :
    ∃ r, c ≤ r ∧ BodyLoss j e.x r e.v := by
  rcases last.window h with loss|⟨_,vac,_⟩
  · exact loss
  exact ((congrArg j.U.L.present vac).mp occupied j.U.L.vacancy.empty).elim

theorem LastStamp.cohort_excludes (last : LastStamp j e.x c e.v) (h : LossWindow j e)
    (recovery : ∀ r, c ≤ r → GapDates j e.x r e.v →
      ∀ b, HalfClean j e.x r b → ∃ t, InteriorDate j.s b t ∧ cohort j.r j.h e.x t) :
    ¬j.U.L.present (RawPrint j e.x c) := by
  intro occupied
  obtain ⟨r,after,loss⟩ := last.occupied_loss h occupied
  obtain ⟨b,clear,missing⟩ := loss.half
  obtain ⟨t,inside,row⟩ := recovery r after loss.toGapDates b clear
  exact missing t inside row

end
end Gacs.Paper.Frontier.Cradle.Glass
