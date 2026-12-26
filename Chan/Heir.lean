module

public import Chan.Seat
public import Cont.Lawful

/-! **The new growth cell becomes a sender itself.** One call of the real update `update'` at a time, as pure facts on the
input. `child_fields`: what the installing call writes. `child_wish`, `child_deep`, `child_ready`: what the next call of the
child writes when it reads its sender. `uncharged`, `fresh_timer`: when its death timer is reset. `heir`: all together. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false
variable {s : Level} [Wide s] {i : Input (Control.S s)} {j k : Bool}

/-- The output with a selected edit which is not vacant. -/
theorem update_full (l : (edit' i).kind ≠ .vac) : update' i = {assembled i (edit' i) with req := request' i} :=
  ite_eq_right l

/-- The output at a live cell. -/
theorem live_full (l : i.center.2.kind.live) : update' i = {assembled i (living i) with req := request' i} := by
  have e : edit' i = living i := ite_eq_right l.2
  have f := update_full (i := i) (by rw [e]; exact living_stays _ l)
  rwa [e] at f

/-- **1. The installing call.** At a dormant cell on the grid of its sender on side j, when the timer is due, the output is a
growth cell away from the sender, with the sender's age and growth permissions, at the next address, and it is a sibling of
the sender as the sender was read. -/
theorem child_fields (v : Seated i j) (due : dueExt i j false) (l : i.center.2.kind = .latent) :
    (update' i).kind = .channel (!j) ∧
    (update' i).core.val.age = (i.side j).2.core.val.age ∧
    (update' i).core.val.growing = (i.side j).2.core.val.growing ∧
    (update' i).core.val.addr.val = (i.side j).2.core.val.addr.val + sign (!j) ∧
    siblings (update' i).core.val (i.side j).2.core.val j ∧
    (update' i).death = fresh p₁ := by
  obtain ⟨b,c,g⟩ := v.child due
  have e : edit' i = dormant' i := ite_eq_left l
  have nv : (edit' i).kind ≠ .vac := by rw [e,g]; exact fun h => Kind.noConfusion h
  have core : (update' i).core.val = animate (cells i).center ((cells i).side j) (.channel (!j)) ⟨slot i j,b⟩ := by
    have q := commit_inactive (i := i) (edit' i) (fun h => h.2 l) nv
    unfold Control.commit at q
    rw [ite_eq_right nv,e,c] at q
    rw [update_full nv,e]
    exact q
  have t : ((cells i).side j).addr.val = (⟨slot i j,b⟩ : Address s).val + sign j := (sub_add_cancel _ _).symm
  have sib := (animation (cells i).center ((cells i).side j) j t v.room.2.2).1
  refine ⟨by rw [update_kind,e,g],?_,?_,?_,?_,?_⟩
  · rw [core]; rfl
  · rw [core]; rfl
  · rw [core,Thirteen.reverse_sign]
    exact sub_eq_add_neg _ _
  · rw [core]; exact sib
  · obtain ⟨_,room⟩ := v.room
    have r : dormant' i = ⟨⟨animate (cells i).center ((cells i).side j) (.channel (!j)) ⟨slot i j,b⟩,room.1⟩,fresh _,loaded _,0⟩ := by
      have o : plainOther i = receive i j (.channel (!j)) (germStart i) := by
        unfold plainOther
        cases j
        · rw [ite_eq_left due]; rfl
        · rw [ite_eq_right (fun h => Bool.noConfusion (v.arm _ _ h).1),ite_eq_left due]; rfl
      have y : other' i = plainOther i := by
        have one (k : Bool) (e : Edit s) : yield i k e = e := by
          unfold yield
          split
          · rename_i h
            have := v.only k h
            subst this
            rw [ite_eq_left v.near,ite_eq_left ⟨false,due⟩]
          · rfl
        unfold other'
        rw [one,one]
      have p : prefer' i = receive i j (.channel (!j)) (germStart i) := by
        unfold prefer'
        rw [dite_eq_right (v.calm _),dite_eq_right (v.calm _),y,o]
      have r : receive i j (.channel (!j)) (germStart i) =
          ⟨⟨animate (cells i).center ((cells i).side j) (.channel (!j)) ⟨slot i j,b⟩,room.1⟩,fresh _,loaded _,0⟩ := by
        unfold receive
        rw [ite_eq_left v.near,dite_eq_left b]
        dsimp only
        rw [dite_eq_left room]
      have kk : (receive i j (.channel (!j)) (germStart i)).kind = .channel (!j) := by rw [r]; rfl
      unfold dormant'
      rw [p,ite_eq_right (by rw [kk]; exact fun h => Kind.noConfusion h),r]
    rw [update_full nv,e,r]
    rfl

/-- **2. The wish of a growth cell.** A growth cell in its window with its permission, backed on the inner side and not at the
end of its arm, wishes to grow on, and puts its creation request up. -/
theorem child_wish (g : i.center.2.kind = .channel k)
    (lo : 0 < i.center.2.core.val.age.val) (hi : i.center.2.core.val.age.val ≤ s.compute)
    (sup : armSupport (front i) k) (ne : ¬endCell k i.center.2.core.val.toHead) (nl : ¬channelLimit (front i).center k) :
    wishStep i k = .channel k ∧ onFace i k = true := by
  have na : ¬announces i k := fun a => by
    have m : i.center.2.core.val.kind = .member := a.1.2.1
    exact Kind.noConfusion (g.symm.trans m)
  have ng : ¬germWants i.center.2.sprout k := fun a => by
    have m : i.center.2.core.val.kind = .germ := a.1
    exact Kind.noConfusion (g.symm.trans m)
  have gg : ¬growingTo i k := fun h => by
    have a := h.1
    have b := high_far s
    have c : (front i).center.age.val = i.center.2.core.val.age.val := rfl
    omega
  have gt : extending i k := ⟨fun h => Kind.noConfusion (g.symm.trans h),⟨lo,hi⟩,sup,.inl ⟨.inl g,ne,g⟩,fun _ => nl⟩
  have w : wishStep i k = .channel k := by
    unfold wishStep
    rw [ite_eq_right na,ite_eq_right ng,ite_eq_right gg,ite_eq_left gt]
  refine ⟨w,?_⟩
  unfold onFace
  rw [w]
  simp [Kind.live]

/-- The same on the output. -/
theorem child_wish_out (g : i.center.2.kind = .channel k)
    (lo : 0 < i.center.2.core.val.age.val) (hi : i.center.2.core.val.age.val ≤ s.compute)
    (sup : armSupport (front i) k) (ne : ¬endCell k i.center.2.core.val.toHead) (nl : ¬channelLimit (front i).center k) :
    (update' i).wish k = .channel k ∧ (update' i).core.val.creating k = true := by
  have l : i.center.2.kind.live := by rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  obtain ⟨w,f⟩ := child_wish g lo hi sup ne nl
  rw [live_full l]
  refine ⟨w,?_⟩
  change (if i.center.2.kind.live then onFace i else (living i).core.val.creating) k = true
  rw [ite_eq_left l]
  exact f

/-- A growth cell in its window which stays live is written by the ordinary live step: it keeps its kind, address and
permissions, and its age does not go back. -/
theorem growth_stays (g : i.center.2.kind = .channel k) (hi : i.center.2.core.val.age.val ≤ s.compute) (lv : (update' i).kind.live) :
    (update' i).kind = .channel k ∧ (update' i).core.val.addr = i.center.2.core.val.addr ∧
      (update' i).core.val.growing = i.center.2.core.val.growing := by
  have l : i.center.2.kind.live := by rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have nc : ¬ending i := fun h => by
    have c : i.center.2.core.val.age.val = s.U-1 := h.1
    have a := compute_low s
    have b := (stages s).2.2.2.2.2
    omega
  have nm : i.center.2.kind ≠ .member := by rw [g]; exact fun h => Kind.noConfusion h
  have nd : ¬decision i := fun h => nm h.2.2
  rw [live_full l] at lv ⊢
  cases t : timerOut i with
  | none =>
    have q : living i = retired i i.center.2.death := by unfold living; rw [t]
    rw [q] at lv
    exact (lv.2 rfl).elim
  | some d =>
    have q : living i = proceed i d := by unfold living; rw [t]; exact ite_eq_right nc
    rw [q]
    refine ⟨g,rfl,?_⟩
    change (if decision i then _ else if i.center.2.kind = .member then _ else (cells i).center.growing) = _
    rw [ite_eq_right nd,ite_eq_right nm]
    rfl

/-- The age of such a cell does not go back and rises by at most one. -/
theorem age_step (g : i.center.2.kind = .channel k) (hi : i.center.2.core.val.age.val ≤ s.compute) (lv : (update' i).kind.live) :
    i.center.2.core.val.age.val ≤ (update' i).core.val.age.val ∧ (update' i).core.val.age.val ≤ i.center.2.core.val.age.val+1 := by
  have l : i.center.2.kind.live := by rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have nc : ¬ending i := fun h => by
    have c : i.center.2.core.val.age.val = s.U-1 := h.1
    have a := compute_low s
    have b := (stages s).2.2.2.2.2
    omega
  have nm : ¬(i.center.2.kind = .member ∧ (cells i).center.frozen.val ≠ 0) := fun h => by
    rw [g] at h; exact Kind.noConfusion h.1
  rw [live_full l] at lv ⊢
  cases t : timerOut i with
  | none =>
    have q : living i = retired i i.center.2.death := by unfold living; rw [t]
    rw [q] at lv
    exact (lv.2 rfl).elim
  | some d =>
    have q : living i = proceed i d := by unfold living; rw [t]; exact ite_eq_right nc
    rw [q]
    change i.center.2.core.val.age.val ≤ (ageOut i).val ∧ (ageOut i).val ≤ i.center.2.core.val.age.val+1
    unfold ageOut
    rw [ite_eq_right nm]
    unfold movement marchStep
    dsimp only
    split
    · unfold plus
      dsimp only
      split
      · exact ⟨Nat.le_succ _,le_rfl⟩
      · exact ⟨le_rfl,Nat.le_succ _⟩
    · exact ⟨le_rfl,Nat.le_succ _⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **3. The depth on the inner side.** Reading a sibling inside the colony the new count is above one, whatever the
neighbour's count was (a count is never below one). `calm` is used only on the bases where a cell on its last call lends no
depth. -/
theorem child_deep_in (n : interior (front i) (!k)) (_calm : (i.side (!k)).2.death.dying = false) : 1 < (depthStep i (!k)).val := by
  have r : observesRear (read i) (!k) := n
  have one := (((read i).side (!k)).depth (!k)).property.1
  unfold depthStep
  rw [ite_eq_left r]
  try rw [ite_eq_right (by intro h; have := h.1; simp_all)]
  change 1 < min healSpan (max 1 ((((read i).side (!k)).depth (!k)).val+1))
  have : healSpan = 43 := rfl
  omega

/-- The output of a backed growth cell is deep on its inner side, or it is the first cell beyond the colony. -/
theorem child_deep (b : Bool) (g : i.center.2.kind = .channel k) (hi : i.center.2.core.val.age.val ≤ s.compute)
    (sup : armSupport (front i) k) (lv : (update' i).kind.live) (calm : (i.side (!k)).2.death.dying = false) :
    1 < ((Control.actor (b,update' i)).depth (!k)).val ∨ firstOuter (Control.actor (b,update' i)) k := by
  have l : i.center.2.kind.live := by rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  obtain ⟨kd,ad,_⟩ := growth_stays g hi lv
  rcases sup with n|⟨f,_⟩
  · left
    have d := child_deep_in n calm
    rw [live_full l]
    exact d
  · right
    refine ⟨.inl kd,?_⟩
    change (update' i).core.val.addr.val = _
    rw [ad]
    exact f.2

/-- **4. The child is a sender.** -/
theorem child_ready (b : Bool) (g : i.center.2.kind = .channel k)
    (lo : 0 < i.center.2.core.val.age.val) (hi : i.center.2.core.val.age.val ≤ s.compute)
    (sup : armSupport (front i) k) (ne : ¬endCell k i.center.2.core.val.toHead) (nl : ¬channelLimit (front i).center k)
    (lv : (update' i).kind.live) (fit : (update' i).death.dying = false) (calm : (i.side (!k)).2.death.dying = false)
    (lo' : 0 < (update' i).core.val.age.val) (hi' : (update' i).core.val.age.val ≤ s.compute) :
    Ready (b,update' i) k := by
  have l : i.center.2.kind.live := by rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  obtain ⟨w,c⟩ := child_wish_out g lo hi sup ne nl
  have pair : paired (cells i) (!k) := sup.elim (fun n => n.1) (fun n => n.2)
  have on : (i.side (!k)).2.kind ≠ .vac := pair.2.2.1.1
  refine ⟨lv,fit,?_,?_,lo',hi',child_deep b g hi sup lv calm,c⟩
  · change (update' i).dying (!k) = false
    rw [live_full l]
    change (if i.center.2.kind = .vac then fun _ => false else watchStep i) (!k) = false
    rw [ite_eq_right l.1]
    unfold watchStep
    rw [ite_eq_left on]
    exact calm
  · change (if _ then Kind.latent else (update' i).wish k) = _
    rw [ite_eq_right (fun h => by rw [w] at h; exact Kind.noConfusion h.1)]
    exact w

/-- No growth claim is due at a backed growth cell, unless it grows to the left and the cell before it wishes to grow to the
right over it: the order of the kinds puts `growth true` above `growth false`. -/
theorem no_due (g : i.center.2.kind = .channel k) (pair : paired (cells i) (!k))
    (far : fair i k) (j e : Bool) : ¬dueExt i j e := by
  rintro ⟨a,_⟩
  have st : stronger j ((Control.actor (i.side j)).wish (!j)) (.channel k) := by
    have h := a.2.2.1.1
    rw [←g]
    exact h
  have w : (Control.actor (i.side j)).wish (!j) = ext e (!j) := a.2.2.2.1
  have na : ¬(i.center.2.kind = ext e (!j) ∧ paired (cells i) j) := fun h => a.2.2.2.2.2 (.inl h)
  rw [w] at st
  cases j <;> cases k <;> cases e <;> simp [stronger,ext,Kind.strength] at st
  all_goals first | exact na ⟨g,pair⟩ | exact far.2.1 w | exact far.2.2 w | exact (far.1.resolve_left (by decide)) w

/-- **5. When the death timer is not charged.** At a growth cell in its window, with a sibling on its inner side, no member
offer in sight, and (if it grows to the left) no cell before it which wishes to grow to the right over it. -/
theorem uncharged (g : i.center.2.kind = .channel k)
    (lo : 0 < i.center.2.core.val.age.val) (hi : i.center.2.core.val.age.val ≤ s.compute)
    (pair : paired (cells i) (!k)) (calm : ∀ j, ¬Seventeen.offer (read i) j)
    (far : fair i k) (full : i.center.2.death = fresh p₁) : ¬charged i := by
  have cov : covered (cells i).center k := .inr (.inl ⟨.inl g,.inl ⟨lo,hi⟩⟩)
  have sp : supportsAt (cells i) (!k) := ⟨pair,fun c => by
    have c' : i.center.2.core.val.age.val = s.U-1 := c.2
    have a := compute_low s
    have b := (stages s).2.2.2.2.2
    omega⟩
  have side (j : Bool) : j = k ∨ j = !k := by cases j <;> cases k <;> simp
  rintro (h|h|h|h|h|h|h)
  · rcases h.2 with ⟨j,o⟩|o|o
    · exact calm j o
    · have c : i.center.2.core.val.age.val = s.U-1 := o.1
      have a := compute_low s
      have b := (stages s).2.2.2.2.2
      omega
    · obtain ⟨⟨D,m⟩,_⟩ := o
      exact Kind.noConfusion (g.symm.trans m)
  · obtain ⟨j,c⟩ := h
    have m : i.center.2.core.val.kind = .germ := c.1.1
    exact Kind.noConfusion (g.symm.trans m)
  · obtain ⟨j,ns,nc,_⟩ := h
    replace nc := nc.resolve_right fun q => Kind.noConfusion (g.symm.trans q.1)
    rcases side j with e|e
    · subst e; exact nc cov
    · subst e; exact ns sp
  · obtain ⟨j,_,np,nc⟩ := h.2
    rcases side j with e|e
    · subst e; exact nc cov
    · subst e; exact np pair
  · obtain ⟨j,e,d⟩ := h.2
    exact no_due g pair far j e d
  · rcases h.2 with h|h
    · have c : i.center.2.core.val.age.val = s.U-1 := h
      have a := compute_low s
      have b := (stages s).2.2.2.2.2
      omega
    · rw [full] at h
      revert h
      decide
  · have late : stopAt s < i.center.2.core.val.age.val := h.1.2.2.2.1
    have := high_far s
    omega

/-- An uncharged growth cell in its window stays, with its death timer reset. -/
theorem fresh_timer (g : i.center.2.kind = .channel k) (hi : i.center.2.core.val.age.val ≤ s.compute) (free : ¬charged i) :
    (update' i).kind = .channel k ∧ (update' i).death = fresh p₁ := by
  have l : i.center.2.kind.live := by rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have nc : ¬ending i := fun h => by
    have c : i.center.2.core.val.age.val = s.U-1 := h.1
    have a := compute_low s
    have b := (stages s).2.2.2.2.2
    omega
  have t : timerOut i = some (fresh p₁) := ite_eq_right free
  have q : living i = proceed i (fresh p₁) := by unfold living; rw [t]; exact ite_eq_right nc
  rw [live_full l,q]
  exact ⟨g,rfl⟩

/-- **The heir.** One call of a growth cell which reads its sender as a sibling makes it a sender, as long as the age of the
output is still in the window. -/
theorem heir (b : Bool) (g : i.center.2.kind = .channel k)
    (lo : 0 < i.center.2.core.val.age.val) (hi : i.center.2.core.val.age.val ≤ s.compute)
    (sup : armSupport (front i) k) (ne : ¬endCell k i.center.2.core.val.toHead) (nl : ¬channelLimit (front i).center k)
    (calm : ∀ j, ¬Seventeen.offer (read i) j)
    (far : fair i k) (full : i.center.2.death = fresh p₁)
    (inner : (i.side (!k)).2.death.dying = false)
    (hi' : (update' i).core.val.age.val ≤ s.compute) :
    Ready (b,update' i) k := by
  have pair : paired (cells i) (!k) := sup.elim (fun n => n.1) (fun n => n.2)
  obtain ⟨kd,d⟩ := fresh_timer g hi (uncharged g lo hi pair calm far full)
  have lv : (update' i).kind.live := by rw [kd]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  exact child_ready b g lo hi sup ne nl lv (by rw [d]; rfl) inner (lo.trans_le (age_step g hi lv).1) hi'

end
end Gacs.Paper.SteadyBirth.Chan
