module

public import Chan.Serve

/-! **The next base is never lost and becomes a growth cell** under the candidate law, within growDelay + 270 periods. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

/-- What a cell on the grid of the sender reads. -/
structure Seated {s : Level} (i : Input (Control.S s)) (j : Bool) : Prop where
  asked : extRequest i j false
  only : ∀ k, claimed i k → k = j
  arm : ∀ k g, dueExt i k g → k = j ∧ g = false
  calm : ∀ k, ¬Seventeen.offer (Control.read i) k
  near : i.adjacent j = true
  room : ∃ b : slot i j ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)),
    Twelve.legal (animate (cells i).center ((cells i).side j) (.channel (!j)) ⟨slot i j,b⟩).toHead ∧
      Fourteen.compatible ((cells i).side j) j (.channel (!j))

/-- As `Seated`, but a live cell need not fit the sender. -/
structure Posed {s : Level} (i : Input (Control.S s)) (j : Bool) : Prop where
  asked : extRequest i j false
  only : ∀ k, claimed i k → k = j
  arm : ∀ k g, dueExt i k g → k = j ∧ g = false
  calm : ∀ k, ¬Seventeen.offer (Control.read i) k
  post : (i.adjacent j = true ∧ ∃ b : slot i j ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)),
    Twelve.legal (animate (cells i).center ((cells i).side j) (.channel (!j)) ⟨slot i j,b⟩).toHead ∧
      Fourteen.compatible ((cells i).side j) j (.channel (!j))) ∨ (i.adjacent j = false ∧ i.center.2.kind.live)

theorem Posed.near {s : Level} {i : Input (Control.S s)} {j : Bool} (v : Posed i j) (n : i.adjacent j = true) : Seated i j :=
  ⟨v.asked,v.only,v.arm,v.calm,n,(v.post.resolve_right fun h => Bool.noConfusion (n.symm.trans h.1)).2⟩

theorem Posed.seat {s : Level} {i : Input (Control.S s)} {j : Bool} (v : Posed i j) (l : i.center.2.kind = .latent) : Seated i j :=
  v.near (v.post.resolve_right fun h => h.2.2 l).1

def seatDebt {s : Level} (j : Bool) (d : Control.D s) : ℕ :=
  if d.kind = .channel (!j) then 0 else if d.kind = .latent then (if d.death.dying then 1+dueCost (d.growWait j false) else growDelay+268)
  else if dueCost (d.growWait j false) = 0 then 1+Fourteen.left d.death else 266+dueCost (d.growWait j false)

section call
variable {s : Level} {i : Input (Control.S s)} {d : Control.D s} {j : Bool}

theorem seatDebt_le (d : Control.D s) : seatDebt j d ≤ growDelay+268 := by
  have a := left_le d
  have b := dueCost_le (d.growWait j false)
  have big : 1 < growDelay := by decide
  unfold seatDebt
  generalize growDelay = G at *
  split_ifs <;> omega

theorem Seated.only_due (v : Seated i j) (no : ¬dueExt i j false) : ¬∃ g, dueExt i j g :=
  fun ⟨g,q⟩ => no ((v.arm j g q).2 ▸ q)

/-- When the timer is due the dormant cell becomes the child of the sender. -/
theorem Seated.child (v : Seated i j) (due : dueExt i j false) :
    ∃ b : slot i j ∈ Set.Ico (-(2*(s.Q:ℤ))) (3*(s.Q:ℤ)),
      (dormant' i).core.val = animate (cells i).center ((cells i).side j) (.channel (!j)) ⟨slot i j,b⟩ ∧
        (dormant' i).kind = .channel (!j) := by
  obtain ⟨b,c⟩ := v.room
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
      ⟨⟨animate (cells i).center ((cells i).side j) (.channel (!j)) ⟨slot i j,b⟩,c.1⟩,fresh _,loaded _,0⟩ := by
    unfold receive
    rw [ite_eq_left v.near,dite_eq_left b]
    dsimp only
    rw [dite_eq_left c]
  have k : (receive i j (.channel (!j)) (germStart i)).kind = .channel (!j) := by rw [r]; rfl
  have q : dormant' i = receive i j (.channel (!j)) (germStart i) := by
    unfold dormant'
    rw [p,ite_eq_right (by rw [k]; exact fun h => Kind.noConfusion h)]
  exact ⟨b,by rw [q,r],by rw [q,k]⟩

/-- A seated cell stays present. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.staysC (o : Obeys i d) (v : Seated i j) (on : i.center.2.kind ≠ .vac) : d.kind ≠ .vac := by
  rw [o.kind]
  by_cases l : i.center.2.kind = .latent
  · rw [ite_eq_left l]
    by_cases due : dueExt i j false
    · obtain ⟨_,_,k⟩ := v.child due
      rw [k]; exact fun h => Kind.noConfusion h
    by_cases dy : i.center.2.death.dying = true
    · rw [claimed_waits ⟨dy,false,v.asked⟩ v.only v.near l v.calm (v.only_due due)]
      exact fun h => Kind.noConfusion (l.symm.trans h)
    · rw [same]
      unfold dormant
      split
      · rw [ite_eq_left (Bool.eq_false_iff.mpr dy)]
        exact fun h => Kind.noConfusion (show Kind.germ = .vac from h)
      · assumption
  · rw [ite_eq_right l]
    exact living_stays _ ⟨on,l⟩

theorem Posed.stays (v : Posed i j) (o : Obeys i d) (on : i.center.2.kind ≠ .vac) : d.kind ≠ .vac := by
  by_cases l : i.center.2.kind = .latent
  · exact o.staysC (v.seat l) on
  · rw [o.kind,ite_eq_right l]
    exact living_stays _ ⟨on,l⟩

/-- **Each call at a seated cell pays.** -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.sitsC (o : Obeys i d) (v : Posed i j) (on : i.center.2.kind ≠ .vac) (n : i.center.2.kind ≠ .channel (!j)) :
    seatDebt j d = 0 ∨ seatDebt j d < seatDebt j i.center.2 := by
  have big : 1 < growDelay := by decide
  have dv := v.stays o on
  by_cases g : d.kind = .channel (!j)
  · left; exact ite_eq_left g
  right
  have cost := dueCost_le (d.growWait j false)
  by_cases l : i.center.2.kind = .latent
  · have v := v.seat l
    have ge : ¬dueExt i j false := fun due => by
      obtain ⟨_,_,k⟩ := v.child due
      exact g (by rw [o.kind,ite_eq_left l,k])
    by_cases dy : i.center.2.death.dying = true
    · have e := claimed_waits ⟨dy,false,v.asked⟩ v.only v.near l v.calm (v.only_due ge)
      have k : d.kind = .latent := by rw [o.kind,ite_eq_left l,e]; exact l
      have dd : d.death.dying = true := by rw [o.death dv,ite_eq_left l,e]; exact dy
      have w : d.growWait j false = growTick i j false := by rw [o.grow dv (.inl k)]
      have one : (i.center.2.growWait j false).val ≠ 1 := fun h => ge ⟨v.asked,h⟩
      have no : ¬(dueExt i j false ∧ i.center.2.kind.live) := fun h => ge h.1
      have st := dueCost_step (i.center.2.growWait j false) one
      have nz : dueCost (i.center.2.growWait j false) ≠ 0 := by
        unfold dueCost; rw [ite_eq_right one]; split_ifs <;> omega
      unfold seatDebt
      rw [ite_eq_right g,ite_eq_left k,ite_eq_left dd,ite_eq_right n,ite_eq_left l,ite_eq_left dy,w,growTick,ite_eq_right no,
        decide_eq_true v.asked]
      omega
    · have nl := o.wakesC l (Bool.eq_false_iff.mpr dy) v.calm
      have a := left_le d
      unfold seatDebt
      rw [ite_eq_right g,ite_eq_right nl,ite_eq_right n,ite_eq_left l,ite_eq_right dy]
      generalize growDelay = G at *
      split_ifs <;> omega
  have live : i.center.2.kind.live := ⟨on,l⟩
  have a := left_le i.center.2
  have w : d.growWait j false = growTick i j false := by rw [o.grow dv (.inr live)]
  have old : seatDebt j i.center.2 = if dueCost (i.center.2.growWait j false) = 0 then 1+Fourteen.left i.center.2.death
      else 266+dueCost (i.center.2.growWait j false) := by
    unfold seatDebt; rw [ite_eq_right n,ite_eq_right l]
  rw [old]
  by_cases one : (i.center.2.growWait j false).val = 1
  · have due : dueExt i j false ∧ i.center.2.kind.live := ⟨⟨v.asked,one⟩,live⟩
    have z : dueCost (i.center.2.growWait j false) = 0 := ite_eq_left one
    rw [growTick,ite_eq_left due] at w
    rw [ite_eq_left z]
    by_cases dl : d.kind = .latent
    · have dy := (o.sleepsC live (fun h => h.2 dl)).2
      unfold seatDebt
      rw [ite_eq_right g,ite_eq_left dl,ite_eq_left dy,w,z]
      omega
    · have t := o.timerC live ⟨dv,dl⟩
      have ch : charged i := .inr (.inr (.inr (.inr (.inl ⟨live,j,false,due.1⟩))))
      unfold timerOut at t
      rw [ite_eq_left ch] at t
      have := Fourteen.drops _ (by decide : 0 < p₁) t
      unfold seatDebt
      rw [ite_eq_right g,ite_eq_right dl,w,ite_eq_left z]
      omega
  · have no : ¬(dueExt i j false ∧ i.center.2.kind.live) := fun h => one h.1.2
    have nz : dueCost (i.center.2.growWait j false) ≠ 0 := by
      unfold dueCost; rw [ite_eq_right one]; split_ifs <;> omega
    rw [growTick,ite_eq_right no,decide_eq_true v.asked] at w
    have st := dueCost_step (i.center.2.growWait j false) one
    rw [ite_eq_right nz]
    have a' := left_le d
    by_cases dl : d.kind = .latent
    · have dy := (o.sleepsC live (fun h => h.2 dl)).2
      unfold seatDebt
      rw [ite_eq_right g,ite_eq_left dl,ite_eq_left dy,w]
      omega
    · unfold seatDebt
      rw [ite_eq_right g,ite_eq_right dl,w]
      split_ifs <;> omega

end call

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x : ℤ} {b o t : Time} {k : Bool}

/-- **The base stays and becomes a growth cell in time.** -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.convertsC (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (clean : ∀ q, o ≤ q → q ≤ t → guard M h x q true)
    {c : Bool}
    (seat : ∀ q, o ≤ q → q ≤ t → M.L.present (h x q) → (z.at' h x q).kind ≠ .channel k →
      (s.n ≠ 0 → (z.at' h x q).core.val.color = c) → Posed (z.look h x q) (!k))
    (ob : o+M.P.upper ≤ b) (on : M.L.present (h x b)) (tint : s.n ≠ 0 → (z.at' h x b).core.val.color = c) (long : b+((growDelay+269:ℕ):Time)*M.P.upper ≤ t) :
    ∃ q, b ≤ q ∧ q ≤ t ∧ (z.at' h x q).kind = .channel k ∧ ∀ r, b ≤ r → r ≤ q → M.L.present (h x r) := by
  have oo : o ≤ b := le_self_add.trans ob
  have pl : 0 < M.P.lower/4 := by have := M.P.pos; positivity
  -- as long as it is not a growth cell it stays
  have keep : ∀ q, b ≤ q → q ≤ t → (∀ r, b ≤ r → r < q → (z.at' h x r).kind ≠ .channel k) → ∀ r, b ≤ r → r ≤ q → M.L.present (h x r) := by
    intro q _ qt no r br rq
    by_contra off
    obtain ⟨d,bd,dr,sw,gone,before⟩ := firstExit legal.right legal.finite (P := M.L.present) br on off
    obtain ⟨w,c,i,_⟩ := prior legal.finite (zero_le.trans_lt bd) sw
    have dq := dr.trans rq
    obtain ⟨r',b',d',same'⟩ : ∃ r', b ≤ r' ∧ r' < d ∧ h x r' = h x w := by
      rcases le_total b w with l|l
      · exact ⟨w,l,i.1,rfl⟩
      · exact ⟨b,le_rfl,bd,throughout legal.right i l bd⟩
    have onw : M.L.present (h x w) := same' ▸ before r' b' d'
    obtain ⟨u,wu,ud,late,eq,made⟩ := observation pass legal.right legal.finite c i onw (clean d (oo.trans bd.le) (dq.trans qt))
    have ou : o ≤ u := le_of_add_le_add_right (ob.trans (bd.trans late).le)
    have e : h x u = h x r' := eq.trans same'.symm
    have onu : M.L.present (h x u) := e ▸ before r' b' d'
    have nu : (z.at' h x u).kind ≠ .channel k := by unfold Law.at'; rw [e]; exact no r' b' (d'.trans_le dq)
    have st := (seat u ou ((le_self_add.trans ud).trans (dq.trans qt)) onu nu (fun up => by
      unfold Law.at'; rw [e]
      exact (z.hue_run up ⟨pass,legal.right,legal.finite,fun r l g => before r l (g.trans_lt d'),
        fun r l g => clean r (oo.trans l) ((g.trans d'.le).trans (dq.trans qt))⟩ b').trans (tint up))).stays (z.writes onu made)
      ((z.present _).mp onu)
    exact gone ((z.present _).mpr st)
  by_contra! none
  have no : ∀ q, b ≤ q → q ≤ t → (z.at' h x q).kind ≠ .channel k := by
    by_contra! some
    obtain ⟨q,bq,qt,g⟩ := some
    obtain ⟨d,bd,dq,_,gd,before⟩ : ∃ d, b ≤ d ∧ d ≤ q ∧ True ∧ (z.at' h x d).kind = .channel k ∧
        ∀ r, b ≤ r → r < d → (z.at' h x r).kind ≠ .channel k := by
      by_cases g₀ : (z.at' h x b).kind = .channel k
      · exact ⟨b,le_rfl,bq,trivial,g₀,fun r l r' => (l.not_gt r').elim⟩
      obtain ⟨d,bd,dq,_,gd,before⟩ := firstExit legal.right legal.finite (P := fun v => (z.cell v).2.kind ≠ .channel k) bq g₀ (fun h => h g)
      exact ⟨d,bd.le,dq,trivial,not_not.mp gd,before⟩
    obtain ⟨r,br,rd,off⟩ := none d bd (dq.trans qt) gd
    exact off (keep d bd (dq.trans qt) before r br rd)
  have all := keep t (le_self_add.trans long) le_rfl (fun r l r' => no r l r'.le)
  have run : IntervalChecks M h x b t := ⟨pass,legal.right,legal.finite,all,fun q l r => clean q (oo.trans l) r⟩
  have act : acts M h x b t (fun v => seatDebt (!k) (z.cell v).2) := by
    intro q w l u made
    have onq := all q l u
    exact (z.writes onq made).sitsC (seat q (oo.trans l) u onq (no q l u) (fun up =>
      (z.hue_run up ⟨pass,legal.right,legal.finite,fun r l' g => all r l' (g.trans u),fun r l' g => clean r (oo.trans l') (g.trans u)⟩ l).trans (tint up))) ((z.present _).mp onq) (by rw [Bool.not_not]; exact no q l u)
  have zero := ready run (N := growDelay+268) (fun v => seatDebt_le _) act (by
    refine le_trans (le_of_eq ?_) long
    rw [tau]; push_cast; ring)
  have ng := no t (le_self_add.trans long) le_rfl
  have a := left_le (z.cell (h x t)).2
  unfold seatDebt at zero
  rw [ite_eq_right (by rw [Bool.not_not]; exact ng)] at zero
  split_ifs at zero <;> omega

end
end Gacs.Paper.SteadyBirth.Chan
