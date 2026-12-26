module

public import Chan.Along
public import Cont.Calmly

/-! **The calm surroundings of an arm, from the kinds of the cells.** `Land.kinds` is taken on a longer interval, which
starts two upper periods before the watch: one for the dwell of a letter, one for the delay of the read behind it. From it:
`wishes` over the crossed body, `hush` over the crossed body, and `quiet` for cells in sight. What is kept beside `kinds`
is stated in each theorem: the first word of a newborn (the law record says nothing of a call at a vacant site), a channel
cell with the growth permission, and the cells beyond the crossed body. Three local facts show that these are needed:
`channel_wishes`, `Obeys.stale`, `plain_birth`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false

section call
variable {s : Level} [Wide s] {i : Input (Control.S s)} {d : Control.D s} {k j : Bool}

/-- A wish toward the root as strong as a channel arm toward k is a member bid, a growth offer or, against an arm to the left
only, a channel offer to the right. -/
theorem strong_wish (w : ¬mild k (wishStep i (!k))) :
    announces i (!k) ∨ growingTo i (!k) ∨ (k = false ∧ extending i true) := by
  unfold wishStep at w
  split_ifs at w with a b c e
  · exact .inl a
  · exact absurd (by unfold mild; cases k <;> decide) w
  · exact .inr (.inl c)
  · cases k
    · exact .inr (.inr ⟨rfl,e⟩)
    · exact absurd (by unfold mild; decide) w
  · exact absurd (by unfold mild; cases k <;> decide) w

/-- A cell which is no member, no growth cell toward the root and, against an arm to the left, no channel cell toward the right
has no such wish. -/
theorem soft_kind (nm : i.center.2.kind ≠ .member) (ng : i.center.2.kind ≠ .growth (!k))
    (nc : k = false → i.center.2.kind ≠ .channel true) :
    ¬announces i (!k) ∧ ¬growingTo i (!k) ∧ (k = false → ¬extending i true) := by
  refine ⟨fun a => nm a.1.2.1,fun g => ?_,fun kf e => ?_⟩
  · rcases g.2.2.2.2.1 with x|x
    · exact ng x.2.2
    · exact nm x.2
  · rcases e.2.2.2.1 with x|x
    · exact nc kf x.2.2
    · exact nm x.2

/-- A channel wish is the channel offer. -/
theorem growth_wish (w : wishStep i k = .channel k) : extending i k := by
  unfold wishStep at w
  split_ifs at w with a b c e
  exact e

/-- With no growth sender in sight on side j, the growth timer for that side is at rest after the call. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.unpressedC (o : Obeys i d) (nv : d.kind ≠ .vac)
    (calm : ((front i).side j).wish (!j) ≠ .channel (!j)) : ¬pressed' d j := by
  have nr : ¬extRequest i j false := fun r => calm r.2.2.2.1
  have tick : growTick i j false = loaded _ := by
    unfold growTick
    simp [dueExt,nr,waitStep]
  obtain ⟨v,e⟩ := o.full nv
  have p : (put (assembled i (edit' i)) v).growWait = (assembled i (edit' i)).growWait := by unfold put; split <;> rfl
  have q : (assembled i (edit' i)).growWait j false = loaded _ := by
    change (if (edit' i).kind = .latent ∨ i.center.2.kind.live then growTick i else fun _ _ => loaded _) j false = _
    split
    · exact tick
    · rfl
  unfold pressed'
  rw [not_not,e]
  change (put (assembled i (edit' i)) v).growWait j false = _
  rw [p]
  exact q

/-- A growth cell which stays in sight stays a growth cell, or is made a member at the cut. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.arm_staysC (o : Obeys i d) (g : i.center.2.kind = .channel k) (lv : d.kind.live) :
    d.kind = .channel k ∨ d.kind = .member := by
  have nl : i.center.2.kind ≠ .latent := by rw [g]; exact fun h => Kind.noConfusion h
  have key : (living i).kind = .latent ∨ (living i).kind = .member ∨ (living i).kind = i.center.2.kind := by
    unfold living
    split
    · left; rfl
    · split
      · unfold finish
        split
        · left; rfl
        · right; left; rfl
      · right; right; rfl
  rw [o.kind,ite_eq_right nl] at lv ⊢
  rcases key with e|e|e
  · rw [e] at lv; exact absurd rfl lv.2
  · exact .inr e
  · exact .inl (e.trans g)

/-- **The first word of a newborn under the present rule**: no wish, and all growth timers at rest. With
`Follows.canonical` and `Follows.fresh` this is what `Land.new` and the three `born` inputs below ask. -/
theorem plain_birth (a : Follows i d) (l : i.center.2.kind = .vac) (p : d.kind ≠ .vac) :
    (∀ j, d.wish j = .latent) ∧ ∀ j g, d.growWait j g = loaded _ := by
  obtain ⟨x,rfl⟩ := a.on p
  have nv : ∀ j g, ¬extRequest i j g := fun j g r => r.1 l
  have pw : (put (assembled i (change i)) x).wish = (assembled i (change i)).wish := by unfold put; split <;> rfl
  have pg : (put (assembled i (change i)) x).growWait = (assembled i (change i)).growWait := by unfold put; split <;> rfl
  refine ⟨fun j => ?_,fun j g => ?_⟩
  · rw [pw]
    change wishStep i j = _
    have na : ¬announces i j := fun a => by
      have m : i.center.2.core.val.kind = .member := a.1.2.1
      exact Kind.noConfusion (l.symm.trans m)
    have ng : ¬germWants i.center.2.sprout j := fun a => by
      have m : i.center.2.core.val.kind = .germ := a.1
      exact Kind.noConfusion (l.symm.trans m)
    have gr : ∀ g, ¬canOffer (front i) j g := fun g c => by
      rcases c.2.1 with x|x
      · rcases x.1 with e|e <;> exact Kind.noConfusion (l.symm.trans e)
      · exact Kind.noConfusion (l.symm.trans x.2)
    unfold wishStep
    rw [ite_eq_right na,ite_eq_right ng,ite_eq_right (fun c => gr true c.2.2.2),ite_eq_right (fun c => gr false c.2.2)]
  · rw [pg]
    have tick : growTick i j g = loaded _ := by
      unfold growTick
      simp [dueExt,nv j g,waitStep]
    change (if (change i).kind = .latent ∨ i.center.2.kind.live then growTick i else fun _ _ => loaded _) j g = _
    split
    · exact tick
    · rfl

end call

section time
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {o y : ℤ} {a₀ a q t : Time} {k j : Bool}
  {N : ℕ}

/-- **Where a letter comes from.** A letter shown at q ≥ a at a site which is guarded from a₀ on, a₀ + 2 upper ≤ a: it
stands since a switch σ after a₀, and σ is a birth, or the call behind σ read the occupied site at a date e after a₀. -/
theorem origin (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a) (aq : a ≤ q)
    (clean : ∀ τ, a₀ ≤ τ → τ ≤ q → guard M h y τ true) (on : M.L.present (h y q)) :
    ∃ σ, a₀ < σ ∧ σ ≤ q ∧ h y q = h y σ ∧ (Ten.birth M.L h y σ ∨ ∃ e, a₀ < e ∧ e < σ ∧ M.L.present (h y e) ∧
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h e) y) (h y σ)) := by
  have pos : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  have two : a₀+2*M.P.upper = a₀+M.P.upper+M.P.upper := by rw [two_mul,add_assoc]
  have lead' : a₀+M.P.upper+M.P.upper ≤ a := by rw [←two]; exact lead
  have a1 : a₀+M.P.upper < a := lt_of_lt_of_le (lt_add_of_pos_right _ pos) lead'
  have q0 : 0 < q := (zero_le.trans_lt a1).trans_le aq
  obtain ⟨σ,l1,l2,eq,sw⟩ : ∃ σ, a₀+M.P.upper < σ ∧ σ ≤ q ∧ h y q = h y σ ∧ switch h y σ := by
    by_cases sq : switch h y q
    · exact ⟨q,a1.trans_le aq,le_rfl,rfl,sq⟩
    obtain ⟨w,wq,sw,const,mx,_,nq⟩ := before legal.right legal.finite y q0
    have e := nq sq
    refine ⟨w,?_,wq.le,e,sw⟩
    by_contra c
    have wl : w ≤ a₀+M.P.upper := not_lt.mp c
    have same : ∀ τ, w ≤ τ → τ ≤ q → h y τ = h y q := fun τ p r => by
      rcases r.lt_or_eq with r|r
      · rw [const τ p r,e]
      · rw [r]
    have low : ∀ u, a ≤ u+M.P.upper → a₀+M.P.upper ≤ u := fun u g => le_of_add_le_add_right (lead'.trans g)
    obtain ⟨v,va,av,sv⟩ := last_switch pass
      (show up M h y a from fun u p r => by rw [same u (wl.trans (low u r)) (p.trans aq)]; exact on)
      (show observed M h y a from fun v p r => clean v (le_self_add.trans (low v r.le)) (p.trans aq))
      (le_add_self.trans a1.le)
    have vq : v < q := lt_of_le_of_ne (va.trans aq) fun c => sq (c ▸ sv)
    have vw := mx v vq sv
    exact lt_irrefl a (av.trans_le ((add_le_add (vw.trans wl) le_rfl).trans lead'))
  have s0 : 0 < σ := zero_le.trans_lt l1
  obtain ⟨w,wσ,sww,const,_,nx,_⟩ := before legal.right legal.finite y s0
  have i := nx sw
  have a0σ : a₀ < σ := lt_of_le_of_lt le_self_add l1
  have onσ : M.L.present (h y σ) := by rw [←eq]; exact on
  refine ⟨σ,a0σ,l2,eq,?_⟩
  by_cases onw : M.L.present (h y w)
  · right
    obtain ⟨e,_,ev,lt,same,made⟩ := observation pass legal.right legal.finite sww i onw (clean σ a0σ.le l2)
    have pl : 0 < M.P.lower/4 := by have := M.P.pos; positivity
    exact ⟨e,lt_of_add_lt_add_right (l1.trans lt),(lt_add_of_pos_right _ pl).trans_le ev,by rw [same]; exact onw,made⟩
  · left
    exact ⟨onσ,h y w,⟨w,wσ,fun τ p r => const τ p.le r⟩,onw⟩

/-- **A property of all letters of a site**, from the two ways a letter is written: a birth, or a call at the occupied
site under the law. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.tracedC (z : Law s M) (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (clean : ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h y τ true) {P : Control.D s → Prop}
    (born : ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → P (z.at' h y σ))
    (step : ∀ e σ, a₀ < e → e < σ → σ ≤ t → M.L.present (h y e) → M.L.present (h y σ) →
      Obeys (z.look h y e) (z.at' h y σ) → P (z.at' h y σ))
    (aq : a ≤ q) (qt : q ≤ t) (on : M.L.present (h y q)) : P (z.at' h y q) := by
  obtain ⟨σ,l,u,eq,c⟩ := origin pass legal lead aq (fun τ p r => clean τ p (r.trans qt)) on
  have e' : z.at' h y q = z.at' h y σ := congrArg (fun v => (z.cell v).2) eq
  rw [e']
  rcases c with b|⟨e,ae,eσ,one,made⟩
  · exact born σ l (u.trans qt) b
  · exact step e σ ae eσ (u.trans qt) one (by rw [←eq]; exact on) (z.writes one made)

/-- **`wishes` at one site, exactly.** Each occupied read after a₀ made no member bid toward the root and, against an arm
to the left, no growth offer to the right; a newborn has a weak wish. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.wishes_atC (z : Law s M) (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (clean : ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h y τ true)
    (born : ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → mild k ((z.at' h y σ).wish (!k)))
    (soft : ∀ e, a₀ < e → e ≤ t → M.L.present (h y e) →
      ¬announces (z.look h y e) (!k) ∧ ¬growingTo (z.look h y e) (!k) ∧ (k = false → ¬extending (z.look h y e) true))
    (aq : a ≤ q) (qt : q ≤ t) (on : M.L.present (h y q)) : mild k ((z.at' h y q).wish (!k)) := by
  refine z.tracedC pass legal lead clean (P := fun d => mild k (d.wish (!k))) born
    (fun e σ ae eσ σt one onσ ob => ?_) aq qt on
  show mild k ((z.at' h y σ).wish (!k))
  rw [ob.wish ((z.present _).mp onσ)]
  by_contra w
  rcases strong_wish w with c|c|c
  · exact (soft e ae (eσ.le.trans σt) one).1 c
  · exact (soft e ae (eσ.le.trans σt) one).2.1 c
  · exact (soft e ae (eσ.le.trans σt) one).2.2 c.1 c.2

/-- **`wishes` at a site of weak kinds.** -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.wishes_of_kindsC (z : Law s M) (pass : passed M h) (legal : Regular M.L.vacancy M.B h)
    (lead : a₀+2*M.P.upper ≤ a) (clean : ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h y τ true)
    (born : ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → mild k ((z.at' h y σ).wish (!k)))
    (kinds : ∀ e, a₀ < e → e ≤ t → M.L.present (h y e) → mild k (z.at' h y e).kind ∨ (z.at' h y e).kind = .channel k)
    (aq : a ≤ q) (qt : q ≤ t) (on : M.L.present (h y q)) : mild k ((z.at' h y q).wish (!k)) := by
  refine z.wishes_atC pass legal lead clean born (fun e ae et one => ?_) aq qt on
  have kd := kinds e ae et one
  refine soft_kind (i := z.look h y e) (fun m => ?_) (fun g => ?_) (fun kf x => ?_)
  · have m' : (z.at' h y e).kind = .member := m
    rcases kd with c|c
    · rw [m'] at c; exact not_mild_member k c
    · exact Kind.noConfusion (m'.symm.trans c)
  · have g' : (z.at' h y e).kind = .growth (!k) := g
    rcases kd with c|c
    · rw [g'] at c; exact absurd c (by unfold mild; cases k <;> decide)
    · exact Kind.noConfusion (g'.symm.trans c)
  · subst kf
    have x' : (z.at' h y e).kind = .channel true := x
    rcases kd with c|c
    · rw [x'] at c; exact absurd c (by unfold mild; decide)
    · exact absurd (x'.symm.trans c) (by simp)

/-- **`Land.wishes` over the whole zone**: from `kinds` over the crossed body, and from the reads themselves beyond it. -/
theorem wishes_zone (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (clear : ∀ y, zone M.B o k N y → ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h y τ true)
    (kinds : ∀ y, landIn M.B o k N y → ∀ e, a₀ ≤ e → e ≤ t → M.L.present (h y e) →
      mild k (z.at' h y e).kind ∨ ((M.B:ℤ) ∣ y-o ∧ (z.at' h y e).kind = .channel k))
    (born : ∀ y, zone M.B o k N y → ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → mild k ((z.at' h y σ).wish (!k)))
    (beyond : ∀ y, zone M.B o k N y → ¬landIn M.B o k N y → ∀ e, a₀ ≤ e → e ≤ t → M.L.present (h y e) →
      (∃ q, e ≤ q ∧ q ≤ e+2*M.P.upper ∧ q ≤ t ∧ sighted M h (pitchAt M o k N) k y q) →
      ¬announces (z.look h y e) (!k) ∧ ¬growingTo (z.look h y e) (!k) ∧ (k = false → ¬extending (z.look h y e) true)) :
    ∀ y, zone M.B o k N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → sighted M h (pitchAt M o k N) k y q →
      mild k ((z.at' h y q).wish (!k)) := by
  intro y g q aq qt on see
  by_cases n : landIn M.B o k N y
  · exact z.wishes_of_kindsC pass legal lead (clear y g) (born y g)
      (fun e ae et one => (kinds y n e ae.le et one).imp_right fun c => c.2) aq qt on
  · have eq : q-2*M.P.upper+2*M.P.upper = q := tsub_add_cancel_of_le ((le_add_self.trans lead).trans aq)
    have lo : a₀ ≤ q-2*M.P.upper := le_tsub_of_add_le_right (lead.trans aq)
    refine z.wishes_atC (a₀ := q-2*M.P.upper) (a := q) (t := q) pass legal eq.le (fun τ l u => clear y g τ (lo.trans l) (u.trans qt))
      (fun σ l u => born y g σ (lo.trans_lt l) (u.trans qt))
      (fun e ae et one => beyond y g n e (lo.trans ae.le) (et.trans qt) one ⟨q,et,?_,qt,see⟩) le_rfl le_rfl on
    exact eq.symm.le.trans (add_le_add_left ae.le _)

/-- **`hush` at one occupied site**: no cell in sight on side j shows a growth wish back, at the reads after a₀. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.hush_atC (z : Law s M) (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (clean : ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h y τ true)
    (born : ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → ¬pressed' (z.at' h y σ) j)
    (sight : ∀ e, a₀ < e → e ≤ t → M.L.present (h y e) → ∀ r, Ten.nearSide M.B y j r → seenLetter M.L (h r e) →
      (Control.actor (z.cell (h r e))).wish (!j) ≠ .channel (!j))
    (aq : a ≤ q) (qt : q ≤ t) (on : M.L.present (h y q)) : ¬pressed' (z.at' h y q) j := by
  refine z.tracedC pass legal lead clean (P := fun d => ¬pressed' d j) born (fun e σ ae eσ σt one onσ ob => ?_) aq qt on
  refine ob.unpressedC ((z.present _).mp onσ) ?_
  intro e'
  have e'' : ((z.look h y e).side j).2.repair.wish (!j) = .channel (!j) := e'
  rcases port_place M h y e j with c|⟨r,n,see,c⟩
  · have c' : (z.look h y e).side j = Control.vac s := by
      change z.cell ((ports M.L (Ten.neighborhood M.L M.B (atTime h e) y)).side j) = _
      rw [c,z.vacant]
    rw [c'] at e''
    exact Kind.noConfusion e''
  · have c' : (z.look h y e).side j = z.cell (h r e) := congrArg z.cell c
    rw [c'] at e''
    exact sight e ae (eσ.le.trans σt) one r n see e''

/-- **`Land.hush` over the crossed body, for occupied sites**, from `wishes` over the zone on the longer interval. -/
theorem hush_inner (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (clear : ∀ y, landIn M.B o false N y → ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h y τ true)
    (born : ∀ y, landIn M.B o false N y → ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → ¬pressed' (z.at' h y σ) false)
    (wishes : ∀ y, zone M.B o false N y → ∀ e, a₀ ≤ e → e ≤ t → M.L.present (h y e) →
      sighted M h (pitchAt M o false N) false y e → mild false ((z.at' h y e).wish true)) :
    ∀ y, landIn M.B o false N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → ¬pressed' (z.at' h y q) false := by
  intro y g q aq qt on
  refine z.hush_atC pass legal lead (clear y g) (born y g) (fun e ae et one r n see c => ?_) aq qt on
  have e1 : ((N:ℤ)+1)*M.B = N*M.B+M.B := by ring
  have e3 : ((N:ℤ)+3)*M.B = N*M.B+3*M.B := by ring
  have zr : zone M.B o false N r := by
    simp only [landIn,zone,Ten.nearSide,Bool.false_eq_true,ite_false] at g n ⊢
    rw [e1] at g
    rw [e3]
    omega
  have w := weak_actor (k := false) true (wishes r zr e ae.le et see.1 (.inr ⟨y,n,one,by
    simp only [landIn,pitchAt,Bool.false_eq_true,ite_false] at g ⊢; rw [e1] at g; omega⟩))
  have c' : (Control.actor (z.cell (h r e))).wish true = .channel true := c
  rw [c'] at w
  exact absurd w (by unfold mild; decide)

/-- **No growth claim is timed over the crossed body**, on either side of the arm, from `wishes` over the zone. -/
theorem hush_grow (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (clear : ∀ y, landIn M.B o k N y → ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h y τ true)
    (born : ∀ y, landIn M.B o k N y → ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → ¬SteadyBirth.pressed' (z.at' h y σ) k)
    (wishes : ∀ y, zone M.B o k N y → ∀ e, a₀ ≤ e → e ≤ t → M.L.present (h y e) →
      sighted M h (pitchAt M o k N) k y e → mild k ((z.at' h y e).wish (!k))) :
    ∀ y, landIn M.B o k N y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → ¬SteadyBirth.pressed' (z.at' h y q) k := by
  intro y g q aq qt on
  refine z.hush_at pass legal lead (clear y g) (born y g) (fun e ae et one r n see c => ?_) aq qt on
  have e1 : ((N:ℤ)+1)*M.B = N*M.B+M.B := by ring
  have e3 : ((N:ℤ)+3)*M.B = N*M.B+3*M.B := by ring
  have zr : zone M.B o k N r := by
    cases k <;> simp only [landIn,zone,Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at g n ⊢ <;> rw [e1] at g <;> rw [e3] <;> omega
  have w := weak_actor (k := k) (!k) (wishes r zr e ae.le et see.1 (.inr ⟨y,n,one,by
    cases k <;> simp only [landIn,pitchAt,Bool.false_eq_true,ite_false,ite_true] at g ⊢ <;> rw [e1] at g <;> omega⟩))
  have c' : (Control.actor (z.cell (h r e))).wish (!k) = .growth (!k) := c
  rw [c'] at w
  exact absurd w (by unfold mild; cases k <;> decide)

/-- **`quiet` at one site, for a cell in sight.** No member stands there after a₀, a birth gives a dormant cell, and no
channel cell toward k carries the growth permission in the growth ages. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.quiet_atC (z : Law s M) (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (clean : ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h y τ true)
    (new : ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h y σ → (z.at' h y σ).kind = .latent)
    (kinds : ∀ e, a₀ < e → e ≤ t → M.L.present (h y e) → (z.at' h y e).kind ≠ .member)
    (aq : a ≤ q) (qt : q ≤ t) (lv : (z.at' h y q).kind.live) (n : (z.at' h y q).kind ≠ .channel k) :
    (Control.actor (z.cell (h y q))).wish k ≠ .channel k := by
  have on : M.L.present (h y q) := (z.present _).mpr lv.1
  have key := z.tracedC pass legal lead clean (P := fun d => d.kind.live → d.kind ≠ .channel k → d.wish k ≠ .channel k)
    (fun σ l u b lv _ => absurd (new σ l u b) lv.2)
    (fun e σ ae eσ σt one onσ ob lv n w => by
      have ws : wishStep (z.look h y e) k = .channel k := by
        rw [←congrFun (ob.wish ((z.present _).mp onσ)) k]; exact w
      have gt := growth_wish ws
      rcases gt.2.2.2.1 with x|x
      · rcases ob.arm_staysC x.2.2 lv with r|r
        · exact n r
        · exact kinds σ (ae.trans eσ) σt onσ r
      · exact kinds e ae (eσ.le.trans σt) one x.2) aq qt on
  intro c
  exact key lv n (actor_growth c)

/-- **`Ground.quiet` for cells in sight**, at the pitches of the arm, from `Land.kinds` on the longer interval. -/
theorem quiet_live (pass : passed M h) (legal : Regular M.L.vacancy M.B h) (lead : a₀+2*M.P.upper ≤ a)
    (clear : ∀ m, m+1 ≤ N → ∀ τ, a₀ ≤ τ → τ ≤ t → guard M h (pitchAt M o k (m+1)) τ true)
    (kinds : ∀ y, landIn M.B o k N y → ∀ e, a₀ ≤ e → e ≤ t → M.L.present (h y e) →
      mild k (z.at' h y e).kind ∨ ((M.B:ℤ) ∣ y-o ∧ (z.at' h y e).kind = .channel k))
    (new : ∀ m, m+1 ≤ N → ∀ σ, a₀ < σ → σ ≤ t → Ten.birth M.L h (pitchAt M o k (m+1)) σ →
      (z.at' h (pitchAt M o k (m+1)) σ).kind = .latent) :
    ∀ m, m+1 ≤ N → ∀ q, a ≤ q → q ≤ t → (z.at' h (pitchAt M o k (m+1)) q).kind.live →
      (z.at' h (pitchAt M o k (m+1)) q).kind ≠ .channel k →
        (Control.actor (z.cell (h (pitchAt M o k (m+1)) q))).wish k ≠ .channel k := by
  intro m m1 q aq qt lv n
  refine z.quiet_atC pass legal lead (clear m m1) (new m m1) (fun e ae et one c => ?_) aq qt lv n
  rcases kinds _ (inner_strip m1 (.inl rfl)) e ae.le et one with x|x
  · rw [c] at x; exact not_mild_member k x
  · exact Kind.noConfusion (c.symm.trans x.2)

end time
end
end Gacs.Paper.SteadyBirth.Chan
