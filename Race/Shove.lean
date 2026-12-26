module

public import Race.Ground
public import Race.Weak

/-! §§14.6, 14.16, 17.2. A germ that bids does not only take the cell next to it. A weaker cell that covers part of the
next place is called across the gap, retires, and is erased when the bidder has asked for the place long enough. `shove`:
all of that costs at most 615 periods. The bidder is of any home and on any side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {x y z : ℤ} {T a b q t u v : Time} {r : Bool} {L : ℕ}

/-- The record of a cell which bids toward the side away from r, with its bit up. -/
structure Posts {s : Level} (d : D s) (r : Bool) (L : ℕ) : Prop where
  germ : d.kind = .germ
  wish : d.sprout.wish (!r) = .germ
  make : d.core.val.creating (!r) = true
  clean : d.death.dying = false
  grows : gGrowing d.sprout.toCell
  room : germEnd s false < d.sprout.addr.val ∧ d.sprout.addr.val < germEnd s true
  reserve : 10*d.sprout.age.val + (s.plan.R+230)*d.sprout.size.val < 10*d.sprout.stageEnd.val
  large : L ≤ d.sprout.size.val
  bit : d.sprout.dominant = true
  young : d.core.val.age.val ≤ s.U-2*s.Q

/-- The cell y on side !r of z, and what stands next behind it, lose to a bidder at z of size L with its bit up. -/
structure Loose (e : Round g) (y z : ℤ) (r : Bool) (L : ℕ) (t : Time) : Prop where
  here : Frail (e.j.data y t) L
  dates : (e.j.data y t).kind = .germ → (e.j.data y t).sprout.age.val < e.j.s.U-1 ∧
    (10*(e.j.data y t).sprout.age.val + shiftCost (e.j.data y t).sprout <
      10*(e.j.data y t).sprout.stageEnd.val ∨ dwarf L (e.j.data y t).sprout) ∧
    (e.j.data y t).sprout.size.val < 5*e.j.s.Q ∧
    (e.j.data z t).sprout.addr.val ≠ (e.j.data y t).sprout.addr.val + sign r
  behind : ∀ w, Ten.nearSide e.j.s.B y (!r) w → (e.j.data w t).kind.live → Frail (e.j.data w t) L

structure Press (e : Round g) (y z : ℤ) (r : Bool) (L : ℕ) (a b T : Time) : Prop where
  dyed : Dyed e z T
  cap : b ≤ T
  side : Ten.nearSide e.j.s.B y r z
  posts : ∀ t ∈ Set.Icc a b, Posts (e.j.data z t) r L
  loose : ∀ t ∈ Set.Icc a b, e.j.present y t → Loose e y z r L t

theorem aside (side : Ten.nearSide e.j.s.B y r z) : |y-z| ≤ 2*(e.j.s.B:ℤ) := by
  rw [abs_le]; cases r <;> simp [Ten.nearSide] at side <;> omega

namespace Press
variable (P : Press e y z r L a b T) (seed : Seeded) (day : q ∈ Set.Icc a b) (on : e.j.present y q)
include P seed day on

omit seed day on in
theorem close4 (_seed : Seeded) (_day : q ∈ Set.Icc a b) (_on : e.j.present y q) : |y-z| ≤ 4*(e.j.s.B:ℤ) := (aside P.side).trans (by have := unitB e; omega)

omit seed day on in
theorem donor (_seed : Seeded) (day : q ∈ Set.Icc a b) (on : e.j.present y q) : ((sight e.j y q).side r).2 = e.j.data z q ∧
    ((sight e.j y q).adjacent r = true ↔ y = Ten.shift z (!r) e.j.s.B) :=
  P.dyed.visible P.side (day.2.trans P.cap) on (by rw [(P.posts q day).germ];decide)

theorem beyond : gLess r ((sight e.j y q).side (!r)).2.sprout ((sight e.j y q).side r).2.sprout := by
  have p := P.posts q day
  rw [(P.donor seed day on).1]
  refine weaker ?_ p.germ p.grows p.large p.bit
  rcases actualSide e.j y q (!r) with empty|⟨w,near,live,eq⟩
  · rw [empty]; left; change Kind.vac.strength < _; decide
  · rw [eq]; exact ((P.loose q day on).behind w near live).lower _

theorem gives : cedes (sight e.j y q) r := by
  have p := P.posts q day
  have paid := day.2.trans P.cap
  exact ⟨(P.dyed.seen seed (P.close4 seed day on) paid on r (by
    rw [(P.donor seed day on).1,p.germ];decide)).2,.inr fun k => P.dyed.unmarked seed (P.close4 seed day on) paid on k⟩

theorem grant : gOrder (sight e.j y q) r := by
  have p := P.posts q day
  have s := (P.donor seed day on).1
  refine ⟨?_,?_,⟨?_,?_⟩,P.gives seed day on⟩
  · change ((sight e.j y q).side r).2.kind = .germ; rw [s]; exact p.germ
  · change ((sight e.j y q).side r).2.sprout.wish (!r) = .germ; rw [s]; exact p.wish
  · change ((sight e.j y q).side r).2.death.dying = false; rw [s]; exact p.clean
  · change ((sight e.j y q).side r).2.core.val.creating (!r) = true; rw [s]; exact p.make

theorem picks : prefer (sight e.j y q) = receive (sight e.j y q) r .germ (germStart (sight e.j y q)) := by
  have paid := (day.2.trans P.cap).trans P.dyed.cap
  have order := orders seed (P.dyed.nearby ((P.close4 seed day on).trans (by have := unitB e; omega))) paid
  have ng (k : Bool) : ¬Seventeen.offer (read (sight e.j y q)) k := by
    intro old
    have w : ((sight e.j y q).side k).2.sprout.wish (!k) = .member := old.2.1
    rcases order k (!k) with h|h <;> exact Kind.noConfusion (h.symm.trans w)
  have ex (k d : Bool) : ¬extRequest (sight e.j y q) k d := by
    intro old
    have w : ((sight e.j y q).side k).2.sprout.wish (!k) = Fourteen.ext d (!k) := old.2.2.2.1
    rcases order k (!k) with h|h <;> cases d <;> rw [h] at w <;> contradiction
  have nx (k d : Bool) : ¬dueExt (sight e.j y q) k d := fun old => ex k d old.1
  have get := P.grant seed day on
  have win := P.beyond seed day on
  simp only [prefer,ng,↓reduceDIte,Control.other_quiet _ ex,Control.plainOther,nx,↓reduceIte]
  cases r
  · apply ite_eq_left
    exact ⟨get,fun bad => no_mutual false _ _ ⟨win,bad.2⟩⟩
  rw [ite_eq_right (fun h => h.2 ⟨get,win⟩),ite_eq_left get]

theorem called (old : (e.j.data y q).kind = .germ) : charged (sight e.j y q) ∧ ¬atCut (sight e.j y q) := by
  have p := P.posts q day
  have s := (P.donor seed day on).1
  have w := P.loose q day on
  obtain ⟨age,due,small,off⟩ := w.dates old
  have act : offCount (e.j.data y q).sprout ∨ dwarfed (e.j.data y q).sprout (e.j.data z q).sprout := by
    rcases w.here with h|⟨_,d|k⟩
    · exact Kind.noConfusion (old.symm.trans h)
    · exact .inr (d.dwarfed p.large)
    · exact .inl k.1
  have win : gLess r (e.j.data y q).sprout (e.j.data z q).sprout :=
    weaker (w.here.lower (r:=r) (e.j.data z q).sprout) p.germ p.grows p.large p.bit
  have back := P.beyond seed day on
  rw [s] at back
  refine ⟨.inr (.inl ⟨r,?_,P.gives seed day on⟩),fun h => age.ne h⟩
  have side : (sprouts (sight e.j y q)).side r = (e.j.data z q).sprout := congrArg D.sprout s
  refine ⟨old,?_,?_,?_,?_,?_,⟨⟨small,?_⟩,?_⟩,?_,?_⟩
  all_goals rw [side]
  · exact p.wish
  · exact p.make
  · exact p.clean
  · exact act
  · exact due.imp id fun d => d.dwarfed p.large
  · exact p.reserve
  · exact off
  · exact win
  · exact back

end Press

/-- The request of a bidder is up when the place it asks for was empty for 612 periods. -/
theorem asked (seed : Seeded) (D : Dyed e z T) (cap : t ≤ T) (posts : ∀ s ∈ Set.Icc a t, Posts (e.j.data z s) r L)
    (empty : ∀ s ∈ Set.Icc a t, ¬e.j.present (Ten.shift z (!r) e.j.s.B) s) (late : a+612*e.j.s.high ≤ t) :
    Seventeen.settled ((e.j.data z t).req (!r)) := by
  have B := unitB e
  have place : near (installed g).plan e.j.n e.x z := D.nearby (by rw [sub_self,abs_zero];omega)
  have w : Fourteen.IntervalChecks e.j.M e.j.h z a t := by
    refine ⟨e.j.ok.2,e.j.ground.regular.right,e.j.ground.regular.finite,?_,?_⟩
    · intro u lo hi
      exact ((installed g).present _ _).mpr ((posts u ⟨lo,hi⟩).germ.trans_ne (by decide : Kind.germ ≠ .vac))
    intro u lo hi
    exact dayGuard e.waiting.1 place.inside ((((hi.trans cap).trans D.cap).trans e.time).trans le_self_add)
  apply Seventeen.announced_settled e.j.issuer (j:=!r) w (fun b l d => empty b ⟨l,d⟩) _ late
  intro u' c lo uc ct _
  have paid := (uc.trans ct).trans cap
  refine .inl (boldHere seed (fun k side => D.nearby ?_) (D.kin seed paid (!r)) (paid.trans D.cap))
  change Ten.nearSide e.j.s.B z (!r) k at side
  rw [abs_le]
  cases r <;> simp [Ten.nearSide] at side <;> omega

namespace Press
variable (P : Press e y z r L a b T) (seed : Seeded)
include P seed

omit seed in
/-- A cell of the next place off the grid keeps the place itself empty. -/
theorem blocks (_seed : Seeded) (off : y ≠ Ten.shift z (!r) e.j.s.B) (on : e.j.present y t) (here : t ∈ Set.Icc a b) :
    ¬e.j.present (Ten.shift z (!r) e.j.s.B) t := by
  intro bad
  have B := unitB e
  have there : e.j.present z t := ((installed g).present _ _).mpr
    ((P.posts t here).germ.trans_ne (by decide : Kind.germ ≠ .vac))
  have k₀ := e.j.ground.regular.legal t _ _ on bad
  have k₁ := e.j.ground.regular.legal t _ _ bad on
  have k₂ := e.j.ground.regular.legal t _ _ on there
  have k₃ := e.j.ground.regular.legal t _ _ there on
  have side := P.side
  change _ → _ + (e.j.s.B:ℤ) ≤ _ at k₀ k₁ k₂ k₃
  cases r <;> simp [Ten.nearSide,Ten.shift] at side off k₀ k₁ <;> omega

/-- One call of the blocking cell. -/
theorem call (day : q ∈ Set.Icc a b) (on : e.j.present y q) (off : y ≠ Ten.shift z (!r) e.j.s.B)
    (step : Follows (sight e.j y q) (e.j.data y v)) (ok : Seventeen.settled ((e.j.data z q).req (!r))) :
    ((e.j.data y q).kind = .germ → match Fourteen.next (e.j.data y q).death with
        | none => Occupant e y v
        | some w => (e.j.data y v).kind = .germ ∧ (e.j.data y v).death = w) ∧
      ((e.j.data y q).kind = .latent → (e.j.data y q).death.dying = false →
        (e.j.data y v).kind = .germ ∧ Fourteen.left (e.j.data y v).death ≤ 2*p₁+1) ∧
      (Occupant e y q → ¬e.j.present y v) := by
  have s := (P.donor seed day on).1
  have apart : (sight e.j y q).adjacent r ≠ true := fun h => off ((P.donor seed day on).2.mp h)
  have gone : prefer (sight e.j y q) = disappear e.j.s := (P.picks seed day on).trans (ite_eq_right apart)
  refine ⟨fun germ => ?_,fun lat fresh' => ?_,fun lat => ?_⟩
  · obtain ⟨pay,early⟩ := P.called seed day on germ
    have c := chargedStep step germ pay early
    change match Fourteen.next (e.j.data y q).death with
      | none => _ | some w => _ at c
    cases h : Fourteen.next (e.j.data y q).death with
    | none =>
      exact retires step germ (by rw [timerOut,ite_eq_left pay]; exact h)
    | some w => rw [h] at c; exact c
  · have old : (sight e.j y q).center.2.kind = .latent := lat
    have act : change (sight e.j y q) = germStart (sight e.j y q) := by
      rw [change,ite_eq_right (by rw [old];decide),ite_eq_left old,dormant,gone,
        ite_eq_left (show (disappear e.j.s).kind = .vac from rfl)]
      exact ite_eq_left fresh'
    have kind : (e.j.data y v).kind = .germ := by rw [step.kind,act]; rfl
    refine ⟨kind,?_⟩
    obtain ⟨w,eq⟩ := step.on (by rw [kind];decide)
    rw [eq,put_death]
    exact (Fourteen.range _ (by decide)).2
  · have old : (sight e.j y q).center.2.kind = .latent := lat.1
    have dead : (sight e.j y q).center.2.death.dying ≠ false := by
      change (e.j.data y q).death.dying ≠ false; rw [lat.2]; decide
    have p := P.posts q day
    have clear : clears (sight e.j y q) := by
      refine ⟨r,Bool.eq_false_iff.mpr apart,?_⟩
      rw [s]
      exact ⟨by rw [p.germ];decide,p.clean,ok,.inr p.young⟩
    have act : change (sight e.j y q) = disappear e.j.s := by
      rw [change,ite_eq_right (by rw [old];decide),ite_eq_left old,dormant,gone,
        ite_eq_left (show (disappear e.j.s).kind = .vac from rfl),ite_eq_right dead,ite_eq_left clear]
    intro bad
    exact ((installed g).present _ _).mp bad (step.kind.trans (congrArg Edit.kind act))

omit seed in
/-- The next commitment of the blocking cell. -/
theorem turn (_seed : Seeded) (from₀ : a ≤ t) (room : t+e.j.s.high ≤ b) (on : e.j.present y t) (sw : switch e.j.h y t) :
    ∃ q v, t < q ∧ q < v ∧ v ≤ t+e.j.s.high ∧ switch e.j.h y v ∧ q ∈ Set.Icc a b ∧ e.j.data y q = e.j.data y t ∧
      e.j.present y q ∧ (∀ s ∈ Set.Ico t v, e.j.present y s) ∧ (∀ s ∈ Set.Ico t v, e.j.data y s = e.j.data y t) ∧ Follows (sight e.j y q) (e.j.data y v) := by
  have B := unitB e
  have space : near (installed g).plan e.j.n e.x y := P.dyed.nearby ((aside P.side).trans (by omega))
  obtain ⟨q,v,tq,qv,vt,next,eq,step⟩ := afterStamp space ((room.trans P.cap).trans P.dyed.cap) sw on
  have keep : ∀ s ∈ Set.Ico t v, e.j.h y s = e.j.h y t := fun s hs =>
    Fourteen.throughout e.j.ground.regular.right next hs.1 hs.2
  have all : ∀ s ∈ Set.Ico t v, e.j.present y s := fun s hs => (congrArg e.j.M.L.present (keep s hs)).mpr on
  exact ⟨q,v,tq,qv,vt,next.2.1,⟨from₀.trans tq.le,(qv.le.trans vt).trans room⟩,eq,all q ⟨tq.le,qv⟩,all,fun s hs => congrArg (fun a => (e.j.cell a).2) (keep s hs),step⟩

theorem drop (off : y ≠ Ten.shift z (!r) e.j.s.B) (ok : ∀ s ∈ Set.Icc a b, Seventeen.settled ((e.j.data z s).req (!r)))
    (from₀ : a ≤ t) (room : t+e.j.s.high ≤ b) (lat : Occupant e y t) (sw : switch e.j.h y t) :
    ∃ u, t < u ∧ u ≤ t+e.j.s.high ∧ ¬e.j.present y u ∧ ∀ s ∈ Set.Ico t u, e.j.present y s := by
  have on : e.j.present y t := ((installed g).present _ _).mpr (lat.1.trans_ne (by decide : Kind.latent ≠ .vac))
  obtain ⟨q,v,tq,qv,vt,_,day,eq,here,all,_,step⟩ := P.turn seed from₀ room on sw
  exact ⟨v,tq.trans qv,vt,(P.call seed day here off step (ok q day)).2.2 (by unfold Occupant; rw [eq]; exact lat),all⟩

/-- A germ stood at y for six periods which ended at most two periods before u. -/
def rested (e : Round g) (y : ℤ) (u : Time) := ∃ d, d+6*e.j.s.high < u ∧ u ≤ d+8*e.j.s.high ∧
  ∀ s ∈ Set.Icc d (d+6*e.j.s.high), (e.j.data y s).kind = .germ

theorem wear (off : y ≠ Ten.shift z (!r) e.j.s.B) (ok : ∀ s ∈ Set.Icc a b, Seventeen.settled ((e.j.data z s).req (!r)))
    (fuel : ℕ) : ∀ t, a ≤ t → t+(fuel+2:ℕ)*e.j.s.high ≤ b → (e.j.data y t).kind = .germ → switch e.j.h y t →
      Fourteen.left (e.j.data y t).death ≤ fuel →
      ∃ u, t < u ∧ u ≤ t+(fuel+2:ℕ)*e.j.s.high ∧ ¬e.j.present y u ∧ (∀ s ∈ Set.Ico t u, e.j.present y s) ∧ rested e y u ∧
        ∀ s ∈ Set.Ico t u, u ≤ s+e.j.s.high ∨ (e.j.data y s).kind = .germ := by
  induction fuel with
  | zero =>
    intro t _ _ _ _ left
    have := (Fourteen.range (e.j.data y t).death (by decide)).1
    omega
  | succ n ih =>
    intro t from₀ room germ sw left
    have sum : t+(n+1+2:ℕ)*e.j.s.high = t+e.j.s.high+(n+2:ℕ)*e.j.s.high := by push_cast; ring
    have on : e.j.present y t := ((installed g).present _ _).mpr (germ.trans_ne (by decide : Kind.germ ≠ .vac))
    have one : t+e.j.s.high ≤ b := (le_self_add.trans_eq sum.symm).trans room
    obtain ⟨q,v,tq,qv,vt,swv,day,eq,here,all,same,step⟩ := P.turn seed from₀ one on sw
    have c := (P.call seed day here off step (ok q day)).1 (by rw [eq]; exact germ)
    rw [eq] at c
    have join {u : Time} (more : ∀ s ∈ Set.Ico v u, e.j.present y s) : ∀ s ∈ Set.Ico t u, e.j.present y s := by
      intro s hs
      rcases lt_or_ge s v with h|h
      · exact all s ⟨hs.1,h⟩
      · exact more s ⟨h,hs.2⟩
    have more : v+(n+2:ℕ)*e.j.s.high ≤ t+(n+1+2:ℕ)*e.j.s.high := (add_le_add_left vt _).trans_eq sum.symm
    have av : a ≤ v := day.1.trans qv.le
    cases h : Fourteen.next (e.j.data y t).death with
    | none =>
      rw [h] at c
      have two : v+e.j.s.high ≤ v+(n+2:ℕ)*e.j.s.high := by
        refine add_le_add_right (le_mul_of_one_le_left' ?_) _
        exact_mod_cast (by omega : 1 ≤ n+2)
      obtain ⟨u,vu,uv,no,rest⟩ := P.drop seed off ok av ((two.trans more).trans room) c swv
      refine ⟨u,(tq.trans qv).trans vu,(uv.trans two).trans more,no,join rest,?_,fun s hs => ?_⟩
      rotate_left
      · rcases lt_or_ge s v with h|h
        · exact .inr (by rw [same s ⟨hs.1,h⟩]; exact germ)
        · exact .inl (uv.trans (add_le_add_left h _))
      have guardY := nearGuard (P.dyed.nearby ((aside P.side).trans (by have := unitB e; omega)))
      let i := (e.j.data y q).core.val.addr
      have pay := (P.called seed day here (by rw [eq]; exact germ)).1
      have body' : body e.j (home e.j y i) i.val = y := own e.j y i
      obtain ⟨d,six,old⟩ := seasoned (c:=home e.j y i) (i:=i) (t:=q) seed (by rw [body']; exact guardY)
        ((day.2.trans P.cap).trans P.dyed.cap)
        (by unfold Pressure.here; rw [body']; exact ⟨by rw [eq]; exact germ,rfl⟩) (by
          change timerOut (sight e.j (body e.j (home e.j y i) i.val) q) = none
          rw [body',timerOut,ite_eq_left pay]
          change Fourteen.next (e.j.data y q).death = none
          rw [eq]; exact h)
      refine ⟨d,six.trans_lt (qv.trans vu),?_,fun s hs => ?_⟩
      · have vq : v ≤ q+e.j.s.high := vt.trans (add_le_add_left tq.le _)
        refine (uv.trans (add_le_add_left vq _)).trans_eq ?_
        rw [←six]; ring
      · have was := old s (six ▸ hs)
        unfold Pressure.here at was
        rw [body'] at was
        exact was.1
    | some w =>
      rw [h] at c
      have less := Fourteen.drops _ (by decide) h
      obtain ⟨u,vu,uv,no,rest,old,hot⟩ := ih v av (more.trans room) c.1 swv (by rw [c.2]; omega)
      refine ⟨u,(tq.trans qv).trans vu,uv.trans more,no,join rest,old,fun s hs => ?_⟩
      rcases lt_or_ge s v with h|h
      · exact .inr (by rw [same s ⟨hs.1,h⟩]; exact germ)
      · exact hot s ⟨h,hs.2⟩

end Press
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
