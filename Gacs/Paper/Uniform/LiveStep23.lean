module

public import Gacs.Paper.Uniform.LiveLine23
public import Gacs.Paper.Uniform.LiveReceive23

/-! One tick of the ideal row writes the paced rack. Every stored date is read
back exactly: old letters came out of the store, new ones carry a clock age. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

section local_rule
variable (g : Pace23.Layout) (i : Ten.Input Card) (k l : Bool)

theorem wipeOther {f : Field} (h : (f == .age) = false) (a : Letter) : wipeOne f a = a := by
  simp [wipeOne,h]

theorem wipe_phase (a : Letter) : Pace23.phase (wipeOne .age a) = Pace23.phase a := by
  cases a <;> rfl
theorem wipe_rest (a : Letter) : Pace23.rest (wipeOne .age a) = Pace23.rest a := by
  cases a <;> rfl

theorem step_wipe : Pace23.step g (wipeView i) k l = Pace23.step g i k l := by
  have r : Pace23.ready g (wipeView i) k l = Pace23.ready g i k l := by
    unfold Pace23.ready
    change (Pace23.rest (wipeOne .age (i.center.mail k l .age)) == 0 &&
      (Pace23.port g i k l true).all (fun u => Pace23.phase (wipeOne .age ((i.side (!k)).mail k u .age)) !=
        Pace23.phase (wipeOne .age (i.center.mail k l .age))) &&
      (Pace23.port g i k l false).all (fun u => Pace23.phase (wipeOne .age ((i.side k).mail k u .age)) ==
        Pace23.phase (wipeOne .age (i.center.mail k l .age)))) = _
    simp only [wipe_phase,wipe_rest]
  have a : Pace23.advance g (wipeView i) k l = Pace23.advance g i k l := rfl
  unfold Pace23.step
  rw [r,a]
  have m : Pace23.marker (wipeView i).center.here ((wipeView i).center.mail k l .age) (Pace23.ready g i k l) =
      Pace23.marker i.center.here (i.center.mail k l .age) (Pace23.ready g i k l) := by
    change Pace23.marker i.center.here (wipeOne .age (i.center.mail k l .age)) _ = _
    unfold Pace23.marker; simp only [wipe_phase,wipe_rest]
  dsimp only
  rw [m]
  rfl

variable (s : Level)
theorem guard_cases (f : Field) (x : Face) (z : Letter) :
    (Pace23.atLevel s).guard f l x z = none ∨
      ((Pace23.atLevel s).guard f l x z = z ∧ keyed s z) := by
  change ageSeal s f l x .guarded (fence s .guarded z) = none ∨
    (ageSeal s f l x .guarded (fence s .guarded z) = z ∧ _)
  cases z with
  | none => left; unfold ageSeal fence; dsimp only; split <;> rfl
  | some z =>
    by_cases w : indexed s z
    · have e : fence s .guarded (some z) = some z := by simp [fence,w]
      rw [e]
      have y : keyed s (some z) := by intro a h; cases h; exact w
      unfold ageSeal
      dsimp only
      split
      · split
        · exact .inr ⟨rfl,y⟩
        exact .inl rfl
      exact .inr ⟨rfl,y⟩
    have e : fence s .guarded (some z) = none := by simp [fence,w]
    rw [e]
    left; unfold ageSeal; dsimp only; split <;> rfl

theorem writeback_wipe (f : Field) (b : Bool) :
    wipeOne f (Sign23.stampIt b f (Pace23.writeback (Pace23.atLevel s) i k l (Pace23.step (Pace23.atLevel s) i k l) f)) =
      Pace23.writeback (Pace23.atLevel s) (wipeView i) k l
        (Pace23.step (Pace23.atLevel s) (wipeView i) k l) f := by
  rw [step_wipe]
  cases f
  case age =>
    have e : Pace23.writeback (Pace23.atLevel s) (wipeView i) k l (Pace23.step (Pace23.atLevel s) i k l) .age =
        Pace23.writeback (Pace23.atLevel s) i k l (Pace23.step (Pace23.atLevel s) i k l) .age := by
      unfold Pace23.writeback
      cases h : (Pace23.step (Pace23.atLevel s) i k l).taken <;> simp [Pace23.Call.edit,Mutation.replace] <;> rfl
    rw [e]
    let c := (Pace23.step (Pace23.atLevel s) i k l).clock
    have adj : c.adj = false := by
      change (Pace23.step (Pace23.atLevel s) i k l).clock.adj = false
      unfold Pace23.step
      dsimp only
      split <;> rfl
    have w : Pace23.writeback (Pace23.atLevel s) i k l (Pace23.step (Pace23.atLevel s) i k l) .age =
        (Pace23.atLevel s).guard .age l i.center.here (some c) := by
      unfold Pace23.writeback
      cases h : (Pace23.step (Pace23.atLevel s) i k l).taken <;> simp [Pace23.Call.edit,Mutation.replace] <;> rfl
    rw [w]
    rcases guard_cases l s .age i.center.here (some c) with h|⟨h,-⟩ <;> rw [h]
    · rfl
    simp only [Sign23.stampIt,wipeOne]
    change some {c with adj := false} = some c
    rw [← adj]
  all_goals rfl
end local_rule

section dates
variable (s : Level)

/-- The posted date of a letter fits its field. -/
def Dated (a : Letter) := ∀ z, a = some z → (Store.number s).ok z.posted

theorem stored_ok (z : Panel) (w : ℕ) (k l : Bool) (f : Field) :
    (Store.header s).optional.ok ((Store.load s z w).rack k l f) := by
  have v := ((Store.format s).valid (w % 2^Store.size s)).2.2.1
  change (Store.header s).optional.ok (((Store.format s).get (w % 2^Store.size s)).2.2.1 k l f)
  generalize ((Store.format s).get (w % 2^Store.size s)).2.2.1 = r at v ⊢
  obtain ⟨⟨a,b⟩,c,e⟩ := v
  cases k <;> cases l <;> cases f <;>
    first
      | exact a.1 | exact a.2.1 | exact a.2.2.1 | exact a.2.2.2.1 | exact a.2.2.2.2
      | exact b.1 | exact b.2.1 | exact b.2.2.1 | exact b.2.2.2.1 | exact b.2.2.2.2
      | exact c.1 | exact c.2.1 | exact c.2.2.1 | exact c.2.2.2.1 | exact c.2.2.2.2
      | exact e.1 | exact e.2.1 | exact e.2.2.1 | exact e.2.2.2.1 | exact e.2.2.2.2

/-- A letter put down by this mutation carries a date that fits. -/
def Fresh (m : Mutation) : Prop := match m with
  | .post a | .move a _ => (Store.number s).ok a.posted
  | _ => True

theorem Fresh.dated {s : Level} {m : Mutation} (h : Fresh s m) {a : Letter} (o : Dated s a) :
    Dated s (m.replace a) := by
  cases m
  · exact o
  · intro z e; cases e
  · intro z e; cases e; exact h
  intro z e; cases e; exact h

theorem dated_of (a : Letter) (h : (Store.header s).optional.ok a) : Dated s a :=
  fun z e => (h z e).2.2.1

variable {s} (g : Pace23.Layout) (i : Ten.Input Card) (k l : Bool)
    (young : i.center.here.age < s.U)
    (own : ∀ l f, Dated s (i.center.mail k l f))
    (up : ∀ l f, Dated s ((i.side (!k)).mail k l f))
include young own up

omit own in
theorem advance_fine :
    let w := Pace23.advance g i k l
    (Store.number s).ok w.index.posted ∧ Fresh s w.mark ∧ Fresh s w.data ∧ Fresh s w.pay := by
  have now : (Store.number s).ok i.center.here.age := Store.holds s _ young
  have zero : (Store.number s).ok 0 := Store.holds s _ (by omega)
  have st (e : Edge) (q : Stamp) : (stamped e q).posted = q.posted := by cases e <;> rfl
  have empty (j : ℕ) : (Store.number s).ok (Pace23.blank j).index.posted ∧ Fresh s (Pace23.blank j).mark ∧
      Fresh s (Pace23.blank j).data ∧ Fresh s (Pace23.blank j).pay := ⟨zero,trivial,trivial,trivial⟩
  suffices h : ∀ w, Pace23.advance g i k l = w →
      (Store.number s).ok w.index.posted ∧ Fresh s w.mark ∧ Fresh s w.data ∧ Fresh s w.pay from h _ rfl
  intro w h
  unfold Pace23.advance at h
  dsimp only at h
  cases hp : Pace23.port g i k l true with
  | none =>
    simp only [hp] at h
    split at h <;> subst h
    · exact ⟨now,now,now,now⟩
    exact empty _
  | some lp =>
    simp only [hp,Option.bind_some] at h
    cases hz : (i.side (!k)).mail k lp .newborn with
    | none =>
      simp only [hz] at h
      split at h <;> subst h
      · exact ⟨now,now,now,now⟩
      exact empty _
    | some z =>
      simp only [hz] at h
      split at h
      · subst h; exact ⟨now,now,now,now⟩
      split at h
      · rename_i a b c ha hb hc
        split at h
        · subst h
          refine ⟨?_,?_,?_,?_⟩
          · change (Store.number s).ok (stamped _ z).posted
            rw [st]; exact up _ _ _ hz
          · change (Store.number s).ok (stamped _ c).posted
            rw [st]; exact up _ _ _ hc
          · change (Store.number s).ok (stamped _ a).posted
            rw [st]; exact up _ _ _ ha
          change (Store.number s).ok (stamped _ b).posted
          rw [st]; exact up _ _ _ hb
        subst h; exact empty _
      subst h; exact empty _

theorem edit_dated (f : Field) :
    Dated s (((Pace23.step g i k l).edit f).replace (i.center.mail k l f)) := by
  have now : (Store.number s).ok i.center.here.age := Store.holds s _ young
  have w := advance_fine g i k l young up
  by_cases a : f = .age
  · subst a
    have e : (Pace23.step g i k l).edit .age = .post (Pace23.step g i k l).clock := by
      unfold Pace23.Call.edit; cases (Pace23.step g i k l).taken <;> rfl
    rw [e]
    intro z h; cases h
    unfold Pace23.step; dsimp only
    split <;> exact now
  unfold Pace23.step
  dsimp only
  split
  · cases f
    · exact absurd rfl a
    · exact w.2.1.dated (own l _)
    · intro z e; cases e; exact w.1
    · exact w.2.2.1.dated (own l _)
    · exact w.2.2.2.dated (own l _)
  cases f <;> first | exact absurd rfl a | exact own l _

theorem written_ok (f : Field) (b : Bool) :
    (Store.header s).optional.ok
      (Sign23.stampIt b f (Pace23.writeback (Pace23.atLevel s) i k l (Pace23.step (Pace23.atLevel s) i k l) f)) := by
  have d := edit_dated (Pace23.atLevel s) i k l young own up f
  have q : (Store.header s).optional.ok
      (Pace23.writeback (Pace23.atLevel s) i k l (Pace23.step (Pace23.atLevel s) i k l) f) := by
    unfold Pace23.writeback
    rcases guard_cases l s f i.center.here
        (((Pace23.step (Pace23.atLevel s) i k l).edit f).replace (i.center.mail k l f)) with h|⟨h,y⟩
    · rw [h]; intro z e; cases e
    rw [h]
    intro z e
    have u := y z e
    have t : z.target < s.U := u.2.trans (by
      have := stages s
      have := Fabric.available s
      omega)
    exact ⟨Store.holds s _ (show z.origin < s.U by rw [u.1]; exact t),Store.holds s _ t,d z e,trivial,trivial⟩
  unfold Sign23.stampIt
  split
  · intro z e
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp e
    exact q y hy
  exact q

end dates

section tick
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {x y : ℤ} {n : ℕ}
    (ck : Clocked v d n) {job : Wave.Triple s} (fee : Funded v (task job)) (md : p.mode = .guarded)

include ck fee in
/-- The real switch stores exactly the mail of the local call. -/
theorem written (x i : ℤ) :
    ∃ z, d.memo v x (n+1) i =
      Store.load s.next z (Store.store s.next (p.call (d.site v x n i).blur).effect.mail) := by
  have g : Boot.live (d.site v x n i) := by
    unfold Boot.live
    rw [Seed.member ck]; decide
  have f := (Control.with_result (d.site v x n i).old
    (d.site v x n i).old.center.2.result).remains g
  rw [Control.put_kind] at f
  obtain ⟨j,eq⟩ := d.previous v x n i
  have w := v.scalar_written (extra m) (suffix m) _ j (fee.shape _ rfl)
    (Seed.clean ck _ _) f g.1 le_rfl
  let r := d.site v x (n+1) i
  refine ⟨Access.panel .center r,?_⟩
  change Store.replace (Access.panel .center r)
    ((Store.format s.next).get (Access.inner .center r % 2^Store.size s.next)) = _
  have u : Access.inner .center r % 2^Store.size s.next =
      Store.store s.next (p.call (d.site v x n i).blur).effect.mail := by
    unfold r
    rw [eq]
    exact w
  rw [u,Store.load,Nat.mod_eq_of_lt (Store.fits _ _)]

include md in
theorem call_rack (z : Sample) (k l : Bool) (f : Field) :
    (p.call z).effect.mail.rack k l f =
      Sign23.stampIt (Sign23.bit z.s (Access.pre z) (Access.same z) k l) f
        (Pace23.writeback (Pace23.atLevel z.s) (Access.pre z) k l
          (Pace23.step (Pace23.atLevel z.s) (Access.pre z) k l) f) := by
  rw [Fit23.after_call,Fit23.after_mail]
  have e : (Fit23.rawly p z).mail.rack = Deck23.rack z.s (looks (input z)) (Access.same z) := by
    change (if (p.cfg z.s).mode == .guarded then _ else _) = _
    rw [show (p.cfg z.s).mode = .guarded from md]; rfl
  split
  · change (Fit23.rawly p z).mail.rack k l f = _
    rw [e]; rfl
  rw [e]; rfl

theorem memo_dated (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (i : ℤ) (k l : Bool) (f : Field) :
    Dated s.next ((d.memo v x n i).rack k l f) :=
  dated_of _ _ (stored_ok s.next (Access.panel .center (d.site v x n i))
    (Access.inner .center (d.site v x n i)) k l f)

theorem age_lt (ck : Clocked v d n) (x i : ℤ) : (d.port v x n i).center.here.age < s.next.U := by
  have e : (d.port v x n i).center.here.age = _ := (ck (x+i)).age
  rw [e]
  exact Nat.mod_lt _ (by have := stages s.next; omega)

include ck fee md in
/-- The paced rack of row n+1 is the writeback of the lane step at row n. -/
theorem racked (k l : Bool) (f : Field) :
    wipe (d.memo v 0 (n+1) y).rack k l f =
      Pace23.writeback (Pace23.atLevel s.next) (wipeView (d.port v 0 n y)) k l
        (Pace23.step (Pace23.atLevel s.next) (wipeView (d.port v 0 n y)) k l) f := by
  obtain ⟨z,w⟩ := written ck fee 0 y
  have e := call_rack md (d.site v 0 n y).blur k l f
  have ok := written_ok (s:=s.next) (d.port v 0 n y) k l (age_lt ck 0 y)
    (fun l f => memo_dated v d 0 n y k l f)
    (fun l f => by
      rw [Drainage.portSide ck]
      exact memo_dated v d 0 n _ k l f) f
    (Sign23.bit s.next (d.port v 0 n y) (Access.same (d.site v 0 n y).blur) k l)
  have e' : (p.call (d.site v 0 n y).blur).effect.mail.rack k l f = _ := e
  change wipeOne f ((d.memo v 0 (n+1) y).rack k l f) = _
  rw [w,Store.stamp _ _ _ _ _ _ (by rw [e']; exact ok),e']
  exact writeback_wipe (d.port v 0 n y) k l s.next f _

end tick

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
