module

public import Gacs.Paper.Uniform.LivePair23

/-! What one early row does to a receiving bay, on both planes of bits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {n : ℕ}

/-- On a landing lane nothing is born: a tap is a transfer or a blank. -/
theorem land_kind {g : Pace23.Layout} {i : Ten.Input Card} {k : Bool} {w : Pace23.Move}
    (h : (Pace23.step g i k true).tap = some w) :
    (∃ a b e, Pace23.port g i k true true = some e ∧ w.data = .move a (Slot.link k e false) ∧
      w.pay = .move b (Slot.link k e true)) ∨ (w.data = .clear ∧ w.pay = .clear) := by
  have e : w = Pace23.advance g i k true := by
    unfold Pace23.step at h
    dsimp only at h
    split at h
    · dsimp only at h
      split at h
      · exact (Option.some.inj h).symm
      cases h
    cases h
  have h := e.symm
  unfold Pace23.advance at h
  dsimp only at h
  rw [ite_eq_right (by simp)] at h
  cases hp : Pace23.port g i k true true with
  | none =>
    simp only [hp] at h
    subst h; exact .inr ⟨rfl,rfl⟩
  | some lp =>
    simp only [hp,Option.bind_some] at h
    cases hz : (i.side (!k)).mail k lp .newborn with
    | none =>
      simp only [hz] at h
      subst h; exact .inr ⟨rfl,rfl⟩
    | some y =>
      simp only [hz] at h
      split at h
      · split at h
        · subst h; exact .inl ⟨_,_,lp,rfl,rfl,rfl⟩
        subst h; exact .inr ⟨rfl,rfl⟩
      subst h; exact .inr ⟨rfl,rfl⟩

/-- The bay value the lane's tap leaves: hold, blank, or the half travelling with it. -/
def landing (w : Spot → Thread) (pay : Bool) (n : ℕ) (y : ℤ) (j b : Bool) : Option Pace23.Move → Bool
  | none => w (n,y) (Slot.box (bay j pay) b)
  | some q => match (if pay then q.pay else q.data) with
    | .move _ src => w (n,fromAddr y (some j)) (Slot.box src b)
    | .clear => false
    | _ => w (n,y) (Slot.box (bay j pay) b)

abbrev tapped (v : Literal p m) (d : Seed s) (n : ℕ) (y : ℤ) (j : Bool) : Option Pace23.Move :=
  (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) (!j) true).tap

abbrev open_ (v : Literal p m) (d : Seed s) (n : ℕ) (y : ℤ) : Prop :=
  (d.memo v 0 n y).latch.receiving = true

/-- A plane whose link slots run with the lanes and whose bays run with the receiver. -/
structure Carrier (v : Literal p m) (d : Seed s) (w : Spot → Thread) (pay : Bool) (n : ℕ) : Prop where
  law : Law v d w pay (fun x => ∃ k, (∃ l, x = Slot.link k l pay) ∨ x = originSlot k pay) n
  tap : ∀ y j b, open_ v d n y → Seal23.resetting s.next (tick v d n y) = false →
    Seal23.listening s.next (tick v d n y) = true →
    Sign23.lit (d.port v 0 n y).center (!j) true = true →
    w (n+1,y) (Slot.box (bay j pay) b) = landing w pay n y j b (tapped v d n y j)
  rest : ∀ y j b, ((d.memo v 0 n y).latch.receiving = false ∨
      Seal23.resetting s.next (tick v d n y) = false ∧ Seal23.listening s.next (tick v d n y) = false) →
    w (n+1,y) (Slot.box (bay j pay) b) = w (n,y) (Slot.box (bay j pay) b)

theorem Law.mono {w : Spot → Thread} {pay : Bool} {S T : ℕ → Prop} (h : Law v d w pay S n)
    (f : ∀ x, T x → S x) : Law v d w pay T n :=
  ⟨fun y x b o t => h.hold y x b o (f x t),fun y x b o t => h.zero y x b o (f x t),
    fun y x b a u o t => h.next y x b a u o (f x t)⟩

theorem spare_origin (k : Bool) : Spare (originSlot k false) := by
  intro b; cases k <;> cases b <;> decide

section carriers
variable (ck : Clocked v d n) {job : Wave.Triple s} (fee : Funded v (task job))
    (md : p.mode = .guarded) (young : ∀ y, tick v d n y < s.next.compute)
include ck fee md young

/-- The mark and the scalar pair change together with the tap. -/
theorem mark_tap (y : ℤ) (j : Bool) (o : open_ v d n y)
    (no : Seal23.resetting s.next (tick v d n y) = false)
    (yes : Seal23.listening s.next (tick v d n y) = true)
    (lit : Sign23.lit (d.port v 0 n y).center (!j) true = true) :
    Seal23.localPair (d.memo v 0 (n+1) y) j =
      match tapped v d n y j with
      | none => Seal23.localPair (d.memo v 0 n y) j
      | some w => Deck23.carry (looks (input (d.site v 0 n y).blur)) j w.data := by
  rw [pair_step ck fee md (young y) j,no,yes]
  unfold Seal23.receive
  dsimp only
  rw [o]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  have hd : Fit23.heardB (d.site v 0 n y).blur j = true := lit
  unfold Fit23.realTap Deck23.tap
  rw [ite_eq_left hd]
  change (Option.map _ (tapped v d n y j)).getD _ = _
  cases tapped v d n y j <;> rfl

theorem thin_carrier : Carrier v d (thin v d) false n := by
  refine ⟨(thin_law ck fee md young).mono ?_,?_,?_⟩
  · rintro x ⟨k,⟨l,rfl⟩|rfl⟩
    · exact spare_link k l false
    exact spare_origin k
  · intro y j b o no yes lit
    have h := mark_tap ck fee md young y j o no yes lit
    have lo := congrArg Seal23.Pair.lo h
    have hi := congrArg Seal23.Pair.hi h
    have nb (q : ℕ) : ((looks (input (d.site v 0 n y).blur)).side j).old.narrow q =
        thin v d (n,fromAddr y (some j)) q := by
      change (Access.side j (d.site v 0 n y).blur).old.narrow _ = _
      rw [Seed.neighbor ck]; rfl
    unfold landing
    cases e : tapped v d n y j with
    | none =>
      rw [e] at lo hi
      cases b
      · exact lo
      exact hi
    | some w =>
      rw [e] at lo hi
      rcases land_kind e with ⟨a,_,q,-,da,-⟩|⟨da,-⟩
      · simp only [Bool.false_eq_true,↓reduceIte,da] at lo hi ⊢
        rw [← nb]
        cases b
        · exact lo
        exact hi
      simp only [Bool.false_eq_true,↓reduceIte,da] at lo hi ⊢
      cases b
      · exact lo
      exact hi
  intro y j b h
  have q : Seal23.localPair (d.memo v 0 (n+1) y) j = Seal23.localPair (d.memo v 0 n y) j := by
    rw [pair_step ck fee md (young y) j]
    unfold Seal23.receive
    rcases h with h|⟨a,c⟩
    · simp [h]
    simp [a,c]
  cases b
  · exact congrArg Seal23.Pair.lo q
  exact congrArg Seal23.Pair.hi q

omit ck fee md young in
/-- Outside a listening or resetting row the bank leaves every bay alone. -/
theorem stage_rest (y : ℤ) (j pay b : Bool)
    (h : (d.memo v 0 n y).latch.receiving = false ∨
      Seal23.resetting s.next (tick v d n y) = false ∧ Seal23.listening s.next (tick v d n y) = false) :
    code (staged v d n y) (bay j pay) b = idle := by
  have base : code (Deck23.lanes s.next (looks (input (d.site v 0 n y).blur)) {}) (bay j pay) b = idle :=
    Deck23.spared s.next (ports (looks (input (d.site v 0 n y).blur)) View.card) _ b
      (by cases j <;> cases pay <;> decide)
  have still (o : Orders) (i : Bool) : Deck23.bank s.next (looks (input (d.site v 0 n y).blur))
      (Deck23.heard (looks (input (d.site v 0 n y).blur)))
      (Seal23.resetting s.next (tick v d n y)) (Seal23.listening s.next (tick v d n y)) o i = o := by
    unfold Deck23.bank
    rcases h with h|⟨a,c⟩
    · exact ite_eq_left (by
        change (!(d.memo v 0 n y).latch.receiving) = true
        rw [h]; rfl)
    rw [a,c]
    split <;> rfl
  unfold staged Deck23.stage
  dsimp only
  split
  · refine (congrArg (fun o => code o (bay j pay) b) ((still _ true).trans (still _ false))).trans base
  exact base

open Twenty in
theorem broad_carrier (room : Slot.boxes ≤ mailCount s) (pay : Bool) (c : Fin (Seed.width s)) :
    Carrier v d (broad v d c) pay n := by
  have law := broad_law ck fee md young room pay c
  have into_ (j : Bool) : occupiedSlot pay (bay j pay) := occupiedSlot.receipt j pay
  refine ⟨law.mono (fun _ _ => trivial),?_,?_⟩
  · intro y j b o no yes lit
    have h : code (staged v d n y) (bay j pay) b =
        code ((Pace23.physical s.next (d.port v 0 n y) (!j) true).write (!j) true {}) (bay j pay) b :=
      stage_bay s.next (looks (input (d.site v 0 n y).blur)) j pay b (here_member ck y) (young y)
        o no yes lit
    have t := tap_bay s.next (d.port v 0 n y) (!j) pay b
    rw [Bool.not_not] at t
    have t := h.trans t
    unfold landing
    cases e : tapped v d n y j with
    | none =>
      have e' : (Pace23.physical s.next (d.port v 0 n y) (!j) true).tap = none := e
      rw [e'] at t
      exact law.hold y _ b (into_ j) trivial t
    | some w =>
      have e' : (Pace23.physical s.next (d.port v 0 n y) (!j) true).tap = some w := e
      rw [e'] at t
      rcases land_kind e with ⟨a,a',q,-,da,pa⟩|⟨da,pa⟩
      · have r : ∃ z, (if pay then w.pay else w.data) = .move z (Slot.link (!j) q pay) := by
          cases pay
          · exact ⟨a,da⟩
          exact ⟨a',pa⟩
        obtain ⟨z,r⟩ := r
        simp only [r] at t ⊢
        exact law.next y _ b (some j) _ (into_ j) trivial (occupiedSlot.link (!j) q pay) t
      have r : (if pay then w.pay else w.data) = .clear := by
        cases pay
        · exact da
        exact pa
      simp only [r] at t ⊢
      exact law.zero y _ b (into_ j) trivial t
  intro y j b h
  exact law.hold y _ b (into_ j) trivial (stage_rest y j pay b h)
end carriers

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
