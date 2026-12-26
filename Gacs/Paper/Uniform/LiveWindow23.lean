module

public import Gacs.Paper.Uniform.LiveTaps23

/-! One listening window. Whatever the lanes hold when the window opens, 200 Q
rows later the bay holds the neighbor colony's own word, and keeps it. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {n : ℕ}

theorem stage_origin (y : ℤ) (k pay b : Bool) : code (staged v d n y) (originSlot k pay) b = idle := by
  have base : code (Deck23.lanes s.next (looks (input (d.site v 0 n y).blur)) {}) (originSlot k pay) b = idle :=
    Deck23.spared s.next (ports (looks (input (d.site v 0 n y).blur)) View.card) _ b
      (by cases k <;> cases pay <;> decide)
  unfold staged Deck23.stage
  dsimp only
  split
  · rw [Deck23.bank_else _ _ _ _ _ _ _ _ _ (by cases k <;> cases pay <;> decide)
        (by cases k <;> cases pay <;> decide),
      Deck23.bank_else _ _ _ _ _ _ _ _ _ (by cases k <;> cases pay <;> decide)
        (by cases k <;> cases pay <;> decide)]
    exact base
  exact base

/-- The word a colony offers does not move while the lanes run. -/
theorem still_origin {w : Spot → Thread} {pay : Bool} {A B : ℕ}
    (car : ∀ n, A ≤ n → n < B → Carrier v d w pay n) (y : ℤ) (k b : Bool) :
    ∀ n, A ≤ n → n ≤ B → w (n,y) (Slot.box (originSlot k pay) b) = w (A,y) (Slot.box (originSlot k pay) b) := by
  intro n a
  induction n,a using Nat.le_induction with
  | base => intro _; rfl
  | succ n a ih =>
    intro b'
    exact ((car n a (by omega)).law.hold y _ b (occupiedSlot.origin k pay) ⟨k,.inr rfl⟩
      (stage_origin y k pay b)).trans (ih (by omega))

/-- The relay command at a bay is the landing rule. -/
theorem value_bay (w : Spot → Thread) (pay b : Bool) (y : ℤ) (k : Bool) (next : Thread) :
    Relay23.value k (w (n,y)) (w (n,fromAddr y (some (!k)))) next
        ((Pace23.step (Pace23.atLevel s.next) (wipeView (d.port v 0 n y)) k true).write k true {})
        (Slot.box (bay (!k) pay) b) =
      landing w pay n y (!k) b (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k true).tap := by
  rw [step_wipe]
  have t := tap_bay s.next (d.port v 0 n y) k pay b
  change Mail.code ((Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k true).write k true {}) _ _ =
    match (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k true).tap with
      | none => Mail.idle
      | some w => match (if pay then w.pay else w.data) with
        | .move _ src => Mail.read (some (!k)) (Slot.box src b)
        | .clear => (none,.fill false)
        | _ => Mail.idle at t
  have ne : ((!k) == k) = false := by cases k <;> rfl
  unfold Relay23.value landing
  cases e : (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k true).tap with
  | none =>
    rw [e] at t
    have g := congrArg Prod.fst t
    have z := congrArg Prod.snd t
    simp only [Mail.code,idle] at g z
    simp only [g,z]; rfl
  | some q =>
    rw [e] at t
    dsimp only at t ⊢
    cases r : (if pay then q.pay else q.data) <;> rw [r] at t <;>
      have g := congrArg Prod.fst t <;> have z := congrArg Prod.snd t <;>
      simp only [Mail.code,Mail.read,idle] at g z <;> simp only [g,z,ne] <;> rfl

variable {x : ℤ} {j : Bool} {low aux : Spot → Thread} {A B L R : ℕ}

theorem spot_home (x : ℤ) (k : Bool) (a : ℕ) (h : a < s.Q) :
    spot s x k (s.Q+(if k then a else s.Q-1-a)) = x+a := by
  unfold spot; cases k <;> simp <;> omega
theorem spot_away (x : ℤ) (j : Bool) (a : ℕ) (h : a < s.Q) :
    spot s x (!j) (if (!j) then a else s.Q-1-a) = x+a+(s.Q:ℤ)*dir j := by
  unfold spot; cases j <;> simp [dir] <;> omega

theorem window (root : Turn.seat s.next x = 0) (clock : ∀ n, A ≤ n → n ≤ B → Clocked v d n)
    {job : Wave.Triple s} (fee : Funded v (task job)) (md : p.mode = .guarded)
    (young : ∀ n, A ≤ n → n < B → ∀ y, tick v d n y < s.next.compute)
    (calm : ∀ n, A ≤ n → n < B → ∀ y, safe s.next (some (tick v d n y)) = true)
    (cl : ∀ n, A ≤ n → n < B → Carrier v d low false n)
    (ca : ∀ n, A ≤ n → n < B → Carrier v d aux true n)
    (lo : A+2+s.next.Q ≤ L) (hi : R ≤ B) (long : L+200*s.next.Q ≤ R) {a : ℕ} (ha : a < s.next.Q)
    (opened : ∀ n, L ≤ n → n < R → open_ v d n (x+a))
    (no : ∀ n, L ≤ n → n < R → Seal23.resetting s.next (tick v d n (x+a)) = false)
    (yes : ∀ n, L ≤ n → n < R → Seal23.listening s.next (tick v d n (x+a)) = true) :
    ∀ n, L+200*s.next.Q ≤ n → n ≤ R →
      ((d.memo v 0 n (x+a)).latch.port j).adj = true ∧
      (∀ b, low (n,x+a) (Slot.box (bay j false) b) =
        low (A,x+a+(s.next.Q:ℤ)*dir j) (Slot.box (originSlot (!j) false) b)) ∧
      ∀ b, aux (n,x+a) (Slot.box (bay j true) b) =
        aux (A,x+a+(s.next.Q:ℤ)*dir j) (Slot.box (originSlot (!j) true) b) := by
  obtain ⟨k,rfl⟩ : ∃ k, j = !k := ⟨!j,by simp⟩
  rw [Bool.not_not]
  let r := road v d x k low aux
  have ck : ∀ n, L ≤ n → n ≤ R → Clocked v d n := fun n a b => clock n (by omega) (by omega)
  have sv : Relay23.Survey r (L:Time) (R:Time) := survey root ck low aux
  have ef : Relay23.effects r (L:Time) (R:Time) :=
    effects root ck fee md (S₀:=fun z => ∃ k, (∃ l, z = Slot.link k l false) ∨ z = originSlot k false)
      (S:=fun z => ∃ k, (∃ l, z = Slot.link k l true) ∨ z = originSlot k true)
      (fun k l => ⟨k,.inl ⟨l,rfl⟩⟩) (fun n a b => (cl n (by omega) (by omega)).law)
      (fun k l => ⟨k,.inl ⟨l,rfl⟩⟩) (fun n a b => (ca n (by omega) (by omega)).law)
  let o := if k then a else s.next.Q-1-a
  have ho : o < s.next.Q := by unfold o; split <;> omega
  have rec_ : Relay23.receiver r a = s.next.Q+o := by
    change 2*s.next.Q-s.next.Q+o = _; omega
  have home : spot s.next x k (s.next.Q+o) = x+a := spot_home x k a ha
  have sh : Relay23.short (column v d low) (L:Time) = ((L+200*s.next.Q:ℕ):Time) := by
    change (L:Time)+((200*s.next.Q:ℕ):Time)*1 = _
    push_cast; ring
  have q := (stages s.next).1
  have listen : Relay23.Listening r (L:Time) (R:Time) a := by
    unfold Relay23.Listening
    dsimp only
    intro u t lu tr sw ur _
    generalize hi_ : Relay23.receiver r a = i at sw ur ⊢
    rw [rec_] at hi_
    have hi_ := hi_.symm
    obtain ⟨n,rfl⟩ := (sw_iff _ t).mp sw
    have ur : u = (n:Time)-1/2 := ur
    have n0 : L < n := by
      by_contra! c
      have c' : (n:Time) ≤ L := by exact_mod_cast c
      rcases Nat.eq_zero_or_pos L with z|z
      · omega
      have : u < (n:Time) := by
        rw [ur]
        refine tsub_lt_self ?_ (by norm_num)
        have : 0 < n := by
          rcases Nat.eq_zero_or_pos n with e|e
          · subst e
            rw [ur,Nat.cast_zero,zero_tsub] at lu
            have : (0:Time) < L := by exact_mod_cast z
            exact absurd lu (not_le.mpr this)
          exact e
        exact_mod_cast this
      exact absurd (lu.trans_lt (this.trans_le c')) (lt_irrefl _)
    have nR : n ≤ R := by exact_mod_cast tr
    obtain ⟨n,rfl⟩ : ∃ q, n = q+1 := ⟨n-1,by omega⟩
    have fu : ⌊u⌋₊ = n := by
      have hu : u = (n:Time)+1/2 := by
        rw [ur,Nat.cast_add,Nat.cast_one]
        refine tsub_eq_of_eq_add ?_
        rw [add_assoc]; congr 1; norm_num
      rw [Nat.floor_eq_iff zero_le,hu]
      exact ⟨le_self_add,by gcongr; norm_num⟩
    have fn : ⌊((n+1:ℕ):Time)⌋₊ = n+1 := Nat.floor_natCast _
    have cn := ck n (by omega) (by omega)
    have lit := lit_lane (k:=k) root clock fee md calm o ho n (by omega) (by omega)
    rw [home] at lit
    have lit' : Sign23.lit (d.port v 0 n (x+a)).center (!(!k)) true = true := by rwa [Bool.not_not]
    have op := opened n (by omega) (by omega)
    have no_ := no n (by omega) (by omega)
    have ys := yes n (by omega) (by omega)
    have st : r.site i = x+a := by rw [hi_]; exact home
    have pr : r.site (i-1) = fromAddr (x+a) (some (!k)) := by
      rw [← home,spot_back x k (by omega),hi_]; rfl
    have ld : Relay23.land r i = true := decide_eq_true (by rw [hi_]; exact Nat.le_add_right _ _)
    have tp : tapped v d n (x+a) (!k) =
        (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n (x+a)) k true).tap := by
      unfold tapped; rw [Bool.not_not]
    have opn : Relay23.operation r i u =
        Pace23.step (Pace23.atLevel s.next) (wipeView (d.port v 0 n (x+a))) k true := by
      change Pace23.step _ (wipeView (d.port v 0 ⌊u⌋₊ (r.site i))) k (Relay23.land r i) = _
      rw [fu,st,ld]; rfl
    refine ⟨?_,?_⟩
    · intro pay b
      cases pay
      · change low (⌊((n+1:ℕ):Time)⌋₊,r.site i) (Slot.box (bay (!k) false) b) =
          Relay23.value k (low (⌊u⌋₊,r.site i)) (low (⌊u⌋₊,r.site (i-1))) (low (⌊u⌋₊,r.site (i+1)))
            ((Relay23.operation r i u).write k (Relay23.land r i) {}) (Slot.box (bay (!k) false) b)
        rw [opn,fn,fu,st,pr,ld,value_bay,← tp]
        exact (cl n (by omega) (by omega)).tap _ _ b op no_ ys lit'
      change aux (⌊((n+1:ℕ):Time)⌋₊,r.site i) (Slot.box (bay (!k) true) b) =
        Relay23.value k (aux (⌊u⌋₊,r.site i)) (aux (⌊u⌋₊,r.site (i-1))) (aux (⌊u⌋₊,r.site (i+1)))
          ((Relay23.operation r i u).write k (Relay23.land r i) {}) (Slot.box (bay (!k) true) b)
      rw [opn,fn,fu,st,pr,ld,value_bay,← tp]
      exact (ca n (by omega) (by omega)).tap _ _ b op no_ ys lit'
    have mk := congrArg Seal23.Pair.adj
      (mark_tap cn fee md (young n (by omega) (by omega)) (x+a) (!k) op no_ ys lit')
    change ((d.memo v 0 ⌊((n+1:ℕ):Time)⌋₊ (r.site i)).latch.port (!k)).adj =
      match (Relay23.operation r i u).tap with
      | none => ((d.memo v 0 ⌊u⌋₊ (r.site i)).latch.port (!k)).adj
      | some w => (w.data.replace (Relay23.lineBox r i u .util)).any Stamp.adj
    rw [opn,fn,fu,st,step_wipe,← tp]
    change ((d.memo v 0 (n+1) (x+a)).latch.port (!k)).adj = _ at mk
    rw [mk]
    cases e : tapped v d n (x+a) (!k) with
    | none => rfl
    | some w =>
      dsimp only
      rcases land_kind e with ⟨_,_,_,-,da,-⟩|⟨da,-⟩ <;> rw [da] <;> rfl
  obtain ⟨u,t,-,st,-,-,keep⟩ := Relay23.service r (L:Time) (R:Time) sv ef a ha (R:Time)
    ⟨by rw [sh]; exact_mod_cast long,le_rfl⟩ listen
  intro n ln nr
  obtain ⟨mk,got⟩ := keep (n:Time) ⟨st.trans (by rw [sh]; exact_mod_cast ln),by exact_mod_cast nr⟩
  rw [ite_eq_left (show r.active = true from rfl)] at got
  obtain ⟨w,⟨lw,wn⟩,same⟩ := got
  have fn : ⌊(n:Time)⌋₊ = n := Nat.floor_natCast _
  have w0 : L ≤ ⌊w⌋₊ := Nat.le_floor lw
  have w1 : ⌊w⌋₊ ≤ n := by
    have := Nat.floor_mono wn
    rwa [Nat.floor_natCast] at this
  have here_ : r.site (Relay23.receiver r a) = x+a := by rw [rec_]; exact home
  have there : r.site (Relay23.orient r a) = x+a+(s.next.Q:ℤ)*dir (!k) := by
    have := spot_away (s:=s.next) x (!k) a ha
    rwa [Bool.not_not] at this
  refine ⟨?_,fun b => ?_,fun b => ?_⟩
  · change ((d.memo v 0 ⌊(n:Time)⌋₊ (r.site (Relay23.receiver r a))).latch.port (!k)).adj = true at mk
    rwa [fn,here_] at mk
  · have z := same false b
    change low (⌊(n:Time)⌋₊,r.site (Relay23.receiver r a)) (Slot.box (bay (!k) false) b) =
      low (⌊w⌋₊,r.site (Relay23.orient r a)) (Slot.box (originSlot k false) b) at z
    rw [fn,here_,there] at z
    exact z.trans (still_origin cl _ k b _ (by omega) (by omega))
  have z := same true b
  change aux (⌊(n:Time)⌋₊,r.site (Relay23.receiver r a)) (Slot.box (bay (!k) true) b) =
    aux (⌊w⌋₊,r.site (Relay23.orient r a)) (Slot.box (originSlot k true) b) at z
  rw [fn,here_,there] at z
  exact z.trans (still_origin ca _ k b _ (by omega) (by omega))

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
