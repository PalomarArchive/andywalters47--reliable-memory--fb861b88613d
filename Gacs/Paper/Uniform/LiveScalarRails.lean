module

public import Gacs.Paper.Uniform.LiveScalarPasses
public import Gacs.Paper.Uniform.LiveFinalLeg

/-! §§19.7, 19.11. The protected narrow arm with the real header
encoder, on both boxes of Hold, of the marked copy, of the three vote
banks and of the three check banks, and on the low draw, buffer and
result. Every row of the arm except the encode row is the systematic
one; the encode row is silent away from its own vote bank. Two
invariants follow a clean site through the window. The Refresh jobs
before the window leave both boxes of Hold alone. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section

open Pulse Pulse.BusRun

namespace Rails

/-- Both boxes of Hold, marked, votes and checks; the low draw, buffer and result. -/
def banked (k : ℕ) : Prop :=
  k = 8 ∨ k = 9 ∨ k = 108 ∨ k = 109 ∨ k = 110 ∨ k = 58 ∨ k = 50 ∨
    k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
    k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43

def pairF : Thread → Thread := fun x k =>
  if k = 58 then x 110 else if k = 108 then x 8 else if k = 109 then x 9 else x k
def loadF : Thread → Thread := fun x k => if k = 50 then x 58 else x k
def gateF : Thread → Thread := fun x k => if k = 50 then false else x k
def tallyF : Thread → Thread := fun x k =>
  if k = 38 then x 108 ^^ x 10 else if k = 39 then x 109 ^^ x 11
  else if k = 40 then x 108 ^^ x 12 else if k = 41 then x 109 ^^ x 13
  else if k = 42 then x 108 ^^ x 14 else if k = 43 then x 109 ^^ x 15 else x k
def installF : Thread → Thread := fun x k =>
  if k = 10 then x 38 else if k = 11 then x 39 else if k = 12 then x 40
  else if k = 13 then x 41 else if k = 14 then x 42 else if k = 15 then x 43 else x k

/-- One age of a pass. The encode ages are the identity here: the vote
bank being printed is excluded where this is used. -/
def passFlow (v : Visit) (last n : ℕ) : Thread → Thread :=
  if n < v.gap then id
  else if n < Protection.startArgs v then pairF
  else if n < Protection.readStart v then id
  else if n < Protection.gateStart v then loadF
  else if n < Protection.afterRead v then
    if v.addr.toNat = last then id else gateF
  else id

def lateF (v : Visit) (t : ℕ) : Thread → Thread :=
  if t + 2*v.s.Q < Protection.cut v then id
  else if t + v.s.Q < Protection.cut v then tallyF
  else installF

theorem decodeRow (s : Level) (a : ℤ) (t : ℕ) (A B : Track) :
    (Syntax.program ⟨s,a,t,.complement,true,A,B⟩).narrow =
      (wires ⟨s,a,t,.complement,true,A,B⟩).narrow := by
  change Syntax.narrow (Need.mk s a t .complement true A B) = _
  rw [Syntax.narrow,ite_eq_left (.inl (show (Need.mk s a t .complement true A B).decode = true
    from rfl))]

variable (I : Ten.Input View) (shown : Bool → Bool) (v : Visit) (last : ℕ)

theorem early {r n : ℕ} (e : n < Protection.afterRead v) :
    Protection.passWire last Syntax.program v r n = Protection.passWire last wires v r n := by
  unfold Protection.passWire
  rw [decodeRow]
  split_ifs <;> rfl

theorem wiresActs (r n : ℕ) (e : n < Protection.afterRead v) {k : ℕ} (h : banked k) :
    weave I (Live.visible (Protection.passWire last wires v r n) shown) k =
      passFlow v last n I.center.old.narrow k := by
  unfold Protection.passWire passFlow
  split_ifs <;>
    (rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rfl)

theorem storedOf {k : ℕ} (h : banked k) : Ribbon.stored k = true := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide

theorem clearWeave {o : Orders} {k : ℕ} (c : clearAt o k) (e : Ribbon.stored k = true) :
    weave I (Live.visible o shown) k = I.center.old.narrow k := by
  obtain ⟨put,move,act⟩ := c
  simp [weave,Live.visible,put,move,act,e,screen,actBit]

theorem encodeClear {d : ℕ} (ok : Height.Scale v.s.plan d) (pitch : v.addr.toNat < v.s.Q)
    {r : ℕ} (hr : r < 3) (z : ℕ) {k : ℕ} (h : banked k)
    (f : k ≠ 10+2*r ∧ k ≠ 11+2*r) :
    clearAt (Syntax.program ⟨v.s,v.addr,z,.complement,false,whole resultSlot,
      whole (Slot.vote r)⟩).narrow k := by
  have away : Warp.away k (Slot.vote r) := by
    have f1 := f.1
    have f2 := f.2
    interval_cases r <;>
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd rfl f1 | exact absurd rfl f2 | (unfold Warp.away; decide)
  have dst : Slot.vote r < 30 := by unfold Slot.vote; omega
  exact (Warp.headers (Need.mk v.s v.addr z .complement false (whole resultSlot)
    (whole (Slot.vote r))) ok pitch (Or.inl rfl) rfl (Or.inl dst) away).2

theorem passActs {d : ℕ} (ok : Height.Scale v.s.plan d) (pitch : v.addr.toNat < v.s.Q)
    {r : ℕ} (hr : r < 3) (n : ℕ) {k : ℕ} (h : banked k)
    (f : Protection.afterRead v ≤ n → k ≠ 10+2*r ∧ k ≠ 11+2*r) :
    weave I (Live.visible (Protection.passWire last Syntax.program v r n) shown) k =
      passFlow v last n I.center.old.narrow k := by
  by_cases e : n < Protection.afterRead v
  · rw [early v last e]
    exact wiresActs I shown v last r n e h
  have z := Proc.sizes v
  have h1 : ¬n < v.gap := by omega
  have h2 : ¬n < Protection.startArgs v := by omega
  have h3 : ¬n < Protection.readStart v := by omega
  have h4 : ¬n < Protection.gateStart v := by omega
  rw [Protection.passWire,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,
    ite_eq_right e,passFlow,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,
    ite_eq_right e]
  exact clearWeave I shown (encodeClear v ok pitch hr _ h (f (by omega))) (storedOf h)

/-- One call inside the window, on the banked bits. -/
def stepped (v : Visit) (last t : ℕ) (x y : Thread) : Prop :=
  (∀ q n, q < 3 → n < v.passCost → v.passCost*q+n = t → ∀ k, banked k →
    (Protection.afterRead v ≤ n → k ≠ 10+2*q ∧ k ≠ 11+2*q) →
      y k = passFlow v last n x k) ∧
  (¬t < 3*v.passCost → ∀ k, banked k → y k = lateF v t x k)

theorem acts {d : ℕ} (ok : Height.Scale v.s.plan d) (pitch : v.addr.toNat < v.s.Q) (t : ℕ) :
    stepped v last t I.center.old.narrow
      (weave I (Live.visible (Protection.branch last Syntax.program v t) shown)) := by
  constructor
  · intro q n hq hn hd k hk side
    subst hd
    have a : v.passCost*q+n < 3*v.passCost := by interval_cases q <;> omega
    have hp : 0 < v.passCost := by omega
    have dv : (v.passCost*q+n)/v.passCost = q := by
      rw [Nat.mul_add_div hp,Nat.div_eq_of_lt hn,Nat.add_zero]
    have rm : (v.passCost*q+n)%v.passCost = n := by
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hn]
    rw [Protection.branch,ite_eq_left a,Protection.pass,dv,rm]
    exact passActs I shown v last ok pitch hq n hk side
  · intro a k hk
    rw [Protection.branch,ite_eq_right a]
    unfold lateF
    split_ifs <;>
      (rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rfl)


section flows
variable (n t c : ℕ) (x : Thread)

theorem passSame {k : ℕ} (h : k = 8 ∨ k = 9 ∨ k = 110 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
    k = 13 ∨ k = 14 ∨ k = 15) : passFlow v last n x k = x k := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold passFlow <;> split_ifs <;> rfl

theorem passMarked (hc : c ≤ 1) : passFlow v last n x (108+c) =
    if v.gap ≤ n ∧ n < Protection.startArgs v then x (8+c) else x (108+c) := by
  have z := Proc.sizes v
  interval_cases c <;> unfold passFlow <;> split_ifs <;> first | rfl | (exfalso; omega)

theorem passBuffer : passFlow v last n x 58 =
    if v.gap ≤ n ∧ n < Protection.startArgs v then x 110 else x 58 := by
  have z := Proc.sizes v
  unfold passFlow
  split_ifs <;> first | rfl | (exfalso; omega)

theorem passResult : passFlow v last n x 50 =
    if Protection.readStart v ≤ n ∧ n < Protection.gateStart v then x 58
    else if (Protection.gateStart v ≤ n ∧ n < Protection.afterRead v) ∧
      v.addr.toNat ≠ last then false
    else x 50 := by
  have z := Proc.sizes v
  unfold passFlow
  split_ifs <;> first | rfl | (exfalso; omega)


theorem lateSame {k : ℕ} (h : k = 8 ∨ k = 9 ∨ k = 110 ∨ k = 108 ∨ k = 109 ∨ k = 58 ∨ k = 50) :
    lateF v t x k = x k := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold lateF <;> split_ifs <;> rfl

theorem lateCheck (hc : c ≤ 1) (r : ℕ) (hr : r < 3) : lateF v t x (38+2*r+c) =
    if ¬(t + 2*v.s.Q < Protection.cut v) ∧ t + v.s.Q < Protection.cut v
      then x (108+c) ^^ x (10+2*r+c) else x (38+2*r+c) := by
  interval_cases c <;> interval_cases r <;> unfold lateF <;> split_ifs <;>
    first | rfl | (exfalso; omega)

theorem lateVote (hc : c ≤ 1) (r : ℕ) (hr : r < 3) : lateF v t x (10+2*r+c) =
    if ¬(t + v.s.Q < Protection.cut v) then x (38+2*r+c) else x (10+2*r+c) := by
  interval_cases c <;> interval_cases r <;> unfold lateF <;> split_ifs <;>
    first | rfl | (exfalso; omega)


end flows

variable {v} {last} {x y : Thread} {t t' : ℕ}

/-- The low source of a clean site inside the window. `e` is the draw bit. -/
structure Fed (v : Visit) (e : Bool) (t : ℕ) (x : Thread) : Prop where
  draw : x 110 = e
  buffer : v.gap < t → x 58 = e
  loaded : Protection.readStart v < t → x 50 = e

theorem Fed.start {e : Bool} (d : x 110 = e) : Fed v e 0 x :=
  ⟨d,fun m => absurd m (Nat.not_lt_zero _),fun m => absurd m (Nat.not_lt_zero _)⟩

theorem Fed.advance {e : Bool} (st : Fed v e t x) (off : v.addr.toNat ≠ last → e = false)
    (f : stepped v last t x y) (l : t ≤ t') (r : t' ≤ t+1) : Fed v e t' y := by
  have z := Proc.sizes v
  by_cases a : t < 3*v.passCost
  · have hp : 0 < v.passCost := by omega
    have hq : t/v.passCost < 3 := (Nat.div_lt_iff_lt_mul hp).2 a
    have hn : t%v.passCost < v.passCost := Nat.mod_lt _ hp
    have hd : v.passCost*(t/v.passCost)+t%v.passCost = t := Nat.div_add_mod _ _
    generalize t/v.passCost = q at hq hd
    generalize t%v.passCost = n at hn hd
    have g := f.1 q n hq hn hd
    refine ⟨?_,?_,?_⟩
    · exact (g 110 (by unfold banked; omega) (fun _ => by omega)).trans
        ((passSame v last n x (by omega)).trans st.draw)
    · intro m
      rw [g 58 (by unfold banked; omega) (fun _ => by omega),passBuffer v last n x]
      by_cases h : v.gap ≤ n ∧ n < Protection.startArgs v
      · rw [ite_eq_left h]
        exact st.draw
      rw [ite_eq_right h]
      exact st.buffer (by interval_cases q <;> omega)
    · intro m
      rw [g 50 (by unfold banked; omega) (fun _ => by omega),passResult v last n x]
      by_cases h : Protection.readStart v ≤ n ∧ n < Protection.gateStart v
      · rw [ite_eq_left h]
        exact st.buffer (by interval_cases q <;> omega)
      rw [ite_eq_right h]
      by_cases h' : (Protection.gateStart v ≤ n ∧ n < Protection.afterRead v) ∧
          v.addr.toNat ≠ last
      · rw [ite_eq_left h']
        exact (off h'.2).symm
      rw [ite_eq_right h']
      exact st.loaded (by interval_cases q <;> omega)
  · have g := f.2 a
    refine ⟨?_,?_,?_⟩
    · exact (g 110 (by unfold banked; omega)).trans
        ((lateSame v t x (by omega)).trans st.draw)
    · intro _
      exact (g 58 (by unfold banked; omega)).trans
        ((lateSame v t x (by omega)).trans (st.buffer (by omega)))
    · intro _
      exact (g 50 (by unfold banked; omega)).trans
        ((lateSame v t x (by omega)).trans (st.loaded (by omega)))

/-- One box of a clean site inside the window. `c` is 0 for the low box and
1 for the high box, `hb` the Hold bit and `w r` the bit printed by pass `r`. -/
structure Boxed (v : Visit) (c : ℕ) (hb : Bool) (w : ℕ → Bool) (t : ℕ) (x : Thread) : Prop where
  hold : x (8+c) = hb
  marked : 2*v.passCost + v.gap < t → x (108+c) = hb
  printed : ∀ r < 3, (r+1)*v.passCost ≤ t → t + v.s.Q < Protection.cut v →
    x (10+2*r+c) = w r
  checked : ∀ r < 3, Protection.cut v < t + 2*v.s.Q → x (38+2*r+c) = (hb ^^ w r)
  stored : ∀ r < 3, Protection.cut v < t + v.s.Q → x (10+2*r+c) = (hb ^^ w r)

theorem Boxed.start {c : ℕ} {hb : Bool} {w : ℕ → Bool} (h : x (8+c) = hb) :
    Boxed v c hb w 0 x := by
  have z := Proc.sizes v
  refine ⟨h,?_,?_,?_,?_⟩
  · intro m; omega
  · intro r hr m _; interval_cases r <;> omega
  · intro r _ m; omega
  · intro r _ m; omega

theorem Boxed.advance {c : ℕ} {hb : Bool} {w : ℕ → Bool} (st : Boxed v c hb w t x)
    (hc : c ≤ 1) (f : stepped v last t x y) (l : t ≤ t') (r : t' ≤ t+1)
    (fresh : ∀ j < 3, t < (j+1)*v.passCost → (j+1)*v.passCost ≤ t' → y (10+2*j+c) = w j) :
    Boxed v c hb w t' y := by
  have z := Proc.sizes v
  by_cases a : t < 3*v.passCost
  · have hp : 0 < v.passCost := by omega
    have hq : t/v.passCost < 3 := (Nat.div_lt_iff_lt_mul hp).2 a
    have hn : t%v.passCost < v.passCost := Nat.mod_lt _ hp
    have hd : v.passCost*(t/v.passCost)+t%v.passCost = t := Nat.div_add_mod _ _
    generalize t/v.passCost = q at hq hd
    generalize t%v.passCost = n at hn hd
    have g := f.1 q n hq hn hd
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact (g (8+c) (by unfold banked; omega) (fun _ => by omega)).trans
        ((passSame v last n x (by omega)).trans st.hold)
    · intro m
      rw [g (108+c) (by unfold banked; omega) (fun _ => by omega),passMarked v last n c x hc]
      by_cases h : v.gap ≤ n ∧ n < Protection.startArgs v
      · rw [ite_eq_left h]
        exact st.hold
      rw [ite_eq_right h]
      exact st.marked (by interval_cases q <;> omega)
    · intro j hj m cc
      by_cases fr : t < (j+1)*v.passCost
      · exact fresh j hj fr m
      have side : Protection.afterRead v ≤ n → 10+2*j+c ≠ 10+2*q ∧ 10+2*j+c ≠ 11+2*q := by
        intro _
        interval_cases q <;> interval_cases j <;> omega
      rw [g (10+2*j+c) (by unfold banked; omega) side]
      exact (passSame v last n x (by omega)).trans
        (st.printed j hj (by omega) (by omega))
    · intro j _ m
      omega
    · intro j _ m
      omega
  · have g := f.2 a
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact (g (8+c) (by unfold banked; omega)).trans
        ((lateSame v t x (by omega)).trans st.hold)
    · intro _
      exact (g (108+c) (by unfold banked; omega)).trans
        ((lateSame v t x (by omega)).trans (st.marked (by omega)))
    · intro j hj m cc
      rw [g (10+2*j+c) (by unfold banked; omega),lateVote v t c x hc j hj,
        ite_eq_right (fun h => h (by omega))]
      exact st.printed j hj (by interval_cases j <;> omega) (by omega)
    · intro j hj m
      rw [g (38+2*j+c) (by unfold banked; omega),lateCheck v t c x hc j hj]
      by_cases h : ¬(t + 2*v.s.Q < Protection.cut v) ∧ t + v.s.Q < Protection.cut v
      · rw [ite_eq_left h,st.marked (by omega),
          st.printed j hj (by interval_cases j <;> omega) h.2]
      rw [ite_eq_right h]
      exact st.checked j hj (by omega)
    · intro j hj m
      rw [g (10+2*j+c) (by unfold banked; omega),lateVote v t c x hc j hj]
      by_cases h : ¬(t + v.s.Q < Protection.cut v)
      · rw [ite_eq_left h]
        exact st.checked j hj (by omega)
      rw [ite_eq_right h]
      exact st.stored j hj (by omega)

/-- A job that leaves bit `k` of a shared slot alone, for every mail order idle there. -/
def Still (q : Task) (k : ℕ) : Prop :=
  ∀ advance s (z : Ten.Input View) (o : Orders) (u : Bool → Bool),
    Proc.action o k = Mail.idle → Proc.run q advance s z o u k = z.center.old.narrow k

theorem still {q : Task} {k : ℕ} (st : Ribbon.stored k = true) (sh : sharedSlot k = true)
    (legs : Proc.avoids q.leg k) (old : ∀ o, Proc.action (q.assign o) k = Proc.action o k)
    (bulk : bulkOnly q.pending) : Still q k := by
  intro advance s b o u ho
  have rest : Proc.action (Proc.base q advance s b o) k = Mail.idle :=
    (Proc.courier (q.assign o) s b _ advance legs).trans ((old o).trans ho)
  have l : (mirror (Proc.base q advance s b o)).move k = none := by
    change (if sharedSlot k then (Proc.base q advance s b o).move k else none) = none
    rw [ite_eq_left sh]
    exact congrArg Prod.fst rest
  have r : (mirror (Proc.base q advance s b o)).action k = .keep := by
    change (if sharedSlot k then (Proc.base q advance s b o).action k else .keep) = .keep
    rw [ite_eq_left sh]
    exact congrArg Prod.snd rest
  have pause : weave b (Live.visible (Live.merge (mirror (Proc.base q advance s b o)) {}) u) k =
      b.center.old.narrow k := by
    simp [weave,Live.visible,Live.merge,l,r,st,actBit,screen]
    intro _; rfl
  unfold Proc.run
  cases e : q.pending with
  | none => exact pause
  | some n =>
    rw [e] at bulk
    obtain ⟨j,x⟩ := bulk
    simp only [narrowRow,Option.map_some,Option.getD_some,scalarJob,x]
    exact pause

theorem noLeg (k : ℕ) : Proc.avoids none k := by intro _ h; cases h

variable (b : Bool)

theorem holdShared : Ribbon.stored (Slot.box Slot.hold b) = true ∧
    sharedSlot (Slot.box Slot.hold b) = true := by
  cases b <;> exact ⟨by decide,by decide⟩

theorem restStill : Still blank (Slot.box Slot.hold b) :=
  still (holdShared b).1 (holdShared b).2 (noLeg _) (fun _ => rfl) trivial

theorem travelStill {l : Option Leg} (h : Proc.avoids l (Slot.box Slot.hold b)) :
    Still (Live.copy l) (Slot.box Slot.hold b) :=
  still (holdShared b).1 (holdShared b).2 h (fun _ => rfl) trivial

theorem chosenElse (dst a₀ a₁ a₂ : ℕ) (h : dst ≠ Slot.hold) :
    Still (assign fun o => o.majority dst a₀ a₁ a₂) (Slot.box Slot.hold b) := by
  refine still (holdShared b).1 (holdShared b).2 (noLeg _) ?_ trivial
  intro o
  have h' : dst ≠ 4 := h
  have n1 : Slot.box Slot.hold b ≠ Slot.box dst false := by
    cases b <;> simp only [Slot.box,Slot.hold,Bool.toNat_true,Bool.toNat_false] <;> omega
  have n2 : Slot.box Slot.hold b ≠ Slot.box dst true := by
    cases b <;> simp only [Slot.box,Slot.hold,Bool.toNat_true,Bool.toNat_false] <;> omega
  simp only [Proc.action,Live.assign,Orders.majority,Orders.act,ite_eq_right n1,ite_eq_right n2]

theorem singleOff (s : Level) (a c x y n t : ℕ)
    (e : Place.bank c ≠ .bank (Slot.box Slot.hold b)) :
    Proc.avoids (transferOne s a c x y n t) (Slot.box Slot.hold b) :=
  TailRails.guarded b _ _ _ e

theorem doubleOff (s : Level) (a c x y n t : ℕ) (l : c ≠ Slot.hold) :
    Proc.avoids (transferPair s a c x y n t) (Slot.box Slot.hold b) :=
  singleOff b _ _ _ _ _ _ _ (TailRails.off b l _)

variable (v) (i k : ℕ)

theorem firstStill : Still (v.putFirst k) (Slot.box Slot.hold b) := by
  rw [Visit.putFirst]
  split
  · exact travelStill b (doubleOff b _ _ _ _ _ _ _ (by decide))
  exact travelStill b (TailRails.spreadSafe b _ _ _ _ _ _ (by decide))

theorem getStill : Still (v.nextSlice i k) (Slot.box Slot.hold b) := by
  unfold Visit.nextSlice
  split
  · exact travelStill b (TailRails.spreadSafe b _ _ _ _ _ _ (by decide))
  split
  · exact travelStill b (doubleOff b _ _ _ _ _ _ _ (by decide))
  exact restStill b

theorem slideStill : Still (v.slide i k) (Slot.box Slot.hold b) := by
  unfold Visit.slide
  split
  · exact restStill b
  apply travelStill
  apply doubleOff
  change 22+k/(40*v.s.Q) ≠ 4
  generalize k/(40*v.s.Q) = u
  omega

theorem sliceStill (update : Bool) (r : ℕ) :
    Still (v.slice update r k) (Slot.box Slot.hold b) := by
  unfold Visit.slice
  dsimp only
  split_ifs <;> exact restStill b

theorem packetStill (update : Bool) :
    Still (v.onePacket update i k) (Slot.box Slot.hold b) := by
  unfold Visit.onePacket
  dsimp only
  split
  · split
    · exact getStill v b i k
    exact travelStill b (TailRails.spreadSafe b _ _ _ _ _ _ (by decide))
  split
  · apply sliceStill
  split
  · apply chosenElse
    split <;> decide
  split
  · apply travelStill
    apply TailRails.spreadSafe
    split <;> decide
  split
  · apply slideStill
  exact restStill b

/-- Refresh and Update leave both boxes of Hold alone. -/
theorem repairStill (update : Bool) : Still (v.repair update k) (Slot.box Slot.hold b) := by
  unfold Visit.repair
  dsimp only
  split
  · split
    · apply firstStill
    exact restStill b
  split
  · exact restStill b
  apply packetStill

end Rails

end
end Gacs.Paper.Uniform.Live.Parity.Scalar
