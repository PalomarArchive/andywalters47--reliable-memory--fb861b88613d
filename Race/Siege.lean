module

public import Race.Hue

/-! §§14.12, 14.16, 21.11. A capture together with the very call that makes the
new cell, so that the whole state of the newborn is known, not only its core.
The newborn then asks for the next cell in the same direction. -/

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
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}

/-- The call from date u to date v takes the dormant cell y for the donor on side r. -/
structure Taking (j : Stage p δ) (y : ℤ) (r : Bool) (L : ℕ) (u v : Time) : Prop where
  empty : (sight j y u).center.2.kind = .latent
  held : Backed (sight j y u) r L
  call : Follows (sight j y u) (j.data y v)

def taken (j : Stage p δ) (y : ℤ) (r : Bool) (L : ℕ) (a b : Time) : Prop :=
  ∃ u v, a < u ∧ u < v ∧ v ≤ b ∧ Taking j y r L u v

theorem Taking.entry (h : Taking j y r L u v) : entry j y r u v :=
  ⟨h.empty,h.held.install h.call h.empty⟩

theorem taken.won (h : taken j y r L a b) : won j y r a b := by
  obtain ⟨u,v,k,l,m,n⟩ := h
  exact ⟨u,v,k,l,m,n.entry⟩

theorem taken.more (w : taken j y r L a b) (early : u ≤ a) (late : b ≤ v) : taken j y r L u v := by
  obtain ⟨q,s,k,l,m,n⟩ := w
  exact ⟨q,s,early.trans_lt k,l,m.trans late,n⟩

/-- A stand in which the conditions on the cell are asked only until it is taken. -/
structure Siege (j : Stage p δ) (y : ℤ) (r : Bool) (L : ℕ) (a b : Time) : Prop where
  span : a + (4+responseCalls:Time)*j.s.high ≤ b
  endAt : b ≤ byFinish p.plan j.n + 3*j.s.high
  heads : ∀ t ∈ Set.Icc a b, ¬taken j y r L a t → Heading j y r L t
  receive : ∀ t ∈ Set.Icc a b, ¬taken j y r L a t → Receiver j y r L t

namespace Siege
variable (w : Siege j y r L a b) (loc : LocalInput j.trial p.orbit j.n x j.w)
  (safe : inner p.plan j.n x y) (pitch : inner p.plan j.n x (donor j y r))

/-- Without a capture the siege is a stand. -/
theorem stand (w : Siege j y r L a b) (no : ¬taken j y r L a b) : Stand j y r L a b :=
  ⟨w.span,w.endAt,fun t ht => w.heads t ht fun k => no (k.more le_rfl ht.2),fun t ht _ => w.receive t ht fun k => no (k.more le_rfl ht.2)⟩

include w loc safe pitch
theorem ink (own : bold j y b) (there : bold j (donor j y r) b)
    (start : (j.data y a).core.val.color = (j.data (donor j y r) a).core.val.color)
    (no : ¬taken j y r L a b) (ht : t ∈ Set.Icc a b) :
    (j.data y t).core.val.color = (j.data (donor j y r) t).core.val.color := by
  have stop := ht.2.trans w.endAt
  have me := inkHeld loc safe ht.1 stop (fun z n q h => own z n q (h.trans ht.2))
    fun u hu => (w.receive u ⟨hu.1,hu.2.trans ht.2⟩ fun k => no (k.more le_rfl (hu.2.trans ht.2))).occupied
  have other := inkHeld loc pitch ht.1 stop (fun z n q h => there z n q (h.trans ht.2))
    fun u hu => Or.inl (w.heads u ⟨hu.1,hu.2.trans ht.2⟩ fun k => no (k.more le_rfl (hu.2.trans ht.2))).bids.1
  exact me.trans (start.trans other.symm)

theorem holds (own : bold j y b) (there : bold j (donor j y r) b)
    (start : (j.data y a).core.val.color = (j.data (donor j y r) a).core.val.color)
    (no : ¬taken j y r L a b) (from₀ : a+2*j.s.high ≤ t) (byThen : t ≤ b) :
    Backed (sight j y t) r L := by
  have here : t ∈ Set.Icc a b := ⟨le_self_add.trans from₀,byThen⟩
  have st := w.stand no
  have head := w.heads t here fun k => no (k.more le_rfl byThen)
  have recv := w.receive t here fun k => no (k.more le_rfl byThen)
  have col := w.ink loc safe pitch own there start no here
  obtain ⟨side,link⟩ := livePort_raw loc safe (byThen.trans w.endAt) head.live recv.on
  have meet := link ((p.fits_iff j.n recv.on head.on).mpr (Or.inr col))
  obtain ⟨wish,make⟩ := st.posts loc pitch from₀ byThen
  constructor
  · rw [side]; exact head.reserve
  · rw [side]; exact head.bids.1
  · rw [side]; exact head.strong
  · rw [side]; exact head.bit
  · rw [side]; exact head.bids.2.1
  · rw [side]; exact ⟨head.bids.2.2.2.2.1,head.bids.2.2.2.2.2.1⟩
  · exact meet
  · rw [side]; exact wish
  · rw [side]; exact make
  · rw [side]; exact head.clean
  · rw [side]; exact st.raised loc pitch from₀ byThen
  · rw [side]; exact col
  · rw [side]; exact recv.flank
  · intro u
    rcases Bool.eq_or_eq_not u r with rfl|rfl
    · rw [side]; exact .inr wish
    · rw [Bool.not_not]; exact recv.orders
  · intro g
    rw [side]
    exact recv.passive g

theorem reads (own : bold j y b) (there : bold j (donor j y r) b)
    (start : (j.data y a).core.val.color = (j.data (donor j y r) a).core.val.color)
    (no : ¬taken j y r L a b) (after : a+2*j.s.high ≤ t) (byThen : t+j.s.high ≤ b)
    (stamp : switch j.h y t) (on : j.present y t) :
    ∃ u v, t < u ∧ u < v ∧ v ≤ t+j.s.high ∧ switch j.h y v ∧
      (sight j y u).center.2 = j.data y t ∧ Backed (sight j y u) r L ∧
      Follows (sight j y u) (j.data y v) := by
  obtain ⟨v,next,up⟩ := nextAt (j:=j) on (dayGuard loc safe
    ((le_self_add.trans byThen).trans w.endAt))
  have byStop := up.trans byThen
  have paid := dayGuard loc safe (byStop.trans w.endAt)
  obtain ⟨u,lt,room,_,eq,act⟩ := Fourteen.observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next on paid
  change j.h y u = j.h y t at eq
  have h : u < v := (lt_add_of_pos_right _ (by
    have := j.M.P.pos
    positivity : 0 < j.M.P.lower/4)).trans_le room
  refine ⟨u,v,lt,h,up,next.2.1,?_,w.holds loc safe pitch own there start no
    (after.trans lt.le) (h.le.trans byStop),j.physical _ _ _ act⟩
  change (j.cell (j.h y u)).2 = (j.cell (j.h y t)).2
  rw [eq]

/-- A cell beside a standing home of any size is taken before the price is spent. -/
theorem takes (own : bold j y b) (there : bold j (donor j y r) b)
    (start : (j.data y a).core.val.color = (j.data (donor j y r) a).core.val.color) :
    taken j y r L a b := by
  by_contra no
  have recv (t : Time) (h : t ∈ Set.Icc a b) := w.receive t h fun k => no (k.more le_rfl h.2)
  have awake (t : Time) (after : a+2*j.s.high ≤ t) (byThen : t+j.s.high ≤ b)
      (stamp : switch j.h y t) (old : (j.data y t).kind = .latent) : False := by
    obtain ⟨u,v,lt,h,up,_,eq,back,act⟩ := w.reads loc safe pitch own there start no after byThen stamp
      ((p.present _ _).mpr (old.trans_ne (by decide : Kind.latent ≠ .vac)))
    exact no ⟨u,v,(le_self_add.trans after).trans_lt lt,h,up.trans byThen,by rw [eq,old],back,act⟩
  have press : ∀ fuel : ℕ, ∀ t, a+2*j.s.high ≤ t → t+(fuel+1:ℕ)*j.s.high ≤ b → switch j.h y t →
      (j.data y t).kind = .germ → Fourteen.left (j.data y t).death ≤ fuel → False := by
    intro fuel
    induction fuel with
    | zero =>
      intro t _ _ _ _ left
      have := (Fourteen.range (j.data y t).death (by decide)).1
      omega
    | succ n ih =>
      intro t after byThen stamp old left
      rw [Nat.cast_succ,add_mul,one_mul,add_comm (((n+1:ℕ):Time)*j.s.high),←add_assoc] at byThen
      have on : j.present y t := (p.present _ _).mpr (old.trans_ne (by decide : Kind.germ ≠ .vac))
      obtain ⟨u,v,lt,h,up,swi,eq,leg,act⟩ := w.reads loc safe pitch own there start no after
        (le_self_add.trans byThen) stamp on
      have k : (sight j y u).center.2.kind = .germ := by rw [eq,old]
      have advance : v+(n+1:ℕ)*j.s.high ≤ b := (add_le_add_left up _).trans byThen
      have later := after.trans (lt.trans h).le
      have c := leg.death act k
      rw [eq] at c
      cases g : Fourteen.next (j.data y t).death with
      | none =>
        rw [g] at c
        refine awake v later (le_trans ?_ advance) swi c
        rw [Nat.cast_succ,add_mul,one_mul]
        exact add_le_add_right le_add_self _
      | some d =>
        rw [g] at c
        have drop := Fourteen.drops _ (by decide) g
        exact ih v later advance swi c.1 (by rw [c.2];omega)
  have sum : a+(4+responseCalls:Time)*j.s.high = a+2*j.s.high+j.s.high+j.s.high+responseCalls*j.s.high := by ring
  have room := sum.symm.trans_le w.span
  have r₃ : a+2*j.s.high+j.s.high ≤ b := (le_self_add.trans le_self_add).trans room
  have r₂ : a+2*j.s.high ≤ b := le_self_add.trans r₃
  obtain ⟨s,next,up⟩ := nextAt (j:=j) (recv _ ⟨le_self_add,r₂⟩).on (dayGuard loc safe (r₂.trans w.endAt))
  have after : a+2*j.s.high ≤ s := next.1.le
  have byS : s ≤ b := up.trans r₃
  have span : s+responseCalls*j.s.high ≤ b := (add_le_add_left (up.trans le_self_add) _).trans room
  rcases (recv s ⟨le_self_add.trans after,byS⟩).occupied with old|old
  · exact press (2*p₁+1) s after span next.2.1 old (Fourteen.range _ (by decide)).2
  · refine awake s after ((add_le_add_right ?_ s).trans span) next.2.1 old
    exact le_mul_of_one_le_left' (by norm_num [responseCalls,p₁,p₀])

end Siege

/-- The newborn, with its whole state. -/
theorem Taking.born (h : Taking j y r L u v) :
    let d := ((sight j y u).side r).2
    let k := (j.data y v).sprout
    k.kind = .germ ∧ d.core.val.addr.val = k.addr.val + sign r ∧
      k.age.val = d.core.val.age.val ∧ k.size.val = d.core.val.size.val ∧
      k.stageStart.val = d.core.val.stageStart.val ∧ k.stageEnd.val = d.core.val.stageEnd.val ∧
      k.dominant = d.core.val.dominant ∧ k.color = d.core.val.color ∧
      k.dir = decide (center j.s ≤ k.addr.val) := by
  obtain ⟨addr,pos,_,core,_⟩ := h.held.install h.call h.empty
  have kind : (j.data y v).kind = .germ := by
    change (j.data y v).core.val.kind = _
    rw [core]; rfl
  have on : (j.data y v).kind ≠ .vac := by rw [kind];decide
  have dead : ¬(sight j y u).center.2.kind.live := by rw [h.empty];decide
  refine ⟨kind,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change _ = (j.data y v).core.val.addr.val + sign r
    rw [core]; exact pos
  · change (j.data y v).core.val.age.val = _; rw [core]; rfl
  · change (j.data y v).core.val.size.val = _; rw [core]; rfl
  · change (j.data y v).core.val.stageStart.val = _; rw [core]; rfl
  · change (j.data y v).core.val.stageEnd.val = _; rw [core]; rfl
  · change (j.data y v).core.val.dominant = _; rw [core]; rfl
  · change (j.data y v).core.val.color = _; rw [core]; rfl
  · obtain ⟨q,eq⟩ := h.call.on on
    have out : (change (sight j y u)).kind = .germ := h.call.kind.symm.trans kind
    have idle : ¬Control.continuing (sight j y u) (change (sight j y u)) := fun k => dead k.1
    have same (e : D j.s) : (put e q).dir = e.dir ∧ (put e q).core = e.core := by
      unfold put; split <;> exact ⟨rfl,rfl⟩
    change (j.data y v).dir = decide (center j.s ≤ (j.data y v).core.val.addr.val)
    rw [eq,(same _).1,(same _).2]
    unfold Control.assembled
    dsimp only
    rw [ite_eq_right idle,ite_eq_left out]
    rfl

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Siege.takes
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Taking.born
