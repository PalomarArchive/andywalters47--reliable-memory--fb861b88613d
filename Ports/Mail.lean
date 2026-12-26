module

public import Ports.Groups

/-! CLAUDE_1, 24 December 2026. §§8, 18-21. **The field from single samples.** What remains to be shown about the mail speaks of one
sample at a time: an open cell holds, at the end of a sample, what one steady colony showed during it, or nothing if nobody sent.
Which samples are kept, and that some group is, follows from the receiver's own rule for one call. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b c i m n : ℕ} {d s t v₀ : Time} {k : Bool} {o : ℤ}
variable {P T : ℕ → Time} {L H : ℕ → ℕ → Time} {lost : Finset (ℕ × ℕ)}

/-- A cell whose registers can be trusted at the end of a sample: its column lives through, or no strike is near. -/
def Trusted (e : j.Task) (q : Six.Schedule (completed e).window) (i : ℕ) (a b : Time) : Prop :=
  Duet.Any.Column (completed e).window q i ∨ ∃ s, s+3000*j.s.high ≤ a ∧ ¬risk (completed e).window s b

/-- **What the mail owes**: single samples, up to five of all 512 excepted, and only while the cell listens. -/
structure Posted (e : j.Task) (q : Six.Schedule (completed e).window) (L H : ℕ → ℕ → Time) (lost : Finset (ℕ × ℕ)) : Prop where
  few : lost.card ≤ 5
  served : ∀ b < 32, ∀ m < 16, (b,m) ∉ lost → Deposit.Quiet e (L b) (H b) m → ∀ i < j.s.Q, Trusted e q i (L b m) (H b m) →
    listens e i (H b m) → ∀ k o, Ten.nearSide j.s.next.B e.x k o → (∀ t ∈ Set.Icc (L b m) (H b m), Thrust.Ready j o t) →
      (∀ lane, ∃ t ∈ Set.Icc (L b m) (H b m), Post.digit j e.x i (H b m) k lane =
        Serving.plane j o t i (Slot.box Slot.util lane)) ∧
      ((Post.memory j e.x i (H b m)).latch.port k).adj = Deposit.flush e k o (L b m)
  blank : ∀ b < 32, ∀ m < 16, (b,m) ∉ lost → Deposit.Quiet e (L b) (H b) m → ∀ i < j.s.Q, Trusted e q i (L b m) (H b m) →
    listens e i (H b m) → ∀ k,
      (∀ t ∈ Set.Icc (L b m) (H b m), ∀ o, Ten.nearSide j.s.next.B e.x k o → ¬Thrust.Speaks j o t) →
      (∀ lane, Post.digit j e.x i (H b m) k lane = false) ∧ ((Post.memory j e.x i (H b m)).latch.port k).adj = false

/-- The mail delivers single samples, on the dates of the timetable. -/
def Mail (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) : Prop :=
  ∀ (e : j.Task) (init : j.startBirth), Twenty.guarded j.r j.h e.x e.a true → Gated.Near e →
    (∃ t, smudge j.s j.L j.h e.x e.a t) → ∀ P T L H, Plan e (itinerary e GTargets.relight_bound init) P T L H →
      ∃ lost, Posted e (itinerary e GTargets.relight_bound init) L H lost

/-- A ready colony that is not rechecking shows the same lanes from the first sample to the vote. -/
theorem Plan.steady (p : Plan e q P T L H) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (on : b < 32) (ed : e.u ≤ d) (dP : d+100000000*j.s.high ≤ P b)
    (off : T b+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d) (quiet : ∀ x, around e x → ∀ t ∈ Set.Icc (P b) (T b), guard j.M j.h x t true)
    (none : ∀ h, Legal.bank h = Slot.util → ¬Rechecked e P T L k h b) (side : Ten.nearSide j.s.next.B e.x k o)
    (ready : ∀ t ∈ Set.Icc (P b) (T b), Thrust.Ready j o t) (hi : i < j.s.Q) (ht : t ∈ Set.Icc (L b 0) (T b)) (lane : Bool) :
    Serving.plane j o t i (Slot.box Slot.util lane) = Serving.plane j o (L b 0) i (Slot.box Slot.util lane) := by
  obtain ⟨x1,x2,x3⟩ := p.order on
  have settle := p.settle on
  have two : P b+2*j.s.high ≤ T b := ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans settle).trans x2
  have body := Thrust.ready_strip (Thrust.calm_of near hit k o d (T b) side ed (Thrust.soon_open init (p.soon on init wide)).2.le off)
    ((add_le_add_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:Time) ≤ 100000000 by norm_num) (zero_le (a:=j.s.high))) _).trans dP)
    two le_rfl ready
  have late : EarlyStrip.margin j (P b) ≤ L b 0 := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans settle
  have inP (r) (hr : r ∈ Set.Icc (L b 0) t) : r ∈ Set.Icc (P b) (T b) := ⟨x1.trans hr.1,hr.2.trans ht.2⟩
  have cover : around e (point j o i) := by
    have w : (j.s.next.B:ℤ) = j.s.B*j.s.Q := by
      have h : j.s.next.B = j.s.B*j.s.Q := (limits j.s).1.trans (Nat.mul_comm _ _)
      rw [h]; push_cast; rfl
    have a : (i:ℤ)*j.s.B ≤ j.s.B*j.s.Q := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) (Int.natCast_nonneg _)
    have a0 : (0:ℤ) ≤ (i:ℤ)*j.s.B := by positivity
    have pt : point j o i = o+(i:ℤ)*j.s.B := rfl
    refine around_of ?_ ?_ <;> rw [pt] <;>
      cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side <;> omega
  have margin := (Thrust.shares j).2.2.2
  have big := (slot_sizes j).2.1
  refine Duet.Any.lanes_stay hi ht.1 (fun r hr => (ready r (inP r hr)).1) (fun r hr => quiet _ cover r (inP r hr))
    (fun r hr s hs rs => body.monotone hi (late.trans hr.1) rs (inP s hs).2) (fun r hr => ?_)
    (fun r hr bad => ?_) lane
  · have x := (ready r (inP r hr)).2 i hi
    simp only [Uniform.Live.safe,decide_eq_true_eq] at x
    have y := x.2
    change heightAt j o i r+_ ≤ _ at y
    omega
  obtain ⟨h,eq,lo,up⟩ := bad
  exact none h eq ⟨o,side,ready,i,hi,r,⟨hr.1,hr.2.trans ht.2⟩,lo,up⟩

/-- **The samples of a good group are equal.** -/
theorem Posted.equal (M : Posted e q L H lost) (p : Plan e q P T L H) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (on : b < 32) (ed : e.u ≤ d) (dP : d+100000000*j.s.high ≤ P b)
    (off : T b+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d) (quiet : ∀ x, around e x → ∀ t ∈ Set.Icc (P b) (T b), guard j.M j.h x t true)
    (none : ∀ k h, Legal.bank h = Slot.util → ¬Rechecked e P T L k h b) (sound : ∀ k, Thrust.Sound e k P T b)
    (free : ∀ m, (b,m) ∉ lost) (hi : i < j.s.Q) (open' : ∀ m < 16, listens e i (H b m)) :
    ∀ m < 16, ∀ r < 6, held e i (H b m) r = held e i (H b 0) r := by
  intro m hm
  obtain ⟨x1,x2,x3⟩ := p.order on
  have risk' := no_risk hit dP off
  have part (m) (hm : m < 16) := p.inside on hm
  have sub (m) (hm : m < 16) (t) (ht : t ∈ Set.Icc (L b m) (H b m)) : t ∈ Set.Icc (L b 0) (T b) :=
    ⟨(part m hm).1.trans ht.1,ht.2.trans (part m hm).2.2⟩
  have sub' (m) (hm : m < 16) (t) (ht : t ∈ Set.Icc (L b m) (H b m)) : t ∈ Set.Icc (P b) (T b) :=
    ⟨x1.trans (sub m hm t ht).1,(sub m hm t ht).2⟩
  have still (m) (hm : m < 16) : Deposit.Quiet e (L b) (H b) m := fun x hx t ht => quiet x hx t (sub' m hm t ht)
  have trust (m) (hm : m < 16) : Trusted e q i (L b m) (H b m) :=
    .inr ⟨P b,(p.settle on).trans (part m hm).1,fun bad => risk' (risk_sub bad (part m hm).2.2)⟩
  have both (k : Bool) : (∀ lane, Post.digit j e.x i (H b m) k lane = Post.digit j e.x i (H b 0) k lane) ∧
      ((Post.memory j e.x i (H b m)).latch.port k).adj = ((Post.memory j e.x i (H b 0)).latch.port k).adj := by
    rcases sound k with ⟨o,side,ready⟩|silent
    · have all (m) (hm : m < 16) := M.served b on m hm (free m) (still m hm) i hi (trust m hm) (open' m hm) k o side
        fun t ht => ready t (sub' m hm t ht)
      have one (m) (hm : m < 16) (lane) : Post.digit j e.x i (H b m) k lane =
          Serving.plane j o (L b 0) i (Slot.box Slot.util lane) := by
        obtain ⟨t,ht,eq⟩ := (all m hm).1 lane
        exact eq.trans (p.steady init wide near hit on ed dP off quiet (none k) side ready hi (sub m hm t ht) lane)
      have still' : Deposit.flush e k o (L b m) = Deposit.flush e k o (L b 0) :=
        have at' (m) (hm : m < 16) : L b m ∈ Set.Icc (P b) (T b) := sub' m hm _ ⟨le_rfl,(part m hm).2.1⟩
        have same (m) (hm : m < 16) := Deposit.flush_steady side (fun t ht => (ready t ht).1) quiet (at' m hm)
        (same m hm).trans (same 0 (by omega)).symm
      exact ⟨fun lane => (one m hm lane).trans (one 0 (by omega) lane).symm,((all m hm).2.trans still').trans (all 0 (by omega)).2.symm⟩
    have all (m) (hm : m < 16) := M.blank b on m hm (free m) (still m hm) i hi (trust m hm) (open' m hm) k
      fun t ht o side => (silent t (sub' m hm t ht) o side).1
    exact ⟨fun lane => ((all m hm).1 lane).trans ((all 0 (by omega)).1 lane).symm,(all m hm).2.trans (all 0 (by omega)).2.symm⟩
  have f := both false
  have t := both true
  intro r hr
  interval_cases r
  exacts [f.1 false,f.1 true,t.1 false,t.1 true,f.2,t.2]

/-- **The relay from the receiver's own rule and single samples.** -/
theorem relay_of_mail (R : Rule j) (M : Mail g j) : Deposit.Relay g j := by
  intro e init wide near hit
  let q := itinerary e GTargets.relight_bound init
  have cap := Twenty.captured_first j.gridline (Deposit.reads_safe init) e.openAt e.event
  have row : members j.r j.h e.x e.u := (cap.2.1 _ le_rfl le_self_add).1
  obtain ⟨P,T,L,H,p⟩ := plan q
  obtain ⟨lost,N⟩ := M e init wide near hit P T L H p
  obtain ⟨v₀,hv⟩ := hit
  obtain ⟨b,on,free,sound,⟨d,ed,dP,off⟩,quiet,none⟩ := p.good init wide near hv cap (lost.image Prod.fst)
    (Finset.card_image_le.trans N.few)
  have free' (m) : (b,m) ∉ lost := fun bad => free (Finset.mem_image.mpr ⟨(b,m),bad,rfl⟩)
  -- the good group closes the latches, unless they were closed before
  have shut := R.accepts on cap row (p.slots b on) ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (p.warm on))
    (p.settle on) (p.post b on) (no_risk hv dP off)
    fun i hi open' => N.equal p init wide near hv on ed dP off quiet none sound free' hi open'
  have closed : ∃ c, ¬AllOpen e q (T c) := by
    refine ⟨b,fun all => ?_⟩
    obtain ⟨i,c⟩ : ∃ i, Duet.Any.Column (completed e).window q i := by
      rcases Duet.Any.two_columns q cap with h|h|h
      exacts [⟨_,h.1⟩,⟨_,h.1⟩,⟨_,h.1⟩]
    exact Bool.false_ne_true ((shut i c.on).symm.trans (all i c))
  -- the first group that closes them is kept
  let f := Nat.find closed
  have least : f ≤ b := Nat.find_min' closed (fun all => by
    obtain ⟨i,c⟩ : ∃ i, Duet.Any.Column (completed e).window q i := by
      rcases Duet.Any.two_columns q cap with h|h|h
      exacts [⟨_,h.1⟩,⟨_,h.1⟩,⟨_,h.1⟩]
    exact Bool.false_ne_true ((shut i c.on).symm.trans (all i c)))
  have fon : f < 32 := by omega
  have opens := p.open_samples R cap row fon fun c eq => not_not.mp (Nat.find_min closed (show c < f by omega))
  have kept := (R.decides fon cap row (p.slots f fon) ((p.warm fon).trans (p.order fon).1) (p.post f fon) (opens 0 (by omega))).resolve_left
    (Nat.find_spec closed)
  obtain ⟨cal,first,apart⟩ := (p.slots f fon).calendar fon init wide
  refine ⟨reading e (H f),L f,H f,(Finset.range 16).filter fun m => (f,m) ∈ lost,?_,cal,first,apart,fun m hm _ _ => kept m hm,?_,?_⟩
  · refine (Finset.card_le_card_of_injOn (fun m => (f,m)) (fun m hm => (Finset.mem_filter.mp hm).2) fun a _ b _ eq => ?_).trans (N.few.trans (by decide))
    exact (Prod.mk.inj eq).2
  · intro m hm use still k o side ready i c
    exact N.served f fon m hm (fun bad => use (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,bad⟩)) still i c.on (.inl c)
      (opens m hm i c) k o side ready
  intro m hm use still k silent i c
  exact (N.blank f fon m hm (fun bad => use (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm,bad⟩)) still i c.on (.inl c)
    (opens m hm i c) k silent).1

/-- **The field from the receiver's rule for one call and the delivery of single samples.** -/
theorem ports_mailed (R : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → Rule j)
    (M : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth → Mail g j) :
    ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task) (_wet : e.Struck) (init : j.startBirth),
      MailTime.seen g j →
      let w := WorkBand.Cycle.Shelter.select e GTargets.relight_bound init
        (WorkBand.Cycle.Shelter.canonical e GTargets.relight_bound init)
      Twenty.guarded j.r j.h e.x e.a true → Gated.Near e → WorkBand.Cycle.Shelter.door g e w :=
  Deposit.ports_island fun g j init => relay_of_mail (R g j init) (M g j init)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.ports_mailed
