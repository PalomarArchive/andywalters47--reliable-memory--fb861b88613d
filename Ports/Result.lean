module

public import Ports.Tint

/-! CLAUDE_1, 24 December 2026. §§8.4, 18, 19.4, 20.2–3, 21.1. **The ports of a struck work period, from the relay.** Suppose
the first words are codewords, and sixteen samples were relayed to the receiver's columns and kept there. Then the task's
input agrees with the logical input at one early date. Nothing is assumed about the strike, about the number of neighbours
which come and go, or about which samples are good; the relay may even give up six of them. One sample serves both sides, so
the date is its beginning. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass Duet Duet.Any Loading Live.Recover Gap15
open scoped Classical
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
  {q : Six.Schedule (completed e).window} {scar : Fin 2 → ℕ} {a b c d t v₀ T : Time} {k : Bool} {z : ℕ → Take} {w : j.U.S}
  {o y : ℤ} {lo hi : ℕ → Time} {m : ℕ} {lost : Finset ℕ}

/-- The cells around the task pass the test throughout sample `m`. -/
def Quiet (e : j.Task) (lo hi : ℕ → Time) (m : ℕ) : Prop :=
  ∀ x, Shelter.around e x → ∀ t ∈ Set.Icc (lo m) (hi m), guard j.M j.h x t true

/-- **What the relay owes**, for one accepted group of sixteen samples, up to six of which it may lose. Only quiet samples count. If a colony on a side
lets all its cells send throughout the sample, then every bit of the sample was on the lanes of that colony at some date of
the sample, and the tag says whether the colony touches. If no cell of any colony on a side passes the gate, the sample is
blank. In both cases the closed latches keep the sample. -/
structure Relayed (e : j.Task) (q : Six.Schedule (completed e).window) (z : ℕ → Take) (lo hi : ℕ → Time)
    (lost : Finset ℕ) : Prop where
  few : lost.card ≤ 6
  cal : Thrust.Calendar e lo hi
  first : e.u+1002*Thrust.arc j.s ≤ lo 0
  apart : ∀ r, r+1 < 16 → hi r+(1002*Thrust.arc j.s+40*j.s.high) < lo (r+1)
  kept : ∀ m < 16, m ∉ lost → Quiet e lo hi m → (z m).kept e q
  served : ∀ m < 16, m ∉ lost → Quiet e lo hi m → ∀ k o, Ten.nearSide j.s.next.B e.x k o →
    (∀ t ∈ Set.Icc (lo m) (hi m), Thrust.Ready j o t) → ∀ i, Duet.Any.Column (completed e).window q i →
      (∀ lane, ∃ t ∈ Set.Icc (lo m) (hi m), (z m).digit i k lane = Serving.plane j o t i (Slot.box Slot.util lane)) ∧
      (z m).tag i k = flush e k o (lo m)
  blank : ∀ m < 16, m ∉ lost → Quiet e lo hi m → ∀ k,
    (∀ t ∈ Set.Icc (lo m) (hi m), ∀ o, Ten.nearSide j.s.next.B e.x k o → ¬Thrust.Speaks j o t) →
      ∀ i, Duet.Any.Column (completed e).window q i → ∀ lane, (z m).digit i k lane = false

/-- The input of side `k` where a colony is shown whose row kept the color of its capture. -/
theorem side_shown (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (soon : MailTime.soon g j e t)
    (h : Thrust.Shown e k o t) {f : Time} (cur : currentWord j.r j.h o f t) (hue : rowHue j o t = rowHue j o f) :
    (MailTime.momentInput g j e t).side k = decoded j.r j.h o t ∧
      (MailTime.momentInput g j e t).adjacent k = flush e k o t := by
  have now := Thrust.soon_open init soon
  have eq := MailTime.Floor.located g j e wide h.1 now h.2
  have mine := task_hue init ⟨now.1.le,now.2⟩
  have word := shown_content init wide h.1 now cur
  have other : j.hueOf (decoded j.r j.h o t) = rowHue j o t :=
    ((congrArg j.hueOf word).trans (content_hue ((congrArg j.U.L.present word).mp h.2))).trans hue.symm
  refine ⟨congrArg Prod.fst eq,(congrArg Prod.snd eq).trans (decide_eq_decide.mpr (and_congr_right fun _ => ?_))⟩
  exact (fits_next mine.1 h.2).trans (iff_of_eq (congrArg₂ (· = ·) mine.2 other))

/-- The input of side `k` where nobody is shown. -/
theorem side_dark (none : ∀ o, ¬Thrust.Shown e k o t) :
    ¬seenLetter j.U.L ((MailTime.momentInput g j e t).side k) := by
  have off : ¬∃ y, Ten.neighbor j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x k y :=
    fun ⟨y,h⟩ => none y ⟨h.2.2.1,h.2.1⟩
  have eq : (MailTime.momentInput g j e t).side k = j.U.L.vacancy.vac :=
    congrArg Prod.fst (Ten.port_of_absent j.U.L off)
  rw [eq]
  exact fun h => h.1 j.U.L.vacancy.empty

/-- A mask for the receiver and any one colony on each side. -/
theorem side_mask (wide : Twenty.guarded j.r j.h e.x e.a true) (hit : hitAt j.s j.L j.h e.x e.a false y v₀)
    (site : Bool → ℤ) (side : ∀ k, Ten.nearSide j.s.next.B e.x k (site k)) (off : ∀ k, (j.s.next.B:ℤ) ≤ |site k-e.x|) :
    ∃ scar, Curtain.Broad j e.x v₀ scar e.x ∧ ∀ k, Curtain.Broad j e.x v₀ scar (site k) := by
  have hf := side false
  have ht := side true
  have of := off false
  have ot := off true
  simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at hf ht
  rw [abs_of_neg (by omega)] at of
  rw [abs_of_pos (by omega)] at ot
  obtain ⟨scar,all⟩ := Curtain.broad_mask wide hit ![e.x,site false,site true] (by
    intro m n ne
    rw [le_abs]
    fin_cases m <;> fin_cases n <;> simp at ne ⊢ <;> omega)
  exact ⟨scar,all 0,fun k => by cases k; exacts [all 1,all 2]⟩

/-- A sample with the codeword of a clean letter off the mask, while nobody is shown and the letter is empty. -/
theorem Take.truthful.of_empty {z : Take} (clean : Solid w)
    (bits : ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
      ∀ m : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
        z.digit (posAt j.s (Ribbon.receiver305 g).degree p m) k (laneAt j.s p) =
          Ribbon.canonical (Ribbon.receiver305 g).scale w p m)
    (gone : ¬j.U.L.present w) (dark : ¬seenLetter j.U.L ((MailTime.momentInput g j e t).side k)) :
    z.truthful e q scar k t := by
  have code : Spells g j scar w (z.lanes k) := by
    intro p away
    funext m
    rw [Duet.digit,z.lanes_at]
    exact bits p away m
  refine ⟨z.lanes k,code.conforms,fun p _ m => (z.lanes_at _ _).symm,.inr ⟨?_,dark⟩⟩
  have eq := code.read clean
  exact fun h => gone (eq ▸ h.1)

/-- A sample which is blank off the mask, while nobody is shown. -/
theorem Take.truthful.of_blank {z : Take} (cols : Duet.Any.Columns (completed e).window q scar)
    (bits : ∀ i, Duet.Any.Column (completed e).window q i → ∀ lane, z.digit i k lane = false)
    (dark : ¬seenLetter j.U.L ((MailTime.momentInput g j e t).side k)) : z.truthful e q scar k t := by
  refine ⟨fun _ _ => false,⟨fun _ _ => false,?_⟩,fun p away m => bits _ (cols p away m) _,.inr ⟨?_,dark⟩⟩
  · intro p _
    rw [Recover.blankEncode]
    funext m
    unfold Ribbon.wordAt
    split <;> rfl
  exact Ribbon.muted (Ribbon.receiver305 g).scale _ _

/-- **A sound sample is truthful** at its beginning, for every mask that serves the receiver and one colony on the side. -/
theorem Relayed.truthful (R : Relayed e q z lo hi lost) (first : Thrust.FirstWord g j) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : hitAt j.s j.L j.h e.x e.a false y v₀) (on : m < 16) (use : m ∉ lost)
    (quiet : Quiet e lo hi m)
    (away : hi m+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high+1002*Thrust.arc j.s ≤ lo m) (sound : Thrust.Sound e k lo hi m) :
    ∃ o, Ten.nearSide j.s.next.B e.x k o ∧ (j.s.next.B:ℤ) ≤ |o-e.x| ∧
      ∀ scar, Curtain.Broad j e.x v₀ scar e.x → Curtain.Broad j e.x v₀ scar o → (z m).truthful e q scar k (lo m) := by
  obtain ⟨o1,half,big,_⟩ := Thrust.arc_sizes j
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  have open' (t) (ht : t ∈ Set.Icc (lo m) (hi m)) := Thrust.soon_open init (R.cal.soon m on t ht)
  have start : e.u+1002*Thrust.arc j.s ≤ lo m := by
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h]; exact R.first
    exact R.first.trans ((R.cal.span 0 (by omega)).trans (le_self_add.trans (R.cal.apart 0 m h on)))
  have len := R.cal.span m on
  have here : lo m ∈ Set.Icc (lo m) (hi m) := ⟨le_rfl,len⟩
  have late : v₀ ≤ e.a+3*j.s.next.high := hit.2.1.2
  -- the last quiet date before the sample
  obtain ⟨d,ed,off,dl⟩ : ∃ d, e.u ≤ d ∧ (hi m+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d) ∧ d+1002*Thrust.arc j.s ≤ lo m := by
    rcases away with h|h
    · exact ⟨e.u,le_rfl,.inl h,start⟩
    refine ⟨max e.u (v₀+20*j.s.high),le_max_left _ _,.inr (le_max_right _ _),?_⟩
    rcases le_total e.u (v₀+20*j.s.high) with le|le
    · rwa [max_eq_right le]
    rwa [max_eq_left le]
  have early : e.u+12000000000*halfRead j.s ≤ lo m := by
    rify at start big half o1 ⊢; linarith only [start,big,half,o1]
  have room : d+100*j.s.high+12000000000*halfRead j.s ≤ lo m := by
    rify at dl big half o1 ⊢; linarith only [dl,big,half,o1]
  have smudged : smudge j.s j.L j.h e.x e.a v₀ := ⟨y,hit⟩
  have airing {o : ℤ} {t : Time} (ht : t ∈ Set.Icc (lo m) (hi m)) (cell : Thrust.Speaks j o t) : Airing e o v₀ d t :=
    ⟨R.cal.soon m on t ht,ed,off.imp_left (le_trans (add_le_add_left ht.2 _)),early.trans ht.1,room.trans ht.1,cell⟩
  rcases sound with ⟨o,side,ready⟩|silent
  · obtain ⟨f,steady⟩ := Thrust.steady init wide near smudged side len (R.cal.soon m on) ed off early room ready
    have A := (steady _ here).1
    have me : j.U.L.present (decoded j.r j.h e.x (lo m)) :=
      (beforeNext j e ⟨(open' _ here).1.le,(open' _ here).2⟩).symm ▸ e.event.2.1
    refine ⟨o,side,?_,fun scar own cov => ?_⟩
    · rcases Thrust.speaker_apart A init near smudged side me with h|h
      · exfalso
        cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side <;> omega
      rwa [abs_sub_comm]
    have cols := own_columns init hit late own q
    -- the word of the colony, at every date of the sample
    have held : ∀ t ∈ Set.Icc (lo m) (hi m),
        Solid (Thrust.wordOf j o f) ∧ Duet.Any.Holds g j scar o t (Thrust.wordOf j o f) ∧ rowHue j o t = rowHue j o f := by
      intro t ht
      obtain ⟨A',cur,_⟩ := steady t ht
      obtain ⟨x,cell,gate⟩ := A'.cell
      exact Thrust.sent_dyed first init wide near hit side A'.soon A'.start A'.off A'.early A'.room cell gate cov cur
    have clean := (held _ here).1
    have bits : ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
        ∀ n : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
          (z m).digit (posAt j.s (Ribbon.receiver305 g).degree p n) k (laneAt j.s p) =
            Ribbon.canonical (Ribbon.receiver305 g).scale (Thrust.wordOf j o f) p n := by
      intro p out n
      obtain ⟨t,ht,eq⟩ := (R.served m on use quiet k o side ready _ (cols p out n)).1 (laneAt j.s p)
      exact eq.trans ((held t ht).2.1 p out n)
    have paint := (steady _ here).2.2
    by_cases live : j.U.L.present (decoded j.r j.h o (lo m))
    · have input := side_shown init wide (R.cal.soon m on _ here) (k:=k) ⟨side,live⟩ (steady _ here).2.1 (held _ here).2.2
      exact .of_word clean bits ((congrArg (j.paints · _) input.1).mpr paint) fun i c => ((R.served m on use quiet k o side ready i c).2).trans input.2.symm
    refine .of_empty clean bits (fun on => live ((j.paints_present paint).mpr on)) (side_dark fun p shown => ?_)
    rcases Thrust.speaker_apart A init near smudged side shown.2 with h|h
    · exact live (h ▸ shown.2)
    have legal := (Nineteen.regular j.r j.h j.gridline).legal (lo m)
    have a1 : e.x < p → e.x+(j.s.next.B:ℤ) ≤ p := legal e.x p me shown.2
    have a2 : p < e.x → p+(j.s.next.B:ℤ) ≤ e.x := legal p e.x shown.2 me
    have apart' : e.x = o ∨ (j.s.next.B:ℤ) ≤ |e.x-o| := Thrust.speaker_apart A init near smudged side me
    have sp := shown.1
    rw [le_abs] at h
    rw [le_abs] at apart'
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side sp <;> omega
  have none : ∀ o, ¬Thrust.Shown e k o (lo m) := fun o shown => (silent _ here o shown.1).2 shown
  refine ⟨Ten.shift e.x k j.s.next.B,?_,?_,fun scar own _ => ?_⟩
  · cases k <;> simp [Ten.nearSide,Ten.shift] <;> omega
  · cases k <;> simp [Ten.shift]
  exact .of_blank (own_columns init hit late own q) (R.blank m on use quiet k fun t ht o side => (silent t ht o side).1) (side_dark none)

/-- **The ports of a struck period, from the relay and a fact on first words.** -/
theorem door_of_relay (first : Thrust.FirstWord g j) (init : j.startBirth) (run : GTargets.actual) (other : Bool)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : hitAt j.s j.L j.h e.x e.a false y v₀)
    (R : Relayed e (itinerary e run init) z lo hi lost) :
    Shelter.door g e (select e run init (Shelter.picked e run init other)) := by
  have cap := Twenty.captured_first j.gridline (reads_safe init) e.openAt e.event
  obtain ⟨one,half,nx⟩ := Thrust.sizes j
  obtain ⟨m,on,use,sound,away,quiet⟩ := Thrust.one_sound (s:=v₀-20*j.s.high) (c:=1002*Thrust.arc j.s+40*j.s.high)
    lost R.few init wide near ⟨y,hit⟩ R.cal R.first (by
      rcases le_total (20*j.s.high) v₀ with h|h
      · exact .inl (tsub_add_cancel_of_le h).le
      right
      have late := Thrust.capture_late cap
      change 100000000000*j.s.high ≤ e.u at late
      rify at h late one ⊢; linarith only [h,late,one]) (by
      have h : v₀ ≤ v₀-20*j.s.high+20*j.s.high := le_tsub_add
      rify at h ⊢; linarith only [h]) R.apart
  have off : hi m+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high+1002*Thrust.arc j.s ≤ lo m := by
    refine away.imp (fun h => (lt_tsub_iff_right.mp h).le) fun h => ?_
    have le : v₀ ≤ v₀-20*j.s.high+20*j.s.high := le_tsub_add
    rify at h le ⊢; linarith only [h,le]
  choose site side far truth using fun k => R.truthful first init wide near hit on use quiet off (sound k)
  obtain ⟨scar,own,cov⟩ := side_mask wide hit site side far
  have late : v₀ ≤ e.a+3*j.s.next.high := hit.2.1.2
  have cols := own_columns init hit late own (itinerary e run init)
  have heard (k : Bool) : Heard e (itinerary e run init) scar k (lo m) :=
    (truth k scar own (cov k)).heard cap cols (R.kept m on use quiet)
  exact (Heard.both cols (heard true) (heard (!true))).door init e run other (R.cal.soon m on _ ⟨le_rfl,R.cal.span m on⟩)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Relayed.truthful
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.door_of_relay
