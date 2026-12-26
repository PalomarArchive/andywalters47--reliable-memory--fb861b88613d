module

public import Gacs.Paper.S20.Clock

/-! Consumer F, 20.3 to 10.16(d).
Recover the correct pre-birth value,
same-date snapshot and both alternatives
for the new letter. Only a valid packed
vacancy has to be canonical. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) {x : ℤ} {a v : Time}

def standard :=
  ∀ y z, ¬A.L.present (r.tracks.pack y z) → r.tracks.pack y z = A.L.vacancy.vac

/-- A decoded word is either a present letter or the one clean vacancy. -/
theorem exact_word (k : standard r) (v : Block L.S s.Q) (dead : ¬A.L.present (content r.tracks v)) :
    content r.tracks v = A.L.vacancy.vac := by
  rw [content_present] at dead
  by_cases ok : Nineteen.accepted r.tracks v
  · have blank : letter r.tracks v = A.L.vacancy.vac := by
      rw [letter,ite_eq_left ok] at dead ⊢
      exact k _ _ dead
    rw [content,blank,r.tracks.painted_vacancy]
  exact content_vacant r.tracks ok

def newborn (x : ℤ) (a v : Time) :=
  Ten.date0 A.L (times s) (decoded r h) x a v

def found (x : ℤ) (v : Time) :=
  prior r h x v ∧ A.L.present (decoded r h x v) ∧
    leftValue (decoded r h) x v A.L.vacancy.vac ∧
    decoded r h x v = content r.tracks (Nineteen.block s L h x v)

/-- With the designated blank packed
letter the decoder has exactly one clean
vacancy, even at an expired snapshot. -/
theorem blank (k : standard r) (e : ¬marked s L h x v)
    (z : ¬A.L.present (decoded r h x v)) : decoded r h x v = A.L.vacancy.vac := by
  unfold decoded filterConflicts at z ⊢
  split
  · rfl
  rename_i miss
  rw [ite_eq_right miss] at z
  change ¬A.L.present (proposal r h x v) at z
  change proposal r h x v = _
  rw [proposal,ite_eq_right e] at z ⊢
  split
  · rename_i h'
    rw [dite_eq_left h',fromRow,retained] at z
    rw [fromRow,retained]
    split
    · rename_i keep
      rw [dite_eq_left keep,content_present] at z
      rw [content]
      by_cases j : Nineteen.accepted r.tracks (Nineteen.block s L h x ((commits r h x _).max' keep))
      · rw [letter,ite_eq_left j] at z ⊢
        rw [k _ _ z,r.tracks.painted_vacancy]
      rw [letter_vacant r.tracks j,r.tracks.painted_vacancy]
    rfl
  rfl

/-- Under the actual guard the switch
after a vacant sample is necessarily an
occupied snapshot at the new date. -/
theorem locate (d : discrete h) (safe : protectedReads r h) (k : standard r) {j : Bool}
    (b : guarded r h x a j) (p : newborn r h x a v) : found r h x v := by
  obtain ⟨f,t,z⟩ := p
  have good (i : Time) (l : a ≤ i) (g : i ≤ a+2*s.next.high) : ¬marked s L h x i := by
    intro n
    have pos := (limits s.next).2.2.1.trans_le (limits s.next).2.2.2.1
    exact b i ⟨l.trans_lt (lt_add_of_pos_right i (by positivity)),
      g.trans (by rw [show (3:Time)=2+1 by norm_num,add_mul,← add_assoc]; exact le_self_add)⟩
      ⟨x,Ten.center_in (limits s.next).2.1 _ _,(marked_iff r h x i).mpr n⟩
  have u : a+s.next.high < v := t.1
  have l : a ≤ v := le_self_add.trans u.le
  have old : leftValue (decoded r h) x v (decoded r h x (a+s.next.high)) := unchanged r h d t
  rw [blank r h k (good _ le_self_add (u.le.trans z)) f] at old
  have e := t.2.1
  have o : A.L.present (decoded r h x v) := by
    by_contra q
    rcases e with e | ⟨i,g,h'⟩
    · exact (zero_le.trans_lt u).ne e.symm
    exact h' ((blank r h k (good v l z) q).trans (left_unique old g))
  obtain ⟨capt,ok,eq⟩ := capture_at_switch r h d o e (read_prior r h safe b l z)
  exact ⟨⟨capt.1,ok,eq⟩,o,old,eq.trans (raw_at r h d capt)⟩

structure Spawn (x : ℤ) (v : Time) where
  input : Ten.Input A.S
  empty : input.center = A.L.vacancy.vac
  clean : Ten.clean A.L input
  control : r.tracks.util.Data
  pkts : ∀ i, (r.tracks.pay i).Data
  legal : A.L.det (r.tracks.paint (r.tracks.hue (Nineteen.block s L h x v)) (r.tracks.pack control pkts)) = A.Tr input
  holds : Nineteen.unpack r.tracks.util (Nineteen.block s L h x v) = control
  init : ∀ i, close (r.tracks.pay i) (Nineteen.block s L h x v) (pkts i)

/-- The growth or germ packets give the
same value as the newborn read in the
upper history, including Rand. -/
theorem born_value (p : found r h x v) (k : Spawn r h x v) :
    decoded r h x v = r.tracks.paint (r.tracks.hue (Nineteen.block s L h x v)) (r.tracks.pack k.control k.pkts) :=
  p.2.2.2.trans (by
    rw [Nineteen.content,Nineteen.letter,ite_eq_left p.1.2.1,k.holds]
    exact congrArg (fun g => r.tracks.paint _ (r.tracks.pack k.control g))
      (funext fun i => (unpack_close (r.tracks.pay i) (k.init i)).1))

/-- Initializing a vacant input with an
aligned legal family of packets entails
legalBirth in the history. -/
theorem born_step (p : found r h x v) (k : Spawn r h x v) :
    Ten.validStep A.L A.Tr (decoded r h) x v :=
  ⟨_,p.2.2.1,k.input,k.empty,k.clean,by rw [born_value r h p k,k.legal]⟩

end
end Gacs.Paper.Twenty
