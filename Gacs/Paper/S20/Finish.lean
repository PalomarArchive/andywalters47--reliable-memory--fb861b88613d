module

public import Gacs.Paper.S20.Vote
public import Gacs.Paper.S20.TwoCuts

/-! Consumer F, §§19.7, 19.12 and 20.2.
Vacancy either comes from the decoder's
cutoff or failed check, or is itself a
represented value. Successful votes use
the same upper control and payload. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S)
    (x : ℤ) (a v : Time)

def expired :=
  (¬∃ u : Time, u ≤ v ∧ v < u+Nineteen.lookback s ∧ candidate r h x u) ∨
  ∃ u, Nineteen.last r h x u v ∧
    ¬Nineteen.accepted r.tracks (Nineteen.block s L h x u)

structure Installed (z : A.S) where
  date : Time
  latest : Nineteen.last r h x date v
  control : r.tracks.util.Data
  packets : ∀ i, (r.tracks.pay i).Data
  data : z = r.tracks.paint (r.tracks.hue (Nineteen.block s L h x date)) (r.tracks.pack control packets)
  held : Voted r.tracks.util {t | smudge s L h x a t} control (Nineteen.block s L h x date)
  payload : ∀ i, Voted (r.tracks.pay i) {t | smudge s L h x a t} (packets i)
    (Nineteen.block s L h x date)

def finish (z : A.S) :=
  (z = A.L.vacancy.vac ∧ expired r h x v) ∨ Nonempty (Installed r h x a v z)

/-- An expired input or rejected last
reading gives vacancy when not marked. -/
theorem at_end (d : discrete h) (e : ¬marked s L h x v) {u : Time}
    (safe : protectedReads r h) (g : guarded r h x a false) (p : paired r h x a u v)
    (k : expired r h x v) :
    decoded r h x v = A.L.vacancy.vac := by
  have result : proposal r h x v = A.L.vacancy.vac := by
    rcases k with p | ⟨w,l,bad⟩
    · have f : ¬(choices r h x ⌊v⌋₊).Nonempty := by
        rintro ⟨j,b⟩
        exact p ⟨j,(in_choices r h x).mp b⟩
      rw [proposal,ite_eq_right e,dite_eq_right f]
    rw [proposed_at_last r h d l e,raw_at r h d (captured_final d safe g p l),
      content_vacant r.tracks bad]
  refine (retain r h ?_).trans result
  intro bad
  rw [result] at bad
  exact (bad A.L.vacancy.empty).elim

/-- The value read by the actual history
decoder is the value committed by Finish.
The two damaged pairs include the moved
copy from the payload computation. -/
theorem finish_reads (d : discrete h) (g : guarded r h x a false)
    {u : Time} (safe : protectedReads r h) (pair : paired r h x a u v)
    (e : ¬marked s L h x v ∧ unobstructed r h x v) {z : A.S} (k : finish r h x a v z) :
    decoded r h x v = z := by
  rcases k with ⟨rfl,f⟩ | p₀
  · exact at_end r h x a v d e.1 safe g pair f
  obtain ⟨p⟩ := p₀
  rw [at_last r h d p.latest e.1 e.2,
    raw_at r h d (captured_final d safe g pair p.latest)]
  apply Eq.trans _ p.data.symm
  exact content_close r.tracks (voted_close r h g p.held)
    (fun i => voted_close r h g (p.payload i))

variable (u : Time)

structure Evaluation where
  read : Ten.Input A.S
  home : read.center = decoded r h x u
  clean : Ten.clean A.L read
  output : A.S
  interpreter : A.L.det output = A.Tr read
  final : finish r h x a v output

def commonRead (k : Evaluation r h x a v u) :=
  ∃ t, u < t ∧ t+s.next.low/4 ≤ v ∧
    Ten.clean A.L (Ten.neighborhood A.L s.next.B (atTime (decoded r h) t) x) ∧
    A.Tr k.read = A.Tr (Ten.neighborhood A.L s.next.B (atTime (decoded r h) t) x)

/-- The output's deterministic field
is the program result on a clean input.
The actual installed Rand is unrestricted
by this deterministic conclusion. -/
theorem delivered (d : discrete h) (safe : protectedReads r h) (g : guarded r h x a false) (p : paired r h x a u v)
    (k : Evaluation r h x a v u) :
    Ten.produced A.L A.Tr k.read (decoded r h x v) := by
  have m := (first r h p).1.trans p.2.2.1.1.le
  have b : 0 < Nineteen.lookback s := by
    have := (stages s).1
    have := (scales_pos s.plan.large s.n).2.2
    unfold Nineteen.lookback
    positivity
  have e := read_prior r h safe g m p.2.2.2 v le_rfl
    (lt_add_of_pos_right _ (by positivity))
  rw [finish_reads r h x a v d g safe p e k.final]
  exact ⟨k.clean,k.interpreter⟩

/-- The direct computation guard suffices
for legality once the executed vote data
are supplied. -/
theorem legal_pair (d : discrete h) (safe : protectedReads r h) (g : guarded r h x a false) (p : paired r h x a u v)
    (k : Evaluation r h x a v u) :
    Ten.validStep A.L A.Tr (decoded r h) x v :=
  ⟨_,unchanged r h d p.2.2.1,k.read,k.home,delivered r h x a v u d safe g p k⟩

/-- An actual simultaneous read of both
neighbors upgrades the direct conclusion to
the atomicity condition with its full lag. -/
theorem atomic_pair (d : discrete h) (safe : protectedReads r h) (g : guarded r h x a false) (p : paired r h x a u v)
    (k : Evaluation r h x a v u) (z : commonRead r h x a v u k) :
    Ten.atomic A.L A.Tr s.next.B (times s) (decoded r h) x u v := by
  obtain ⟨t,l,b,c,e⟩ := z
  exact ⟨_,l,b,c,(delivered r h x a v u d safe g p k).2.trans e⟩

end
end Gacs.Paper.Twenty
