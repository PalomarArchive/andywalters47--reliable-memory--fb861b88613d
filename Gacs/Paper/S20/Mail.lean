module

public import Gacs.Paper.S20.Interval

/-! Consumer F, 19.4 to 20.7.
Interpret each port from its actual
received package records. Separate the
absent and masked modes from a verified
neighbor packet, retaining the adjacency
tag used by the rule. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A)
    (h : History ℤ L.S) (x : ℤ)

structure Mail (s : Level) (S : Type) where
  age : Option (Age s)
  doomed : Bool
  new : Bool
  raw : Block S s.Q
  adj : Bool

def masked (m : Mail s L.S) :=
  m.doomed = true ∨ (m.new = true ∧ ∃ d, m.age = some d ∧ d.val < s.plan.K*s.Q)

def unpackMail (m : Mail s L.S) :=
  (if masked (L := L) m then A.L.vacancy.vac else letter r.tracks m.raw,m.adj)

def matchesPacket (m : Mail s L.S) (z : A.S) :=
  ∃ c u v, z = r.tracks.paint c (r.tracks.pack u v) ∧ Nineteen.close r.tracks.util m.raw u ∧
    ∀ i, Nineteen.close (r.tracks.pay i) m.raw (v i)

def deliveredPort (j : Bool) (t : Time) (m : Mail s L.S) :=
  let p := Ten.neighbor A.L s.next.B (atTime (decoded r h) t) x j
  ((¬∃ y, p y) ∧ m.adj = false ∧
    (masked (L := L) m ∨ matchesPacket r m A.L.vacancy.vac)) ∨
  ∃ y, p y ∧ m.adj = decide (y = Ten.shift x j s.next.B ∧ A.L.fits (decoded r h x t) (decoded r h y t)) ∧
    ¬masked (L := L) m ∧ matchesPacket r m (decoded r h y t)

/-- The error test and the held adjacency
flag reconstruct the observation of
one side in 10.7, up to its color. This uses separation
at the claimed common time. -/
theorem read_port {j : Bool} {t : Time} {m : Mail s L.S}
    (g : Regular A.L.vacancy s.next.B (decoded r h)) (b : deliveredPort r h x j t m) :
    (∃ c, (Ten.port A.L s.next.B (atTime (decoded r h) t) x j).1 = r.tracks.paint c (unpackMail r m).1) ∧
      (Ten.port A.L s.next.B (atTime (decoded r h) t) x j).2 = (unpackMail r m).2 := by
  rcases b with ⟨k,d,f⟩ | ⟨y,p,d,e,c,u,v,z,a,q⟩
  · rw [Ten.port_of_absent A.L k,unpackMail,d]
    refine ⟨?_,rfl⟩
    by_cases f' : masked (L := L) m
    · exact ⟨false,by rw [ite_eq_left f',r.tracks.painted_vacancy]⟩
    obtain ⟨c,u,v,l,a,q⟩ := f.resolve_left f'
    exact ⟨c,by rw [ite_eq_right f',letter_close r.tracks a q]; exact l⟩
  rw [Ten.port_of_neighbor A.L (g.1 t) p,unpackMail,d,ite_eq_right e,
    letter_close r.tracks a q]
  exact ⟨⟨c,z⟩,rfl⟩

/-- An observation of a neighbor is clean, and a contact fits. -/
theorem port_clean {j : Bool} {t : Time} (g : Regular A.L.vacancy s.next.B (decoded r h)) :
    (Ten.port A.L s.next.B (atTime (decoded r h) t) x j).1 ∉ A.L.bad ∧
      ((Ten.port A.L s.next.B (atTime (decoded r h) t) x j).2 = true →
        A.L.fits (decoded r h x t) (Ten.port A.L s.next.B (atTime (decoded r h) t) x j).1) := by
  by_cases k : ∃ y, Ten.neighbor A.L s.next.B (atTime (decoded r h) t) x j y
  · obtain ⟨y,p⟩ := k
    rw [Ten.port_of_neighbor A.L (g.1 t) p]
    exact ⟨fun bad => p.2.1 (A.L.holes bad),fun f => (of_decide_eq_true f).2⟩
  rw [Ten.port_of_absent A.L k]
  exact ⟨r.tracks.vacancy,fun f => (Bool.false_ne_true f).elim⟩

structure Receipt (s : Level) (S : Type) where
  time : Time
  letters : Bool → Mail s S

def agrees (t : Receipt s L.S) :=
  ∀ j, safeAge s (t.letters j).age

def answer (z : A.S) (t : Receipt s L.S) : Ten.Input A.S :=
  ⟨z,fun j => (unpackMail r (t.letters j)).1,fun j => (unpackMail r (t.letters j)).2⟩

def arriving (j : Bool) (t : ℝ) :=
  ∃ y, Ten.neighbor A.L s.next.B (atTime (decoded r h) t.toNNReal) x j y

end
end Gacs.Paper.Twenty
