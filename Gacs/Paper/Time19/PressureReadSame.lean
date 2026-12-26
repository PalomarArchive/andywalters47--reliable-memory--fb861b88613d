module

public import Gacs.Paper.Time19.PressureNotOvertaken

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
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem censusAt.center (h : censusAt e c i t) (seed : Seeded) (ok : Ordered e c t) :
    ∃ k u, followsCount e c k u i t := by
  obtain ⟨f,book⟩ := ok.rules
  obtain ⟨k,mid,core,lo,_⟩ := centerAge seed ok.cap ok.clear (ok.paired t le_rfl) h.1
  obtain ⟨u,early,st,age⟩ := witnessed seed ok.cap ok.clear core mid _ lo
  refine ⟨k,u,⟨mid,st,?_⟩,early,h,age.symm⟩
  have valid := st.valid seed (early.trans ok.cap) (ok.clear.earlier early)
  have gate := (stampValid valid (st.ready seed ok.clear ok.cap early).2.2.1 (huge g)).2
  apply gate.mp
  change datedAge e c k u + 2 = _
  rw [book u early k st,age,←book _ le_rfl i h.1,h.raw seed ok]
  exact h.2

theorem followsCount.reading (h : followsCount e c k u i t) (seed : Seeded) (ok : Ordered e c t) :
    Pressure.reading e c i t = Pressure.reading e c k u := by
  have old := already seed g e c t ok k u i h
  have same : (col e.j c i.val t).ends = (col e.j c k.val u).ends := by
    funext r
    exact Subtype.ext (notOvertaken seed g e c t ok k u i h i old r)
  rw [Pressure.reading,Pressure.reading,same]

theorem twoCounts (seed : Seeded) (ok : Ordered e c b) (first : censusAt e c i t)
    (early : t ≤ b) (other : censusAt e c k b)
    (same : datedAge e c i t = datedAge e c k b) : reading e c i t = reading e c k b := by
  have prior := ok.before early
  obtain ⟨z,v,h⟩ := first.center seed prior
  have w : followsCount e c z v k b :=
    ⟨h.1,h.2.1.trans early,other,same.symm.trans h.2.2.2⟩
  exact (h.reading seed prior).trans (w.reading seed ok).symm

theorem readSame : ReadSame := by
  intro seed g e c b ok
  have all : uniformOn e c (fun t => t ≤ b) := by
    intro t ht i first u hu k last same
    rcases le_total t u with early|late
    · exact twoCounts seed (ok.before hu) first early last same
    exact (twoCounts seed (ok.before ht) last late first same.symm).symm
  exact all.law

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
