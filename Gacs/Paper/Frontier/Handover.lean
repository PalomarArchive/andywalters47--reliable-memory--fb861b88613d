module

public import Gacs.Paper.Frontier.Exchange

/-! G → F → E. Use the actual recovery theorem in the distinct-time handover needed by Played. The proof does not infer a clean release date merely from recovery. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {c : Controls r} {M : Ten.Rob L.S L.D}
    {x y : ℤ} {a b u v t : Time}

/-- An overlap to which §19.5 is actually applied. This
retains the two independent observations and the upper date. -/
structure Overlap (r : Reader s L U) (h : History ℤ L.S) where
  left : ℤ
  other : ℤ
  old : Time
  later : Time
  now : Time
  apart : left ≠ other
  distance : |other-left| < (s.next.B:ℤ)
  order : old < later
  before : later ≤ now
  recent : now < old+Nineteen.lookback s
  safe : ¬marked s L h left now
  safeOther : ¬marked s L h other now
  earlierRow : candidate r h left old
  otherRow : candidate r h other later
  read : U.L.present (fromRow r h left old)
  readOther : U.L.present (fromRow r h other later)
  watched : Nineteen.observed r h left now ∨ Nineteen.observed r h other now

/-- An overlapping snapshot must have displaced part of
the earlier physical row by the later lower date. -/
theorem Overlap.displaced (e : Overlap r h) (d : Regular L.L.vacancy s.B h) :
    ¬occupies s L h r.state e.left e.later := by
  intro o
  have a := occupied e.otherRow.2.2
  have b := abs_lt.mp e.distance
  rcases e.apart.lt_or_gt with k|k
  · have := separated d _ o a k
    omega
  have := separated d _ a o k
  omega

/-- A lower history must identify a relevant repair epoch
and its rim geometry, before using the rule projections. -/
structure Episode (s : Level) where
  island : Time
  rims : Seventeen.Rims s

variable {f : Gap15.Fields (scene r h c M)}
    {z : Seventeen.Issuer s M} {p : Seventeen.Portal s M}

/-- Exact §19.5 handover. The missing history statement supplies
Purge and a usable recovery window for each displaced overlap.
There is no assumption of a later candidate or of a decoding.
The proof invokes the §17.2 theorem on this very scene. -/
theorem exchange (d : Regular L.L.vacancy s.B h)
    (w : M.B = s.B) (letter : M.L = L.L)
    (g : Fifteen.Ground (scene r h c M))
    (law : Gap15.Protocol f) (fill : Seventeen.Fills (scene r h c M) z p)
    (writer : Seventeen.WritesFace p)
    (repair : ∀ e : Overlap r h, ¬occupies s L h r.state e.left e.later →
      ∃ k : Episode s, Seventeen.AfterPurge (scene r h c M) z p law.signal e.left k.rims k.island ∧
        Usable r h c M e.left e.old (Seventeen.sewnAt (scene r h c M) k.island k.rims) e.now) :
    handover r h := by
  intro x y xy close v t a l m b q q' i j k k' watch
  let e : Overlap r h := ⟨x,y,v,t,a,xy,close,l,m,b,q,q',i,j,k,k',watch⟩
  obtain ⟨_,after,window⟩ := repair e (e.displaced d)
  exact candidate_after d w letter g (Seventeen.colony law fill writer after).1 window

end
end Gacs.Paper.Frontier
