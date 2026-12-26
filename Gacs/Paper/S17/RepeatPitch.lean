module

public import Gacs.Paper.S17.LeadBound
public import Gacs.Paper.S17Control

/-! G → 16.1–3. Two missed dates on the same side force the later exception to involve a real member or a straddling restoration read. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- The period exception is a displaced member in its own
receipt history, or an actual cut seen between it and the
disputed coordinate, with a member on the younger side. -/
def meetsMember {S D : Type} (A : Scene s S D) (a : Time) (o y : ℤ)
    (t b : Time) (m : ℕ) :=
  ∃ (w : Event) (k : ℕ), Precursory A a o y t b m w k ∧
    (((atCell A ⟨w.x,t⟩).kind = .member ∧ ¬away (atCell A ⟨w.x,t⟩) (m+k)) ∨
     (Mature (atCell A ⟨w.x,t⟩) (15000000*s.Q) ∧ beforeFinish (atCell A ⟨w.x,t⟩) ∧
       ∃ v ≤ t, t ≤ v+spanCost s 11 ∧ ∃ n < k, ∃ z dir, CutVisit A o y z v dir n))

/-- Failed availability after charging one initial absence. -/
def witnessed {S D : Type} (A : Scene s S D) (a : Time) (o y : ℤ)
    (t b : Time) (m : ℕ) := anchored A a o y t b m ∨ meetsMember A a o y t b m

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)
variable {o : ℤ} {m i k : ℕ} {w : Event}

/-- On a second miss, an actual nonmember precursor must
have faced a genuine member across the cut. Otherwise §14.3
would supply a live aligned occupation at the first miss. -/
theorem repeat_stock (f : Gap15.funded j.s)
    (g : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (inside : i < j.s.Q)
    (late : a+j.s.high < u) (time : u+spanCost j.s 11 ≤ t)
    (prior : ¬atIndex j.r j.h o i u)
    (chain : Precursory j.A a o (Nineteen.place j.s o i) t b m w k)
    (old : (atCell j.A ⟨w.x,t⟩).kind ≠ .member) :
    meetsMember j.A a o (Nineteen.place j.s o i) t b m := by
  obtain ⟨n,nk,dir,route⟩ := approach chain.base inside chain.reached.reach
  have paid : 25*n ≤ j.s.Q := (Nat.mul_le_mul_left 25 nk).trans chain.near
  have warm := late.trans_le (le_self_add.trans time)
  obtain ⟨stock,role⟩ := j.mature_precursor f g warm chain old
  have start : a+j.s.high+Locus.lag j.s n < t :=
    (add_lt_add_of_lt_of_le late (old_price paid)).trans_le time
  have scan := strip_scan (r:=j.r) (c:=j.c) (M:=j.M)
    rfl rfl rfl rfl j.ground g.dry g.old g.span
  have before := chain.alive.1.trans chain.reached.ordered
  obtain ⟨v,vt,elapsed,hit⟩ :=
    route.walk (j.protocol f).table j.orders (actualPurge j) scan
      (fun _ dist _ d => j.see g dist d.1 d.2) g.span paid stock (enough_age paid)
      start before
  have cost := elapsed.trans (add_le_add_right (old_price paid) _)
  rcases hit with win|⟨z,l,x,visit⟩
  · have uv : u ≤ v := le_of_add_le_add_right (time.trans cost)
    obtain ⟨alive,base⟩ := win u late uv
    exact False.elim (prior (j.already alive base))
  exact ⟨w,k,chain,Or.inr ⟨stock,role,v,vt,cost,z,l.trans_le nk,x,dir,visit⟩⟩

/-- Thus ordinary legal occupations, including all old channels
and germs by themselves, cannot explain recurring absence. -/
theorem twice (f : Gap15.funded j.s)
    (g : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (inside : i < j.s.Q)
    (late : a+j.s.high < u) (time : u+spanCost j.s 11 ≤ t)
    (prior : ¬atIndex j.r j.h o i u)
    (now : decision j.A a o (Nineteen.place j.s o i) t b m) :
    witnessed j.A a o (Nineteen.place j.s o i) t b m := by
  rcases now with yes|⟨z,n,h⟩
  · exact Or.inl yes
  right
  by_cases mem : (atCell j.A ⟨z.x,t⟩).kind = .member
  · exact ⟨z,n,h,Or.inl ⟨mem,h.phase.resolve_left (not_not.mpr mem)⟩⟩
  exact j.repeat_stock f g inside late time prior h mem

end Stage

end
end Gacs.Paper.Frontier
