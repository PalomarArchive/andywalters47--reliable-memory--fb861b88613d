module

public import Gacs.Paper.Frontier.DuetRenewal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

theorem Edition.shorter (e : Edition (g:=g) j o i a w t) (start : w ≤ q)
    (finish : q ≤ t) (fee : q ≤ a+reachSpan j.s) :
    Patch (g:=g) j o (pitch j o i) a w q := by
  refine ⟨e.stretch.start,start,fee,?_⟩
  intro x near
  obtain ⟨col,obs,live,stamp⟩ := e.stretch.sc x near
  exact ⟨col.short finish,fun _ date => obs _ ⟨date.1,date.2.trans finish⟩,live,stamp⟩

theorem Edition.localSpan (ed : Edition (g:=g) j o i a w t)
    (near : Near j.s (pitch j o i) x 530) (date : q ∈ Set.Icc w t) :
    ∃ c z, a ≤ c ∧ c+j.s.high < z ∧ w ≤ z ∧ z ≤ q ∧ q ≤ c+reachSpan j.s ∧
      (atCell j.A ⟨x,z⟩).kind.live ∧ Twelve.colony x (atCell j.A ⟨x,z⟩).toHead = o ∧
      (z = w ∨ belonging j.A o x z) := by
  rcases le_or_gt q (a+reachSpan j.s) with short|long
  · obtain ⟨_,_,life,stamp⟩ := ed.stretch.sc x (by
      obtain ⟨d,l,h⟩ := near;exact ⟨d,by omega,h⟩)
    have early := ed.stretch.start
    exact ⟨a,w,le_rfl,early,le_rfl,date.1,short,
      life _ ⟨le_self_add.trans early.le,le_rfl⟩,stamp,.inl rfl⟩
  obtain ⟨v,wv,vq,cost,m⟩ := renewal ed near long date.2
  have wide : 44100*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast reach_modulus j.s) zero_le
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  unfold reachSpan at long
  rw [mul_assoc] at long
  have av : a+2*j.s.high ≤ v := by
    rify at wide high long cost ⊢;linarith only [wide,high,long,cost]
  obtain ⟨u,eq⟩ := exists_add_of_le av
  refine ⟨a+u,v,le_self_add,?_,wv.le,le_self_add.trans vq,?_,?_,?_,.inr m⟩
  · rify at eq high ⊢;linarith only [eq,high]
  · unfold reachSpan
    rw [mul_assoc]
    rify at cost eq wide high ⊢;linarith only [cost,eq,wide,high]
  · rw [m.2];trivial
  exact ((Twelve.placed x _ (j.data x v).core.property).1 m.2).trans m.1

theorem Edition.old (ed : Edition (g:=g) j o i a w t)
    (near : Near j.s (pitch j o i) x 530) (date : q ∈ Set.Icc w t)
    (stock : Mature (atCell j.A ⟨x,q⟩) (15000000*j.s.Q)) :
    Twelve.colony x (atCell j.A ⟨x,q⟩).toHead = o := by
  obtain ⟨c,z,ac,ready,_,zq,fee,_,home,_⟩ := ed.localSpan near date
  have col := sectionOf (j:=j) (ed.stretch.sc x (by
    obtain ⟨d,l,h⟩ := near;exact ⟨d,by omega,h⟩)).1 ac date.2
  have limit : 15000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have law := j.table (Sprout.funds j)
  have full := col.old_unbroken law j.orders fee stock limit
  have seen : presentResidue j.A x q (index (atCell j.A ⟨x,q⟩).toHead) := ⟨stock.live,rfl⟩
  have h := (col.preserved law full ready zq le_rfl seen).2
  unfold Twelve.colony at home ⊢
  rwa [←h]

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

