module

public import Gacs.Paper.Frontier.CallerAperture
public import Gacs.Paper.Frontier.WorkBandVisit
public import Gacs.Paper.Frontier.WorkBandGate
public import Gacs.Paper.Frontier.WorkBandTerminalRead
public import Gacs.Paper.Uniform.LiveParityInputs

/-! §19.5. During the copy interval the two terminal pins retain their values outside their own job. The protected destination condition is essential for the corrected program. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open Caller.Field
open Systematic
namespace Loading
variable {c : Visit} {d h : ℕ}


variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

set_option maxHeartbeats 800000 in
theorem call (b : Passage j o lo hi pivot r) (on : i < j.s.Q)
    (lower : lo < u) (endAt : t ≤ hi)
    (act : PhysicalRead j.A (point j o i) u t)
    (start : Warp.ready (localVisit j.s i) ≤ heightAt j o i u)
    (limit : heightAt j o i u < j.s.process) (hk : needed k) (high : 128 ≤ k)
    (miss : avoids ((localVisit j.s i).compute (Live.clock j.s (heightAt j o i u))) k) :
    Caller.Field.pin a j k (atPitch a j o t i) =
      perform (localVisit j.s i) (Live.clock j.s (heightAt j o i u))
        (lines (Caller.Field.sampleAt a j o i u).center) k := by
  let V := localVisit j.s i
  let I := Caller.Field.sampleAt a j o i u
  have q := inStrip a j on b.strip b.time lower endAt act
  obtain ⟨aux,adv,value⟩ := q.effect
  have point : I.center.head.addr = ↑i := q.addr
  have eq : I.center.head.age = heightAt j o i u := q.day
  have go : j.s.compute ≤ I.center.head.age := by rw [eq]; exact le_self_add.trans start
  have op : Warp.ordinary (V.compute (Live.clock j.s I.center.head.age)) := by
    rw [eq]
    exact Warp.other _ fun e y => (Warp.range V e).2.2.not_gt (start.trans_lt y.2)
  rw [value _ (by have := hk.1;unfold Systematic.watch at this;unfold Live.Ribbon.count;omega)]
  refine (terminalRead I adv op
    (by rw [point];unfold Wave.inside;constructor <;> omega)
    a.scale a.width (a.headerWidth j.n) high ⟨.guarded,305,aux⟩ (by rw [Systematic.visit,point];rfl)
    q.member go (eq.trans_lt limit) hk (by rw [eq];exact miss)).trans ?_
  rw [eq]

end Loading

end
end Gacs.Paper.Frontier.WorkBand
