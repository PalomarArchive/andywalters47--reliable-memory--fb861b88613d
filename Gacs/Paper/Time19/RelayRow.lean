module

public import Gacs.Paper.Time19.RelayPrior

/-! The retained scalar traverses a staggered row. Each step consumes at most two units of age and the final idle age uses the last real write. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Fifteen Gacs.Paper.Uniform
open Frontier.Caller Frontier.Caller.Field Stage WorkBand
open Live Live.Systematic Live.Parity Live.Caller.Last Live.Caller.Ballots
open scoped Classical Template.Eval Control
noncomputable section

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v : Time} {pivot i k : ℕ}


variable (b : Stretch j o lo hi pivot) {bit : Bool}

def Basis (o : ℤ) (lo hi : Time) (bit : Bool) :=
  ∀ t ∈ Set.Icc lo hi, firstAge j.s ≤ heightAt j o 0 t → heightAt j o 0 t < endAge j.s →
    (bank a.frame j.n (atPitch a j o t 0)).retained = bit

variable (first : Basis a j o lo hi bit)
include b first

theorem reaches (on : i < j.s.Q) (dt : t ∈ Set.Icc lo hi)
    (low : firstAge j.s + 2*i ≤ heightAt j o i t) (high : heightAt j o i t < endAge j.s) :
    wireIn a j o i t = bit := by
  induction i generalizing t with
  | zero =>
    rw [wireIn,ite_eq_left rfl]
    exact first t dt (by omega) high
  | succ i ih =>
    have prev : i < j.s.Q := by omega
    have r := (b.strip.rows t dt).2.1
    have left : heightAt j o i t ≤ heightAt j o (i+1) t + 1 :=
      pitch_distance (s:=j.s) (n:=1) r on i prev (by omega) (by omega)
    have right : heightAt j o (i+1) t ≤ heightAt j o i t + 1 :=
      pitch_distance (s:=j.s) (n:=1) r prev (i+1) on (by omega) (by omega)
    obtain ⟨u,du,earlier,last,code⟩ := prevWire a j b prev dt (by omega) (by omega)
    rw [wireIn,ite_eq_right (Nat.succ_ne_zero i),Nat.succ_sub_one]
    exact code.trans (ih prev du earlier last)

omit b first in
theorem space : Desk.stem Access.fixed j.s < j.s.Q := by
  have fee : Desk.stem Access.fixed j.s + 1 ≤ Height.checks j.s * (54*j.s.P) :=
    a.space j.n
  have h := Height.header j.s a.scale
  have room : Height.checks j.s * (54*j.s.P) ≤ j.s.Q :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right (Height.checks j.s) 8)).trans h
  exact fee.trans room

def voteValue (bit : Bool) : Option (Fin 3) → Bool
  | none => bit
  | some _ => false

theorem foundation (ell : Option (Fin 3)) (dt : t ∈ Set.Icc lo hi)
    (old : clockAt a j o (Desk.stem Access.fixed j.s) t = pulseAt j.s ell) :
    let i := Desk.stem Access.fixed j.s
    readRule a j o lo t i (pulseAt j.s ell - 2) (clockAt a j o i t)
      (pin a j Header.prepared) (fun _ => voteValue bit ell) := by
  intro i q r begin' end' call past before
  have on : i < j.s.Q := space a j
  have dq : q ∈ Set.Icc lo hi := ⟨begin'.le,call.before.le.trans (end'.trans dt.2)⟩
  have dr : r ∈ Set.Icc lo hi := ⟨begin'.le.trans call.before.le,end'.trans dt.2⟩
  have view := cutView a j b on dq dr call.called
  obtain ⟨aux,adv,e⟩ := view.effect
  let z := sampleAt a j o i q
  have bound := (Live.Caller.Ballots.times ell (charge a j)).2.2.2
  change clockAt a j o i t = _ at old
  have move := computes z aux view.member view.addr view.day (by omega : clockAt a j o i q < j.s.process)
  split
  · rename_i atStart
    cases ell with
    | none =>
      change heightAt j o i q = endAge j.s + 1 - 2 at atStart
      have low : firstAge j.s + 2*i ≤ heightAt j o i q := by unfold endAge at atStart;omega
      have high : heightAt j o i q < endAge j.s := by unfold endAge at *;omega
      exact (writeWire a j b on dq dr call.called (by omega) high
        (.inr ⟨rfl,rfl⟩)).trans (reaches a j b first on dq low high)
    | some l =>
      have out := Live.Caller.Last.call ⟨.guarded,305,aux⟩ j.s z false adv
        (Live.Caller.Last.early _ z (by
      have := view.day
      change (sampleAt a j o i q).center.head.age < j.s.process
      omega)) (k:=Header.prepared) (by decide) (by decide) (Local.fill (b:=false))
        (by rw [move,atStart];exact resetPin (charge a j) l)
      exact (e Header.prepared (by decide)).trans out
  have out := Live.Caller.Last.call ⟨.guarded,305,aux⟩ j.s z false adv
    (Live.Caller.Last.early _ z (by
      have := view.day
      change (sampleAt a j o i q).center.head.age < j.s.process
      omega)) (k:=Header.prepared) (by decide) (by decide) Local.keep (by
      rw [move];exact stay (charge a j) ell i (by omega) (before.trans_eq old))
  change _ = z.center.old.narrow Header.prepared at out
  rw [show z.center.old = _ from view.old] at out
  exact (e Header.prepared (by decide)).trans out

end
end Gacs.Paper.Frontier.Time19
