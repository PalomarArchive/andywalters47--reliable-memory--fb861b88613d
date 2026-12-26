module

public import Gacs.Paper.Uniform.LiveProcEvents

/-! §19.11. First possible write to each narrow bank and
the order of all repeat writes. Costs and indices come from
the executable task, including the final idle gap. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
open scoped Classical
noncomputable section

namespace Proc


variable (v : Visit)

def stamp (r k : ℕ) := v.refreshCost + (k + v.passCost*r)
def markedAt := stamp v 0 v.gap
def loadedAt := stamp v 0 (loadAt v)
def storedAt (r : Fin 3) := stamp v r.val (storeAt v)
def cut := v.refreshCost + (3*v.passCost+v.gap)

theorem times : v.gap < loadAt v ∧ loadAt v + v.code ≤ storeAt v ∧
    storeAt v < v.passCost ∧ v.gap + v.s.Q ≤ loadAt v ∧ cut v < v.total := by
  have q := (stages v.s).1; have p := codePos v
  unfold loadAt storeAt cut Visit.total Visit.passCost
  omega

theorem fits (r : Fin 3) : storedAt v r < cut v := by
  have a := Nat.mul_le_mul_left v.passCost (show r.val ≤ 2 by omega)
  have g := times v
  unfold storedAt stamp cut;omega

theorem occurrence (r k : ℕ) (a : r < 3) (b : k < v.passCost) :
    event v (stamp v r k) = phase v r k := by
  have e : 0 < v.passCost := by omega
  have l := Nat.mul_le_mul_left v.passCost (show r ≤ 2 by omega)
  unfold stamp event
  rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,roundAt,ite_eq_left (by omega),
    Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ e,Nat.div_eq_of_lt b,
    Nat.mod_eq_of_lt b,zero_add]

theorem firstMark : event v (markedAt v) = .mark := by
  have t := times v
  have p := codePos v;have q := (stages v.s).1
  rw [markedAt,occurrence v _ _ (by decide) (by omega),phase,
    ite_eq_right (by omega),ite_eq_left (by omega)]

theorem firstLoad : event v (loadedAt v) = .load := by
  have t := times v; have p := codePos v
  rw [loadedAt,occurrence v _ _ (by decide) (by omega),phase,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]

theorem firstStore (r : Fin 3) : event v (storedAt v r) = .store r.val := by
  have t := times v
  rw [storedAt,occurrence v _ _ r.isLt (by omega),phase,ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem firstCommit : event v (cut v) = .commit := by
  have q := (stages v.s).1
  unfold cut event
  rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,roundAt,
    ite_eq_right (by omega),ite_eq_left (by omega)]

def ordered (t : ℕ) : Event → Prop
  | .idle => True
  | .mark => t < cut v
  | .load => markedAt v < t
  | .store _ => loadedAt v < t
  | .commit => cut v ≤ t

theorem onTime (t : ℕ) : ordered v t (event v t) := by
  have h := times v
  have p := codePos v
  have m : (t-v.refreshCost)%v.passCost ≤ t-v.refreshCost := Nat.mod_le _ _
  unfold event roundAt
  split
  · trivial
  split
  · unfold phase
    split_ifs <;> simp only [ordered,cut,markedAt,loadedAt,stamp,Nat.mul_zero,Nat.add_zero] <;> omega
  split
  · change cut v ≤ t
    unfold cut;omega
  trivial

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
