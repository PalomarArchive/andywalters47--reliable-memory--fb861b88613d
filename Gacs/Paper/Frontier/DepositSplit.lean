module

public import Gacs.Paper.Frontier.DepositSum

/-! §19.11. Reassemble the actual control, utility and final Rand address
from the deterministic and isolated one-bit code contributions. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Parity.Height RS
open scoped Classical
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)

theorem lastBit {s : Level} (z : Upper.Raw s (Ribbon.Solo s)) (i : ℕ) :
    Upper.readBit (Desk.narrow z) i =
    (Upper.readBit (Desk.narrow (s:=s) (a:=Ribbon.Solo s) (false,z.2)) i ^^
      (if i = Binary.width s.next + (Ribbon.Solo s).utility then z.1 else false)) := by
  let q := Binary.width s.next + (Ribbon.Solo s).utility
  by_cases h : i < q
  · have h' : i < q+1 := Nat.lt_succ_of_lt h
    rw [Upper.readBit, Upper.readBit,dite_eq_left h',dite_eq_left h',ite_eq_right h.ne]
    have x : (⟨i,h'⟩ : Fin (q+1)) = Fin.castAdd 1 ⟨i,h⟩ := rfl
    rw [x,Desk.narrow,Desk.narrow]
    simp only [Fin.append_left,Bool.xor_false]
  by_cases e : i = q
  · subst i
    have h' : q < q+1 := by omega
    rw [Upper.readBit,Upper.readBit,dite_eq_left h',dite_eq_left h',ite_eq_left rfl]
    have x : (⟨q,h'⟩ : Fin (q+1)) = Fin.natAdd q (0:Fin 1) := rfl
    rw [x,Desk.narrow,Desk.narrow]
    simp only [q,Fin.append_right,Bool.false_xor]
  have u : ¬ i < q+1 := by omega
  rw [Upper.readBit, Upper.readBit,dite_eq_right u,dite_eq_right u,ite_eq_right e]
  rfl

theorem word (z : j.U.S) :
    Ribbon.scalarInput j.s a.degree z =
      fun i k => body a j z i k ^^ pulse a j z i k := by
  funext i
  apply Stripes.equal
  intro lane
  funext k
  let t := finProdFinEquiv (i,k)
  change Stripes.stripe _ lane k = (Stripes.stripe (body a j z i) lane k ^^
    Stripes.stripe (pulse a j z i) lane k)
  simp only [body,pulse,Ribbon.scalarInput,Ribbon.scalarWord,Ribbon.pins,Stripes.stripe_bundle]
  exact lastBit (s:=j.s) z t.val

theorem joined (z : j.U.S) (i b) :
    (packet a j).code.encode (Ribbon.scalarInput j.s a.degree z) i b =
    ((packet a j).code.encode (body a j z) i b ^^
     (packet a j).code.encode (pulse a j z) i b) := by
  rw [word]
  exact stripeSum (E:=Header.identity (checks j.s) 1) (room:=header_room j.s a.scale)
    (body a j z) (pulse a j z) i b

#print axioms joined

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
