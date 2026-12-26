module

public import Gacs.Paper.Frontier.ReceiptPreserveRead
public import Gacs.Paper.Frontier.WorkBandContacts

/-! §§19.4–5. The reference codeword required for the two-interval result follows from an encoded observation on the actual layout. No codeword premise on received storage. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Loading Loading.Post
namespace Preserve
variable {s : Level} {r : ℕ}
set_option maxRecDepth 2400
open Live.Desk
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
  {x o : ℤ} {u w t lo hi cut : Time} {i n k : ℕ} {d h : Bool} {base : Fin 2 → ℕ}
  {ink : Ribbon.Ink}
local notation "localCell" => Post.memory

theorem fromBlock (v : Block j.L.S j.s.Q) (z : j.U.S)
    (code : Ribbon.encoded (p:=a.frame) (n:=j.n) a.scale v z) :
    Exact (s:=j.s) a.scale (Ribbon.bands a.frame j.n v) := by
  unfold Ribbon.encoded at code
  dsimp only at code
  refine ⟨Recover.single (Ribbon.scalarInput j.s a.degree z),?_⟩
  exact (Ribbon.values (p:=a.frame) (n:=j.n) a.scale v).trans
    ((congrArg Recover.single code).trans
      (Recover.encode (header_room j.s a.scale) (Ribbon.scalarInput j.s a.degree z)))

theorem source (issued : Post.native a j o t) :
    Exact (s:=j.s) a.scale (Ribbon.bands a.frame j.n (block j.s j.L j.h o t)) :=
  fromBlock a j _ _ issued.2

end Preserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

