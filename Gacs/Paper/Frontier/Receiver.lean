module

public import Gacs.Paper.Frontier.ReceiptFusionPick
public import Gacs.Paper.Frontier.Deployed
public import Gacs.Paper.Uniform.LiveReaderLiteral

/-! §§11.6, 19, 20.7. A fixed installation of the two-rail reader. Choose K = 2^46 for the overlap of the receipt windows. Control, the 305 setup and the abstract work bill are unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Gacs.Paper.Uniform.Live.Recover
noncomputable section

/-- §11's free scale is picked before histories. The larger cut-off
is paid by the same plan as all control and service requirements. -/
def Ribbon.receiver305 (g : Goal) :=
  (ReceiptFusion.roomPossible g (2^46) (by decide) (Receiver.literal 305 128)).choose

def Assembly.receiver : Installation :=
  Assembly.install (Receiver.literal 305 128) (2^46) (by decide) Ribbon.receiver305

theorem Ribbon.compact305 (g : Goal) (n : ℕ) :
    ReceiptFusion.compact ⟨(Ribbon.receiver305 g).layout,n⟩ (Ribbon.receiver305 g).degree :=
  (ReceiptFusion.roomPossible g (2^46) (by decide) (Receiver.literal 305 128)).choose_spec n

theorem Ribbon.room1024 (g : Goal) : 1024 ≤ (Ribbon.receiver305 g).layout.K :=
  (show 1024 ≤ 2^46 by decide).trans (Ribbon.receiver305 g).cost.ge

theorem receiverDesign (g : Goal) :
    Assembly.receiver.design g = (Ribbon.receiver305 g).design := rfl

end
end Gacs.Paper.Frontier
