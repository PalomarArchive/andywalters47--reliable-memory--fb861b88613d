module

public import Gacs.Paper.Uniform.EvalPlaces
public import Gacs.Paper.Uniform.FixedWrite

/-! I → 19.6. Addresses of positions on Cpt.Output are
computed from the old reader's two terminal descriptors.
Both widths are charged in the parameter text. The saturation
at the colony boundary is inactive whenever the simulated
frame fits. The actual output segment begins at address one. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier
open scoped Classical
noncomputable section

def limit (s : Level) := min s.Q (Binary.width s.next)
def crest (s : Level) := min s.Q (Binary.head s.next).width
def target (s : Level) (l : Lane) := 1 + offset (limit s) (crest s) l

def totalWord : Num 1 (fun x => limit x.s) := Num.named 23 (fun _ => rfl)
def totalHead : Num 1 (fun x => crest x.s) := Num.named 24 (fun _ => rfl)

def pointing (l : Lane) : Num 3 (fun x => target x.s l) :=
  match l with
  | .kind k => by
      by_cases h : k.val = 0
      · simp only [target,offset,ite_eq_left h]
        exact Num.add (Num.lit 1) (Num.sub totalWord (Num.lit (Binary.localData.width - deathSlot)))
      simp only [target,offset,ite_eq_right h]
      exact Num.lit (1+k.val)
  | .ink => Num.add (Num.lit 1) (Num.sub totalHead (Num.lit 2))
  | .ask j => Num.add (Num.lit 1)
      (Num.sub totalWord (Num.lit (Binary.localData.width - skip j)))

def address (x : Sample) := x.data.center.2.1.core.val.addr.val

def atSource (l : Lane) : Gate 67 (fun x => address x = (target x.s l:ℤ)) :=
  (headIn none).addr.eq (Signed.ofNat (pointing l)).widen

def before (l : Lane) : Gate 66 (fun x => address x < (target x.s l:ℤ)) :=
  (headIn none).addr.lt (Signed.ofNat (pointing l)).widen

theorem head_le (s : Level) : (Binary.head s).width ≤ Binary.width s := by
  simp only [Binary.width,Binary.record,Binary.cell,Binary.pair,Binary.via]
  omega

theorem header_room (s : Level) (a : Upper.Sizes) :
    Binary.width s.next ≤ Upper.total s a := by
  change Binary.width s.next ≤ Binary.width s.next + a.utility + _
  omega

theorem from_space (s : Level) (a : Upper.Sizes) (P : Rules) (A : ℕ)
    (h : (Fabric.bill P A s a).space + 1 ≤ s.Q) :
    Binary.width s.next + 1 < s.Q := by
  have k := base_length P (text P (settings s a)).length (Upper.total s a)
  change lengthBound P (text P (settings s a)).length (Upper.total s a) + 1 + 1 ≤ s.Q at h
  have w := header_room s a
  omega

theorem exact_place {s : Level} (h : Binary.width s.next ≤ s.Q) (l : Lane) :
    target s l = 1 + place s.next l := by
  unfold target limit crest
  rw [min_eq_right h,min_eq_right ((head_le _).trans h)]
  rfl

theorem at_bit {s : Level} (h : Binary.width s.next + 1 < s.Q)
    (d : Control.D s.next) (l : Lane) :
    target s l < s.Q ∧
    bears (Binary.code d) (target s l - 1) (expected d l) := by
  have k := labelled d l
  have w : place s.next l < Binary.width s.next := k.choose
  rw [exact_place (by omega),Nat.add_sub_cancel_left]
  exact ⟨by omega,k⟩

end
end Gacs.Paper.Uniform.Template.Eval
