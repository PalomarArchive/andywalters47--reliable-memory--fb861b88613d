module

public import Gacs.Paper.Uniform.LiveSizes
public import Gacs.Paper.Uniform.LiveAccess

/-! I → F. Every working register comes from an actual old
scalar field. No decoder or old scheduling data are passed
as free inputs. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open Digits
local infixr:65 " ⋄ " => Digits.both
noncomputable section

variable {m d : ℕ}

def Inlet.separate {α β : Type} (A : Sample → Digits α) (B : Sample → Digits β)
    (a : Sample → α) (b : Sample → β) (s : Power m d A)
    (z : Inlet m d (fun x => (A x).both (B x)) (fun x => (a x,b x))) :
    Inlet m (d+1) A a × Inlet m (d+1) B b :=
  ⟨Inlet.left s z,Inlet.right s z⟩

namespace Access
def memory (k : Nine.Direction) (x : Sample) := (read k x).scalar

def cylinder (m : ℕ) (k : Nine.Direction) : Inlet m 31
    (fun x => Store.format x.s) (fun x => Store.strip (memory k x)) :=
  ⟨_,(Form.use (f := inner k) (readInner k)).mod (Names.long m).widen,
    fun x => by
      have inv : ∀ p v, Store.strip (Store.replace p v) = v := by
        rintro p ⟨a,b,c,d,e,f,g,h,i,j,y⟩
        simp [Store.strip,Store.replace]
      exact (inv (panel k x) _).symm⟩

end Access

structure RegisterIn (m d : ℕ) (v : Sample → Memory) where
  fresh : Inlet m d (fun _ => Digits.flag) (fun x => (v x).fresh)
  latch : Inlet m d (fun x => Store.latch x.s) (fun x => (v x).latch)
  rack : Inlet m d (fun x => Store.rack x.s) (fun x => (v x).rack)
  courier : Inlet m d (fun x => (Store.header x.s).optional.pair) (fun x => (v x).courier)
  command : Inlet m d (fun _ => Digits.flag.array 3) (fun x => (v x).votes.command)
  joined : Inlet m d (fun x => Store.order x.s) (fun x => (v x).votes.joined)
  broadcast : Inlet m d (fun x => Store.order x.s) (fun x => (v x).votes.broadcast)
  order : Inlet m d (fun x => Store.order x.s) (fun x => (v x).votes.order)
  retained : Inlet m d (fun _ => Digits.flag) (fun x => (v x).retained)
  drawn : Inlet m d (fun _ => Digits.flag) (fun x => (v x).drawn)
  narrow : Inlet m d (fun _ => Digits.flag.array Ribbon.count) (fun x => fun i : Fin Ribbon.count => (v x).narrow i.val)

namespace RegisterIn

def openAll (v : Sample → Memory)
    (w : Inlet m 31 (fun x => Store.format x.s) (fun x => Store.strip (v x))) :
    RegisterIn m 41 v := by
  let t0 := Inlet.separate (fun _ => Digits.flag)
    (fun x => Store.latch x.s ⋄ Store.rack x.s ⋄ (Store.header x.s).optional.pair ⋄ Digits.flag.array 3 ⋄ Store.order x.s ⋄ Store.order x.s ⋄ Store.order x.s ⋄ Digits.flag ⋄ Digits.flag ⋄ Digits.flag.array Ribbon.count)
    (fun x => (v x).fresh) (fun x => ((v x).latch,((v x).rack,((v x).courier,((v x).votes.command,((v x).votes.joined,((v x).votes.broadcast,((v x).votes.order,((v x).retained,((v x).drawn,fun i : Fin Ribbon.count => (v x).narrow i.val))))))))))
    ((Sizes.bit m).widen (e := 31)) w
  let t1 := Inlet.separate (fun x => Store.latch x.s)
    (fun x => Store.rack x.s ⋄ (Store.header x.s).optional.pair ⋄ Digits.flag.array 3 ⋄ Store.order x.s ⋄ Store.order x.s ⋄ Store.order x.s ⋄ Digits.flag ⋄ Digits.flag ⋄ Digits.flag.array Ribbon.count)
    (fun x => (v x).latch) (fun x => ((v x).rack,((v x).courier,((v x).votes.command,((v x).votes.joined,((v x).votes.broadcast,((v x).votes.order,((v x).retained,((v x).drawn,fun i : Fin Ribbon.count => (v x).narrow i.val)))))))))
    ((Sizes.latch m).widen (e := 32)) t0.2
  let t2 := Inlet.separate (fun x => Store.rack x.s)
    (fun x => (Store.header x.s).optional.pair ⋄ Digits.flag.array 3 ⋄ Store.order x.s ⋄ Store.order x.s ⋄ Store.order x.s ⋄ Digits.flag ⋄ Digits.flag ⋄ Digits.flag.array Ribbon.count)
    (fun x => (v x).rack) (fun x => ((v x).courier,((v x).votes.command,((v x).votes.joined,((v x).votes.broadcast,((v x).votes.order,((v x).retained,((v x).drawn,fun i : Fin Ribbon.count => (v x).narrow i.val))))))))
    ((Sizes.rack m).widen (e := 33)) t1.2
  let t3 := Inlet.separate (fun x => (Store.header x.s).optional.pair)
    (fun x => Digits.flag.array 3 ⋄ Store.order x.s ⋄ Store.order x.s ⋄ Store.order x.s ⋄ Digits.flag ⋄ Digits.flag ⋄ Digits.flag.array Ribbon.count)
    (fun x => (v x).courier) (fun x => ((v x).votes.command,((v x).votes.joined,((v x).votes.broadcast,((v x).votes.order,((v x).retained,((v x).drawn,fun i : Fin Ribbon.count => (v x).narrow i.val)))))))
    ((Sizes.courier m).widen (e := 34)) t2.2
  let t4 := Inlet.separate (fun _ => Digits.flag.array 3)
    (fun x => Store.order x.s ⋄ Store.order x.s ⋄ Store.order x.s ⋄ Digits.flag ⋄ Digits.flag ⋄ Digits.flag.array Ribbon.count)
    (fun x => (v x).votes.command) (fun x => ((v x).votes.joined,((v x).votes.broadcast,((v x).votes.order,((v x).retained,((v x).drawn,fun i : Fin Ribbon.count => (v x).narrow i.val))))))
    ((Sizes.command m).widen (e := 35)) t3.2
  let t5 := Inlet.separate (fun x => Store.order x.s)
    (fun x => Store.order x.s ⋄ Store.order x.s ⋄ Digits.flag ⋄ Digits.flag ⋄ Digits.flag.array Ribbon.count)
    (fun x => (v x).votes.joined) (fun x => ((v x).votes.broadcast,((v x).votes.order,((v x).retained,((v x).drawn,fun i : Fin Ribbon.count => (v x).narrow i.val)))))
    ((Sizes.order m).widen (e := 36)) t4.2
  let t6 := Inlet.separate (fun x => Store.order x.s)
    (fun x => Store.order x.s ⋄ Digits.flag ⋄ Digits.flag ⋄ Digits.flag.array Ribbon.count)
    (fun x => (v x).votes.broadcast) (fun x => ((v x).votes.order,((v x).retained,((v x).drawn,fun i : Fin Ribbon.count => (v x).narrow i.val))))
    ((Sizes.order m).widen (e := 37)) t5.2
  let t7 := Inlet.separate (fun x => Store.order x.s)
    (fun _ => Digits.flag ⋄ Digits.flag ⋄ Digits.flag.array Ribbon.count)
    (fun x => (v x).votes.order) (fun x => ((v x).retained,((v x).drawn,fun i : Fin Ribbon.count => (v x).narrow i.val)))
    ((Sizes.order m).widen (e := 38)) t6.2
  let t8 := Inlet.separate (fun _ => Digits.flag)
    (fun _ => Digits.flag ⋄ Digits.flag.array Ribbon.count)
    (fun x => (v x).retained) (fun x => ((v x).drawn,fun i : Fin Ribbon.count => (v x).narrow i.val))
    ((Sizes.bit m).widen (e := 39)) t7.2
  let t9 := Inlet.separate (fun _ => Digits.flag)
    (fun _ => Digits.flag.array Ribbon.count)
    (fun x => (v x).drawn) (fun x => fun i : Fin Ribbon.count => (v x).narrow i.val)
    ((Sizes.bit m).widen (e := 40)) t8.2
  exact {
    fresh := t0.1.widen
    latch := t1.1.widen
    rack := t2.1.widen
    courier := t3.1.widen
    command := t4.1.widen
    joined := t5.1.widen
    broadcast := t6.1.widen
    order := t7.1.widen
    retained := t8.1.widen
    drawn := t9.1
    narrow := t9.2 }

def atPort (m : ℕ) (k : Nine.Direction) : RegisterIn m 41 (Access.memory k) :=
  openAll _ (Access.cylinder m k)

end RegisterIn
end
end Gacs.Paper.Uniform.Live
