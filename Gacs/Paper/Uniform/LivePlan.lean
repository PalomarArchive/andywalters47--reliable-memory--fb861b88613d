module

public import Gacs.Paper.Uniform.LiveSwitch

/-! §§18–19. The same finite post, timing and coding prescription
is used at the physical level and by the uniform compiler. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access

structure Plan where
  mode : Reading
  setup : ℕ
  codec : Need → Live.Rows

end Gacs.Paper.Uniform.Live.Access
