import AdS4CFT3.D4FluxActualTensorRankMaps

/-! # Explicit additive group instances of the nested true tensor kernels

The physical kernel is three nested submodules. Record the
standard inherited additive groups explicitly so the circle
actions can be formed without repeated expensive recursive
typeclass searches through the actual exact sequence. These
are the ordinary Submodule instances, not a new algebra.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorRankMapInstances
open D4FluxActualTensorHarmonicCoordinates (SH)
open D4FluxActualTensorRankMaps (STF SD VD TTKer)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
instance stfGroup (n:ℕ):AddCommGroup (STF n):=by
  letI : AddCommGroup ↥(SH n):=Submodule.addCommGroup (SH n)
  exact Submodule.addCommGroup (STF n)
instance sdGroup (n:ℕ):AddCommGroup (SD n):=Submodule.addCommGroup (SD n)
instance vdGroup (n:ℕ):AddCommGroup (VD n):=Submodule.addCommGroup (VD n)
instance ttGroup (n:ℕ):AddCommGroup (TTKer n):=Submodule.addCommGroup (TTKer n)
end D4FluxActualTensorRankMapInstances
