import AdS4CFT3.ThermalQuotientThermalExterior
import Mathlib.Analysis.Calculus.ImplicitContDiff
/-! The bifurcating integral branches are C¹ in a neighborhood, not
merely differentiable at the critical point. This is needed for the
first law at a nonzero source. The Besov-like radial weights never
depend on the control parameter. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
theorem qFreeState_C1 (g γ b:ℝ):ContDiffAt ℝ 1 (qFreeState g γ b) (0,b):=
  (qFree_smooth g γ b).contDiffAt_implicitFunction one_ne_zero (qFree_inv g γ b)
lemma qUV_C1 (g γ:ℝ):ContDiffAt ℝ 1 (qUVResidual g γ) (0,qFixBase g γ):=by
  let b:=qFixBase g γ;let x:QControl:=(0,b)
  have P:ContDiffAt ℝ 1 (qFreeP g γ b) x:=qReadHair.contDiff.contDiffAt.comp x (qFreeState_C1 g γ b)
  have S:ContDiffAt ℝ 1 (fun z:QControl=>z.1) x:=contDiffAt_fst
  have X:ContDiffAt ℝ 1 (fun z:QControl=> -2*z.1*qFreeP g γ b z) x:=(contDiffAt_const.mul S).mul P
  exact contDiffAt_snd.sub ((contDiffAt_const.mul P).mul (qExpR_smooth.contDiffAt.comp x X))
lemma qFixedC_C1 (g γ:ℝ):ContDiffAt ℝ 1 (qFixedC g γ) 0:=by
  let b:=qFixBase g γ;let x:QControl:=(0,b)
  have C:=qUV_C1 g γ;have E:= (qUVStrict g γ).hasFDerivAt.fderiv
  have I:(fderiv ℝ (qUVResidual g γ) (0,b) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible:=by rw[E];exact qUV_invertible g γ
  let f:=C.implicitFunction one_ne_zero I;have F:ContDiffAt ℝ 1 f 0:=C.contDiffAt_implicitFunction one_ne_zero I
  have B:f 0=b:=(C.eventually_apply_eq_iff_implicitFunction one_ne_zero I).self_of_nhds.mp rfl
  have L:Tendsto (fun z:ℝ=>(z,f z)) (𝓝 0) (𝓝 (0,b)):=tendsto_id.prodMk_nhds (B ▸ F.continuousAt.tendsto)
  have K:=L.eventually ((qUVStrict g γ).eventually_apply_eq_iff_implicitFunctionOfProdDomain (qUV_invertible g γ))
  apply F.congr_of_eventuallyEq
  filter_upwards[K,C.eventually_apply_implicitFunction one_ne_zero I] with z Z T;exact Z.mp T
theorem qFixedY_C1 (g γ:ℝ):ContDiffAt ℝ 1 (qFixedY g γ) 0:=by
  have X:ContDiffAt ℝ 1 (qFixedX g γ) 0:=contDiffAt_id.prodMk (qFixedC_C1 g γ)
  have Y:=qFreeState_C1 g γ (qFixBase g γ);rw[←qFixedX_zero] at Y;exact Y.comp 0 X
lemma qFixedR_C1 (g γ:ℝ):ContDiffAt ℝ 1 (qFixedR g γ) 0:=by
  have P:ContDiffAt ℝ 1 (qFixedP g γ) 0:=qReadHair.contDiff.contDiffAt.comp 0 (qFixedY_C1 g γ)
  exact (contDiffAt_id.mul P).exp
theorem smooth_nonzero_thermal_family (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,
    ContDiffAt ℝ 1 (fun b:ℝ=>qFixedY g γ (b^2)) a ∧ ContDiffAt ℝ 1 (fun b:ℝ=>qFixedR g γ (b^2)) a:=by
  have P:ContDiffAt ℝ 1 (fun b:ℝ=>b^2) 0:=by fun_prop
  have D:=qFixedY_C1 g γ;have E:=qFixedR_C1 g γ
  have H:ContDiffAt ℝ 1 (fun b:ℝ=>qFixedY g γ (b^2)) 0:=by
    have J:ContDiffAt ℝ 1 (qFixedY g γ) ((0:ℝ)^2):=by simpa using D
    have K:=J.comp 0 P;simpa only[Function.comp_def] using K
  have I:ContDiffAt ℝ 1 (fun b:ℝ=>qFixedR g γ (b^2)) 0:=by
    have J:ContDiffAt ℝ 1 (qFixedR g γ) ((0:ℝ)^2):=by simpa using E
    have K:=J.comp 0 P;simpa only[Function.comp_def] using K
  exact (H.eventually (by decide)).and (I.eventually (by decide))
#print axioms smooth_nonzero_thermal_family
end
end AdS4CFT3.Scalar.Thermal
