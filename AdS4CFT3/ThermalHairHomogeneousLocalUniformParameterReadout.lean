import AdS4CFT3.ThermalHairHomogeneousUniformMovingRadialReadout
import AdS4CFT3.ThermalHairHomogeneousUniformRadialMixedDerivative

/-! # Local moving compact profile readouts

A compact nonlinear profile may diverge at the UV endpoint,
so use a nonsingular local radial window instead of requiring
global continuity at u=0 or 1. The same uniform Banach first
jet gives ordinary parameter derivatives at fixed coordinate,
moving-coordinate derivatives, and mixed derivative
commutation when the physical radial derivative admits such
a profile. No higher parameter differentiability is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure LocalUniformParameterReadout (t u:ℝ) (F:ℝ→ℝ→E) : Prop where
  rep : ∃l h:ℝ,∃U:u∈Ioo l h,
    ∃Q:ℝ→C(Icc l h,E),∃Q1:C(Icc l h,E),
      HasDerivAt Q Q1 t∧
      (∀ᶠ s in 𝓝 t,∀x∈Ioo l h,F s x=uniformRadialReadout (U.1.trans U.2).le (Q s) x)

namespace LocalUniformParameterReadout
variable {t u:ℝ} {F:ℝ→ℝ→E} (A:LocalUniformParameterReadout t u F)
include A

theorem parameter :DifferentiableAt ℝ (fun s=>F s u) t:=by
  obtain ⟨l,h,U,Q,Q1,H,D⟩:=A.rep
  exact ((uniform_fixed_profile_readout_jet (U.1.trans U.2).le H).congr_of_eventuallyEq
    (D.mono fun _ E=>E u U)).differentiableAt

theorem moving_parameter {x:ℝ→ℝ} {dx:ℝ} (X:x t=u) (D:HasDerivAt x dx t)
    (F0:DifferentiableAt ℝ (F t) u):
    HasDerivAt (fun s=>F s (x s))
      (deriv (fun s=>F s u) t+dx • deriv (F t) u) t:=by
  obtain ⟨l,h,U,Q,Q1,H,E⟩:=A.rep
  let L:l≤h:=(U.1.trans U.2).le
  have near:F t=ᶠ[𝓝 u] uniformRadialReadout L (Q t):=by
    filter_upwards [isOpen_Ioo.mem_nhds U] with y Y
    exact E.self_of_nhds y Y
  have Q0:HasDerivAt (uniformRadialReadout L (Q t)) (deriv (F t) u) u:=
    F0.hasDerivAt.congr_of_eventuallyEq near.symm
  have jet:HasDerivAt (fun s=>F s u) (uniformRadialReadout L Q1 u) t:=
    (uniform_fixed_profile_readout_jet L H).congr_of_eventuallyEq (E.mono fun _ E=>E u U)
  have M:=uniform_moving_radial_readout_jet L H D (X.symm ▸ Q0.differentiableAt)
  rw [X,Q0.deriv,←jet.deriv] at M
  apply M.congr_of_eventuallyEq
  have inside:∀ᶠ s in 𝓝 t,x s∈Ioo l h:=D.continuousAt.eventually (isOpen_Ioo.mem_nhds (X.symm ▸ U))
  filter_upwards [inside,E] with s S Es
  exact Es (x s) S

end LocalUniformParameterReadout

variable [CompleteSpace E]
theorem local_uniform_readout_mixed_derivatives
    {t u l h:ℝ} (U:u∈Ioo l h) {F G:ℝ→ℝ→E}
    (P:LocalUniformParameterReadout t u F)
    (Q:LocalUniformParameterReadout t u G)
    (H:∀ᶠ s in 𝓝 t,∀x∈Ioo l h,HasDerivAt (F s) (G s x) x):
    HasDerivAt (fun x=>deriv (fun s=>F s x) t)
      (deriv (fun s=>G s u) t) u:=by
  obtain ⟨a,b,W,K,K1,D,Krep⟩:=Q.rep
  let a':=max a l
  let b':=min b h
  have V:u∈Ioo a' b':=⟨max_lt W.1 U.1,lt_min W.2 U.2⟩
  have H0:∀ᶠ s in 𝓝 t,∀x∈Ioo a' b',HasDerivAt (F s) (G s x) x:=by
    filter_upwards [H] with s Hs x X
    exact Hs x ⟨(le_max_right a l).trans_lt X.1,X.2.trans_le (min_le_right b h)⟩
  have C:∀ᶠ s in 𝓝 t,∀x∈Ioo a' b',G s x=uniformRadialReadout (W.1.trans W.2).le (K s) x:=by
    filter_upwards [Krep] with s Es x X
    exact Es x ⟨(le_max_left a l).trans_lt X.1,X.2.trans_le (min_le_left b h)⟩
  -- Restrict the existing Banach profile to the shared smaller window.
  let k: Icc a' b'→Icc a b:=fun x=>⟨x.1,(le_max_left a l).trans x.2.1,x.2.2.trans (min_le_left b h)⟩
  have kc:Continuous k:=continuous_subtype_val.subtype_mk _
  let restrictMap:C(Icc a b,E)→L[ℝ] C(Icc a' b',E):=
    ContinuousMap.compCLM ℝ E ⟨k,kc⟩
  have D':HasDerivAt (fun s=>restrictMap (K s)) (restrictMap K1) t:=
    by simpa only [Function.comp_def] using restrictMap.hasFDerivAt.comp_hasDerivAt t D
  have readout_eq (J:C(Icc a b,E)) {x:ℝ} (X:x∈Ioo a' b'):
      uniformRadialReadout (V.1.trans V.2).le (restrictMap J) x=
        uniformRadialReadout (W.1.trans W.2).le J x:=by
    change J (k (uniformRadialClamp (V.1.trans V.2).le x))=J (uniformRadialClamp (W.1.trans W.2).le x)
    apply congrArg J
    apply Subtype.ext
    rw [uniformRadialClamp_interior _ (Ioo_subset_Icc_self X)]
    exact (uniformRadialClamp_interior _ ⟨(le_max_left a l).trans X.1.le,X.2.le.trans (min_le_left b h)⟩).symm
  have H':∀ᶠ s in 𝓝 t,∀x∈Ioo a' b',
      HasDerivAt (F s) (uniformRadialReadout (V.1.trans V.2).le (restrictMap (K s)) x) x:=by
    filter_upwards [H0,C] with s Hs Cs x X
    rw [readout_eq _ X,←Cs x X]
    exact Hs x X
  obtain ⟨A,B⟩:=uniform_radial_parameter_mixed_jet V P.parameter.hasDerivAt D' H'
  have G0:HasDerivAt (fun s=>G s u) (uniformRadialReadout (V.1.trans V.2).le (restrictMap K1) u) t:=by
    rw [readout_eq _ V]
    exact (uniform_fixed_profile_readout_jet (W.1.trans W.2).le D).congr_of_eventuallyEq
      (Krep.mono fun _ Es=>Es u W)
  exact A.congr_deriv G0.deriv.symm

#print axioms LocalUniformParameterReadout.moving_parameter
#print axioms local_uniform_readout_mixed_derivatives
end AdS4CFT3.Scalar.Thermal.Homogeneous
