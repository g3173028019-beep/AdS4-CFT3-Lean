import AdS4CFT3.DiskQESLocalScalarWeakACRepresentation

/-!
# Genuine absolutely continuous weak Jacobi first-order system
For a strictly nonzero continuous radial coefficient and a continuous
angular coefficient on a true compact interior window, the actual
weak height and current each have continuous representatives.
Their actual derivatives follow from the continuous right sides.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

structure LocalScalarJacobiFirstOrder (r s : ℝ) (p w f g A B : ℝ→ℝ)
    (q : ℕ) (u v : ℝ→ℝ) : Prop where
  heightContinuous : ContinuousOn u (Icc r s)
  fluxContinuous : ContinuousOn v (Icc r s)
  heightMeasured : u=ᵐ[volume.restrict (Ioo r s)] f
  slopeMeasured : deriv u=ᵐ[volume.restrict (Ioo r s)] g
  heightDerivative : ∀t∈Ioo r s,HasDerivAt u ((v t+A t)/p t) t
  fluxDerivative : ∀t∈Ioo r s,HasDerivAt v ((q:ℝ)^2*w t*u t+(q:ℝ)*B t) t

theorem actual_local_scalar_first_order {r s : ℝ} (RS : r<s)
    (q : ℕ) (p w f g A B : ℝ→ℝ)
    (PC : ContinuousOn p (Icc r s)) (WC : ContinuousOn w (Icc r s))
    (PN : ∀t∈Icc r s,p t≠0)
    (AC : ContinuousOn A (Icc r s)) (BC : ContinuousOn B (Icc r s))
    (W0 : ScalarWeakDerivativeOn r s f g)
    (W1 : ScalarWeakDerivativeOn r s (fun t=>p t*g t-A t)
      (fun t=>(q:ℝ)^2*w t*f t+(q:ℝ)*B t)):
    ∃u v:ℝ→ℝ,LocalScalarJacobiFirstOrder r s p w f g A B q u v := by
  let J:=fun t=>p t*g t-A t
  let F:=fun t=>(q:ℝ)^2*w t*f t+(q:ℝ)*B t
  obtain ⟨u,HU⟩:=actual_scalar_weak_AC_representative (f:=f) (g:=g) RS W0
  obtain ⟨v,HV⟩:=actual_scalar_weak_AC_representative (f:=J) (g:=F) RS W1
  have UC:ContinuousOn u (Icc r s):=HU.continuous
  have VC:ContinuousOn v (Icc r s):=HV.continuous
  let G:=fun t=>(v t+A t)/p t
  let V:=fun t=>(q:ℝ)^2*w t*u t+(q:ℝ)*B t
  have GC:ContinuousOn G (Icc r s):=(VC.add AC).div PC PN
  have KC:ContinuousOn (fun t:ℝ=>(q:ℝ)^2) (Icc r s):=continuousOn_const
  have LC:ContinuousOn (fun t:ℝ=>(q:ℝ)) (Icc r s):=continuousOn_const
  have FC:ContinuousOn V (Icc r s):=((KC.mul WC).mul UC).add (LC.mul BC)
  have Vae:J=ᵐ[volume.restrict (Ioo r s)] v:=HV.measured.symm
  have Uae:f=ᵐ[volume.restrict (Ioo r s)] u:=HU.measured.symm
  have Gae:g=ᵐ[volume.restrict (Ioo r s)] G:=by
    filter_upwards [Vae,ae_restrict_mem (μ:=volume) (s:=Ioo r s) measurableSet_Ioo] with t T U
    change J t=v t at T
    unfold J at T
    unfold G
    have N:=PN t (Ioo_subset_Icc_self U)
    apply (eq_div_iff N).mpr
    rw [mul_comm]
    exact sub_eq_iff_eq_add.mp T
  have Fae:F=ᵐ[volume.restrict (Ioo r s)] V:=by
    filter_upwards [Uae] with t T
    change f t=u t at T
    unfold F V
    rw [T]
  have GD:∀t∈Ioo r s,HasDerivAt u (G t) t:=
    HU.derivative G GC Gae
  have FD:∀t∈Ioo r s,HasDerivAt v (V t) t:=
    HV.derivative V FC Fae
  have DU:deriv u=ᵐ[volume.restrict (Ioo r s)] g:=by
    filter_upwards [Gae,ae_restrict_mem (μ:=volume) (s:=Ioo r s) measurableSet_Ioo] with t Y T
    exact (GD t T).deriv.trans Y.symm
  exact ⟨u,v,⟨UC,VC,HU.measured,DU,GD,FD⟩⟩

#print axioms actual_local_scalar_first_order
end AdS4CFT3.DiskQES.Angular
