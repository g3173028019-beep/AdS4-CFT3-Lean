import AdS4CFT3.DiskQESAngularHomogeneousAnchorEndpointFlux
import AdS4CFT3.DiskQESAngularPhysicalAxisReflectionFTC
import AdS4CFT3.DiskQESAngularSourcedModeBoundaryFlux
import AdS4CFT3.DiskQESAngularPositiveModeAxisEnergyFlux

/-!
# Exact physical boundary Green readout of the normalizable flux
For a genuine finite-energy positive-frequency sourced mode u,
the homogeneous regular boundary-source probe U_q has actual
boundary height 1 and known radial current. The shifted
Wronskian tends to ℓ at the conformal boundary by u/t³
finite and t p U_q′ finite. At the physical axis its derivative
is integrable source work, hence its limit exists. The other
terms vanish there and U_q u′ is actually integrable on the
axis strip; linear degeneracy of p forces that Wronskian
limit to vanish. Thus the true normalizable radial flux
is exactly ℓ=∫[A U_q′−q B U_q], without assuming a boundary
expansion or a finite unweighted axis derivative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk AnnularRT

theorem positive_mode_anchor_wronskian_rim_limit {q : ℕ} (Q : 0<q) {u A : ℝ→ℝ} {ℓ : ℝ}
    (F : Tendsto (fun t=>radialWeight t*deriv u t) (𝓝[>] (0:ℝ)) (𝓝 ℓ))
    (N : Tendsto (fun t=>u t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)))
    (A0 : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (physicalShiftedModalWronskian u (U (q:ℝ)) A) (𝓝[>] (0:ℝ)) (𝓝 ℓ) := by
  have K:= (positive_anchor_rim_height q).mul (F.sub A0)
  rw [sub_zero,one_mul] at K
  have T:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have X: Tendsto (fun t=>u t*(radialWeight t*deriv (U (q:ℝ)) t)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E: Tendsto (fun t=>(u t/t^3)*(t*(radialWeight t*deriv (U (q:ℝ)) t))*t^2)
        (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using (N.mul (positive_anchor_scaled_rim_current q)).mul (T.pow 2)
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with t T
    have R:0<t:=T
    field_simp [R.ne'] <;>ring
  have E:=K.sub X
  rw [sub_zero] at E
  exact E

theorem positive_mode_anchor_wronskian_axis_zero {q : ℕ} (Q : 0<q) {u A B : ℝ→ℝ}
    (V : radialC2 u)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv u x-A x)
      ((q:ℝ)^2*angularWeight t*u t+(q:ℝ)*B t) t)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (Uax : Tendsto u (𝓝[<] (1:ℝ)) (𝓝 0))
    (Aax : Tendsto A (𝓝[<] (1:ℝ)) (𝓝 0))
    (AI : IntegrableOn (fun t=>A t*deriv (U (q:ℝ)) t) (Ioo (0:ℝ) 1) volume)
    (BI : IntegrableOn (fun t=>B t*U (q:ℝ) t) (Ioo (0:ℝ) 1) volume):
    Tendsto (physicalShiftedModalWronskian u (U (q:ℝ)) A) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  let v:=U (q:ℝ)
  let F:=physicalShiftedModalWronskian u v A
  let G:=fun t=>(q:ℝ)*v t*B t-deriv v t*A t
  have D0:∀t∈Ioo (0:ℝ) 1,HasDerivAt F (G t) t:=fun t T=>
    actual_shifted_modal_wronskian_derivative V (positive_anchor_physical_C2 q) D T
  have GI:IntervalIntegrable G volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    apply ((BI.const_mul (q:ℝ)).sub AI).congr
    exact ae_of_all _ fun t=>by change (q:ℝ)*(B t*v t)-A t*deriv v t=G t;unfold G;ring
  obtain ⟨ℓ,L⟩:=actual_integrable_derivative_axis_limit D0 GI
  have P:Tendsto (fun t=>radialWeight t*(v t*deriv u t)) (𝓝[<] (1:ℝ)) (𝓝 ℓ):=by
    have E:= (L.add (Uax.mul (positive_anchor_axis_current Q))).add ((positive_anchor_axis_height Q).mul Aax)
    simp only [zero_mul,add_zero] at E
    apply E.congr
    intro t
    change F t+u t*(radialWeight t*deriv v t)+v t*A t=radialWeight t*(v t*deriv u t)
    unfold F physicalShiftedModalWronskian
    ring
  have J0:=actual_anchor_cross_radial_slope_axis_integrable Q V R
  have J1:IntervalIntegrable (fun t=>v t*deriv u t) volume (1/2) 1:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr J0
  have J2:IntervalIntegrable (fun t=>v (1-t)*deriv u (1-t)) volume 0 (1/2):=by
    have E:IntervalIntegrable (fun t=>v (1-t)*deriv u (1-t)) volume 0 (1-(1/2)):=
      by simpa only [sub_self,sub_zero] using (J1.comp_sub_left 1).symm
    norm_num at E
    exact E
  have J3:IntegrableOn (fun t=>v (1-t)*deriv u (1-t)) (Ioo (0:ℝ) (1/2)) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp J2
  have P0:Tendsto (fun t=>radialWeight (1-t)*(v (1-t)*deriv u (1-t))) (𝓝[>] (0:ℝ)) (𝓝 ℓ):=
    P.comp actual_reflect_axis_from_rim
  have Z:ℓ=0:=integrable_linearly_degenerate_flux_zero (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<8) J3 (fun t T=>physical_radial_weight_reflected_axis_upper T) P0
  rwa [Z] at L

theorem actual_positive_mode_normalizable_green_readout {q : ℕ} (Q : 0<q) {u A B : ℝ→ℝ} {ℓ : ℝ}
    (V : radialC2 u)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv u x-A x)
      ((q:ℝ)^2*angularWeight t*u t+(q:ℝ)*B t) t)
    (R : IntegrableOn (fun t=>radialWeight t*(deriv u t)^2) (Ioo (0:ℝ) 1) volume)
    (Uax : Tendsto u (𝓝[<] (1:ℝ)) (𝓝 0))
    (Aax : Tendsto A (𝓝[<] (1:ℝ)) (𝓝 0))
    (Au : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0))
    (F : Tendsto (fun t=>radialWeight t*deriv u t) (𝓝[>] (0:ℝ)) (𝓝 ℓ))
    (N : Tendsto (fun t=>u t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)))
    (AI : IntegrableOn (fun t=>A t*deriv (U (q:ℝ)) t) (Ioo (0:ℝ) 1) volume)
    (BI : IntegrableOn (fun t=>B t*U (q:ℝ) t) (Ioo (0:ℝ) 1) volume):
    ℓ=∫t in Ioo (0:ℝ) 1,A t*deriv (U (q:ℝ)) t-(q:ℝ)*B t*U (q:ℝ) t := by
  let v:=U (q:ℝ)
  let G:=fun t=>(q:ℝ)*v t*B t-deriv v t*A t
  have D0:∀t∈Ioo (0:ℝ) 1,HasDerivAt (physicalShiftedModalWronskian u v A) (G t) t:=fun t T=>
    actual_shifted_modal_wronskian_derivative V (positive_anchor_physical_C2 q) D T
  have GI:IntervalIntegrable G volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    apply ((BI.const_mul (q:ℝ)).sub AI).congr
    exact ae_of_all _ fun t=>by change (q:ℝ)*(B t*v t)-A t*deriv v t=G t;unfold G;ring
  have L0:=positive_mode_anchor_wronskian_rim_limit Q F N Au
  have L1:=positive_mode_anchor_wronskian_axis_zero Q V D R Uax Aax AI BI
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one D0 GI L0 L1
  rw [zero_sub,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at E
  have J:(fun t=>A t*deriv v t-(q:ℝ)*B t*v t)=fun t=> -G t:=by
    funext t;unfold G;ring
  change ℓ=∫t in Ioo (0:ℝ) 1,A t*deriv v t-(q:ℝ)*B t*v t
  rw [J,integral_neg,E,neg_neg]

#print axioms actual_positive_mode_normalizable_green_readout
end AdS4CFT3.DiskQES.Angular
