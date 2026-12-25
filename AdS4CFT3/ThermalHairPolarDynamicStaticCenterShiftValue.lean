import AdS4CFT3.ThermalHairPolarDynamicRegularizedAdvancedCenterRows
import AdS4CFT3.ThermalHairPolarDynamicAnalyticCenterRegularization

/-!
# The static value of the removed shift quotient is physically fixed

The analytic quotient J/z at zero is the actual derivative
of the raw stationary shift. For a regular holomorphic
advanced seed satisfying the physical mixed Einstein row
at nearby nonzero frequency, the quotient's value is not
a free extra static datum: it is uniquely determined by
the actual advanced area-normal derivative and the true
metric/area/matter center values. This makes the
regularized static radial normalization explicit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex
open scoped Topology

theorem regularized_center_area_velocity_at_zero {r s:ℂ} (rn:r≠0) (sn:s≠0)
    (d Z p γ l:ℂ) {v:ℂ→Cell} {a:ℂ→Advanced} {h:ℂ→ℂ}
    (A:AnalyticAt ℂ v 0) (shiftZero:v 0 1=0)
    (raw:∀z:ℂ,v z=stationary r s z (h z) (a z))
    (hc:ContinuousAt h 0)
    (vc:ContinuousAt (fun z=>(a z).volumeJet) 0)
    (sc:ContinuousAt (fun z=>(a z).size) 0)
    (mixed:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),advancedMixedResidual r d s Z p γ l z (a z)=0):
    regularOffSlope r d s Z p γ l (regularizedCenter v 0)=h 0*(a 0).volumeJet:=by
  let u:=regularizedCenter v
  let F:=fun z=>regularOffSlope r d s Z p γ l (u z)
  let G:=fun z=>sizeNormal s z (h z) (a z)
  have eq:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),F z=G z:=by
    filter_upwards [mixed,self_mem_nhdsWithin] with z m zn
    have nonzero:z≠0:=zn
    have L:=advanced_mixed_residual_lift rn sn nonzero d Z p γ l (h z) (a z)
    rw [m,mul_zero] at L
    have R:=regularized_center_recovers_raw shiftZero z
    rw [raw z] at R
    dsimp only [F,G,u]
    rw [←offSlope_scaleShift nonzero rn,R]
    exact sub_eq_zero.mp L
  have uc:ContinuousAt u 0:=(regularized_center_analytic A).continuousAt
  have hj(i:Fin 5):ContinuousAt (fun z=>u z i) 0:=(continuous_apply i).continuousAt.comp uc
  have h0:=hj 0;have h1:=hj 1;have h2:=hj 2;have h3:=hj 3
  have Fc:ContinuousAt F 0:=by
    dsimp [F,regularOffSlope]
    fun_prop (disch:=first | assumption)
  have Gc:ContinuousAt G 0:=by
    dsimp [G,sizeNormal]
    fun_prop (disch:=first | assumption)
  have FL : Tendsto F (𝓝[≠] (0:ℂ)) (𝓝 (F 0)) := Fc.tendsto.mono_left nhdsWithin_le_nhds
  have glim : Tendsto G (𝓝[≠] (0:ℂ)) (𝓝 (G 0)) := Gc.tendsto.mono_left nhdsWithin_le_nhds
  have eq' : G =ᶠ[𝓝[≠] (0:ℂ)] F := by
    filter_upwards [eq] with z h using h.symm
  have e : F 0 = G 0 := tendsto_nhds_unique FL (Filter.Tendsto.congr' eq' glim)
  simpa only [F,G,u,sizeNormal,zero_mul,zero_div,add_zero] using e

theorem regularized_center_static_shift_value {r s d l:ℂ}
    (rn:r≠0) (sn:s≠0) (dn:d≠0) (ln:l≠0)
    (Z p γ:ℂ) {v:ℂ→Cell} {a:ℂ→Advanced} {h:ℂ→ℂ}
    (A:AnalyticAt ℂ v 0) (shiftZero:v 0 1=0)
    (raw:∀z:ℂ,v z=stationary r s z (h z) (a z))
    (hc:ContinuousAt h 0) (vc:ContinuousAt (fun z=>(a z).volumeJet) 0)
    (sc:ContinuousAt (fun z=>(a z).size) 0)
    (mixed:∀ᶠ z:ℂ in 𝓝[≠] (0:ℂ),advancedMixedResidual r d s Z p γ l z (a z)=0):
    deriv (fun z=>v z 1) 0=
      4*r^2/(l*d)*(h 0*(a 0).volumeJet-v 0 0/(2*r)-
        (Z/(2*s)-1/r)*v 0 2+γ*p*v 0 3):=by
  have E:=regularized_center_area_velocity_at_zero rn sn d Z p γ l A shiftZero raw hc vc sc mixed
  unfold regularOffSlope at E
  change v 0 0/(2*r)+l*d*regularizedCenter v 0 1/(4*r^2)+(Z/(2*s)-1/r)*v 0 2-γ*p*v 0 3=
    h 0*(a 0).volumeJet at E
  rw [regularized_center_shift_derivative] at E
  have t:4*r^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero _ rn)
  have ld:l*d≠0:=mul_ne_zero ln dn
  have e:l*d*deriv (fun z=>v z 1) 0/(4*r^2)=h 0*(a 0).volumeJet-v 0 0/(2*r)-
      (Z/(2*s)-1/r)*v 0 2+γ*p*v 0 3:=by linear_combination E
  calc
    deriv (fun z=>v z 1) 0=4*r^2/(l*d)*(l*d*deriv (fun z=>v z 1) 0/(4*r^2)):=by
      field_simp [rn,ln,dn] <;> ring
    _= _:=by rw [e]

#print axioms regularized_center_static_shift_value
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
