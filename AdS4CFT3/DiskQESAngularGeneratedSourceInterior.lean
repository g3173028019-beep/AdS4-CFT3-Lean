import AdS4CFT3.DiskQESAngularGeneratedAxisWeights
import AdS4CFT3.DiskQESAngularCubicSourceRimAsymptotic

/-!
# Interior continuity and true rim limits of the generated sources

The leading source is only continuous, not assumed smooth.
Its response nevertheless has continuous second jet because
the full equation expresses u″ as a continuous function of
the source and the first response jets in the regular interior.
Thus the generated cubic n/3n forcing is continuous there,
and its verified UV t³ asymptotic supplies vanishing weighted
rim limits against both Green branches.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT Renyi.Disk

def generatedOne (n : ℝ) (j : ℝ→ℝ) := sourceOne n (response n j) (responseSlope n j)
def generatedThree (n : ℝ) (j : ℝ→ℝ) := sourceThree n (response n j) (responseSlope n j)

theorem second_slope_continuous_interior {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (deriv (responseSlope n j)) t := by
  let f:=fun x:ℝ=>x*((n^2*(response n j x/x^3)*x^2/(1-x^2)+x*j x+
    2*(responseSlope n j x/x^2))/(1-x^2))
  have A:ContinuousAt (response n j) t:=(response_deriv n J T).continuousAt
  have B:ContinuousAt (responseSlope n j) t:=(response_slope_actual_diff N J T).continuousAt
  have C:=J.continuous.continuousAt (x:=t)
  have F:ContinuousAt f t:=by unfold f;fun_prop (disch:=first | exact T.1.ne' | exact pow_ne_zero _ T.1.ne' | exact (gap T.1.le T.2).ne')
  apply F.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  have H:=(response_slope_second_jet N J X)
  unfold f
  exact ((div_eq_iff X.1.ne').mp H).trans (mul_comm _ _)

theorem cubic_energy_slope_continuity {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (radialEnergySlope n j) t ∧ ContinuousAt (angularEnergySlope n j) t := by
  have A:ContinuousAt (response n j) t:=(response_deriv n J T).continuousAt
  have B:ContinuousAt (responseSlope n j) t:=(response_slope_actual_diff N J T).continuousAt
  have C:=second_slope_continuous_interior N J T
  have D:ContinuousAt ang t:=by unfold ang;fun_prop
  constructor
  · have X:ContinuousAt (fun x:ℝ=>x) t:=continuousAt_id
    exact ((X.const_mul (-2)).mul (B.pow 2)).add (((D.const_mul 2).mul B).mul C)
  · have X:ContinuousAt (fun x:ℝ=>x) t:=continuousAt_id
    have E:=(((A.const_mul 2).mul B).mul D).add ((X.const_mul 2).mul (A.pow 2))
    exact ((E.const_mul (n^2)).div (D.pow 2) (pow_ne_zero _ (ang_pos T).ne'))

theorem generated_sources_continuous {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    ContinuousOn (generatedOne n j) (Ioo 0 1) ∧ ContinuousOn (generatedThree n j) (Ioo 0 1) := by
  have V (t:ℝ) (T:t∈Ioo (0:ℝ) 1):ContinuousAt (generatedOne n j) t ∧ ContinuousAt (generatedThree n j) t:=by
    have U:ContinuousAt (response n j) t:=(response_deriv n J T).continuousAt
    have D:ContinuousAt (responseSlope n j) t:=(response_slope_actual_diff N J T).continuousAt
    have C:=J.continuous.continuousAt (x:=t)
    have A:ContinuousAt (modeRadialEnergy (responseSlope n j)) t:=(actual_radial_energy_d N J T).continuousAt
    have B:ContinuousAt (modeAngularEnergy n (response n j)) t:=(actual_angular_energy_d (n:=n) J T).continuousAt
    obtain ⟨A1,B1⟩:=cubic_energy_slope_continuity N J T
    have P:ContinuousAt radialWeight t:=(jacobi_radial_weight_d T).continuousAt
    have W:ContinuousAt angularWeight t:=by
      unfold angularWeight
      have V:ContinuousAt ang t:=by unfold ang;fun_prop
      have X:ContinuousAt (fun x:ℝ=>x^2) t:=continuousAt_id.pow 2
      exact continuousAt_const.div (X.mul V) (mul_ne_zero (pow_ne_zero 2 T.1.ne') (ang_pos T).ne')
    have W0:ContinuousAt w t:=W
    have Q1:ContinuousAt (angOne n (response n j) (responseSlope n j)) t:=(((W.const_mul n).mul U).mul (A.add (B.const_mul 3))).div_const 8
    have Q3:ContinuousAt (angThree n (response n j) (responseSlope n j)) t:=(((W.const_mul n).mul U).mul (A.sub B)).div_const 8
    let F:=fun x:ℝ=> -((n^2*w x*response n j x+j x)*(3*modeRadialEnergy (responseSlope n j) x+
         modeAngularEnergy n (response n j) x)+
        radialWeight x*responseSlope n j x*(3*radialEnergySlope n j x+angularEnergySlope n j x))/8+
      n*angOne n (response n j) (responseSlope n j) x
    let G:=fun x:ℝ=> -((n^2*w x*response n j x+j x)*(modeRadialEnergy (responseSlope n j) x-
         modeAngularEnergy n (response n j) x)+
        radialWeight x*responseSlope n j x*(radialEnergySlope n j x-angularEnergySlope n j x))/8+
      3*n*angThree n (response n j) (responseSlope n j) x
    have H0:=((W0.const_mul (n^2)).mul U).add C
    have H1:=P.mul D
    have HF:ContinuousAt F t:=(((H0.mul ((A.const_mul 3).add B)).add
      (H1.mul ((A1.const_mul 3).add B1))).neg.div_const 8).add (Q1.const_mul n)
    have HG:ContinuousAt G t:=(((H0.mul (A.sub B)).add
      (H1.mul (A1.sub B1))).neg.div_const 8).add (Q3.const_mul (3*n))
    constructor
    · apply HF.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      exact (generated_cubic_source_jet N J X).1
    · apply HG.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
      exact (generated_cubic_source_jet N J X).2
  exact ⟨fun t T=>(V t T).1.continuousWithinAt,fun t T=>(V t T).2.continuousWithinAt⟩

theorem generated_source_rim_zero {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (generatedOne n j) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (generatedThree n j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨A,B⟩:=generated_sources_uv N J
  have X:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have F:=A.mul (X.pow 3)
  have G:=B.mul (X.pow 3)
  norm_num at F G
  constructor
  · apply F.congr'
    filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
    change generatedOne n j t/t^3*t^3=generatedOne n j t
    field_simp [T.ne']
  · apply G.congr'
    filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
    change generatedThree n j t/t^3*t^3=generatedThree n j t
    field_simp [T.ne']

theorem generated_weight_rim_zero {m : ℝ} (M : 1<m) {f : ℝ→ℝ}
    (F : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (fun t=>anchorMode m t*f t) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun t=>U m t*f t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨E,_,H,_⟩:=regulated_anchors M
  have A:=H.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  rw [E] at A
  have B:=(UD m (x:=0) le_rfl zero_lt_one).continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  rw [U_zero] at B
  exact ⟨by simpa using A.mul F,by simpa using B.mul F⟩

#print axioms generated_sources_continuous
#print axioms generated_source_rim_zero
end AdS4CFT3.DiskQES.Angular
