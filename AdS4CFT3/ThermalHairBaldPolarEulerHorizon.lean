import AdS4CFT3.ThermalHairBaldPolarEulerMaster
import AdS4CFT3.ThermalHairBaldPolarOvertoneHorizon

/-!
# Nonzero, genuinely ingoing, reconstructed polar Einstein metric

Smoothness of the Gauss factor is not alone sufficient for a stationary
metric: two apparent horizon poles must cancel when reconstructing the
advanced shift. We use the radial Gauss identity for that cancellation
and differentiate the Euler moments to certify that the whole advanced
frame, including the mixed size equation, is continuous at the horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open AdS4CFT3.Scalar.Thermal Set Filter Complex
open scoped Topology

def oddSlope (lam : ℝ) (z : ℂ) (r : ℝ) :=2*(r:ℂ)⁻¹*D lam z r
def evenSlope (lam : ℝ) (z : ℂ) (r : ℝ) :=
  2*D lam z r+4*((r:ℂ)⁻¹)^2*deriv (deriv (shape lam z)) (coord r)

def advanced (lam : ℝ) (z : ℂ) (r : ℝ) :=
  Overtone.regular r lam z (F lam z r) (oddSlope lam z r) (evenSlope lam z r) (smooth z r)

theorem horizontal_identity {lam r : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (rp : 0<r) :
    (1-(r:ℂ)⁻¹^2)*evenSlope lam z r-2*(z+1)*(r:ℂ)⁻¹*oddSlope lam z r-
      ((lam:ℂ)+z*(z+1))*F lam z r=0 :=by
  have j:=true_gauss lp zp (show 0<coord r from sq_pos_of_pos (inv_pos.mpr rp))
  dsimp only [evenSlope,oddSlope,F,D,coord] at *;push_cast at j
  linear_combination (norm:=ring) 4*j

theorem canonical_advanced_normal {r : ℝ} (rp : 0<r) (u v z : ℂ) :
    normal r z u v=Overtone.normalShape z (r:ℂ)⁻¹ u (2*(r:ℂ)⁻¹*v) :=by
  dsimp [normal,f,Overtone.normalShape]
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;> ring

theorem smooth_second_at_tip {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    ContinuousAt (deriv (deriv (shape lam z))) 1 :=by
  obtain ⟨A,B⟩:=parameter_domain lp zp
  have J:=((moment_deriv A.le B (by norm_num : 0<(1/2:ℝ)) (by norm_num : 0<(1:ℝ)) 2).continuousAt.const_mul
    (a lam z*(a lam z+1)))
  apply J.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (0:ℝ)<1)] with u up
  exact (euler_jets A.le B (by norm_num : 0<(1/2:ℝ)) up).2.deriv

theorem regular_frame {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    ContinuousAt (fun r : ℝ=>asFields (advanced lam z r)) 1 :=by
  have C:ContinuousAt coord 1:=by unfold coord;fun_prop (disch:=norm_num)
  have at1:coord 1=1:=by norm_num [coord]
  have f:ContinuousAt (F lam z) 1:=(show ContinuousAt (shape lam z) (coord 1) by
    rw [at1];exact (shape_jets lp zp zero_lt_one).1.continuousAt).comp C
  have d:ContinuousAt (D lam z) 1:=(show ContinuousAt (deriv (shape lam z)) (coord 1) by
    rw [at1];exact (shape_jets lp zp zero_lt_one).2.continuousAt).comp C
  have dd:ContinuousAt (fun r=>deriv (deriv (shape lam z)) (coord r)) 1:=
    (show ContinuousAt (deriv (deriv (shape lam z))) (coord 1) by rw [at1];exact smooth_second_at_tip lp zp).comp C
  have v:ContinuousAt (oddSlope lam z) 1:=by unfold oddSlope;fun_prop (disch:=first | assumption | norm_num)
  have w:ContinuousAt (evenSlope lam z) 1:=by unfold evenSlope;fun_prop (disch:=first | assumption | norm_num)
  have t:ContinuousAt (smooth z) 1:=by unfold smooth;fun_prop (disch:=norm_num)
  exact Overtone.frame_continuity lam z f v w t

theorem true_ingoing {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (zn : z≠0) (γ : ℂ) :
    Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z (metric lam z)
      (phase z) (advanced lam z) (advanced lam z 1) :=by
  have ln:(lam:ℂ)+2≠0:=by exact_mod_cast (show lam+2≠0 by linarith)
  have p (r : ℝ) (er : 1<r):1+(r:ℂ)⁻¹≠0:=by
    have rp:0<r:=by linarith
    exact_mod_cast (show 1+r⁻¹≠0 by positivity)
  refine ⟨(regular_frame lp zp).tendsto.mono_left nhdsWithin_le_nhds,Eventually.of_forall (fun _=>Complex.exp_ne_zero _),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r er
    have rp:0<r:=zero_lt_one.trans er
    unfold metric reconstruct ψ momentum amplitude
    rw [canonical_advanced_normal rp]
    exact (Overtone.optical_lift (nonzero_radius er) (speed_nonzero er) (p r er) ln _ _ _ (phase z r) (smooth z r)
      (horizontal_identity lp zp rp)).symm
  · filter_upwards [self_mem_nhdsWithin] with r er
    have rp:0<r:=zero_lt_one.trans er
    unfold metric reconstruct ψ momentum amplitude
    rw [canonical_advanced_normal rp]
    exact Overtone.optical_mixed (nonzero_radius er) (speed_nonzero er) (p r er) ln zn _ _ _ (phase z r) (smooth z r) γ
      (horizontal_identity lp zp rp)

theorem tip_nonzero {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    ∃c : ℂ,c≠0 ∧ Tendsto (fun r=>ψ lam z r/phase z r) (𝓝[>]1) (𝓝 c) :=by
  have C:Tendsto coord (𝓝[>]1) (𝓝 1):=by
    have c:ContinuousAt coord 1:=by unfold coord;fun_prop (disch:=norm_num)
    simpa [coord] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 1))
  have q:=(shape_jets lp zp zero_lt_one).1.continuousAt.tendsto.comp C
  refine ⟨_,mul_ne_zero (Complex.exp_ne_zero _) (horizon_shape lp zp),((smooth_tip z).mul q).congr' ?_⟩
  filter_upwards with r;dsimp [ψ,F,amplitude];field_simp [show phase z r≠0 from Complex.exp_ne_zero _]

#print axioms true_ingoing
#print axioms tip_nonzero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
