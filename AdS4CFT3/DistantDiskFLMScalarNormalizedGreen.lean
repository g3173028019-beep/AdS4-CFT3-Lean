import AdS4CFT3.DistantDiskFLMScalarAbelianPole
import AdS4CFT3.DistantDiskFLMScalarMassiveGreen

/-!
# General scalar Green function with universal AdS₄ short-distance pole

For scalar Δ>1/2 and curvature radius L>0, the actual hypergeometric
Green branch is normalized by Γ(a)Γ(b)/(4π²L² Γ(c)). It solves KG
away from its source and its invariant singularity is exactly
1/(8π²L²(s-1)), compatible with the local Euclidean four-dimensional
Hadamard normalization and s-1∼d_geo²/(2L²). The distributional
delta-source and Lorentzian analytic continuation need separate
geometric/operator-domain input.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

def greenNormalization (d L : ℝ) := 1/(4*π^2*L^2*poleAmplitude d)
def normalizedGreen (d L s : ℝ) := greenNormalization d L*invariantGreen d s

theorem normalized_constant_pos {d L : ℝ} (D : 1/2<d) (P : 0<L) :
    0<greenNormalization d L := by
  unfold greenNormalization
  have A:=pole_amplitude_pos D
  positivity

theorem green_normalization_gamma {d L : ℝ} (D : 1/2<d) (P : 0<L) :
    greenNormalization d L=Gamma (hyperA d)*Gamma (hyperB d)/
      (4*π^2*L^2*Gamma (hyperC d)) := by
  obtain ⟨A,B,C⟩:=hyper_params_pos D
  unfold greenNormalization poleAmplitude
  field_simp [pi_ne_zero,P.ne',(Gamma_pos_of_pos A).ne',
    (Gamma_pos_of_pos B).ne',(Gamma_pos_of_pos C).ne'] <;>ring

theorem argument_tends_to_pole :
    Tendsto invariantArgument (𝓝[>] (1:ℝ)) (𝓝[<] (1:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · unfold invariantArgument
    have T:ContinuousAt (fun s:ℝ=>1/s^2) 1:=by fun_prop (disch:=norm_num)
    simpa using T.continuousWithinAt.tendsto (s:=Ioi (1:ℝ))
  · filter_upwards [self_mem_nhdsWithin] with s (S:1<s)
    exact (abs_lt.mp (inverse_argument_mem S)).2

theorem unnormalized_green_pole {d : ℝ} (D : 1/2<d) :
    Tendsto (fun s:ℝ=>(s-1)*invariantGreen d s)
      (𝓝[>] (1:ℝ)) (𝓝 (poleAmplitude d/2)) := by
  have H:=(exact_hypergeometric_pole D).comp argument_tends_to_pole
  have B:ContinuousAt (fun s:ℝ=>s^(-d)*(s^2/(s+1))) 1:=by
    apply (continuousAt_id.rpow_const (Or.inl (by norm_num))).mul
    fun_prop (disch:=norm_num)
  have C:=B.continuousWithinAt.tendsto (s:=Ioi (1:ℝ))
  norm_num at C
  have J:=C.mul H
  rw [show (1/2:ℝ)*poleAmplitude d=poleAmplitude d/2 by ring] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with s (S:1<s)
  have P:s≠0:=by linarith
  have Q:s+1≠0:=by linarith
  simp only [Function.comp_apply,invariantArgument,invariantGreen,monomialSeries]
  field_simp [P,Q] <;>ring

theorem exact_normalized_invariant_pole {d L : ℝ} (D : 1/2<d) (P : 0<L) :
    Tendsto (fun s:ℝ=>(s-1)*normalizedGreen d L s)
      (𝓝[>] (1:ℝ)) (𝓝 (1/(8*π^2*L^2))) := by
  have A:=pole_amplitude_pos D
  have H:=(unnormalized_green_pole D).const_mul (greenNormalization d L)
  have E:greenNormalization d L*(poleAmplitude d/2)=1/(8*π^2*L^2):=by
    unfold greenNormalization;field_simp [pi_ne_zero,P.ne',A.ne'] <;>ring
  rw [E] at H
  apply H.congr
  intro s;unfold normalizedGreen;ring

theorem normalized_green_jets {d L : ℝ} (D : 1/2<d) :
    ChordJets (normalizedGreen d L) (fun s=>greenNormalization d L*invariantGreenD d s)
      (fun s=>greenNormalization d L*invariantGreenDD d s) := by
  obtain ⟨H,J⟩:=invariant_green_jets D
  exact ⟨fun s S=>(H s S).const_mul _,fun s S=>(J s S).const_mul _⟩

theorem actual_normalized_separated_KG {d L a r z : ℝ} (D : 1/2<d)
    (A : 0<a) (R : 0<r) (Z : 0<z) :
    laplace (chordKernel a (normalizedGreen d L)) r z-
      d*(d-3)*chordKernel a (normalizedGreen d L) r z=0 := by
  apply actual_massive_KG (normalized_green_jets D) (d*(d-3)) _ A R Z
  intro s S;unfold normalizedGreen
  linear_combination greenNormalization d L*invariant_green_equation D S

#print axioms exact_normalized_invariant_pole
#print axioms actual_normalized_separated_KG
end AdS4CFT3.DistantDiskFLM.ScalarGreen
