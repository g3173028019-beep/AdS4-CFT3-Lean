import AdS4CFT3.DistantDiskFLMDiracBesselHeavyMass
import Mathlib.Analysis.Calculus.LHopital

/-!
# Renormalized nonlocal response in the first higher-mass band

For 0<ν<1 the scaled true Bessel profile satisfies
(x^ν K_ν)' = −x^ν K_{1−ν}. The already derived positive-order Gamma
coefficient therefore yields a finite second coefficient after the
leading source-induced divergence is removed. No analytic continuation
of a divergent bulk integral is assumed. For 1/2<m<3/2 this is
precisely the extra local term needed to recover the physical regular
Dirac normalizable response.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

def scaledKernel (ν x : ℝ) := x^ν*bessel ν x
def leadingCoeff (ν : ℝ) := (2:ℝ)^(ν-1)*Gamma ν
def secondCoeff (ν : ℝ) := -leadingCoeff (1-ν)/(2*ν)

theorem scaledKernel_d {x : ℝ} (X : 0<x) (ν : ℝ) :
    HasDerivAt (scaledKernel ν) (-(x^ν*bessel (ν-1) x)) x := by
  have A:=Real.hasDerivAt_rpow_const (p:=ν) (Or.inl X.ne')
  have B:=lower_order_derivative X ν
  unfold scaledKernel; apply (A.fun_mul B).congr_deriv
  rw [rpow_sub X ν 1,rpow_one]; field_simp [X.ne'] <;> ring

theorem scaled_first_limit {ν : ℝ} (N : 0<ν) :
    Tendsto (scaledKernel ν) (𝓝[>] (0:ℝ)) (𝓝 (leadingCoeff ν)) :=
  UV_coefficient N

theorem subleading_limit {ν : ℝ} (N : 0<ν) (U : ν<1) :
    Tendsto (fun x:ℝ=>(scaledKernel ν x-leadingCoeff ν)/x^(2*ν))
      (𝓝[>] (0:ℝ)) (𝓝 (secondCoeff ν)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun x=> -(x^ν*bessel (ν-1) x))
    (g':=fun x=>(2*ν)*x^(2*ν-1))
  · filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    exact (scaledKernel_d X ν).sub_const _
  · filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    exact Real.hasDerivAt_rpow_const (Or.inl X.ne')
  · filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    exact mul_ne_zero (mul_ne_zero (by norm_num) N.ne') (rpow_pos_of_pos X _).ne'
  · simpa using (scaled_first_limit N).sub_const (leadingCoeff ν)
  · have J := (continuousAt_rpow_const 0 (2*ν) (Or.inr (by positivity))).continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
    rw [zero_rpow (by positivity : 2*ν≠0)] at J; exact J
  · have H:=((scaled_first_limit (show 0<1-ν by linarith only [U])).neg).div_const (2*ν)
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    unfold scaledKernel
    rw [show ν-1= -(1-ν) by ring,bessel_even]
    have J : x^ν=x^(1-ν)*x^(2*ν-1) := by rw [←rpow_add X]; congr 1; ring
    rw [J]; field_simp [(rpow_pos_of_pos X (2*ν-1)).ne',N.ne'] <;> ring

theorem second_gamma_coefficient {ν : ℝ} (N : 0<ν) (U : ν<1) :
    secondCoeff ν=(2:ℝ)^(-ν-1)*Gamma (-ν) := by
  unfold secondCoeff leadingCoeff
  have H:=Gamma_add_one (neg_ne_zero.mpr N.ne')
  rw [show -ν+1=1-ν by ring] at H
  rw [H,show 1-ν-1=(-ν-1)+1 by ring,rpow_add zero_lt_two,rpow_one]
  field_simp [N.ne'] <;> ring

theorem scaled_subleading {p ν : ℝ} (P : 0<p) (N : 0<ν) (U : ν<1) :
    Tendsto (fun z:ℝ=>(scaledKernel ν (p*z)-leadingCoeff ν)/(p*z)^(2*ν))
      (𝓝[>] (0:ℝ)) (𝓝 (secondCoeff ν)) := by
  have V : Tendsto (fun z:ℝ=>p*z) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have J : Continuous (fun z:ℝ=>p*z):=continuous_const.mul continuous_id
      simpa using J.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with z (Z:0<z); exact mul_pos P Z
  exact (subleading_limit N U).comp V

/-- Subtract the true local source-induced z^(1−m) term. The
remaining response coefficient is the actual second Bessel coefficient
at ν=m−1/2 with the correct momentum power. -/
theorem renormalized_first_band {p m : ℝ} (P : 0<p) (M : 1/2<m) (U : m<3/2) :
    Tendsto (fun z:ℝ=>z^(-m)*((spinor p m).f z-amplitude (m-1/2) p*z^(1-m)))
      (𝓝[>] (0:ℝ)) (𝓝 (p^(m-1/2)*secondCoeff (m-1/2))) := by
  have H:=(scaled_subleading P (show 0<m-1/2 by linarith only [M]) (show m-1/2<1 by linarith only [U])).const_mul (p^(m-1/2))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  let ν:=m-1/2
  have HP : p^ν≠0 := (rpow_pos_of_pos P _).ne'
  have HZ : z^ν≠0 := (rpow_pos_of_pos Z _).ne'
  have E : (p*z)^(2*ν)=(p^ν*z^ν)^2 := by
    rw [show 2*ν=ν+ν by ring,rpow_add (mul_pos P Z),mul_rpow P.le Z.le]; ring
  change p^ν*((scaledKernel ν (p*z)-leadingCoeff ν)/(p*z)^(2*ν))=_
  unfold scaledKernel leadingCoeff amplitude spinor; dsimp only
  rw [E,mul_rpow P.le Z.le,mul_sub,←mul_assoc,←rpow_add Z]
  have B : z^(-m)*(2^(ν-1)*Gamma ν/p^ν)*z^(1-m)=z^(-m+(1-m))*(2^(ν-1)*Gamma ν/p^ν) := by
    rw [mul_comm (z^(-m)),mul_assoc,←rpow_add Z,mul_comm]
  change p^ν*((p^ν*z^ν*bessel ν (p*z)-2^(ν-1)*Gamma ν)/(p^ν*z^ν)^2)=z^(-m+1/2)*bessel ν (p*z)-z^(-m)*((2^(ν-1)*Gamma ν/p^ν)*z^(1-m))
  rw [←mul_assoc (z^(-m))]
  rw [B]
  have E1 : z^(-m+1/2)= (z^ν)⁻¹ := by rw [←rpow_neg Z.le]; congr 1; dsimp [ν]; ring
  have E2 : z^(-m+(1-m))=((z^ν)^2)⁻¹ := by
    rw [pow_two,←rpow_add Z,←rpow_neg Z.le]; congr 1; dsimp [ν]; ring
  rw [E1,E2]; field_simp [HP,HZ] <;> ring

#print axioms subleading_limit
#print axioms renormalized_first_band
end AdS4CFT3.DistantDiskFLM.DiracBessel
