import AdS4CFT3.DistantDiskFLMDiracBesselSecondBand
import AdS4CFT3.DistantDiskFLMDiracBesselFirstBandFixedSource

/-!
# Actual second-band spinor with both local source contributions removed

Translate the dimensionless second-band residual into the physical
radial solution at p>0. Both explicit terms are read from the same
positive Gamma coefficients of the solved bulk field. The surviving
normalizable coefficient is p^(m−1/2) times the verified third
coefficient, and equals the analytic response amplitude.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel

def secondLocal (p m : ℝ) := leadingCoeff (m-3/2)*p^(5/2-m)/2

theorem physical_second_band {p m : ℝ} (P : 0<p) (M : 3/2<m) (U : m<5/2) :
    Tendsto (fun z:ℝ=>z^(-m)*((spinor p m).f z-amplitude (m-1/2) p*z^(1-m)+secondLocal p m*z^(3-m)))
      (𝓝[>] (0:ℝ)) (𝓝 (response p m)) := by
  let ν:=m-1/2
  have N : 1<ν := by dsimp [ν]; linarith only [M]
  have N2 : ν<2 := by dsimp [ν]; linarith only [U]
  have V : Tendsto (fun z:ℝ=>p*z) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have J : Continuous (fun z:ℝ=>p*z):=continuous_const.mul continuous_id
      simpa using J.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with z (Z:0<z); exact mul_pos P Z
  have H:=((actual_second_band N N2).comp V).const_mul (p^ν)
  have W : p^ν*thirdCoeff ν=response p m := by
    rw [third_gamma_coefficient N N2]
    unfold response amplitude
    have E : p^(1/2-m)=(p^ν)⁻¹ := by rw [←rpow_neg P.le]; congr 1; dsimp [ν]; ring
    rw [E,div_inv_eq_mul]
    rw [show -ν=1/2-m by dsimp [ν]; ring]; ring
  rw [W] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  have HP : p^ν≠0 := (rpow_pos_of_pos P _).ne'
  have HZ : z^ν≠0 := (rpow_pos_of_pos Z _).ne'
  have E : (p*z)^(2*ν)=(p^ν*z^ν)^2 := by
    rw [show 2*ν=ν+ν by ring,rpow_add (mul_pos P Z),mul_rpow P.le Z.le]; ring
  have F1 : z^(-m+1/2)=(z^ν)⁻¹ := by rw [←rpow_neg Z.le]; congr 1; dsimp [ν]; ring
  have F2 : z^(-m+(1-m))=((z^ν)^2)⁻¹ := by
    rw [pow_two,←rpow_add Z,←rpow_neg Z.le]; congr 1; dsimp [ν]; ring
  have F3 : z^(-m+(3-m))=z^2/((z^ν)^2) := by
    rw [pow_two (z^ν),←rpow_add Z,←Real.rpow_two,←rpow_sub Z]
    congr 1
    dsimp [ν]; ring
  have F4 : p^(5/2-m)=p^2/p^ν := by
    rw [←Real.rpow_two,←rpow_sub P]; congr 1; dsimp [ν]; ring
  change p^ν*(scaledSecondResidual ν (p*z)/(p*z)^(2*ν))=_
  unfold scaledSecondResidual scaledKernel amplitude spinor secondLocal; dsimp only
  rw [E,mul_rpow P.le Z.le,mul_add,mul_sub,←mul_assoc (z^(-m)) (z^(1/2:ℝ)),←rpow_add Z,F1,
    show m-3/2=ν-1 by dsimp [ν]; ring,F4]
  have B (a b : ℝ) : z^(-m)*(a*z^b)=z^(-m+b)*a := by
    rw [←mul_assoc,mul_comm (z^(-m)),mul_assoc,←rpow_add Z,mul_comm]
  rw [B,B,F2,F3]
  change p^ν*((p^ν*z^ν*bessel ν (p*z)-leadingCoeff ν+leadingCoeff (ν-1)/2*(p*z)^2)/(p^ν*z^ν)^2)=(z^ν)⁻¹*bessel ν (p*z)-((z^ν)^2)⁻¹*(2^(ν-1)*Gamma ν/p^ν)+(z^2/(z^ν)^2)*(leadingCoeff (ν-1)*(p^2/p^ν)/2)
  unfold leadingCoeff
  field_simp [HP,HZ] <;> ring

#print axioms physical_second_band
end AdS4CFT3.DistantDiskFLM.DiracBessel
