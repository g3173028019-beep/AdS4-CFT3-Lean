import AdS4CFT3.M2SphereUncenteredCubicRankThree
/-! # Common Planck convention for the two sphere cubic computations
The archive's elementary Bopp commutator carries 2 times the spinor
pairing. Rescaling each basic field by 1/sqrt(2) makes [X,Y]=1.
Its two cubic insertions therefore rescale by a total factor 1/8.
The computation below rescales the original integral's observables,
not only a number after the answer has been compared. -/
noncomputable section
namespace AdS4CFT3.M2SphereCubicUnitCalibration
open M2MatrixWard M2CubicPrimitive M2RankThreeCubic M2SphereUncenteredCubicRankThree
open MvPolynomial Finset Real
def unitField:ℝ:=(Real.sqrt 2)⁻¹
theorem calibration_square:unitField^2=1/2:=by
  rw [unitField,inv_pow,Real.sq_sqrt (by norm_num)];norm_num

theorem measured_center_planck (p q:MesonPolarization.Spinor):
    (unitField • M2CenterWeyl.side 1 p)*(unitField • M2CenterWeyl.side 1 q)-
      (unitField • M2CenterWeyl.side 1 q)*(unitField • M2CenterWeyl.side 1 p)=
      MesonPolarization.skew p q • (1:M2CenterWeyl.Op):=by
  calc
    _=unitField • (unitField • (M2CenterWeyl.side 1 p*M2CenterWeyl.side 1 q-
        M2CenterWeyl.side 1 q*M2CenterWeyl.side 1 p)):=by
          simp only [smul_sub,smul_mul_assoc,mul_smul_comm]
    _=_:=by
      rw [M2CenterWeyl.comm,smul_smul,smul_smul]
      congr 1
      linear_combination 2*MesonPolarization.skew p q*calibration_square

def rescaleFields : P 3→ₐ[ℝ]P 3:=
  MvPolynomial.aeval fun a:Color 3=>(C unitField:P 3)*X a

theorem scaled_term (t:Term):rescaleFields (polyT t)=(unitField^3) • polyT t:=by
  simp only [rescaleFields,polyT,map_mul,aeval_C,aeval_X,algebraMap_eq,Algebra.smul_def,
    map_pow];ring

theorem scaled_trace : rescaleFields bare=(unitField^3) • bare:=by
  rw [literal_uncentered]
  unfold poly
  rw [map_list_sum,List.map_map,List.smul_sum,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun t _=>scaled_term t)

theorem paired_scaling (f:P 3)(r:ℝ)(nz:r≠0):
    paired (r • f) (r • f)=r^2*paired f f:=by
  have e:pairedBC (r • f) (r • f)=r^2 • pairedBC f f:=by
    apply bc_ext;intro z
    rw [fischer,map_smul,fischer,smul_eq_mul,support_smul_eq nz,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro d _
    simp only [MvPolynomial.coeff_smul,smul_eq_mul];ring
  unfold paired;rw [e,map_smul,smul_eq_mul]

/-- Independently measurable absolute response of the original rank-three
uncentered trace, in the ε₁=1 convention. -/
theorem original_unit_sphere_cubic : paired (rescaleFields bare) (rescaleFields bare)=27/8:=by
  rw [scaled_trace,paired_scaling _ _ (by unfold unitField;positivity),measured_uncentered_three,
    show (unitField^3)^2=(unitField^2)^3 by ring,calibration_square]
  norm_num

#print axioms measured_center_planck
#print axioms original_unit_sphere_cubic
end AdS4CFT3.M2SphereCubicUnitCalibration
