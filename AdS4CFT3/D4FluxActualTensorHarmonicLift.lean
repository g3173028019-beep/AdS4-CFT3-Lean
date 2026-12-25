import AdS4CFT3.D4FluxActualTensorTracefreeTop

/-! # True divergence of the harmonic tracefree top lift -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorHarmonicLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualScalarHarmonicTop
open D4FluxActualTensorVectorHarmonic
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open MvPolynomial

theorem partial_smul (i:Axis) (a:ℂ) (f:P):pderiv i (a • f)=a • pderiv i f:=by
  rw [smul_eq_C_mul,pderiv_C_mul,←smul_eq_C_mul]
theorem divergence_sub (T S:Field) (j:Axis):
    divergence (T-S) j=divergence T j-divergence S j:=by
  simp only [divergence,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]
theorem divergence_smul (a:ℂ) (T:Field) (j:Axis):
    divergence (a • T) j=a • divergence T j:=by
  simp only [divergence,Pi.smul_apply,partial_smul,←Finset.smul_sum]
theorem cross_coordinate (v:VecField) (j:Axis):
    (∑i:Axis,pderiv i (X j*v i))=v j+X j*vD v:=by
  classical
  simp only [pderiv_mul,Finset.sum_add_distrib,←Finset.mul_sum,vD]
  rw [show (∑i:Axis,pderiv i (X j)*v i)=v j by
    rw [Finset.sum_eq_single j]
    · rw [pderiv_X_self,one_mul]
    · intro i _ h
      rw [pderiv_X_of_ne (Ne.symm h),zero_mul]
    · simp]
theorem cross_radial (v:VecField) (j:Axis):
    (∑i:Axis,pderiv i (r2*pderiv j (v i)))=
      (2:ℂ) • (pderiv j (vN v)-v j)+r2*pderiv j (vD v):=by
  simp only [pderiv_mul,r2_partial,smul_mul_assoc,Finset.sum_add_distrib,←Finset.smul_sum,
    ←Finset.mul_sum,vN_derivative,add_sub_cancel_left,vD,map_sum]
  rw [show (∑i:Axis,pderiv i (pderiv j (v i)))=∑i:Axis,pderiv j (pderiv i (v i)) from
    Finset.sum_congr rfl (fun i _=>pderiv_comm i j (v i))]
theorem rawLift_div {n:ℕ} {v:VecField} (hv:vH n v) (j:Axis):
    divergence (rawLift n v) j=
      (((n:ℂ)+9)-2*coeffTop n*((n:ℂ)-1)) • v j+X j*vD v-
      (2*coeffTop n) • pderiv j (vN v)-coeffTop n • (r2*pderiv j (vD v)):=by
  simp only [divergence,rawLift,top,map_add,map_sub,partial_smul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum,
    div_radial (hv j),r2_div_grad (hv j),cross_coordinate,cross_radial,
    smul_add,smul_sub,smul_smul]
  module

def A (n:ℕ):ℂ:=(n:ℂ)+9-2*coeffTop n*((n:ℂ)-1)
def B (n:ℕ):ℂ:=1+coeffTop n/2
def C (n:ℕ):ℂ:= -2*coeffTop n-1/4
def D (n:ℕ):ℂ:= -3*coeffTop n/4
theorem lift_div {n:ℕ} {v:VecField} (hv:vH n v) (j:Axis):
    divergence (liftTF n v) j=A n • v j+B n • (X j*vD v)+
      C n • pderiv j (vN v)+D n • (r2*pderiv j (vD v)):=by
  rw [liftTF,traceFree,divergence_sub,divergence_smul,identity_div,
    rawLift_div hv,rawLift_trace]
  simp only [partial_smul,map_sub,pderiv_mul,r2_partial,smul_mul_assoc,smul_add,smul_sub,smul_smul,A,B,C,D]
  module
end AdS4CFT3.D4FluxActualTensorHarmonicLift
#print axioms AdS4CFT3.D4FluxActualTensorHarmonicLift.lift_div
