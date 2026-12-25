import AdS4CFT3.SphereSpinDerivatives
import AdS4CFT3.LensKillingSpinors
/-! The round S⁷ Dirac differential in the ambient spin trivialization.
Project the eight Cartesian unit vectors to the seven-dimensional
tangent hyperplane; they give its Parseval frame. Contract the actual
spin connection, obtaining the polar first-order formula and its 7/2
shift with the previously fixed outward orientation. -/
noncomputable section
namespace AdS4CFT3.RoundSevenDirac
open HopfClifford SphereSpinConnection SphereSpinDerivatives
open scoped BigOperators
def axis (i:Axis):Vec:=fun j=>if j=i then 1 else 0
def tang (n:Vec) (i:Axis):Vec:=axis i+(-n i) • n

theorem d_left (x y:Vec) (r:ℝ) (z:Vec):dot (x+r • y) z=dot x z+r*dot y z:=by
  simp [dot,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
theorem d_right (x y:Vec) (r:ℝ) (z:Vec):dot x (y+r • z)=dot x y+r*dot x z:=by
  simp [dot,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm,mul_assoc]
theorem da (i:Axis) (x:Vec):dot (axis i) x=x i ∧ dot x (axis i)=x i:=by
  simp [dot,axis,ite_mul,mul_ite]
theorem tangent (n:Vec) (hn:dot n n=1) (i:Axis):dot n (tang n i)=0:=by rw [tang,d_right,(da i n).2,hn];ring
theorem tangsq (n:Vec) (hn:dot n n=1) (i:Axis):dot (tang n i) (tang n i)=1-n i*n i:=by
  rw [tang,d_left,d_right,d_right,(da i (axis i)).1,(da i n).1,(da i n).2,hn];simp [axis];ring

theorem frame (n v:Vec) (hv:dot n v=0):∑ i:Axis,(v i) • tang n i=v:=by
  funext j;change (∑ i:Axis,(v i)*((axis i j)+(-n i)*n j))=v j
  simp only [mul_add,Finset.sum_add_distrib];have e:(∑ i:Axis,v i*(-n i)*n j)=0:=by
    rw [←Finset.sum_mul];have h:(∑ i:Axis,v i*(-n i))= -dot n v:=by simp [dot,mul_comm]
    rw [h,hv,neg_zero,zero_mul]
  simp only [←mul_assoc,e,add_zero];simp [axis,mul_ite]

theorem slash_axis (i:Axis):slash (axis i)=gamma i:=by
  rw [slash,Finset.sum_eq_single i]
  · simp [axis]
  · intro j _ h;simp [axis,h]
  · simp
theorem cliff_tang (n:Vec) (hn:dot n n=1) (i:Axis):intrinsic n (tang n i)=slash n*gamma i-(n i:ℂ) • (1:EndSpin):=by
  rw [intrinsic,tang,slash_add,slash_axis,slash_smul,mul_add,mul_smul_comm,slash_square,hn];simp [sub_eq_add_neg];exact neg_smul (n i:ℂ) (1:EndSpin)
theorem sum_weighted (n:Vec) (hn:dot n n=1):∑ i:Axis,(n i:ℂ) • intrinsic n (tang n i)=0:=by
  simp_rw [cliff_tang n hn,smul_sub,smul_smul,←mul_smul_comm,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_smul]
  have e:(∑ i:Axis,(n i:ℂ)*n i)=1:=by exact_mod_cast hn
  change slash n*slash n-_ • (1:EndSpin)=0;rw [slash_square,hn,e];simp

theorem trace_cliff (n:Vec) (hn:dot n n=1):
    (∑ i:Axis,intrinsic n (tang n i)*intrinsic n (tang n i))=(-7:ℂ) • (1:EndSpin):=by
  have e (i:Axis):intrinsic n (tang n i)*intrinsic n (tang n i)=-((1:ℂ)-(n i:ℂ)*n i) • (1:EndSpin):=by
    rw [intrinsic_product n _ _ hn (tangent n hn i),slash_square,tangsq n hn];push_cast;exact (neg_smul _ _).symm
  simp_rw [e];rw [←Finset.sum_smul];congr 1
  rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib,show (∑i:Axis,(n i:ℂ)*n i)=1 by exact_mod_cast hn];norm_num [Axis,Slot]

abbrev Jet:=Axis→Spinor
def euler (n:Vec) (J:Jet):Spinor:=∑ i:Axis,(n i:ℂ) • J i
def ambient (J:Jet):Spinor:=∑ i:Axis,gamma i (J i)
def tangentJet (n:Vec) (J:Jet) (i:Axis):Spinor:=J i-(n i:ℂ) • euler n J
def angular (R:ℝ) (n:Vec) (v:Spinor) (J:Jet):Spinor:=
  ∑ i:Axis,intrinsic n (tang n i) (nabla R n (tang n i) v ((R:ℂ)⁻¹ • tangentJet n J i))

theorem principal (n:Vec) (hn:dot n n=1) (J:Jet):
    (∑ i:Axis,intrinsic n (tang n i) (tangentJet n J i))=slash n (ambient J)-euler n J:=by
  simp only [tangentJet,map_sub,map_smul,Finset.sum_sub_distrib]
  have z:∑ i:Axis,(n i:ℂ) • intrinsic n (tang n i) (euler n J)=0:=by
    have h:=LinearMap.congr_fun (sum_weighted n hn) (euler n J)
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply] using h
  rw [z,sub_zero];simp_rw [cliff_tang n hn,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Module.End.mul_apply]
  rw [Finset.sum_sub_distrib,←map_sum];rfl

theorem polar (R:ℝ) (hR:R≠0) (n:Vec) (hn:dot n n=1) (v:Spinor) (J:Jet):
    angular R n v J=(R:ℂ)⁻¹ • (slash n (ambient J)-euler n J-(7/2:ℂ) • v):=by
  have C:∑ i:Axis,intrinsic n (tang n i) (intrinsic n (tang n i) v)=(-7:ℂ) • v:=by
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,Module.End.one_apply] using LinearMap.congr_fun (trace_cliff n hn) v
  unfold angular nabla connectionTerm;simp only [map_add,LinearMap.smul_apply,map_smul,Finset.sum_add_distrib,←Finset.smul_sum,C,principal n hn J,smul_smul,smul_sub]
  have e:(2*(R:ℂ))⁻¹*(-7) = -((R:ℂ)⁻¹*(7/2)):=by field_simp [show (R:ℂ)≠0 by exact_mod_cast hR] <;> ring
  rw [e,neg_smul];abel

end AdS4CFT3.RoundSevenDirac
#print axioms AdS4CFT3.RoundSevenDirac.polar

