import AdS4CFT3.HydroElectricRNTimeTensorEquation
/-!
# The intrinsic counterterm for a homogeneous time-dependent tensor source

The boundary metric at a cutoff is flat at zero amplitude but its
linearized intrinsic curvature is not zero. Compute the mixed
Einstein-tensor derivative on that timelike hypersurface (equivalently,
take its Cartesian product with one flat spectator direction). It gives
the λ² subtraction required by the dynamical Brown--York stress.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Counterterm
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

def constantJet (x:ℝ):J:=⟨x,fun _=>0,fun _ _=>0⟩
def metric (r U:ℝ) (i:I):J:=constantJet (if i=0 then 1 else if i=1 then -U else r^2)

def strain (r F l:ℝ) (i:I):J :=
  let c:ℝ:=if i=2 then 1 else if i=3 then -1 else 0
  times c ⟨r^2*F,fun a=>if a=1 then r^2*l*F else 0,
    fun a b=>if a=1 ∧ b=1 then r^2*l^2*F else 0⟩

theorem nz {r U:ℝ} (rn:r≠0) (un:U≠0) (i:I):(metric r U i).x≠0:=by
  fin_cases i <;> simp [metric,constantJet,rn,un]

theorem flat (r U:ℝ) (j k:I):Ric (metric r U) j k=0:=by
  simp only [Ric,DΓ,Γ,di,lo,dlo,metric,constantJet,ite_self,neg_zero,zero_div,add_zero,sub_zero,
    zero_mul,mul_zero,Finset.sum_const_zero]

theorem diagonal_variation {r U:ℝ} (rn:r≠0) (un:U≠0) (F l:ℝ) (i:I):
    inv (metric r U) i*δRic (metric r U) (strain r F l) i i=
      (if i=2 then l^2*F/(2*U) else if i=3 then -l^2*F/(2*U) else 0) := by
  fin_cases i <;>
    norm_num [δRic,δDΓ,δΓ,Γ,di,dg0,dg1,lo,dlo,inv,metric,strain,constantJet,times,Fin.sum_univ_four] <;>
    field_simp [rn,un] <;> ring <;> simp

def mixed (r U F l e:ℝ) (i:I):ℝ :=
  let g:=affine (metric r U) (strain r F l) e
  inv g i*Ric g i i

theorem mixed_deriv {r U:ℝ} (rn:r≠0) (un:U≠0) (F l:ℝ) (i:I) :
    HasDerivAt (fun e:ℝ=>mixed r U F l e i)
      (if i=2 then l^2*F/(2*U) else if i=3 then -l^2*F/(2*U) else 0) 0 := by
  let g:=metric r U;let s:=strain r F l
  apply ((invD g s (nz rn un i)).fun_mul (actual g s (nz rn un) i i)).congr_deriv
  rw [at0,show Ric g i i=0 from flat r U i i,mul_zero,zero_add];exact diagonal_variation rn un F l i

def intrinsicEinstein (r U F l e:ℝ):ℝ:=mixed r U F l e 2-(∑i,mixed r U F l e i)/2

theorem curvature_counterterm {r U:ℝ} (rn:r≠0) (un:U≠0) (F l:ℝ) :
    HasDerivAt (intrinsicEinstein r U F l) (l^2*F/(2*U)) 0 := by
  have C:HasDerivAt (fun e:ℝ=>∑i,mixed r U F l e i) 0 0:=by
    have S:HasDerivAt (fun e:ℝ=>∑i,mixed r U F l e i)
      (∑i:I,if i=2 then l^2*F/(2*U) else if i=3 then -l^2*F/(2*U) else 0) 0:=
      HasDerivAt.fun_sum fun i _=>mixed_deriv rn un F l i
    apply S.congr_deriv;norm_num [Fin.sum_univ_four];ring
  apply ((mixed_deriv rn un F l 2).fun_sub (C.div_const 2)).congr_deriv;norm_num

/-- Mixing indices removes the unperturbed curvature times δγ contribution;
the K contribution depends on the radial logarithmic slope of the strain.
The two sources are independent unless the true radial equation is imposed. -/
theorem extrinsic_tensor {r U:ℝ} (rn:r≠0) (F D:ℝ) :
    let induced:=fun e:ℝ=>r^2*(1+e*F)
    let radial:=fun e:ℝ=>Real.sqrt U/2*(2*r*(1+e*F)+r^2*e*D)
    HasDerivAt (fun e:ℝ=>radial e/induced e) (Real.sqrt U*D/2) 0 := by
  have Y:=AdS4CFT3.Renyi.Shape.Tensor.lin 1 F
  have Q:=((Y.const_mul (2*r)).fun_add (((hasDerivAt_id' (0:ℝ)).const_mul (r^2)).mul_const D)).const_mul (Real.sqrt U/2)
  apply (Q.fun_div (Y.const_mul (r^2)) (by simp [rn])).congr_deriv
  simp only [zero_mul,add_zero,mul_zero,one_mul,mul_one];field_simp [rn];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Counterterm
