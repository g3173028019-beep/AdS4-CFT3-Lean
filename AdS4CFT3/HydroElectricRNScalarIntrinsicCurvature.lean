import AdS4CFT3.HydroElectricRNScalarExpansionChart
import AdS4CFT3.HydroElectricRNTensorIntrinsicCounterterm
/-!
# The scalar intrinsic counterterm on a timelike charged FLRW cutoff

Directly contract the intrinsic Ricci tensor. A second time derivative of
the cutoff lapse cancels identically, while the physical proper-time
Hubble square and derivative survive. These are second-gradient terms,
even when the lapse itself contains a first-gradient correction.
-/
noncomputable section
set_option maxHeartbeats 590000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Intrinsic
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

def timeJet (x d dd:ℝ):J:=
  ⟨x,fun a=>if a=1 then d else 0,fun a b=>if a=1 ∧ b=1 then dd else 0⟩
def induced (B Bt Btt S w:ℝ) (i:I):J:=
  if i=0 then timeJet 1 0 0 else if i=1 then timeJet (-B) (-Bt) (-Btt)
  else timeJet (S^2) (2*w*S^2) (4*w^2*S^2)
def ric (B Bt Btt S w:ℝ) (i:I):ℝ:=
  let g:=induced B Bt Btt S w
  inv g i*Ric g i i

theorem real_spatial_jets (w t r:ℝ) :
    HasDerivAt (fun s=>(scale w s*r)^2) (2*w*(scale w t*r)^2) t ∧
    HasDerivAt (fun s=>2*w*(scale w s*r)^2) (4*w^2*(scale w t*r)^2) t:=by
  have d:=((scale_d w t).mul_const r).fun_pow 2
  have S:HasDerivAt (fun s=>(scale w s*r)^2) (2*w*(scale w t*r)^2) t:=by
    apply d.congr_deriv;ring
  refine ⟨S,?_⟩;apply (S.const_mul (2*w)).congr_deriv;ring

theorem spectator (B Bt Btt S w:ℝ):ric B Bt Btt S w 0=0:=by
  norm_num [ric,induced,timeJet,Ric,DΓ,Γ,di,lo,dlo,inv,Fin.sum_univ_four]

theorem timelike {B S:ℝ} (bn:B≠0) (sn:S≠0) (Bt Btt w:ℝ):
    ric B Bt Btt S w 1=2*w^2/B-w*Bt/B^2:=by
  norm_num [ric,induced,timeJet,Ric,DΓ,Γ,di,lo,dlo,inv,Fin.sum_univ_four]
  field_simp [bn,sn] <;>ring

theorem spacelike {B S:ℝ} (bn:B≠0) (sn:S≠0) (Bt Btt w:ℝ) (i:I) (hi:i=2 ∨ i=3):
    ric B Bt Btt S w i=2*w^2/B-w*Bt/(2*B^2):=by
  rcases hi with rfl|rfl <;>
    norm_num [ric,induced,timeJet,Ric,DΓ,Γ,di,lo,dlo,inv,Fin.sum_univ_four] <;>
    field_simp [bn,sn] <;>ring

def einstein (B Bt Btt S w:ℝ) (i:I):ℝ:=ric B Bt Btt S w i-(∑a,ric B Bt Btt S w a)/2

theorem actual_einstein {B S:ℝ} (bn:B≠0) (sn:S≠0) (Bt Btt w:ℝ):
    einstein B Bt Btt S w 1= -w^2/B ∧
    einstein B Bt Btt S w 2= -w^2/B+w*Bt/(2*B^2) ∧
    einstein B Bt Btt S w 3= -w^2/B+w*Bt/(2*B^2) := by
  unfold einstein;rw [Fin.sum_univ_four,spectator,timelike bn sn,
    spacelike bn sn _ _ _ 2 (Or.inl rfl),spacelike bn sn _ _ _ 3 (Or.inr rfl)]
  constructor
  · field_simp [bn] <;>ring
  constructor <;>field_simp [bn] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Intrinsic
