import AdS4CFT3.D4FluxNonuniformMonopoleBPS
import AdS4CFT3.D4FluxRankTwoGroundTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrating the charges of a genuinely nonuniform monopole profile

For the split (n₁+n₂,0) versus (n₁,n₂) saddle use the ordinary
Noether matter densities from arXiv:1007.4560 (3.18)–(3.20).
North regular gauge sets h₁(1)=h₂(1)=0; fluxes are differences
between the south and north values. Gauss' law turns the local
stress and charge currents into boundary terms, whatever the
nonuniform interior. The flavor symplectic scale derived from the
difference of the two occupation currents is k(n₁−n₂). -/
noncomputable section
namespace AdS4CFT3.D4FluxNonuniformMonopoleCharges
open MeasureTheory Set
open D4FluxNonuniformMonopoleBPS (Channels Raw I j)
def interval:=Set.Icc (-1:ℝ) 1
def chargeDensity (f g:Channels) (x:ℝ):ℝ:=g 0 x*f 0 x+g 1 x*f 1 x
def angularDensity (f g h:Channels) (x:ℝ):ℝ:=2*(h 0 x*g 0 x*f 0 x+h 1 x*g 1 x*f 1 x)
def flavorDensity (f g:Channels) (x:ℝ):ℝ:=g 0 x*f 0 x-g 1 x*f 1 x
def Q (k:ℝ) (f g:Channels):ℝ:= -k*(∫x in (-1:ℝ)..1,chargeDensity f g x)
def J (k:ℝ) (f g h:Channels):ℝ:= -k*(∫x in (-1:ℝ)..1,angularDensity f g h x)
def symplectic (k:ℝ) (f g:Channels):ℝ:= -2*k*(∫x in (-1:ℝ)..1,flavorDensity f g x)
def flux (h:Channels) (a:Fin 2):ℝ:=h (j a) (-1)-h (j a) 1
structure Boundary (f g h:Channels):Prop where
  cf:∀i,ContinuousOn (f i) interval
  cg:∀i,ContinuousOn (g i) interval
  ch:∀i,ContinuousOn (h i) interval
  north:∀i,h i 1=0
private theorem integrable {v:ℝ→ℝ} (H:ContinuousOn v interval):IntervalIntegrable v volume (-1:ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable;simpa [interval,Set.uIcc_of_le (show (-1:ℝ)≤1 by norm_num)] using H
theorem hderivs {f g h:Channels} (R:Raw f g h) {x:ℝ} (p:x∈I):
    HasDerivAt (h 0) (2*g 1 x*f 1 x) x ∧ HasDerivAt (h 1) (2*g 0 x*f 0 x) x :=
  ⟨R.gaussH 0 x p,R.gaussH 1 x p⟩
theorem integral_charges {f g h:Channels} (R:Raw f g h) (B:Boundary f g h) (k:ℝ):
    Q k f g=k*(flux h 0+flux h 1)/2 ∧ J k f g h=k*flux h 0*flux h 1 ∧
    symplectic k f g=k*(flux h 0-flux h 1) := by
  have le:(-1:ℝ)≤1:=by norm_num
  have q:(∫x in (-1:ℝ)..1,chargeDensity f g x)=(h 0 1+h 1 1)/2-(h 0 (-1)+h 1 (-1))/2:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun x=>(h 0 x+h 1 x)/2) le
    · exact ((B.ch 0).add (B.ch 1)).div_const 2
    · intro x px;obtain ⟨h₁,h₂⟩:=hderivs R px
      apply ((h₁.fun_add h₂).div_const 2).congr_deriv;unfold chargeDensity;ring
    · exact integrable (((B.cg 0).mul (B.cf 0)).add ((B.cg 1).mul (B.cf 1)))
  have jx:(∫x in (-1:ℝ)..1,angularDensity f g h x)=h 0 1*h 1 1-h 0 (-1)*h 1 (-1):=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun x=>h 0 x*h 1 x) le
    · exact (B.ch 0).mul (B.ch 1)
    · intro x px;obtain ⟨h₁,h₂⟩:=hderivs R px
      apply (h₁.fun_mul h₂).congr_deriv;unfold angularDensity;ring
    · exact integrable (continuousOn_const.mul ((((B.ch 0).mul (B.cg 0)).mul (B.cf 0)).add
        (((B.ch 1).mul (B.cg 1)).mul (B.cf 1))))
  have fl:(∫x in (-1:ℝ)..1,flavorDensity f g x)=(h 1 1-h 0 1)/2-(h 1 (-1)-h 0 (-1))/2:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun x=>(h 1 x-h 0 x)/2) le
    · exact ((B.ch 1).sub (B.ch 0)).div_const 2
    · intro x px;obtain ⟨h₁,h₂⟩:=hderivs R px
      apply ((h₂.fun_sub h₁).div_const 2).congr_deriv;unfold flavorDensity;ring
    · exact integrable (((B.cg 0).mul (B.cf 0)).sub ((B.cg 1).mul (B.cf 1)))
  unfold Q J symplectic;rw [q,jx,fl]
  simp only [flux,show j 0=1 by decide,show j 1=0 by decide,B.north];refine ⟨?_,?_,?_⟩ <;>ring
/-- The large-k dynamical charges reproduce the excitation exponent,
    not the separate regulated Casimir prefactor. -/
theorem matching_index {f g h:Channels} (R:Raw f g h) (B:Boundary f g h) (k d e:ℕ)
    (h₁:flux h 0=(d+e:ℕ)) (h₂:flux h 1=(d:ℝ)):
    (D4FluxRankTwoGroundTransport.ground2 k 0 d e:ℝ)=4*d+2*(Q k f g+2*J k f g h) ∧
    symplectic k f g=(k:ℝ)*e := by
  obtain ⟨q,z,s⟩:=integral_charges R B (k:ℝ)
  rw [q,z,s,h₁,h₂];unfold D4FluxRankTwoGroundTransport.ground2;push_cast;constructor <;>ring
end AdS4CFT3.D4FluxNonuniformMonopoleCharges
#print axioms AdS4CFT3.D4FluxNonuniformMonopoleCharges.matching_index
