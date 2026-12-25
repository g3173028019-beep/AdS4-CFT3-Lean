import AdS4CFT3.HydroElectricRNDyonicChargePhysicalFamily
import AdS4CFT3.HydroElectricRNDyonicChargeSheetReconstruction
/-!
# The new three-variable radial chart is the old physical chart on a=3/5

Equality holds for the full pair of cutoff fields, not only for a few
Taylor coefficients at chaos. The global inverse is the same algebra
element on that slice, which makes the previously measured transverse
Jacobian available when the total charge varies.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation ChargeKernel

def slice (q:Param):Parameters:=(0,q)

lemma slice_data (q:Param):
    charge (slice q)=a0 ∧ mom (slice q)= -(SeedMoment.χ:ℂ)+5/12*q.1 ∧
    freq (slice q)=(SeedMoment.χ:ℂ)/2+q.2 ∧ mu (slice q)=1:=by
  have a:charge (slice q)=a0:=by change a0+0=a0;ring
  refine ⟨a,?_,?_,?_⟩
  · unfold mom;rw [a];change (q.1-ChargeVariation.center a0^2)/(4*a0)=_
    unfold ChargeVariation.center a0 SeedMoment.χ;push_cast;ring
  · unfold freq;rw [a];change chi a0/2+q.2=_
    unfold chi a0 SeedMoment.χ;push_cast;ring
  · have d:denominator (slice q)=denominator 0:=rfl
    rw [mu,d,denominator0,Ring.inverse_one]

lemma slice_profiles (q:Param):
    data.A (slice q)=(5/12*q.1) • (1:X)+(2*q.2) • RN.β ∧
    data.B (slice q)= -coordinate ∧ data.D (slice q)=(2*q.2) • (1:X):=by
  obtain ⟨a,k,s,ratio0⟩:=slice_data q
  have a':charge 0=a0:=by change a0+0=a0;ring
  have k':mom 0= -(SeedMoment.χ:ℂ):=by
    simpa only [show slice (0:Param)=0 from rfl,show (0:Param).1=(0:ℂ) from rfl,mul_zero,add_zero] using (slice_data 0).2.1
  have χ:chi a0=(SeedMoment.χ:ℂ):=by norm_num [chi,a0,SeedMoment.χ]
  have D:driftX (slice q)=(2*q.2) • (1:X):=by
    apply ContinuousMap.ext;intro u
    change dsX 0 u-scalar _ u-mu _ u*(dsX _ u-scalar _ u)=2*q.2*1
    rw [ratio0,ds_eval,ds_eval,scalar_eval,scalar_eval,s,χ,a,a']
    change _-1*(_-_)=_;ring
  refine ⟨?_,?_,D⟩
  · apply ContinuousMap.ext;intro u
    change mu (slice q) u*potX (slice q) u-potX 0 u+driftX (slice q) u*RN.β u=_
    rw [ratio0,pot_eval,pot_eval,D];unfold pot;rw [k,k',a,a']
    change 1*(_-_*_+_)-(_-_*_+_)+(2*q.2*1)*RN.β u=5/12*q.1*1+2*q.2*RN.β u;ring
  · change -(mu (slice q)*coordinate)=_;rw [ratio0,one_mul]

theorem components (q:Param):
    diag RN.actual.H data (slice q)=q.1 • RN.actual.Aη+q.2 • RN.actual.Az ∧
      off RN.actual.H data (slice q)=RN.actual.B:=by
  obtain ⟨A,B,D⟩:=slice_profiles q
  constructor
  · apply ContinuousLinearMap.ext;intro v
    change RN.actual.H ((data.A (slice q))*primitive v-(data.D (slice q))*v)=_
    rw [A,D,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul,one_mul,map_sub,map_add,map_smul,map_smul,map_smul]
    change (5/12*q.1) • RN.actual.H (primitive v)+(2*q.2) • RN.actual.H (RN.β*primitive v)-
      (2*q.2) • RN.actual.H v=q.1 • ((5/12:ℂ) • RN.actual.H (primitive v))+
        q.2 • ((2:ℂ) • (RN.actual.H (RN.β*primitive v)-RN.actual.H v))
    simp only [smul_sub,smul_smul];module
  · apply ContinuousLinearMap.ext;intro v
    change RN.actual.H (data.B (slice q)*primitive v)= -RN.actual.H (coordinate*primitive v)
    rw [B];have n:(-coordinate)*primitive v= -(coordinate*primitive v):=by
      apply ContinuousMap.ext;intro u;change -(coordinate u)*primitive v u= -(coordinate u*primitive v u);ring
    rw [n,map_neg]

theorem inverse_agrees (q:Param):solution RN.actual.H data (slice q)=RN.actual.sol q:=by
  obtain ⟨e,o⟩:=components q
  have op:radialInverse RN.actual.H data (slice q)=RN.actual.system q:=by
    unfold radialInverse InverseData.system;congr 1
    apply ContinuousLinearMap.ext;intro v
    obtain ⟨a,b⟩:=tower_components RN.actual.H data (slice q) v
    rw [e,o] at a b
    apply Prod.ext
    · rw [a];change (q.1 • RN.actual.Aη v.1+q.2 • RN.actual.Az v.1)+q.1 • RN.actual.B v.2=
        0+q.1 • (RN.actual.Aη v.1+RN.actual.B v.2)+q.2 • RN.actual.Az v.1
      apply ContinuousMap.ext;intro u
      change q.1*RN.actual.Aη v.1 u+q.2*RN.actual.Az v.1 u+q.1*RN.actual.B v.2 u=
        0+q.1*(RN.actual.Aη v.1 u+RN.actual.B v.2 u)+q.2*RN.actual.Az v.1 u;ring
    · rw [b];change (q.1 • RN.actual.Aη v.2+q.2 • RN.actual.Az v.2)+RN.actual.B v.1=
        RN.actual.B v.1+q.1 • RN.actual.Aη v.2+q.2 • RN.actual.Az v.2
      abel
  unfold solution InverseData.sol;rw [op];congr 1
  obtain ⟨A,B,D⟩:=slice_profiles q;unfold forcing InverseData.rhs
  rw [A,B,map_add,map_smul,map_smul,map_neg,neg_neg]
  apply Prod.ext
  · change -((5/12*q.1) • RN.actual.H 1+(2*q.2) • RN.actual.H RN.β)=_
    apply ContinuousMap.ext;intro u
    change -((5/12*q.1)*RN.actual.H 1 u+(2*q.2)*RN.actual.H RN.β u)=
      (-(5/12*q.1))*RN.actual.H 1 u-(2*q.2)*RN.actual.H RN.β u;ring
  · rfl

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
