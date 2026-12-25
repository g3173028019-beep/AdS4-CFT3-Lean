import AdS4CFT3.HydroElectricRNDyonicChargeAnalyticLapse
import AdS4CFT3.HydroElectricRNDyonicVariableChargeDoublet
/-!
# The coefficient profiles are the charged Einstein–Maxwell profiles

This instantiates the three-parameter analytic doublet with the actual
RN polynomial lapse and both EJL eigenpotentials. At every point of one
common parameter neighborhood, A+tB is the transformed physical potential
and D is the transformed physical drift. This is a statement on the
compact radial interval, not a formal derivative in total charge.
-/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation ChargeKernel

def dsX (p:Parameters):X:=
  scalar (-3*(1+charge p))*coordinate^2+scalar (4*charge p)*coordinate^3
def potX (p:Parameters):X:=
  scalar (mom p)-scalar (ChargeVariation.center (charge p))*coordinate+scalar (4*charge p)*coordinate^2
def driftX (p:Parameters):X:=dsX 0-scalar (chi a0)-mu p*(dsX p-scalar (2*freq p))
def driveX (p:Parameters):X:=mu p*potX p-potX 0+driftX p*RN.β
def splitX (p:Parameters):X:= -(mu p*coordinate)

lemma ds_eval (p:Parameters) (u:Dom):dsX p u=ds (charge p) (u:ℂ):=by
  change scalar _ u*(u:ℂ)^2+scalar _ u*(u:ℂ)^3=_
  simp only [scalar_eval,ds]

lemma pot_eval (p:Parameters) (u:Dom):potX p u=pot p 0 (u:ℂ):=by
  change scalar _ u-scalar _ u*(u:ℂ)+scalar _ u*(u:ℂ)^2=_
  simp only [scalar_eval,pot,add_zero]

lemma coefficients:∀ᶠp in 𝓝 (0:Parameters),∀u:Dom,
    driftX p u=drift p (u:ℂ) ∧ driveX p u=drive p (u:ℂ) (SeedMoment.ratio u) ∧
      splitX p u=mixing p (u:ℂ):=by
  filter_upwards [actual_ratio] with p rr;intro u
  have orig:charge 0=a0:=by change a0+0=a0;ring
  have O:driftX p u=drift p (u:ℂ):=by
    change dsX 0 u-scalar _ u-mu p u*(dsX p u-scalar _ u)=_
    rw [scalar_eval,scalar_eval,ds_eval,ds_eval,orig,(rr u).2];rfl
  refine ⟨O,?_,?_⟩
  · change mu p u*potX p u-potX 0 u+driftX p u*(SeedMoment.ratio u:ℂ)=_
    rw [(rr u).2,pot_eval,pot_eval,O];rfl
  · change -(mu p u*(u:ℂ))=_;rw [(rr u).2];unfold mixing;ring

lemma scalarA {u:Parameters→ℂ} (a:AnalyticAt ℂ u 0):
    AnalyticAt ℂ (fun p=>scalar (u p)) 0:=(scalar.analyticAt _).comp a

lemma dsA:AnalyticAt ℂ dsX 0:=
  ((scalarA (analyticAt_const.fun_mul (analyticAt_const.fun_add chargeA))).fun_mul analyticAt_const).fun_add
    ((scalarA (analyticAt_const.fun_mul chargeA)).fun_mul analyticAt_const)
lemma potA:AnalyticAt ℂ potX 0:=
  ((scalarA momA).fun_sub ((scalarA centerA).fun_mul analyticAt_const)).fun_add
    ((scalarA (analyticAt_const.fun_mul chargeA)).fun_mul analyticAt_const)
lemma driftA:AnalyticAt ℂ driftX 0:=
  analyticAt_const.fun_sub (mu_hol.fun_mul (dsA.fun_sub (scalarA (analyticAt_const.fun_mul freqA))))
lemma driveA:AnalyticAt ℂ driveX 0:=
  ((mu_hol.fun_mul potA).fun_sub analyticAt_const).fun_add (driftA.fun_mul analyticAt_const)
lemma splitA:AnalyticAt ℂ splitX 0:=(mu_hol.fun_mul analyticAt_const).neg

def data:Coeffs where
  A:=driveX;B:=splitX;D:=driftX;holA:=driveA;holB:=splitA;holD:=driftA
  a0:=by
    apply ContinuousMap.ext;intro u
    have eq:=(coefficients.self_of_nhds u).2.1
    exact eq.trans (central_kernel (u:ℂ) (SeedMoment.ratio u)
      ((old_g u).symm ▸ Complex.ofReal_ne_zero.mpr (SeedMoment.positive u.property).1.ne')).2.2.1
  b0:=by unfold splitX;rw [mu0,one_mul]
  d0:=by
    apply ContinuousMap.ext;intro u
    have eq:=(coefficients.self_of_nhds u).1
    exact eq.trans (central_kernel (u:ℂ) 0
      ((old_g u).symm ▸ Complex.ofReal_ne_zero.mpr (SeedMoment.positive u.property).1.ne')).2.1

theorem global_pair:AnalyticAt ℂ (solution RN.actual.H data) 0 ∧
    ∀ᶠp in 𝓝 (0:Parameters),∀V:Pair,radialInverse RN.actual.H data p V=forcing RN.actual.H data p ↔
      V=solution RN.actual.H data p:=resolved RN.actual data

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
