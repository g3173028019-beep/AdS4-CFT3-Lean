import AdS4CFT3.HydroElectricRNDyonicChargePhysicalFamily
import AdS4CFT3.HydroElectricRNDyonicChargeSheetReconstruction
import AdS4CFT3.HydroElectricRNDyonicChargePolarFold
import AdS4CFT3.HydroElectricRNDyonicLabWaveMoments
/-!
# Radial moments of the moving-charge incoming family

All six entries for the Darboux readout come from the same solved
two-component radial inverse. None is a freely supplied boundary
coefficient; the last two are integrals over the entire exterior.
Their joint holomorphy in charge, momentum and frequency includes
the coincident EJL root. The odd functions are divided differences,
not a second unrelated boundary condition.
-/
noncomputable section
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
open ChargeVariation ChargeKernel

def pair (p:Parameters):Pair:=solution RN.actual.H data p
def even (p:Parameters):X:=RN.φ*(1-primitive (pair p).1)
def odd (p:Parameters):X:= -(RN.φ*primitive (pair p).2)
def evenMomentum (p:Parameters):X:=RN.β*even p+RN.φ*(pair p).1
def oddMomentum (p:Parameters):X:=RN.β*odd p+RN.φ*(pair p).2
def moments (p:Parameters):Fold.Moments where
  ve:=even p RN.Lab.u0
  vo:=odd p RN.Lab.u0
  pe:=evenMomentum p RN.Lab.u0
  po:=oddMomentum p RN.Lab.u0
  ie:=primitive (even p) RN.Lab.u0
  io:=primitive (odd p) RN.Lab.u0

lemma full_fields_hol:
    AnalyticAt ℂ even 0 ∧AnalyticAt ℂ odd 0 ∧
    AnalyticAt ℂ evenMomentum 0 ∧AnalyticAt ℂ oddMomentum 0:=by
  have e:AnalyticAt ℂ (fun p=>(pair p).1) 0:=analyticAt_fst.comp global_pair.1
  have o:AnalyticAt ℂ (fun p=>(pair p).2) 0:=analyticAt_snd.comp global_pair.1
  have le:AnalyticAt ℂ even 0:=analyticAt_const.fun_mul
    (analyticAt_const.fun_sub ((primitive.analyticAt _).comp e))
  have lo:AnalyticAt ℂ odd 0:=(analyticAt_const.fun_mul ((primitive.analyticAt _).comp o)).neg
  exact ⟨le,lo,(analyticAt_const.fun_mul le).fun_add (analyticAt_const.fun_mul e),
    (analyticAt_const.fun_mul lo).fun_add (analyticAt_const.fun_mul o)⟩

theorem moments_hol:
    AnalyticAt ℂ (fun p=>(moments p).ve) 0 ∧AnalyticAt ℂ (fun p=>(moments p).vo) 0 ∧
    AnalyticAt ℂ (fun p=>(moments p).pe) 0 ∧AnalyticAt ℂ (fun p=>(moments p).po) 0 ∧
    AnalyticAt ℂ (fun p=>(moments p).ie) 0 ∧AnalyticAt ℂ (fun p=>(moments p).io) 0:=by
  let ev:X→L[ℂ]ℂ:=ContinuousMap.evalCLM ℂ RN.Lab.u0
  obtain ⟨a,b,c,d⟩:=full_fields_hol
  exact ⟨(ev.analyticAt _).comp a,(ev.analyticAt _).comp b,
    (ev.analyticAt _).comp c,(ev.analyticAt _).comp d,
    (ev.analyticAt _).comp ((primitive.analyticAt _).comp a),
    (ev.analyticAt _).comp ((primitive.analyticAt _).comp b)⟩

def form (p:Parameters) (t:ℂ):X:=even p+t • odd p
def formP (p:Parameters) (t:ℂ):X:=evenMomentum p+t • oddMomentum p
lemma compact_form (p:Parameters) (t:ℂ):
    form p t=RN.φ*(1-primitive (sheetField RN.actual data p t)) ∧
    formP p t=RN.β*form p t+RN.φ*sheetField RN.actual data p t:=by
  unfold form formP evenMomentum oddMomentum even odd sheetField combine pair
  rw [map_add,map_smul]
  constructor <;> apply ContinuousMap.ext <;> intro u <;>
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.neg_apply,
      ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul] <;>ring

lemma central_value:(moments 0).ve=(SeedMoment.seed 0:ℂ):=by
  change RN.φ RN.Lab.u0*(1-primitive (pair 0).1 RN.Lab.u0)=_
  have e:=ChargeKernel.center_pair RN.actual data
  change pair 0=(0,RN.actual.H coordinate) at e
  rw [e];dsimp only;rw [map_zero];change (SeedMoment.seed 0:ℂ)*(1-0)=_;ring
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.ChargeBulk
