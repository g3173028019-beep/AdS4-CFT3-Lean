import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.FDeriv.Analytic
/-! # Analytic inverse of a small bounded-operator perturbation on a complex Banach space -/
noncomputable section
namespace AdS4CFT3.Planar.Banach
open Complex Filter Set
open scoped Topology
variable {B:Type*}[NormedAddCommGroup B][NormedSpace ℂ B][CompleteSpace B]
def system(V:ℂ→(B→L[ℂ]B))(z:ℂ):B→L[ℂ]B:=1+(2*I*z) • V z
def inverseMode(V:ℂ→(B→L[ℂ]B))(e:B)(z:ℂ):B:=(Ring.inverse (system V z)) e
def flux(V:ℂ→(B→L[ℂ]B))(J:ℂ→(B→L[ℂ]ℂ))(e:B)(z:ℂ):=J z (inverseMode V e z)
@[simp] lemma system0(V:ℂ→(B→L[ℂ]B)):system V 0=1:=by simp [system]
@[simp] lemma inverse0(V:ℂ→(B→L[ℂ]B))(e:B):inverseMode V e 0=e:=by simp [inverseMode]
lemma sysAna{V:ℂ→(B→L[ℂ]B)}(v:AnalyticAt ℂ V 0):AnalyticAt ℂ (system V) 0:=by
  unfold system;exact analyticAt_const.fun_add ((analyticAt_const.fun_mul analyticAt_id).fun_smul v)
lemma invAna{V:ℂ→(B→L[ℂ]B)}(v:AnalyticAt ℂ V 0)(e:B):AnalyticAt ℂ (inverseMode V e) 0:=by
  have a:AnalyticAt ℂ Ring.inverse (system V 0):=by rw [system0];exact analyticAt_inverse (𝕜:=ℂ) (1:(B→L[ℂ]B)ˣ)
  exact ((ContinuousLinearMap.apply ℂ B e).analyticAt _).comp (a.comp (sysAna v))
lemma fluxAna{V:ℂ→(B→L[ℂ]B)}(v:AnalyticAt ℂ V 0){J:ℂ→(B→L[ℂ]ℂ)}(j:AnalyticAt ℂ J 0)(e:B):AnalyticAt ℂ (flux V J e) 0:=by
  have h:AnalyticAt ℂ (fun p:(B→L[ℂ]ℂ)×B=>p.1 p.2) (J 0,inverseMode V e 0):=(ContinuousLinearMap.id ℂ (B→L[ℂ]ℂ)).analyticAt_bilinear _
  unfold flux;simpa only [Function.comp_def] using h.comp (f:=fun x:ℂ=>(J x,inverseMode V e x)) (x:=0) (j.prod (invAna v e))
theorem solves{V:ℂ→(B→L[ℂ]B)}(v:AnalyticAt ℂ V 0)(e:B):∀ᶠ z:ℂ in 𝓝 0,system V z (inverseMode V e z)=e:=by
  have o:IsOpen {M:B→L[ℂ]B|IsUnit M}:=Units.isOpen
  have at0:IsUnit (system V 0):=by rw [system0];exact isUnit_one
  have q:=(sysAna v).continuousAt.preimage_mem_nhds (o.mem_nhds at0)
  filter_upwards [q] with z nz
  change IsUnit (system V z) at nz
  change (system V z*Ring.inverse (system V z)) e=(1:B→L[ℂ]B) e
  rw [Ring.mul_inverse_cancel _ nz]
end AdS4CFT3.Planar.Banach
