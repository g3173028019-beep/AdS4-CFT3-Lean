import AdS4CFT3.HydroElectricRNDyonicEnergyRenormalization
import AdS4CFT3.HydroElectricRNDyonicChargeNeighborhood
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Compactness.Compact
/-!
# Uniform magnetic-angle stability of a moving physical chaos section

A single charge radius at which *every* orientation has a nonsingular
two-source/response jet is stronger than a single field. Once the full
RN boundary map is jointly analytic in total charge and Fourier data,
the whole compact interval b=cos²θ persists on one charge band. Only
the reference fibers and the exact zero on the moving physical chaos
section enter; invertibility at nearby charges is a conclusion.
-/
noncomputable section
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation
open Longitudinal.MagneticCrossing
namespace AngleTube
abbrev Ambient:=ℂ × Parameters

def location (v:ℂ):Plane:=((chaos v).2.1,(chaos v).2.2)
def point (b:ℝ) (v:ℂ):Ambient:=((b:ℂ),(v,location v))
def fiber (F:Ambient→Plane) (b:ℝ) (v:ℂ) (s:Plane):Plane:=F ((b:ℂ),(v,s))
def includePlane:Plane→L[ℂ]Ambient:=(0:Plane→L[ℂ]ℂ).prod
  ((0:Plane→L[ℂ]ℂ).prod (ContinuousLinearMap.id ℂ Plane))
def jac (F:Ambient→Plane) (b:ℝ) (v:ℂ):Plane→L[ℂ]Plane:=
  (fderiv ℂ F (point b v)).comp includePlane

lemma locus0:location 0=0:=by
  apply Prod.ext <;>norm_num [location,chaos,split,a0]

lemma affine (b:ℝ) (v:ℂ) (q:Plane):HasFDerivAt (fun t:Plane=>((b:ℂ),(v,t))) includePlane q:=
  (hasFDerivAt_const (b:ℂ) q).prodMk ((hasFDerivAt_const v q).prodMk (hasFDerivAt_id q))

lemma coordinates_cont:Continuous (fun p:ℝ × ℂ=>point p.1 p.2):=by
  unfold point location chaos split;fun_prop

lemma jac_matches {F:Ambient→Plane} {b:ℝ} {v:ℂ} (A:AnalyticAt ℂ F (point b v)):
    HasFDerivAt (fiber F b v) (jac F b v) (location v):=
  A.differentiableAt.hasFDerivAt.comp (f:=fun t:Plane=>((b:ℂ),(v,t))) (location v) (affine b v _)

lemma slice_analytic {F:Ambient→Plane} {b:ℝ} {v:ℂ} (A:AnalyticAt ℂ F (point b v)):
    AnalyticAt ℂ (fiber F b v) (location v):=
  A.comp (f:=fun t:Plane=>((b:ℂ),(v,t))) (x:=location v)
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))

lemma stable_near_angle {F:Ambient→Plane} {b:ℝ} (A:AnalyticAt ℂ F (point b 0))
    (G:Nonempty (Normal (fiber F b 0) 0)):
    ∀ᶠp:ℝ × ℂ in 𝓝 (b,0),AnalyticAt ℂ F (point p.1 p.2) ∧ (jac F p.1 p.2).IsInvertible:=by
  obtain ⟨g⟩:=G;obtain ⟨L,j⟩:=g.linear_iso
  have src:=jac_matches A;rw [locus0] at src
  have old:(jac F b 0).IsInvertible:=⟨L,j.hasFDerivAt.unique src⟩
  let compL:(Ambient→L[ℂ]Plane)→L[ℂ](Plane→L[ℂ]Plane):=
    (ContinuousLinearMap.compL ℂ Plane Ambient Plane).flip includePlane
  have d:ContinuousAt (fun p:ℝ × ℂ=>jac F p.1 p.2) (b,0):=
    compL.continuous.continuousAt.comp (A.fderiv.continuousAt.comp (f:=fun p:ℝ × ℂ=>point p.1 p.2) (x:=(b,0)) coordinates_cont.continuousAt)
  have J:=d.tendsto.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds old)
  exact (coordinates_cont.continuousAt.tendsto.eventually A.eventually_analyticAt).and J

theorem uniform_band {F:Ambient→Plane}
    (regular:∀b∈Icc (0:ℝ) 1,AnalyticAt ℂ F (point b 0) ∧ Nonempty (Normal (fiber F b 0) 0))
    (zero:∀ᶠv:ℂ in 𝓝 0,∀b∈Icc (0:ℝ) 1,F (point b v)=0):
    ∀ᶠv:ℂ in 𝓝 0,∀b∈Icc (0:ℝ) 1,Nonempty (Normal (fiber F b v) (location v)):=by
  let good:Set (ℝ × ℂ):={p|AnalyticAt ℂ F (point p.1 p.2) ∧ (jac F p.1 p.2).IsInvertible}
  have K:(Icc (0:ℝ) 1) ×ˢ ({0}:Set ℂ)⊆interior good:=by
    rintro ⟨b,v⟩ ⟨hb,hv⟩;change v=0 at hv;subst v
    apply mem_interior_iff_mem_nhds.mpr
    exact stable_near_angle (regular b hb).1 (regular b hb).2
  obtain ⟨B,V,_,op,bin,vin,both⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior K
  filter_upwards [op.mem_nhds (vin (mem_singleton _)),zero] with v hv z
  intro b hb
  obtain ⟨a,i⟩:=interior_subset (both (show (b,v)∈B ×ˢ V from ⟨bin hb,hv⟩))
  obtain ⟨L,l⟩:=i
  have F':=(slice_analytic a).hasStrictFDerivAt
  have e:(fderiv ℂ (fiber F b v) (location v))=jac F b v:=(jac_matches a).fderiv
  apply normal_of_equiv (d:=L) (slice_analytic a) (z b hb)
  exact F'.congr_fderiv (e.trans l.symm)

end AngleTube
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.ChargeVariation
