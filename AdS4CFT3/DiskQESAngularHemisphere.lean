import AdS4CFT3.DiskQESAngularSources
import AdS4CFT3.DiskQESAngularProjection

/-!
# Non-axisymmetric, sourced *two-dimensional* quantum extremality equation

The radial inhomogeneous solutions are recombined with the measured
physical angle. The angular derivative is taken twice as an actual
derivative, not replaced by a spectral mass assumption. This recovers
the linearized, sourced mean curvature equation of the hemisphere
from its true area Hessian for both quadratures.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk Harmonic

def graph (n : ℝ) (c s : ℝ→ℝ) (t φ : ℝ) := wave n (c t) (s t) φ
def shaped (n : ℝ) (j k : ℝ→ℝ) := graph n (response n j) (response n k)
def jacobiPDE (h : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  deriv (fun r=>radialWeight r*deriv (fun x=>h x φ) r) t+
    angularWeight t*deriv (fun z=>deriv (h t) z) φ

theorem actual_angle_laplacian (n c s x : ℝ) :
    deriv (fun z=>deriv (wave n c s) z) x= -n^2*wave n c s x := by
  have I : (fun z=>deriv (wave n c s) z)=waveFlux n c s := funext (fun z=>(angular_deriv n c s z).deriv)
  rw [I]; change deriv (wave n (n*s) (-n*c)) x=_
  rw [(angular_deriv n (n*s) (-n*c) x).deriv]
  unfold waveFlux wave; ring

theorem wave_radial_flux (n : ℝ) {j k : ℝ→ℝ} (J0 : InteriorSource j) (K0 : InteriorSource k)
    {t : ℝ} (h : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    radialWeight t*deriv (fun x=>shaped n j k x φ) t=
      wave n (p t*deriv (response n j) t) (p t*deriv (response n k) t) φ := by
  have X:=response_deriv n J0 h; have Y:=response_deriv n K0 h
  have Z : HasDerivAt (fun x=>shaped n j k x φ) (wave n (responseSlope n j t) (responseSlope n k t) φ) t :=
    radial_deriv X Y n φ
  rw [Z.deriv,X.deriv,Y.deriv,(weights_agree t).1]; unfold wave; ring

theorem true_shape_equation {n : ℝ} (hn : 1<n) {j k : ℝ→ℝ} (J0 : InteriorSource j) (K0 : InteriorSource k)
    {t : ℝ} (h : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    jacobiPDE (shaped n j k) t φ=wave n (j t) (k t) φ := by
  have X:=response_equation hn J0 h; have Y:=response_equation hn K0 h
  have D:=radial_deriv X Y n φ
  have E : HasDerivAt (fun r=>radialWeight r*deriv (fun x=>shaped n j k x φ) r)
      (wave n (n^2*w t*response n j t+j t) (n^2*w t*response n k t+k t) φ) t := by
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx using wave_radial_flux n J0 K0 hx φ
  unfold jacobiPDE; rw [E.deriv,(weights_agree t).2]
  change _+w t*deriv (fun z=>deriv (wave n (response n j t) (response n k t)) z) φ=_
  rw [actual_angle_laplacian]; unfold wave; ring

theorem graph_pinned {n : ℝ} (hn : 1<n) (j k : ℝ→ℝ) (φ : ℝ) :
    shaped n j k 0 φ=0 ∧ shaped n j k 1 φ=0 := by
  obtain ⟨a,b⟩:=response_endpoints hn j; obtain ⟨c,d⟩:=response_endpoints hn k
  simp [shaped,graph,wave,a,b,c,d]

theorem graph_periodic (n : ℕ) (j k : ℝ→ℝ) (t φ : ℝ) : shaped n j k t (φ+2*π)=shaped n j k t φ :=
  periodic _ _ _

#print axioms true_shape_equation
end AdS4CFT3.DiskQES.Angular
