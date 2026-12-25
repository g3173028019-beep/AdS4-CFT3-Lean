import AdS4CFT3.DiskQESAngularInfiniteCurrentDerivatives
import AdS4CFT3.DiskQESAngularGreenFTC
import AdS4CFT3.DiskQESAngularCompactSliceContinuity

/-!
# Genuine angular and radial Green integrations on compact physical slices

For every actual physical test, the linear-current work has
an actual product derivative on compact slices. Both terms
are integrable there by the proved jet continuity. Angular
periodicity cancels the complete angular seam, whereas the
radial work retains the two true physical radial edges.
This is ordinary one-dimensional FTC on genuine current
functions; no formal termwise integration of mixed Fourier
series is used in the Green identity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def infiniteRadialWeakDensity (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (g : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  infiniteJacobiRadialD n α j t φ*g t φ+linearRadial (infiniteClosedGraph n α j) t φ*graphRadial g t φ

def infiniteAngularWeakDensity (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (g : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  infiniteJacobiAngularD n α j t φ*g t φ+linearAngular (infiniteClosedGraph n α j) t φ*graphAngular g t φ

set_option maxHeartbeats 60000 in
theorem infinite_compact_radial_green_slice {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1) (φ : ℝ):
    (∫t in r..s,infiniteRadialWeakDensity n α j g t φ)=
      linearRadial (infiniteClosedGraph n α j) s φ*g s φ-linearRadial (infiniteClosedGraph n α j) r φ*g r φ := by
  let h:=infiniteClosedGraph n α j
  let d:=(s+1)/2
  have SD:s<d:=by dsimp [d];linarith only [S]
  have D:d<1:=by dsimp [d];linarith only [S]
  have Z:∀t∈Icc r s,t∈Ioo (0:ℝ) 1:=fun t X=>⟨R.trans_le X.1,X.2.trans_lt S⟩
  have K:=actual_infinite_current_derivatives_continuous_on_strip H α R RS.le SD D
  have C0:=compact_joint_radial_slice K.1 φ
  have C3:ContinuousOn (fun t=>graphRadial g t φ) (Icc r s):=fun t X=>(G.jets.pt t (Z t X) φ).continuousAt.continuousWithinAt
  have U : ∀ t∈Icc r s,HasDerivAt (fun x=>linearRadial h x φ) (infiniteJacobiRadialD n α j t φ) t :=
    fun t X=>infinite_closed_current_radial_derivative H α (Z t X) φ
  have V : ∀ t∈Icc r s,HasDerivAt (fun x=>g x φ) (graphRadial g t φ) t :=
    fun t X=>(G.jets.p0 t (Z t X) φ).hasDerivAt
  exact compact_product_green_FTC RS.le
    (u:=fun t:ℝ=>linearRadial h t φ) (v:=fun t:ℝ=>g t φ)
    (du:=fun t:ℝ=>infiniteJacobiRadialD n α j t φ) (dv:=fun t:ℝ=>graphRadial g t φ)
    U V C0 C3

set_option maxHeartbeats 60000 in
theorem infinite_compact_angular_green_slice {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g)
    (Q : CirclePeriodicGraph g) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (∫φ in (0:ℝ)..2*π,infiniteAngularWeakDensity n α j g t φ)=0 := by
  let h:=infiniteClosedGraph n α j
  let d:=(t+1)/2
  have TD:t<d:=by dsimp [d];linarith only [T.2]
  have D:d<1:=by dsimp [d];linarith only [T.2]
  have K:=actual_infinite_current_derivatives_continuous_on_strip H α T.1 (le_refl t) TD D
  have C0:=compact_joint_angle_slice K.2
  have C3:Continuous (graphAngular g t):=continuous_iff_continuousAt.mpr fun φ=>(G.jets.qφ t T φ).continuousAt
  have E:=compact_product_green_FTC (show (0:ℝ)≤2*π by positivity)
    (u:=linearAngular h t) (v:=g t)
    (du:=infiniteJacobiAngularD n α j t) (dv:=graphAngular g t)
    (fun φ _=>infinite_closed_current_angular_derivative H α T φ)
    (fun φ _=>(G.jets.q0 t T φ).hasDerivAt) C0.continuousOn C3.continuousOn
  change (∫φ in (0:ℝ)..2*π,infiniteAngularWeakDensity n α j g t φ)=_ at E
  rw [E]
  exact periodic_angular_boundary_work_zero (infinite_closed_graph_actual_jets H α) (infinite_closed_graph_circle_periodic n α j) Q T

#print axioms infinite_compact_radial_green_slice
#print axioms infinite_compact_angular_green_slice
end AdS4CFT3.DiskQES.Angular
