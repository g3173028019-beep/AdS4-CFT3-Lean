import AdS4CFT3.DiskQESAngularInfiniteCubicSourceContinuity
import AdS4CFT3.DiskQESAngularInfiniteCompactGreenSlices

/-!
# Genuine compact Green integration of the nonlinear cubic force

The positive nonlinear source current is κ times the
linear Jacobi current. Its actual interior divergence was
computed from the infinite Fourier graph; on a compact
radial strip its product derivative integrates by FTC.
Periodic angular edges cancel exactly for the current as
well as for linear work. The result supplies the missing
strong inhomogeneous source represented in the periodic
weak cubic equation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

def physicalCubicRadialCurrent (h : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  cubicWeakMultiplier h (t,φ)*linearRadial h t φ

def physicalCubicAngularCurrent (h : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  cubicWeakMultiplier h (t,φ)*linearAngular h t φ

def infiniteCubicRadialGreenDensity (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (g : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  infiniteCubicSourceR n α j t φ*g t φ+physicalCubicRadialCurrent (infiniteClosedGraph n α j) t φ*graphRadial g t φ

def infiniteCubicAngularGreenDensity (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ) (g : ℝ→ℝ→ℝ) (t φ : ℝ) :=
  infiniteCubicSourceA n α j t φ*g t φ+physicalCubicAngularCurrent (infiniteClosedGraph n α j) t φ*graphAngular g t φ

theorem infinite_compact_cubic_radial_green_slice {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g)
    {r s : ℝ} (R : 0<r) (RS : r<s) (S : s<1) (φ : ℝ):
    (∫t in r..s,infiniteCubicRadialGreenDensity n α j g t φ)=
      physicalCubicRadialCurrent (infiniteClosedGraph n α j) s φ*g s φ-
      physicalCubicRadialCurrent (infiniteClosedGraph n α j) r φ*g r φ := by
  let h:=infiniteClosedGraph n α j
  let d:=(s+1)/2
  have SD:s<d:=by dsimp [d];linarith only [S]
  have D:d<1:=by dsimp [d];linarith only [S]
  have Z:∀t∈Icc r s,t∈Ioo (0:ℝ) 1:=fun t X=>⟨R.trans_le X.1,X.2.trans_lt S⟩
  have K:=actual_infinite_cubic_source_continuous_on_strip H α R RS.le SD D
  have C0:=compact_joint_radial_slice K.1 φ
  have C3:ContinuousOn (fun t=>graphRadial g t φ) (Icc r s):=fun t X=>(G.jets.pt t (Z t X) φ).continuousAt.continuousWithinAt
  have U:∀t∈Icc r s,HasDerivAt (fun x=>physicalCubicRadialCurrent h x φ) (infiniteCubicSourceR n α j t φ) t:=
    fun t X=>actual_infinite_cubic_radial_current_derivative H α (Z t X) φ
  have V:∀t∈Icc r s,HasDerivAt (fun x=>g x φ) (graphRadial g t φ) t:=
    fun t X=>(G.jets.p0 t (Z t X) φ).hasDerivAt
  exact compact_product_green_FTC RS.le (u:=fun t=>physicalCubicRadialCurrent h t φ) (v:=fun t=>g t φ)
    (du:=fun t=>infiniteCubicSourceR n α j t φ) (dv:=fun t=>graphRadial g t φ) U V C0 C3

theorem physical_cubic_current_angular_periodic {h : ℝ→ℝ→ℝ} (H : InteriorGraphJets h) (P : CirclePeriodicGraph h)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    physicalCubicAngularCurrent h t (φ+2*π)=physicalCubicAngularCurrent h t φ := by
  have A:=periodic_graph_actual_angular_derivative H P T φ
  have R:graphRadial h t (φ+2*π)=graphRadial h t φ:=by
    unfold graphRadial
    exact congrArg (fun f:ℝ→ℝ=>deriv f t) (funext fun x=>P x φ)
  unfold physicalCubicAngularCurrent cubicWeakMultiplier Harmonic.fullQuad measuredGraphR measuredGraphA linearAngular
  simp only [Prod.fst,Prod.snd]
  rw [R,A]

theorem infinite_compact_cubic_angular_green_slice {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a C : ℝ} {M : ℕ→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ℕ→ℝ) {g : ℝ→ℝ→ℝ} (G : PhysicalFiniteGraph g)
    (Q : CirclePeriodicGraph g) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    (∫φ in (0:ℝ)..2*π,infiniteCubicAngularGreenDensity n α j g t φ)=0 := by
  let h:=infiniteClosedGraph n α j
  let d:=(t+1)/2
  have TD:t<d:=by dsimp [d];linarith only [T.2]
  have D:d<1:=by dsimp [d];linarith only [T.2]
  have K:=actual_infinite_cubic_source_continuous_on_strip H α T.1 (le_refl t) TD D
  have C0:=compact_joint_angle_slice K.2
  have C3:Continuous (graphAngular g t):=continuous_iff_continuousAt.mpr fun φ=>(G.jets.qφ t T φ).continuousAt
  have E:=compact_product_green_FTC (show (0:ℝ)≤2*π by positivity)
    (u:=physicalCubicAngularCurrent h t) (v:=g t) (du:=infiniteCubicSourceA n α j t) (dv:=graphAngular g t)
    (fun φ _=>actual_infinite_cubic_angular_current_derivative H α T φ)
    (fun φ _=>(G.jets.q0 t T φ).hasDerivAt) C0.continuousOn C3.continuousOn
  change (∫φ in (0:ℝ)..2*π,infiniteCubicAngularGreenDensity n α j g t φ)=_ at E
  rw [E]
  have C:=physical_cubic_current_angular_periodic (infinite_closed_graph_actual_jets H α)
    (infinite_closed_graph_circle_periodic n α j) T 0
  have Z:=Q t 0
  rw [zero_add] at C Z
  rw [C,Z,sub_self]

#print axioms infinite_compact_cubic_radial_green_slice
#print axioms infinite_compact_cubic_angular_green_slice
end AdS4CFT3.DiskQES.Angular
