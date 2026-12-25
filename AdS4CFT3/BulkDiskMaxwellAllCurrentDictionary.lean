import AdS4CFT3.BulkDiskMaxwellFGStress
import AdS4CFT3.BulkDiskMaxwellAnisotropicSubtraction
import AdS4CFT3.BulkDiskMaxwellABJMCurrent

/-!
# Homogeneous current relative entropy, including null and spacelike currents

The previously separate bulk Maxwell energy, sourced FG metric and
physical sheared RT area now give the same ball response for every
real boundary current, not just RN electric rest data. The free
normalizable graviton may have arbitrary spatial anisotropy; its
trace is related to the CFT energy by the standard flat-boundary
Ward identity. This is first order in the metric, i.e. second order
in the current displacement. It makes no claim that a homogeneous
state has globally finite energy, or that every current is a boost
of an equilibrium charged brane.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.BulkDiskModular.Maxwell.DiskShear
open FGSlice

def scale (c : ℝ) (A : Plane) : Plane := ⟨c*A.xx,c*A.xy,c*A.yy⟩
def chargePlane (L G g2 R : ℝ) (j : Mode) : Plane :=
  let c:=coupling L G g2; let s:=fluxSquare j
  ⟨R^4*c*(s-4*j.jx^2),R^4*c*(-4*j.jx*j.jy),R^4*c*(s-4*j.jy^2)⟩

def relativeArea (L G g2 R : ℝ) (B : Plane) (j : Mode) (η : ℝ) :=
  η*boundaryModular R (CFTDensity L G (iso B))-
    (L^2/(4*G))*total (scale (R^3) B) (chargePlane L G g2 R j) η

theorem current_spatial_pullback (L G g2 R : ℝ) (j : Mode) :
    let c:=coupling L G g2; let s:=fluxSquare j; let C:=chargePlane L G g2 R j
    C.xx=R^4*matrix j (c*s) (-4*c) 1 1 ∧ C.xy=R^4*matrix j (c*s) (-4*c) 1 2 ∧
    C.yy=R^4*matrix j (c*s) (-4*c) 2 2 := by
  simp [chargePlane,FGSlice.matrix,identity,projector,currentUp,currentDown]; constructor <;> first | constructor <;> ring | ring

theorem charged_trace (L G g2 R : ℝ) (j : Mode) : iso (chargePlane L G g2 R j)=
    -R^4*coupling L G g2*energySquare j := by unfold iso chargePlane energySquare fluxSquare; dsimp; ring

theorem full_einstein_disk {L G g2 R : ℝ} (LP : 0<L) (GP : 0<G) (g : 0<g2) (rp : 0<R)
    (B : Plane) (j : Mode) :
    HasDerivAt (relativeArea L G g2 R B j) (boostEnergy L g2 R j) 0 := by
  have H:=full_metric_first_variation (scale (R^3) B) (chargePlane L G g2 R j)
  apply (((hasDerivAt_id' (0:ℝ)).mul_const (boundaryModular R (CFTDensity L G (iso B)))).fun_sub
    (H.const_mul (L^2/(4*G)))).congr_deriv
  rw [boundary_value rp,charged_trace,integrated_energy LP g rp]; unfold CFTDensity iso scale coupling response; dsimp
  field_simp [pi_ne_zero,LP.ne',GP.ne',g.ne'] <;> ring

theorem vacuum_zero (L G g2 R : ℝ) (B : Plane) (j : Mode) :
    relativeArea L G g2 R B j 0=0 := by simp [relativeArea,total,raw,determinant,gram]

theorem current_amplitude_limit {L G g2 R : ℝ} (LP : 0<L) (GP : 0<G) (g : 0<g2) (rp : 0<R)
    (B : Plane) (ρ Jx Jy : ℝ) : let j:=currentMode g2 ρ Jx Jy
    Tendsto (fun α:ℝ=>relativeArea L G g2 R B j (α^2)/α^2) (𝓝[≠] (0:ℝ))
      (𝓝 (4*R^4/(15*D4FluxHopfCurrentNormalization.CJ (1/g2))*(ρ^2+Jx^2+Jy^2))) := by
  let j:=currentMode g2 ρ Jx Jy
  have H:=hasDerivAt_iff_tendsto_slope.mp (full_einstein_disk LP GP g rp B j)
  have P : Tendsto (fun x:ℝ=>x^2) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · have H0 : Tendsto (fun x:ℝ=>x) (𝓝[≠] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
      simpa using H0.pow 2
    · filter_upwards [self_mem_nhdsWithin] with x X
      exact pow_ne_zero 2 (show x≠0 from X)
  rw [CJ_response LP rp g] at H
  apply (H.comp P).congr; intro α
  simp [Function.comp_apply,slope_def_field,vacuum_zero,j]

theorem density_null_channel {L G g2 R : ℝ} (LP : 0<L) (GP : 0<G) (g : 0<g2) (rp : 0<R)
    (B : Plane) (ρ : ℝ) : let j:=currentMode g2 ρ ρ 0
    fluxSquare j=0 ∧ deriv (relativeArea L G g2 R B j) 0=4*π^2*g2*R^4*ρ^2/15 := by
  dsimp only; rw [(full_einstein_disk LP GP g rp B _).deriv,normalized_current_energy LP g rp]
  constructor
  · simp [fluxSquare,currentMode]
  · ring

#print axioms full_einstein_disk
#print axioms current_amplitude_limit
#print axioms density_null_channel
end AdS4CFT3.BulkDiskModular.Maxwell.DiskShear
