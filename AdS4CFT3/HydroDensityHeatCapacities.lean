import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Independent heat-capacity ratio of the planar charged AdS₄ brane

Horizon radius `r>0`, positive charge parameter Q, temperature
`r(3-Q²)/(4π)`. Pressure is proportional to (1+Q²)r³, charge density
to 2Qr², and entropy density to 4πr²; the common gauge/gravity factor
cancels in entropy per carrier. Vary the *radius* and solve exactly
for Q on isobars and on fixed charge-density curves. The heat capacities
per charge are T d(s/n)/dT along these curves, not T ds/dT at fixed
chemical potential. This choice is essential for the Landau–Placzek test.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.RN

def horizonTemp (Q r : ℝ) := r*(3-Q^2)/(4*π)
def pressure (Q r : ℝ) := (1+Q^2)*r^3
def numberDensity (Q r : ℝ) := 2*Q*r^2
def entropyDensity (r : ℝ) := 4*π*r^2
def entropyPerCharge (Q : ℝ) := 2*π/Q

theorem entropy_per_carrier {Q r : ℝ} (qn : Q≠0) (rn : r≠0) :
    entropyDensity r / numberDensity Q r = entropyPerCharge Q := by
  unfold entropyDensity numberDensity entropyPerCharge
  field_simp [qn,rn] <;> ring

/-- R(t)=r+t; the positive branch of the isobar contour. Only a
neighborhood of t=0 enters any derivative below. -/
def radialRatio (r t : ℝ) := r/(r+t)
def isobarSq (Q r t : ℝ) := (1+Q^2)*(radialRatio r t)^3-1
def isobarQ (Q r t : ℝ) := sqrt (isobarSq Q r t)
def isochoreQ (Q r t : ℝ) := Q*(radialRatio r t)^2

theorem radial_initial {r : ℝ} (rn : r≠0) : radialRatio r 0=1 := by
  simp [radialRatio,rn]
theorem isobar_seed {Q r : ℝ} (rn : r≠0) : isobarSq Q r 0=Q^2 := by
  rw [isobarSq,radial_initial rn]
  ring
theorem isobar_initial {Q r : ℝ} (qp : 0<Q) (rn : r≠0) : isobarQ Q r 0=Q := by
  rw [isobarQ,isobar_seed rn,Real.sqrt_sq qp.le]
theorem isochore_initial {Q r : ℝ} (rn : r≠0) : isochoreQ Q r 0=Q := by
  simp [isochoreQ,radial_initial rn]

private theorem radiusD (r : ℝ) : HasDerivAt (fun t : ℝ => r+t) 1 0 :=
  (hasDerivAt_id' (0:ℝ)).const_add _

theorem radialD {r : ℝ} (rp : 0<r) :
    HasDerivAt (radialRatio r) (-1/r) 0 := by
  have n : r+0≠0 := by simpa using rp.ne'
  apply ((hasDerivAt_const (0:ℝ) r).fun_div (radiusD r) n).congr_deriv
  field_simp [rp.ne'] <;> ring

theorem isobarSqD {Q r : ℝ} (rp : 0<r) :
    HasDerivAt (isobarSq Q r) (-3*(1+Q^2)/r) 0 := by
  apply ((((radialD rp).fun_pow 3).const_mul (1+Q^2)).sub_const 1).congr_deriv
  rw [radial_initial rp.ne']
  ring

theorem isobarQ_derivative {Q r : ℝ} (qp : 0<Q) (rp : 0<r) :
    HasDerivAt (isobarQ Q r) (-3*(1+Q^2)/(2*Q*r)) 0 := by
  have n : isobarSq Q r 0≠0 := isobar_seed rp.ne' ▸ pow_ne_zero _ qp.ne'
  apply ((isobarSqD (Q:=Q) rp).sqrt n).congr_deriv
  rw [isobar_seed rp.ne',Real.sqrt_sq qp.le]
  field_simp [rp.ne',qp.ne'] <;> ring

theorem isochoreQ_derivative {Q r : ℝ} (rp : 0<r) :
    HasDerivAt (isochoreQ Q r) (-2*Q/r) 0 := by
  apply (((radialD rp).fun_pow 2).const_mul Q).congr_deriv
  rw [radial_initial rp.ne']
  ring

/-- True local level sets, not simply vectors labeled "isobaric" and
"isochoric". Non-extremality is not needed for this chart lemma. -/
theorem fixed_levels {Q r : ℝ} (qp : 0<Q) (rp : 0<r) :
    ∀ᶠ t in 𝓝 0, 0<r+t ∧ 0 < isobarQ Q r t ∧
      pressure (isobarQ Q r t) (r+t)=pressure Q r ∧
      numberDensity (isochoreQ Q r t) (r+t)=numberDensity Q r := by
  have z : 0 < isobarSq Q r 0 := isobar_seed rp.ne' ▸ sq_pos_of_pos qp
  have rr : 0<r+0 := by simpa using rp
  filter_upwards [(isobarSqD (Q:=Q) rp).continuousAt.tendsto.eventually (Ioi_mem_nhds z),
    (radiusD r).continuousAt.tendsto.eventually (Ioi_mem_nhds rr)] with t ht rt
  have hp : 0 < isobarSq Q r t := ht
  have rpos : 0<r+t := rt
  refine ⟨rpos,Real.sqrt_pos.mpr hp,?_,?_⟩
  · unfold pressure isobarQ
    rw [Real.sq_sqrt hp.le]
    unfold isobarSq radialRatio; field_simp [rpos.ne'] <;> ring
  · unfold numberDensity isochoreQ radialRatio; field_simp [rpos.ne'] <;> ring

private theorem entropyD {f : ℝ → ℝ} {Q v : ℝ} (f0 : f 0=Q)
    (df : HasDerivAt f v 0) (qn : Q≠0) :
    HasDerivAt (fun t => entropyPerCharge (f t)) (-(2*π)*v/Q^2) 0 := by
  apply ((hasDerivAt_const (0:ℝ) (2*π)).fun_div df (f0 ▸ qn)).congr_deriv
  rw [f0]; ring

private theorem tempD {f : ℝ → ℝ} {Q v r : ℝ} (f0 : f 0=Q)
    (df : HasDerivAt f v 0) :
    HasDerivAt (fun t => horizonTemp (f t) (r+t))
      ((3-Q^2-r*2*Q*v)/(4*π)) 0 := by
  apply (((radiusD r).fun_mul
    ((hasDerivAt_const (0:ℝ) (3:ℝ)).fun_sub (df.fun_pow 2))).div_const (4*π)).congr_deriv
  rw [f0]
  ring

/-- Both derivatives are genuine changes along an exact equation-of-state
contour, with strictly positive temperature tangent on either branch. -/
theorem fixed_pressure_tangents {Q r : ℝ} (qp : 0<Q) (rp : 0<r) :
    HasDerivAt (fun t => entropyPerCharge (isobarQ Q r t))
      (3*π*(1+Q^2)/(Q^3*r)) 0 ∧
    HasDerivAt (fun t => horizonTemp (isobarQ Q r t) (r+t))
      ((3+Q^2)/(2*π)) 0 := by
  have f0 := isobar_initial qp rp.ne'
  have df := isobarQ_derivative qp rp
  constructor
  · apply (entropyD f0 df qp.ne').congr_deriv; field_simp [qp.ne',rp.ne'] <;> ring
  · apply (tempD (r:=r) f0 df).congr_deriv; field_simp [qp.ne',rp.ne',pi_ne_zero] <;> ring

theorem fixed_density_tangents {Q r : ℝ} (qp : 0<Q) (rp : 0<r) :
    HasDerivAt (fun t => entropyPerCharge (isochoreQ Q r t))
      (4*π/(Q*r)) 0 ∧
    HasDerivAt (fun t => horizonTemp (isochoreQ Q r t) (r+t))
      (3*(1+Q^2)/(4*π)) 0 := by
  have f0 := isochore_initial (Q:=Q) rp.ne'
  have df := isochoreQ_derivative (Q:=Q) rp
  constructor
  · apply (entropyD f0 df qp.ne').congr_deriv; field_simp [qp.ne',rp.ne'] <;> ring
  · apply (tempD (r:=r) f0 df).congr_deriv; field_simp [qp.ne',rp.ne',pi_ne_zero] <;> ring

def heatAlong (Q r : ℝ) (f : ℝ → ℝ) : ℝ :=
  horizonTemp Q r * deriv (fun t => entropyPerCharge (f t)) 0 /
    deriv (fun t => horizonTemp (f t) (r+t)) 0

def cp (Q r : ℝ) := heatAlong Q r (isobarQ Q r)
def cn (Q r : ℝ) := heatAlong Q r (isochoreQ Q r)

/-- Absolute capacities are independent of r in units with k_B=1.
The ratio can only be used strictly away from the extremal endpoint
where both capacities vanish. -/
theorem capacity_values {Q r : ℝ} (qp : 0<Q) (rp : 0<r) :
    cp Q r=3*π*(3-Q^2)*(1+Q^2)/(2*Q^3*(3+Q^2)) ∧
    cn Q r=4*π*(3-Q^2)/(3*Q*(1+Q^2)) := by
  obtain ⟨sP,tP⟩ := fixed_pressure_tangents qp rp
  obtain ⟨sN,tN⟩ := fixed_density_tangents qp rp
  unfold cp cn heatAlong
  rw [sP.deriv,tP.deriv,sN.deriv,tN.deriv]
  unfold horizonTemp
  constructor <;> field_simp [qp.ne',rp.ne',pi_ne_zero,
    show 1+Q^2≠0 by positivity,show 3+Q^2≠0 by positivity] <;> ring

theorem capacity_ratio {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) :
    0<cp Q r ∧ 0<cn Q r ∧ cp Q r/cn Q r=9*(1+Q^2)^2/(8*Q^2*(3+Q^2)) := by
  rw [(capacity_values qp rp).1, (capacity_values qp rp).2]
  have gap := sub_pos.mpr hot
  refine ⟨by positivity,by positivity,?_⟩
  field_simp [qp.ne',gap.ne',pi_ne_zero,show 1+Q^2≠0 by positivity,
    show 3+Q^2≠0 by positivity] <;> ring

end AdS4CFT3.Planar.Hydro.Spectral.RN
