import AdS4CFT3.ThermalHairPolarNewtonVariation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Compact hyperbolic moduli: the Einstein–Hilbert kinetic coefficient

In an orthonormal angular frame a traceless mode has matrix [[u,v],[v,−u]].
The normalization N is its integrated squared tensor norm, not an
unspecified horizon volume. For a source δg_AB=c H T_AB the radial
kinetic term yields the conjugate response c² N χ/(32πG₄), where χ
is the unnormalized r²S H′/H susceptibility. Dividing its dissipative
slope by the entropy of the same compact section gives c² N/(8π Vol).
Only for the off-diagonal unit convention N=2 Vol, c=1 does this equal
1/(4π); this is a tensor-modulus response, not a planar hydrodynamic
momentum-diffusion experiment.

Compare the normalization of a single mixed shear graviton in Iqbal and
Liu, arXiv:0809.3808, eqs. (17),(23). Here the local tensor norm and
compact-source amplitude are kept explicitly.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Newton
open Set Filter Real
open scoped Topology

def localNorm (u v : ℝ) :=2*(u^2+v^2)

/-- Radial ADM velocity bracket, with one temporal eigenvalue and both
angular diagonal and off-diagonal tensor entries. -/
def polarizedBracket (kt ks b u v : ℝ) :=
  (kt+(ks+b*u)+(ks-b*u))^2-(kt^2+(ks+b*u)^2+(ks-b*u)^2+2*(b*v)^2)

theorem angular_tracefree_kinetic (kt ks b u v : ℝ) :
    polarizedBracket kt ks b u v-polarizedBracket kt ks 0 u v= -b^2*localNorm u v:=by
  unfold polarizedBracket localNorm;ring

theorem local_norm_positive {u v : ℝ} (n : u≠0 ∨ v≠0) : 0<localNorm u v:=by
  rcases n with a|b <;> unfold localNorm
  · nlinarith [sq_pos_of_ne_zero a,sq_nonneg v]
  · nlinarith [sq_pos_of_ne_zero b,sq_nonneg u]

/-- n²=D/S and N_r√|q|=D r². The extra factor 1/2 comes from
the mixed-curvature velocity δK^A_B=c H′ T^A_B/(2n). -/
theorem physical_radial_density {D S n : ℝ} (sp : 0<S) (np : 0<n) (rad : n^2=D/S)
    (G r kt ks c h u v : ℝ) :
    eh G*(D*r^2)*(polarizedBracket kt ks (c*h/(2*n)) u v-polarizedBracket kt ks 0 u v)=
    -(eh G/4)*c^2*localNorm u v*(r^2*S)*h^2 := by
  have Ddata:= (eq_div_iff sp.ne').mp rad
  rw [angular_tracefree_kinetic,←Ddata];field_simp [np.ne'] <;> ring

def kineticDensity (G c N r S h : ℝ) := -(eh G/4)*c^2*N*(r^2*S)*h^2
def tensorScale (G c N : ℝ) :=(eh G/2)*c^2*N

theorem true_tensor_momentum (G c N r S h : ℝ) :
    HasDerivAt (kineticDensity G c N r S) (-(tensorScale G c N)*(r^2*S*h)) h:=by
  apply (((hasDerivAt_id' h).fun_pow 2).const_mul (-(eh G/4)*c^2*N*(r^2*S))).congr_deriv
  unfold tensorScale;ring

/-- In the orthonormal radial/time plane the binormal satisfies
ε_ab ε^ab=−2; antisymmetry reverses the second contraction. -/
def binormal (i j : Fin 2) : ℝ :=if i=0 ∧ j=1 then 1 else if i=1 ∧ j=0 then -1 else 0
def planeSign (i : Fin 2) : ℝ := if i=0 then -1 else 1
theorem EH_wald_contraction :
    (∑ i : Fin 2,∑ j : Fin 2,planeSign i*planeSign j*binormal i j*(binormal i j-binormal j i))= -4 := by
  norm_num [Fin.sum_univ_two,binormal,planeSign]

def waldEntropy (G r vol : ℝ) :=r^2*vol/(4*G)
theorem Einstein_entropy (G r vol : ℝ) :
    -2*Real.pi*(eh G/2)*(∑ i : Fin 2,∑ j : Fin 2,planeSign i*planeSign j*binormal i j*(binormal i j-binormal j i))*
      (r^2*vol)=waldEntropy G r vol := by
  rw [EH_wald_contraction];unfold eh waldEntropy
  by_cases n:G=0
  · simp [n]
  · field_simp [n,Real.pi_ne_zero] <;> ring

def physicalChi (G c N : ℝ) (χ : ℂ→ℂ) (z : ℂ) :=(tensorScale G c N:ℂ)*χ z

theorem normalized_slope {U : Set ℂ} {G c N R : ℝ} {χ : ℂ→ℂ} (h : HasDerivWithinAt χ ((R:ℂ)^2) U 0) :
    HasDerivWithinAt (physicalChi G c N χ) (((tensorScale G c N*R^2:ℝ):ℂ)) U 0 := by
  unfold physicalChi
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  exact h.const_mul _

theorem normalized_dissipation {G c N R : ℝ} {χ : ℂ→ℂ}
    (h : Tendsto (fun ω : ℝ=>(χ ((ω:ℂ)*Complex.I)).im/ω) (𝓝[≠]0) (𝓝 (R^2))) :
    Tendsto (fun ω : ℝ=>(physicalChi G c N χ ((ω:ℂ)*Complex.I)).im/ω) (𝓝[≠]0) (𝓝 (tensorScale G c N*R^2)) := by
  apply (h.const_mul (tensorScale G c N)).congr'
  filter_upwards with w;simp [physicalChi,Complex.mul_im];ring

theorem compact_entropy_ratio {G R vol : ℝ} (gp : 0<G) (rp : 0<R) (vp : 0<vol) (c N : ℝ) :
    tensorScale G c N*R^2/waldEntropy G R vol=c^2*N/(8*Real.pi*vol) := by
  unfold tensorScale eh waldEntropy;field_simp [gp.ne',rp.ne',vp.ne',Real.pi_ne_zero] <;> ring

theorem off_diagonal_normalization {G R vol : ℝ} (gp : 0<G) (rp : 0<R) (vp : 0<vol) :
    tensorScale G 1 (2*vol)*R^2/waldEntropy G R vol=1/(4*Real.pi) := by
  rw [compact_entropy_ratio gp rp vp];field_simp [Real.pi_ne_zero,vp.ne'] <;> ring

#print axioms true_tensor_momentum
#print axioms compact_entropy_ratio
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Newton
