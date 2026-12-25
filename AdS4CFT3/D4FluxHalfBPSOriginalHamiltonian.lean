import AdS4CFT3.D4FluxHalfBPSGaugeConjugation
import AdS4CFT3.D4FluxHalfBPSGroundDeterminant
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Gauge-invariant excited half-BPS wavefunctions of the original radial operator

Divide the actual antisymmetric Slater determinant by the squared-radius
Vandermonde on a regular chamber. We use the *original* gauge Jacobian
from the real biunitary block determinant as the measure in the divergence.
When differentiating its current, D²∂(g/D) simplifies to the Wronskian
Dg′−D′g; its mixed first derivatives cancel. This uses equality in a
neighborhood inside the regular chart, not differentiability of a quotient
at a collision. The resulting symmetric wave is an honest eigenfunction
of the matrix radial Hamiltonian at every regular positive radius vector,
with the physical vacuum-subtracted eigenvalue k Σmᵢ / 2. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSOriginalHamiltonian
open Filter Topology
open D4FluxHalfBPSAlternantLaplacian (V D axis planar)
open D4FluxHalfBPSGaugeConjugation (C2 axisWeight divergence normal section_ density other gauge oscillator)
open D4FluxHalfBPSSlaterSpectrum (slater along Hamiltonian)
open D4FluxHalfBPSFermiSea (GNO fill ground raw RCharge)
open D4FluxHalfBPSRadialJacobian (jac)
theorem volume {N:ℕ} (r:V N):density r=(jac r).det := by
  rw [D4FluxHalfBPSRadialJacobian.gauge_volume,D4FluxHalfBPSRadialJacobian.density,density,
    D4FluxHalfBPSAlternantLaplacian.alternant]
  change (∏i,r i)*(D4FluxHalfBPSGroundDeterminant.vand r)^2=_
  rw [D4FluxHalfBPSGroundDeterminant.pair_product,Finset.prod_pow]
def original {N:ℕ} (f:V N→ℝ) (r:V N):ℝ:=∑i:Fin N,
  (-divergence (fun t=>(jac (Function.update r i t)).det) (section_ f r i) (r i)+(r i)^2*f r)
theorem original_eq {N:ℕ} (f:V N→ℝ) (r:V N):original f r=gauge f r := by
  unfold gauge original;apply Finset.sum_congr rfl;intro i _
  have e:section_ density r i=(fun t=>(jac (Function.update r i t)).det):=funext fun t=>volume _
  rw [e]
def Wronskian (w g:ℝ→ℝ) (t:ℝ):ℝ:=w t*deriv g t-deriv w t*g t
theorem wronskian_deriv (w g:ℝ→ℝ) (W:C2 w) (G:C2 g) (t:ℝ):
    HasDerivAt (Wronskian w g) (w t*deriv (deriv g) t-deriv (deriv w) t*g t) t := by
  convert (((W.d t).hasDerivAt.mul (G.dd t).hasDerivAt).sub ((W.dd t).hasDerivAt.mul (G.d t).hasDerivAt)) using 1
    <;>first | (funext x <;>rfl) |ring1
theorem current (s:ℝ) (w g:ℝ→ℝ) (W:C2 w) (G:C2 g) (r:ℝ) (Q:w r≠0):
    (fun t=>axisWeight s w t*deriv (fun v=>g v/w v) t)=ᶠ[𝓝 r](fun t=>s*t*Wronskian w g t) := by
  have P:∀ᶠ t in 𝓝 r,w t≠0:=(W.d r).continuousAt.tendsto.eventually (eventually_ne_nhds Q)
  filter_upwards [P] with t T
  change axisWeight s w t*deriv (g/w) t=_
  rw [((G.d t).hasDerivAt.div (W.d t).hasDerivAt T).deriv]
  unfold axisWeight Wronskian;field_simp [T] <;>ring
theorem lift (s:ℝ) (w g:ℝ→ℝ) (W:C2 w) (G:C2 g) (r:ℝ) (S:s≠0) (R:r≠0) (Q:w r≠0):
    w r*divergence (axisWeight s w) (fun v=>g v/w v) r=planar g r-g r/w r*planar w r := by
  have C:=(current s w g W G r Q).deriv_eq
  have B:=((hasDerivAt_id' r).const_mul s).mul (wronskian_deriv w g W G r)
  have e:deriv (fun t=>s*t*Wronskian w g t) r=_:=B.deriv
  rw [divergence,C,e,planar,planar,axisWeight,Wronskian];field_simp [S,R,Q];ring
theorem projected {N:ℕ} (g:V N→ℝ) (r:V N) (G:∀i,C2 (section_ g r i)) (R:∀i,r i≠0) (Q:D r≠0):
    D r*original (fun x=>g x/D x) r=oscillator g r := by
  have E (i:Fin N):axis r i (r i)=D r:=by simp [axis]
  have L (i:Fin N):D r*(-divergence (section_ density r i) (section_ (fun x=>g x/D x) r i) (r i)+
      (r i)^2*(g r/D r))=normal (section_ g r i) (r i)+(g r/D r)*planar (axis r i) (r i) := by
    have S:other r i≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>R j
    have H:=lift _ _ _ (D4FluxHalfBPSGaugeConjugation.smooth r i) (G i) _ S (R i) (by rwa [E])
    rw [E] at H;rw [D4FluxHalfBPSGaugeConjugation.measured,normal]
    have g₀:section_ g r i (r i)=g r:=by simp [section_]
    change D r*(-divergence _ (fun v=>section_ g r i v/axis r i v) _+_) = _
    rw [g₀] at H ⊢;field_simp [Q] at H ⊢;linear_combination -H
  rw [original_eq,gauge,Finset.mul_sum,oscillator]
  simp_rw [L]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,D4FluxHalfBPSAlternantLaplacian.harmonic r R,mul_zero,add_zero]
theorem smooth_state {N:ℕ} (a:Fin N→ℕ) (r:V N) (i:Fin N):C2 (section_ (slater a) r i):=by
  change C2 (along a r i)
  have P:deriv (along a r i)=D4FluxHalfBPSSlaterSpectrum.d₁ a r i:=funext fun t=>(D4FluxHalfBPSSlaterSpectrum.first _ _ _ _).deriv
  constructor
  · intro t;exact (D4FluxHalfBPSSlaterSpectrum.first _ _ _ t).differentiableAt
  · rw [P];intro t;exact (D4FluxHalfBPSSlaterSpectrum.second _ _ _ t).differentiableAt
theorem oscillators {N:ℕ} (g:V N→ℝ) (r:V N):oscillator g r=Hamiltonian g r := by
  unfold oscillator Hamiltonian;apply Finset.sum_congr rfl;intro i _
  let u:=section_ g r i
  change -(deriv (deriv u) (r i)+deriv u (r i)/(r i))+r i^2*u (r i)=
    -deriv (deriv u) (r i)-(1/(r i))*deriv u (r i)+r i^2*u (r i)
  ring
def wave {N:ℕ} (m:GNO N) (r:V N):ℝ:=slater (fill m).val r/D r
/-- Both determinants acquire the same permutation sign, so the colored
Slater construction descends to a genuine Weyl-invariant eigenvalue wave. -/
theorem Weyl {N:ℕ} (m:GNO N) (r:V N) (σ:Equiv.Perm (Fin N)):
    wave m (r ∘σ)=wave m r := by
  change ((D4FluxHalfBPSSlaterSpectrum.mat (fill m).val r).submatrix id σ).det/
    ((D4FluxHalfBPSAlternantLaplacian.A r).submatrix id σ).det=_
  rw [Matrix.det_permute',Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with H|H <;>simp [H,wave,slater,D]
theorem physical {N:ℕ} (k:ℕ) (m:GNO N) (r:V N) (R:∀i,0<r i) (J:Function.Injective r):
    (k:ℝ)/8*original (wave m) r-(raw k (ground N):ℝ)*wave m r=(RCharge k m:ℝ)/2*wave m r := by
  have P:(jac r).det≠0:=(D4FluxHalfBPSRadialJacobian.regular r R).mpr J
  have Q:D r≠0:=by intro z;apply P;rw [←volume,density,z];simp
  have H:=projected (slater (fill m).val) r (smooth_state _ r) (fun i=>(R i).ne') Q
  rw [oscillators] at H;change D r*original (wave m) r=_ at H
  have T:=D4FluxHalfBPSSlaterSpectrum.physical k m r R
  rw [←H] at T;unfold wave at T ⊢;field_simp [Q] at T ⊢;linear_combination T
end AdS4CFT3.D4FluxHalfBPSOriginalHamiltonian
#print axioms AdS4CFT3.D4FluxHalfBPSOriginalHamiltonian.physical
