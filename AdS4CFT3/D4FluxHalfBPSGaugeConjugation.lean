import AdS4CFT3.D4FluxHalfBPSAlternantLaplacian

/-! # Deriving the matrix-model radial Hamiltonian, without assuming free fermions

On a positive noncoincident gauge slice the bosonic measure is
μ=∏rᵢ D². Its *divergence-form* kinetic operator is conjugated by D to
N independent zero-angular-momentum planar oscillators with measure
∏rᵢ. We derive the first-derivative drift from a derivative of μ, then
show that the apparent multiplication potential is precisely the previously
computed Laplacian of D and hence zero. The result is pointwise on the
regular chart; it does not presume a domain/self-adjoint-extension choice
at r=0 or at coincident singular values. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSGaugeConjugation
open D4FluxHalfBPSAlternantLaplacian (V D axis planar d₁ d₂)
/-- Ordinary partials need only separate twice differentiability. -/
structure C2 (f:ℝ→ℝ):Prop where
  d:Differentiable ℝ f
  dd:Differentiable ℝ (deriv f)
def axisWeight (s:ℝ) (w:ℝ→ℝ) (t:ℝ):ℝ:=s*t*(w t)^2
def divergence (μ f:ℝ→ℝ) (r:ℝ):ℝ:=deriv (fun t=>μ t*deriv f t) r/μ r
def weight (s:ℝ) (w f:ℝ→ℝ) (r:ℝ):ℝ:= -divergence (axisWeight s w) f r+r^2*f r
def normal (f:ℝ→ℝ) (r:ℝ):ℝ:= -planar f r+r^2*f r
theorem measure_deriv (s:ℝ) (w:ℝ→ℝ) (H:C2 w) (r:ℝ):
    HasDerivAt (axisWeight s w) (s*(w r)^2+s*r*(2*w r*deriv w r)) r := by
  convert ((hasDerivAt_id' r).const_mul s).mul ((H.d r).hasDerivAt.pow 2) using 1
    <;>first |(funext x <;>rfl) |(simp <;>ring)
theorem drift (s:ℝ) (w f:ℝ→ℝ) (W:C2 w) (F:C2 f) (r:ℝ) (S:s≠0) (R:r≠0) (Q:w r≠0):
    divergence (axisWeight s w) f r=deriv (deriv f) r+(1/r+2*deriv w r/w r)*deriv f r := by
  have V:=(measure_deriv s w W r).mul (F.dd r).hasDerivAt
  unfold divergence;change deriv (axisWeight s w * deriv f) r / _ = _;rw [V.deriv];simp only [axisWeight];field_simp [S,R,Q];ring
theorem product_deriv (w f:ℝ→ℝ) (W:C2 w) (F:C2 f):
    deriv (fun t=>w t*f t)=fun t=>deriv w t*f t+w t*deriv f t := by
  funext t;exact ((W.d t).hasDerivAt.mul (F.d t).hasDerivAt).deriv
theorem local_intertwining (s:ℝ) (w f:ℝ→ℝ) (W:C2 w) (F:C2 f) (r:ℝ)
    (S:s≠0) (R:r≠0) (Q:w r≠0):
    normal (fun t=>w t*f t) r=w r*weight s w f r-f r*planar w r := by
  have V:=((W.dd r).hasDerivAt.mul (F.d r).hasDerivAt).add ((W.d r).hasDerivAt.mul (F.dd r).hasDerivAt)
  have E:deriv (fun t=>deriv w t*f t+w t*deriv f t) r=_:=V.deriv
  rw [normal,weight,drift s w f W F r S R Q,planar,product_deriv _ _ W F,E,planar]
  field_simp [R,Q];ring
def density {N:ℕ} (r:V N):ℝ:=(∏i,r i)*(D r)^2
def section_ {N:ℕ} (f:V N→ℝ) (r:V N) (i:Fin N):ℝ→ℝ:=fun t=>f (Function.update r i t)
def other {N:ℕ} (r:V N) (i:Fin N):ℝ:=∏j∈Finset.univ.erase i,r j
theorem measured {N:ℕ} (r:V N) (i:Fin N):section_ density r i=axisWeight (other r i) (axis r i) := by
  funext t;unfold section_ density axisWeight other axis
  rw [←Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),Function.update_self]
  congr 2;apply Finset.prod_congr rfl;intro j J;rw [Function.update_of_ne (Finset.ne_of_mem_erase J)]
theorem smooth {N:ℕ} (r:V N) (i:Fin N):C2 (axis r i):=by
  have P:deriv (axis r i)=d₁ r i:=funext fun t=>(D4FluxHalfBPSAlternantLaplacian.first _ _ t).deriv
  constructor
  · exact fun t=>(D4FluxHalfBPSAlternantLaplacian.first _ _ t).differentiableAt
  · rw [P];exact fun t=>(D4FluxHalfBPSAlternantLaplacian.second r i t).differentiableAt
def gauge {N:ℕ} (f:V N→ℝ) (r:V N):ℝ:=∑i,
  (-divergence (section_ density r i) (section_ f r i) (r i)+(r i)^2*f r)
def oscillator {N:ℕ} (f:V N→ℝ) (r:V N):ℝ:=∑i,normal (section_ f r i) (r i)
theorem intertwines {N:ℕ} (f:V N→ℝ) (r:V N) (F:∀i,C2 (section_ f r i)) (R:∀i,r i≠0) (Q:D r≠0):
    oscillator (fun x=>D x*f x) r=D r*gauge f r := by
  have C (i:Fin N):normal (section_ (fun x=>D x*f x) r i) (r i)=
      D r*(-divergence (section_ density r i) (section_ f r i) (r i)+(r i)^2*f r)-
        f r*planar (axis r i) (r i) := by
    have S:other r i≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>R j
    have E:axis r i (r i)=D r:=by simp [axis]
    have V:=local_intertwining (other r i) (axis r i) (section_ f r i) (smooth r i) (F i) (r i) S (R i) (by rwa [E])
    rw [weight,←measured,E] at V
    have e:section_ f r i (r i)=f r:=by simp [section_]
    rw [e] at V;exact V
  simp_rw [oscillator,C];rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,D4FluxHalfBPSAlternantLaplacian.harmonic r R,mul_zero,sub_zero];rfl
end AdS4CFT3.D4FluxHalfBPSGaugeConjugation
#print axioms AdS4CFT3.D4FluxHalfBPSGaugeConjugation.intertwines
