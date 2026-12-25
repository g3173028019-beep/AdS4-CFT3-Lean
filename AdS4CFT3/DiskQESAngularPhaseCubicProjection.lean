import AdS4CFT3.DiskQESAngularMixedCubicProjection
import AdS4CFT3.DiskQESAngularFiniteCubicEuler

/-!
# Literal four-band cubic source with arbitrary incoming phases

The cosine-only sector is reflection-even. Arbitrary independent
phases also represent sine data and allow a general finite real
Fourier source. The bulk mixed radial coefficients and signed
frequencies remain exactly the same; each output carries the
corresponding signed combination of the input phases. In
particular, a vanishing output frequency can retain a nontrivial
constant phase factor. The exact Euler divergence below
differentiates the signed affine angular arguments, not only
the unshifted trigonometric profiles.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Harmonic

def phasedPairNorm (n m A B : ℝ) (u v a b : ℝ→ℝ) (t : ℝ) :=
  ang t*v t*b t*cos A*cos B+n*m*u t*a t/ang t*sin A*sin B

def phasedRadial (n m k α β γ : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ) :=
  -(radialWeight t*f t*cos (k*φ+γ))*phasedPairNorm n m (n*φ+α) (m*φ+β) u v a b t/2

def phasedAngular (n m k α β γ : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ) :=
  k*angularWeight t*e t*sin (k*φ+γ)*phasedPairNorm n m (n*φ+α) (m*φ+β) u v a b t/2

theorem phased_pair_fourier (n m A B : ℝ) (u v a b : ℝ→ℝ) (t : ℝ):
    phasedPairNorm n m A B u v a b t=
      (mixedPairSum n m u v a b t*cos (A+B)+mixedPairDifference n m u v a b t*cos (A-B))/2 := by
  unfold phasedPairNorm mixedPairSum mixedPairDifference
  rw [cos_add,cos_sub];ring

theorem phased_radial_fourier (n m k α β γ : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ):
    phasedRadial n m k α β γ u v a b e f t φ=
      mixedMaxRadial n m k u v a b e f t*cos ((n+m+k)*φ+(α+β+γ))+
      mixedMaxRadial n m k u v a b e f t*cos ((n+m-k)*φ+(α+β-γ))+
      mixedAltRadial n m k u v a b e f t*cos ((n-m+k)*φ+(α-β+γ))+
      mixedAltRadial n m k u v a b e f t*cos ((n-m-k)*φ+(α-β-γ)) := by
  unfold phasedRadial
  rw [phased_pair_fourier]
  unfold mixedMaxRadial mixedAltRadial
  rw [show (n+m+k)*φ+(α+β+γ)=(n*φ+α+(m*φ+β))+(k*φ+γ) by ring,
    show (n+m-k)*φ+(α+β-γ)=(n*φ+α+(m*φ+β))-(k*φ+γ) by ring,
    show (n-m+k)*φ+(α-β+γ)=(n*φ+α-(m*φ+β))+(k*φ+γ) by ring,
    show (n-m-k)*φ+(α-β-γ)=(n*φ+α-(m*φ+β))-(k*φ+γ) by ring]
  generalize n*φ+α=A
  generalize m*φ+β=B
  generalize k*φ+γ=C
  simp only [cos_add,cos_sub];ring

theorem phased_angular_fourier (n m k α β γ : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ):
    phasedAngular n m k α β γ u v a b e f t φ=
      mixedMaxAngular n m k u v a b e f t*sin ((n+m+k)*φ+(α+β+γ))-
      mixedMaxAngular n m k u v a b e f t*sin ((n+m-k)*φ+(α+β-γ))+
      mixedAltAngular n m k u v a b e f t*sin ((n-m+k)*φ+(α-β+γ))-
      mixedAltAngular n m k u v a b e f t*sin ((n-m-k)*φ+(α-β-γ)) := by
  unfold phasedAngular
  rw [phased_pair_fourier]
  unfold mixedMaxAngular mixedAltAngular
  rw [show (n+m+k)*φ+(α+β+γ)=(n*φ+α+(m*φ+β))+(k*φ+γ) by ring,
    show (n+m-k)*φ+(α+β-γ)=(n*φ+α+(m*φ+β))-(k*φ+γ) by ring,
    show (n-m+k)*φ+(α-β+γ)=(n*φ+α-(m*φ+β))+(k*φ+γ) by ring,
    show (n-m-k)*φ+(α-β-γ)=(n*φ+α-(m*φ+β))-(k*φ+γ) by ring]
  generalize n*φ+α=A
  generalize m*φ+β=B
  generalize k*φ+γ=C
  simp only [sin_add,sin_sub,cos_add,cos_sub];ring

theorem phased_radial_divergence (n m k α β γ : ℝ) (u v a b e f : ℝ→ℝ) {t : ℝ}
    (D : DifferentiableAt ℝ (mixedMaxRadial n m k u v a b e f) t)
    (E : DifferentiableAt ℝ (mixedAltRadial n m k u v a b e f) t) (φ : ℝ):
    deriv (fun x=>phasedRadial n m k α β γ u v a b e f x φ) t=
      deriv (mixedMaxRadial n m k u v a b e f) t*cos ((n+m+k)*φ+(α+β+γ))+
      deriv (mixedMaxRadial n m k u v a b e f) t*cos ((n+m-k)*φ+(α+β-γ))+
      deriv (mixedAltRadial n m k u v a b e f) t*cos ((n-m+k)*φ+(α-β+γ))+
      deriv (mixedAltRadial n m k u v a b e f) t*cos ((n-m-k)*φ+(α-β-γ)) := by
  have P:=D.hasDerivAt.mul_const (cos ((n+m+k)*φ+(α+β+γ)))
  have Q:=D.hasDerivAt.mul_const (cos ((n+m-k)*φ+(α+β-γ)))
  have R:=E.hasDerivAt.mul_const (cos ((n-m+k)*φ+(α-β+γ)))
  have S:=E.hasDerivAt.mul_const (cos ((n-m-k)*φ+(α-β-γ)))
  have H:=((P.fun_add Q).fun_add R).fun_add S
  have F:(fun x=>phasedRadial n m k α β γ u v a b e f x φ)=
      fun x=>mixedMaxRadial n m k u v a b e f x*cos ((n+m+k)*φ+(α+β+γ))+
      mixedMaxRadial n m k u v a b e f x*cos ((n+m-k)*φ+(α+β-γ))+
      mixedAltRadial n m k u v a b e f x*cos ((n-m+k)*φ+(α-β+γ))+
      mixedAltRadial n m k u v a b e f x*cos ((n-m-k)*φ+(α-β-γ)):=
    funext fun x=>phased_radial_fourier n m k α β γ u v a b e f x φ
  rw [F];exact H.deriv

theorem phased_angular_divergence (n m k α β γ : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ):
    deriv (phasedAngular n m k α β γ u v a b e f t) φ=
      (n+m+k)*mixedMaxAngular n m k u v a b e f t*cos ((n+m+k)*φ+(α+β+γ))-
      (n+m-k)*mixedMaxAngular n m k u v a b e f t*cos ((n+m-k)*φ+(α+β-γ))+
      (n-m+k)*mixedAltAngular n m k u v a b e f t*cos ((n-m+k)*φ+(α-β+γ))-
      (n-m-k)*mixedAltAngular n m k u v a b e f t*cos ((n-m-k)*φ+(α-β-γ)) := by
  have D:=hasDerivAt_id' φ
  have A:=(((D.const_mul (n+m+k)).add_const (α+β+γ)).sin.const_mul (mixedMaxAngular n m k u v a b e f t))
  have B:=(((D.const_mul (n+m-k)).add_const (α+β-γ)).sin.const_mul (mixedMaxAngular n m k u v a b e f t))
  have C:=(((D.const_mul (n-m+k)).add_const (α-β+γ)).sin.const_mul (mixedAltAngular n m k u v a b e f t))
  have E:=(((D.const_mul (n-m-k)).add_const (α-β-γ)).sin.const_mul (mixedAltAngular n m k u v a b e f t))
  rw [show phasedAngular n m k α β γ u v a b e f t=fun φ=>
      mixedMaxAngular n m k u v a b e f t*sin ((n+m+k)*φ+(α+β+γ))-
      mixedMaxAngular n m k u v a b e f t*sin ((n+m-k)*φ+(α+β-γ))+
      mixedAltAngular n m k u v a b e f t*sin ((n-m+k)*φ+(α-β+γ))-
      mixedAltAngular n m k u v a b e f t*sin ((n-m-k)*φ+(α-β-γ)) from
    funext (phased_angular_fourier n m k α β γ u v a b e f t),(((A.fun_sub B).fun_add C).fun_sub E).deriv]
  ring

theorem phased_cubic_euler_fourier (n m k α β γ : ℝ) (u v a b e f : ℝ→ℝ) {t : ℝ}
    (D : DifferentiableAt ℝ (mixedMaxRadial n m k u v a b e f) t)
    (E : DifferentiableAt ℝ (mixedAltRadial n m k u v a b e f) t) (φ : ℝ):
    deriv (fun x=>phasedRadial n m k α β γ u v a b e f x φ) t+
      deriv (phasedAngular n m k α β γ u v a b e f t) φ=
      mixedMaxSource n m k u v a b e f t*cos ((n+m+k)*φ+(α+β+γ))+
      mixedMinusSource n m k u v a b e f t*cos ((n+m-k)*φ+(α+β-γ))+
      mixedDifferencePlusSource n m k u v a b e f t*cos ((n-m+k)*φ+(α-β+γ))+
      mixedDifferenceMinusSource n m k u v a b e f t*cos ((n-m-k)*φ+(α-β-γ)) := by
  rw [phased_radial_divergence n m k α β γ u v a b e f D E φ,phased_angular_divergence]
  unfold mixedMaxSource mixedMinusSource mixedDifferencePlusSource mixedDifferenceMinusSource;ring

#print axioms phased_radial_fourier
#print axioms phased_angular_fourier
#print axioms phased_cubic_euler_fourier
end AdS4CFT3.DiskQES.Angular
