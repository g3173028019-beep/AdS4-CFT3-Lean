import AdS4CFT3.DiskQESAngularMixedMaximalAxis

/-!
# Exact mixed cubic Fourier currents and their four signed source channels

A general finite angular superposition produces mixed cubic forces,
not just independent n and 3n harmonics. Each ordered triple of
radial amplitudes has two pair contractions and four signed cosine
frequencies n+m+k, n+m-k, n-m+k, n-m-k. The signed sine current
coefficients are fixed by the physical nonlinear current. These
identities hold for arbitrary real radial amplitudes and slopes;
with differentiated radial coefficients the actual Euler divergence
has exactly the stated four source channels, including possible
negative or zero summed frequency.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Harmonic

def mixedPairDifference (n m : ℝ) (u v a b : ℝ→ℝ) (t : ℝ) :=
  ang t*v t*b t+n*m*u t*a t/ang t

def mixedAltRadial (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t : ℝ) :=
  -radialWeight t*f t*mixedPairDifference n m u v a b t/8

def mixedAltAngular (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t : ℝ) :=
  k*angularWeight t*e t*mixedPairDifference n m u v a b t/8

def orderedPairNorm (n m : ℝ) (u v a b : ℝ→ℝ) (t φ : ℝ) :=
  ang t*v t*b t*cos (n*φ)*cos (m*φ)+
    n*m*u t*a t/ang t*sin (n*φ)*sin (m*φ)

def orderedRadial (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ) :=
  -(radialWeight t*f t*cos (k*φ))*orderedPairNorm n m u v a b t φ/2

def orderedAngular (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ) :=
  k*angularWeight t*e t*sin (k*φ)*orderedPairNorm n m u v a b t φ/2

theorem ordered_pair_fourier (n m : ℝ) (u v a b : ℝ→ℝ) (t φ : ℝ):
    orderedPairNorm n m u v a b t φ=
      (mixedPairSum n m u v a b t*cos ((n+m)*φ)+
        mixedPairDifference n m u v a b t*cos ((n-m)*φ))/2 := by
  unfold orderedPairNorm mixedPairSum mixedPairDifference
  rw [show (n+m)*φ=n*φ+m*φ by ring,show (n-m)*φ=n*φ-m*φ by ring,cos_add,cos_sub]
  ring

theorem ordered_radial_fourier (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ):
    orderedRadial n m k u v a b e f t φ=
      mixedMaxRadial n m k u v a b e f t*cos ((n+m+k)*φ)+
      mixedMaxRadial n m k u v a b e f t*cos ((n+m-k)*φ)+
      mixedAltRadial n m k u v a b e f t*cos ((n-m+k)*φ)+
      mixedAltRadial n m k u v a b e f t*cos ((n-m-k)*φ) := by
  unfold orderedRadial
  rw [ordered_pair_fourier n m u v a b t φ]
  unfold mixedMaxRadial mixedAltRadial
  rw [show (n+m+k)*φ=(n+m)*φ+k*φ by ring,show (n+m-k)*φ=(n+m)*φ-k*φ by ring,
    show (n-m+k)*φ=(n-m)*φ+k*φ by ring,show (n-m-k)*φ=(n-m)*φ-k*φ by ring,
    cos_add,cos_sub,cos_add,cos_sub]
  ring

theorem ordered_angular_fourier (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ):
    orderedAngular n m k u v a b e f t φ=
      mixedMaxAngular n m k u v a b e f t*sin ((n+m+k)*φ)-
      mixedMaxAngular n m k u v a b e f t*sin ((n+m-k)*φ)+
      mixedAltAngular n m k u v a b e f t*sin ((n-m+k)*φ)-
      mixedAltAngular n m k u v a b e f t*sin ((n-m-k)*φ) := by
  unfold orderedAngular
  rw [ordered_pair_fourier n m u v a b t φ]
  unfold mixedMaxAngular mixedAltAngular
  rw [show (n+m+k)*φ=(n+m)*φ+k*φ by ring,show (n+m-k)*φ=(n+m)*φ-k*φ by ring,
    show (n-m+k)*φ=(n-m)*φ+k*φ by ring,show (n-m-k)*φ=(n-m)*φ-k*φ by ring,
    sin_add,sin_sub,sin_add,sin_sub]
  ring

def mixedMinusSource (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t : ℝ) :=
  deriv (mixedMaxRadial n m k u v a b e f) t-(n+m-k)*mixedMaxAngular n m k u v a b e f t
def mixedDifferencePlusSource (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t : ℝ) :=
  deriv (mixedAltRadial n m k u v a b e f) t+(n-m+k)*mixedAltAngular n m k u v a b e f t
def mixedDifferenceMinusSource (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t : ℝ) :=
  deriv (mixedAltRadial n m k u v a b e f) t-(n-m-k)*mixedAltAngular n m k u v a b e f t

theorem ordered_radial_divergence (n m k : ℝ) (u v a b e f : ℝ→ℝ) {t : ℝ}
    (D : DifferentiableAt ℝ (mixedMaxRadial n m k u v a b e f) t)
    (E : DifferentiableAt ℝ (mixedAltRadial n m k u v a b e f) t) (φ : ℝ):
    deriv (fun x=>orderedRadial n m k u v a b e f x φ) t=
      deriv (mixedMaxRadial n m k u v a b e f) t*cos ((n+m+k)*φ)+
      deriv (mixedMaxRadial n m k u v a b e f) t*cos ((n+m-k)*φ)+
      deriv (mixedAltRadial n m k u v a b e f) t*cos ((n-m+k)*φ)+
      deriv (mixedAltRadial n m k u v a b e f) t*cos ((n-m-k)*φ) := by
  have H:=(((D.hasDerivAt.mul_const (cos ((n+m+k)*φ))).fun_add
    (D.hasDerivAt.mul_const (cos ((n+m-k)*φ)))).fun_add
      (E.hasDerivAt.mul_const (cos ((n-m+k)*φ)))).fun_add (E.hasDerivAt.mul_const (cos ((n-m-k)*φ)))
  have F:(fun x=>orderedRadial n m k u v a b e f x φ)=
      fun x=>mixedMaxRadial n m k u v a b e f x*cos ((n+m+k)*φ)+
      mixedMaxRadial n m k u v a b e f x*cos ((n+m-k)*φ)+
      mixedAltRadial n m k u v a b e f x*cos ((n-m+k)*φ)+
      mixedAltRadial n m k u v a b e f x*cos ((n-m-k)*φ):=
    funext fun x=>ordered_radial_fourier n m k u v a b e f x φ
  rw [F];exact H.deriv

theorem ordered_angular_divergence (n m k : ℝ) (u v a b e f : ℝ→ℝ) (t φ : ℝ):
    deriv (orderedAngular n m k u v a b e f t) φ=
      (n+m+k)*mixedMaxAngular n m k u v a b e f t*cos ((n+m+k)*φ)-
      (n+m-k)*mixedMaxAngular n m k u v a b e f t*cos ((n+m-k)*φ)+
      (n-m+k)*mixedAltAngular n m k u v a b e f t*cos ((n-m+k)*φ)-
      (n-m-k)*mixedAltAngular n m k u v a b e f t*cos ((n-m-k)*φ) := by
  have D:=hasDerivAt_id' φ
  have A:=((D.const_mul (n+m+k)).sin.const_mul (mixedMaxAngular n m k u v a b e f t))
  have B:=((D.const_mul (n+m-k)).sin.const_mul (mixedMaxAngular n m k u v a b e f t))
  have C:=((D.const_mul (n-m+k)).sin.const_mul (mixedAltAngular n m k u v a b e f t))
  have E:=((D.const_mul (n-m-k)).sin.const_mul (mixedAltAngular n m k u v a b e f t))
  rw [show orderedAngular n m k u v a b e f t=fun φ=>
      mixedMaxAngular n m k u v a b e f t*sin ((n+m+k)*φ)-
      mixedMaxAngular n m k u v a b e f t*sin ((n+m-k)*φ)+
      mixedAltAngular n m k u v a b e f t*sin ((n-m+k)*φ)-
      mixedAltAngular n m k u v a b e f t*sin ((n-m-k)*φ) from
    funext (ordered_angular_fourier n m k u v a b e f t),(((A.fun_sub B).fun_add C).fun_sub E).deriv]
  ring

theorem ordered_cubic_euler_fourier (n m k : ℝ) (u v a b e f : ℝ→ℝ) {t : ℝ}
    (D : DifferentiableAt ℝ (mixedMaxRadial n m k u v a b e f) t)
    (E : DifferentiableAt ℝ (mixedAltRadial n m k u v a b e f) t) (φ : ℝ):
    deriv (fun x=>orderedRadial n m k u v a b e f x φ) t+
      deriv (orderedAngular n m k u v a b e f t) φ=
      mixedMaxSource n m k u v a b e f t*cos ((n+m+k)*φ)+
      mixedMinusSource n m k u v a b e f t*cos ((n+m-k)*φ)+
      mixedDifferencePlusSource n m k u v a b e f t*cos ((n-m+k)*φ)+
      mixedDifferenceMinusSource n m k u v a b e f t*cos ((n-m-k)*φ) := by
  rw [ordered_radial_divergence n m k u v a b e f D E φ,ordered_angular_divergence]
  unfold mixedMaxSource mixedMinusSource mixedDifferencePlusSource mixedDifferenceMinusSource;ring

#print axioms ordered_radial_fourier
#print axioms ordered_angular_fourier
#print axioms ordered_cubic_euler_fourier
end AdS4CFT3.DiskQES.Angular
