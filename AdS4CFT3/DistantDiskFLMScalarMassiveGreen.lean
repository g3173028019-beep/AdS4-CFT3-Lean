import AdS4CFT3.DistantDiskFLMScalarHypergeometricODE
import AdS4CFT3.DistantDiskFLMScalarInvariantKG

/-!
# Genuine regular Euclidean scalar Green branch for all allowed masses

The invariant bi-scalar s^{-Δ}F(Δ/2,(Δ+1)/2;Δ-1/2;s^{-2})
is an actual solution for the AdS mass m²L²=Δ(Δ-3). The derivation
uses both actual invariant metric jets and the genuine Gauss
equation. Boundary falloff selects Δ, including the BF point
and the real alternate branch Δ>1/2. The short-distance Green
normalization is a separate endpoint.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

def invariantArgument (s : ℝ) := 1/s^2
def monomialSeries (d p : ℝ) (j : ℕ) (s : ℝ) := s^p*hyperSeries d j (invariantArgument s)

theorem inverse_argument_mem {s : ℝ} (S : 1<s) : |invariantArgument s|<1 := by
  have T:0<s:=by linarith
  unfold invariantArgument; rw [abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [S,sq_nonneg (s-1)]

theorem inverse_argument_d {s : ℝ} (S : 1<s) :
    HasDerivAt invariantArgument (-2/s^3) s := by
  have T:s≠0:=by linarith
  unfold invariantArgument
  apply ((hasDerivAt_const s (1:ℝ)).fun_div ((hasDerivAt_id' s).fun_pow 2) (pow_ne_zero _ T)).congr_deriv
  field_simp [T] <;>ring

theorem monomial_series_d {d : ℝ} (D : 1/2<d) (p : ℝ) (j : ℕ) {s : ℝ} (S : 1<s) :
    HasDerivAt (monomialSeries d p j)
      (p*monomialSeries d (p-1) j s-2*monomialSeries d (p-3) (j+1) s) s := by
  have T:0<s:=by linarith
  have H := (hyper_derivative D j (inverse_argument_mem S)).comp s (inverse_argument_d S)
  have P := Real.hasDerivAt_rpow_const (p:=p) (Or.inl T.ne')
  have J:=P.fun_mul H
  unfold monomialSeries
  apply J.congr_deriv
  simp only [Function.comp_apply]
  have R:s^(p-3)=s^p/s^3:=by rw [Real.rpow_sub T]; norm_num [Real.rpow_natCast]
  rw [R]; field_simp [T.ne'] <;>ring

def invariantGreen (d : ℝ) := monomialSeries d (-d) 0
def invariantGreenD (d s : ℝ) :=
  -d*monomialSeries d (-d-1) 0 s-2*monomialSeries d (-d-3) 1 s
def invariantGreenDD (d s : ℝ) :=
  d*(d+1)*monomialSeries d (-d-2) 0 s+
  (4*d+6)*monomialSeries d (-d-4) 1 s+4*monomialSeries d (-d-6) 2 s

theorem invariant_green_jets {d : ℝ} (D : 1/2<d) :
    ChordJets (invariantGreen d) (invariantGreenD d) (invariantGreenDD d) := by
  constructor
  · intro s S
    exact monomial_series_d D (-d) 0 S
  · intro s S
    have J0:=(monomial_series_d D (-d-1) 0 S).const_mul (-d)
    have J1:=(monomial_series_d D (-d-3) 1 S).const_mul 2
    unfold invariantGreenD invariantGreenDD
    apply (J0.sub J1).congr_deriv
    rw [show -d-1-1= -d-2 by ring,show -d-1-3= -d-4 by ring,
      show -d-3-1= -d-4 by ring,show -d-3-3= -d-6 by ring]
    norm_num; ring

theorem monomial_shift {s : ℝ} (S : 0<s) (d p : ℝ) (j n : ℕ) :
    monomialSeries d (p-(n:ℝ)) j s=monomialSeries d p j s/s^n := by
  unfold monomialSeries; rw [Real.rpow_sub S,Real.rpow_natCast]; ring

theorem invariant_green_equation {d : ℝ} (D : 1/2<d) {s : ℝ} (S : 1<s) :
    (s^2-1)*invariantGreenDD d s+4*s*invariantGreenD d s-d*(d-3)*invariantGreen d s=0 := by
  have P:0<s:=by linarith
  have O:=actual_gauss_equation D (inverse_argument_mem S)
  unfold invariantGreen invariantGreenD invariantGreenDD
  unfold monomialSeries
  have pow2:s^(-d-2)=s^(-d)/s^2:=by rw [Real.rpow_sub P]; norm_num [Real.rpow_natCast]
  have pow3:s^(-d-3)=s^(-d)/s^3:=by rw [Real.rpow_sub P]; norm_num [Real.rpow_natCast]
  have pow4:s^(-d-4)=s^(-d)/s^4:=by rw [Real.rpow_sub P]; norm_num [Real.rpow_natCast]
  have pow6:s^(-d-6)=s^(-d)/s^6:=by rw [Real.rpow_sub P]; norm_num [Real.rpow_natCast]
  have pow1:s^(-d-1)=s^(-d)/s:=Real.rpow_sub_one P.ne' (-d)
  rw [pow1,pow2,pow3,pow4,pow6]
  have E:(s^2-1)*(d*(d+1)*(s^(-d)/s^2*hyperSeries d 0 (invariantArgument s))+
        (4*d+6)*(s^(-d)/s^4*hyperSeries d 1 (invariantArgument s))+
        4*(s^(-d)/s^6*hyperSeries d 2 (invariantArgument s)))+
        4*s*(-d*(s^(-d)/s*hyperSeries d 0 (invariantArgument s))-
          2*(s^(-d)/s^3*hyperSeries d 1 (invariantArgument s)))-
        d*(d-3)*(s^(-d)*hyperSeries d 0 (invariantArgument s))=
        4*s^(-d)/s^2*(invariantArgument s*(1-invariantArgument s)*hyperSeries d 2 (invariantArgument s)+
        (hyperC d-(1+hyperA d+hyperB d)*invariantArgument s)*hyperSeries d 1 (invariantArgument s)-
        hyperA d*hyperB d*hyperSeries d 0 (invariantArgument s)) := by
    unfold invariantArgument hyperA hyperB hyperC
    field_simp [P.ne'] <;>ring
  rw [E,O,mul_zero]

theorem physical_separated_massive_green {d a r z : ℝ} (D : 1/2<d)
    (A : 0<a) (R : 0<r) (Z : 0<z) :
    laplace (chordKernel a (invariantGreen d)) r z-
      d*(d-3)*chordKernel a (invariantGreen d) r z=0 :=
  actual_massive_KG (invariant_green_jets D) (d*(d-3))
    (fun _ S=>invariant_green_equation D S) A R Z

#print axioms physical_separated_massive_green
end AdS4CFT3.DistantDiskFLM.ScalarGreen
