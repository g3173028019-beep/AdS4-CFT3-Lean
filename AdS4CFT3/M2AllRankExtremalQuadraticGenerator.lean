import AdS4CFT3.M2AllRankGaussianQuadraticDeterminant
import AdS4CFT3.M2AllRankPhysicalQuadratic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
/-! # All extremal single-species quadratic correlators from the finite-N gauge kernel
Put one null direction at each of two ordered sites with ε(X,Y)=1.
There are no same-site contractions. Each *true* color block of the
quadratic Gaussian determinant is 1−uv sech²((x_a−x_b)/2).
Thus the formal, vacuum-normalized Gaussian generator for
(Tr X²)^m (Tr Y²)^m is the unique inverse square root of the product
of these factors. No complex analytic square-root choice is needed;
the exact unnormalized mth coefficient is multiplied by (m!)². -/
noncomputable section
open scoped Classical Matrix PowerSeries
namespace AdS4CFT3.M2AllRankOrdered
open Finset Matrix Oscillatory M2FIRankTwo.Ordered PowerSeries
open M2FIRankTwo (sech)
variable {N:ℕ}
def genericDoublet:Fin 2→Spinor:=![(1,0),(0,1)]
def pairedSources (u v:ℂ):Fin 2→ℂ:=![u,v]
def thermalSquare (x:Vec N)(p:Block N):ℝ:=sech (pairGap x p)^2

theorem actual_doublet_block (x:Vec N)(p:Block N)(u v:ℂ):
    ((1:Matrix (Fin 2) (Fin 2) ℂ)-(2:ℂ) • siteKernel x genericDoublet (pairedSources u v) p).det=
      1-u*v*(thermalSquare x p:ℂ):=by
  have pair:(forward x p.1 p.2:ℂ)*(forward x p.2 p.1:ℂ)=(thermalSquare x p:ℂ):=by
    exact_mod_cast balanced_contact x p.1 p.2
  rw [←pair,Matrix.det_fin_two]
  norm_num [siteKernel,genericDoublet,pairedSources,kernel,flavor,Matrix.one_apply] <;>ring

theorem true_extremal_denominator (x:Vec N)(u v:ℂ):gaussianDenominator x genericDoublet (pairedSources u v)=
    ∏p:Block N,(1-u*v*(thermalSquare x p:ℂ)):=by
  simp only [full_source_determinant,actual_doublet_block]

abbrev WickSeries:=PowerSeries ℝ
def halfLink (z:ℝ):WickSeries:=rescale (-z) (binomialSeries ℝ (-(1/2:ℚ)))
def linkDen (z:ℝ):WickSeries:=1-PowerSeries.C z*PowerSeries.X
def extremalSeries (x:Vec N):WickSeries:=∏p:Block N,halfLink (thermalSquare x p)
def denominatorSeries (x:Vec N):WickSeries:=∏p:Block N,linkDen (thermalSquare x p)

theorem one_half_link (z:ℝ):constantCoeff (halfLink z)=1:=by
  rw [←coeff_zero_eq_constantCoeff_apply,halfLink,coeff_rescale]
  simp [binomialSeries_coeff]

theorem inverse_square_root_link (z:ℝ):(halfLink z)^2*linkDen z=1:=by
  let B:ℚ→WickSeries:=fun r=>binomialSeries ℝ r
  have b1:B 1=1+PowerSeries.X:=by simpa only [Nat.cast_one,pow_one] using (binomialSeries_nat (R:=ℚ) (A:=ℝ) 1)
  have b0:B 0=1:=binomialSeries_zero
  have add(p q:ℚ):B p*B q=B (p+q):=(binomialSeries_add p q).symm
  have h:B (-(1/2))^2*(1+PowerSeries.X)=1:=by
    rw [←b1,pow_two,add,add];norm_num;exact b0
  have e:=congrArg (rescale (-z)) h
  simpa only [halfLink,B,map_mul,map_pow,map_add,map_one,rescale_X,map_neg,neg_mul,←sub_eq_add_neg,linkDen] using e

theorem vacuum_normalized_series (x:Vec N):constantCoeff (extremalSeries x)=1:=by simp [extremalSeries,one_half_link]
theorem no_branch_generator (x:Vec N):(extremalSeries x)^2*denominatorSeries x=1:=by
  rw [extremalSeries,denominatorSeries,←Finset.prod_pow,←Finset.prod_mul_distrib]
  simp only [inverse_square_root_link,prod_const_one]

theorem unique_extremal_generator (x:Vec N)(F:WickSeries)(h0:constantCoeff F=1)
    (eq:F^2*denominatorSeries x=1):F=extremalSeries x:=by
  have nz:denominatorSeries x≠0:=by intro e;rw [e,mul_zero] at eq;exact zero_ne_one eq
  have sq:F^2=(extremalSeries x)^2:=(mul_left_inj' nz).mp (eq.trans (no_branch_generator x).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact h
  · have hh:=congrArg constantCoeff h
    rw [h0,map_neg,vacuum_normalized_series] at hh
    norm_num at hh

def extremalMoment (x:Vec N)(m:ℕ):ℝ:=(m.factorial:ℝ)^2*PowerSeries.coeff m (extremalSeries x)

theorem vacuum_grouped_moment (x:Vec N):extremalMoment x 0=1:=by
  simp [extremalMoment,coeff_zero_eq_constantCoeff_apply,vacuum_normalized_series]

theorem all_coefficients_in_the_product (x:Vec N)(m:ℕ):extremalMoment x m=
    (m.factorial:ℝ)^2*PowerSeries.coeff m (∏p:Block N,
      rescale (-thermalSquare x p) (binomialSeries ℝ (-(1/2:ℚ)))):=rfl

#print axioms true_extremal_denominator
#print axioms no_branch_generator
#print axioms unique_extremal_generator
end AdS4CFT3.M2AllRankOrdered
