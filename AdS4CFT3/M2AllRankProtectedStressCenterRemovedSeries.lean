import AdS4CFT3.M2AllRankProtectedStressWardSpectrum
import AdS4CFT3.M2AllRankFreeCenterCovariance
/-!
# Exact removal of one actual unit Gaussian center link

All diagonal color contacts in the original quadratic-source
determinant are the same unit contact. The known original
free-center linear Gaussian covariance is orthogonal to every
traceless matrix source. Removing one unit half-link from the
actual scalar grouped generator is therefore a well-defined
center-stripped source coefficient construction, independent
of the diagonal index used for the factorization. The first
moment equals the actual traceless quadratic Wick norm.
Identification with the full interacting CFT stress primary
still requires its corresponding center-stripped Ward input.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open scoped Classical PowerSeries
open Finset PowerSeries Oscillatory M2AllRankOrdered
noncomputable section
variable {N:ℕ}

def remainingBlocks (i:Fin N):Finset (Block N):=univ.erase (i,i)

def relativeSeries (x:Vec N) (i:Fin N):WickSeries:=
  ∏p∈remainingBlocks i,halfLink (thermalSquare x p)

def relativeMoment (x:Vec N) (i:Fin N) (m:ℕ):ℝ:=
  (m.factorial:ℝ)^2*coeff m (relativeSeries x i)

theorem actual_center_factor (x:Vec N) (i:Fin N):
    extremalSeries x=halfLink 1*relativeSeries x i:=by
  unfold extremalSeries relativeSeries remainingBlocks
  rw [←mul_prod_erase univ (fun p:Block N=>halfLink (thermalSquare x p))
    (mem_univ (i,i)),thermal_diag]

theorem relative_series_independent (x:Vec N) (i j:Fin N):
    relativeSeries x i=relativeSeries x j:=by
  have H:halfLink (1:ℝ)≠0:=by
    intro Z
    have T:=one_half_link (1:ℝ)
    rw [Z,map_zero] at T
    norm_num at T
  exact mul_left_cancel₀ H ((actual_center_factor x i).symm.trans (actual_center_factor x j))

theorem relative_vacuum (x:Vec N) (i:Fin N):
    constantCoeff (relativeSeries x i)=1:=by
  unfold relativeSeries
  simp only [map_prod,one_half_link,prod_const_one]

theorem deleted_contact (x:Vec N) (i:Fin N) (j:ℕ):
    ∑p∈remainingBlocks i,(thermalSquare x p)^j=
      (∑p:Block N,(thermalSquare x p)^j)-1:=by
  have H:=sum_erase_add (univ:Finset (Block N))
    (fun p=> (thermalSquare x p)^j) (mem_univ (i,i))
  rw [thermal_diag,one_pow] at H
  unfold remainingBlocks
  linarith

theorem relative_first (x:Vec N) (i:Fin N):
    relativeMoment x i 1=quadraticWick x-1/2:=by
  unfold relativeMoment relativeSeries
  rw [(two_extracted_contacts (remainingBlocks i) (thermalSquare x)).2.1]
  have D:=deleted_contact x i 1
  simp only [pow_one] at D
  rw [D,quadratic_integrand]
  change _=(∑p:Block N,thermalSquare x p)/2-1/2
  norm_num
  ring

theorem relative_second (x:Vec N) (i:Fin N):
    relativeMoment x i 2=
      2*(quadraticWick x-1/2)^2+∑p:Block N,(thermalSquare x p)^2-1:=by
  unfold relativeMoment relativeSeries
  rw [(two_extracted_contacts (remainingBlocks i) (thermalSquare x)).2.2]
  have D:=deleted_contact x i 1
  simp only [pow_one] at D
  rw [D,deleted_contact x i 2,quadratic_integrand]
  change _=2*((∑p:Block N,thermalSquare x p)/2-1/2)^2+
    ∑p:Block N,(thermalSquare x p)^2-1
  norm_num
  ring

theorem relative_second_subtraction (x:Vec N) (i:Fin N):
    relativeMoment x i 2=extremalMoment x 2-2*quadraticWick x-1/2:=by
  rw [relative_second,second_grouped_exact]
  ring

theorem actual_relative_two_point (H:0<N) (x:Vec N) (i:Fin N):
    relativeMoment x i 1=tracelessQuadraticWick x:=by
  rw [relative_first,separate_relative_quadratic H,quadratic_integrand]
  ring

end
end AdS4CFT3.M2AllRankProtectedStressBounds
