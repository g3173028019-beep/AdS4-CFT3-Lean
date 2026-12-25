import AdS4CFT3.M2AllRankExtremalQuadraticGenerator
/-! # Extracting every grouped moment, and the physical first two
A branch-free generating function becomes a measurable family of
finite-rank gauge correlators, before any ensemble average. The fourth
grouped observable involves the *square at each Cartan configuration*
and a distinct single-cycle term. Their averages cannot be factored.
This derives the number of contractions from the full Gaussian
source determinant rather than selecting a subset of four-point diagrams. -/
noncomputable section
open scoped Classical PowerSeries
namespace AdS4CFT3.M2AllRankOrdered
open Finset PowerSeries Matrix Oscillatory
open M2FIRankTwo (sech sech_cont sech_pos sech_at_most_one)
variable {N:ℕ}

theorem two_source_cauchy (F G:WickSeries):coeff 2 (F*G)=
    coeff 2 F*constantCoeff G+coeff 1 F*coeff 1 G+constantCoeff F*coeff 2 G:=by
  rw [coeff_mul,show antidiagonal (2:ℕ)={(0,2),(1,1),(2,0)} by decide]
  norm_num [coeff_zero_eq_constantCoeff_apply] <;>ring

theorem extend_source {F:WickSeries}(z:ℝ)(k:ℕ):
    coeff (k+1) (F*PowerSeries.X*PowerSeries.C z)=coeff k F*z:=by
  rw [coeff_mul_C,coeff_succ_mul_X]

theorem half_low_jets (z:ℝ):coeff 1 (halfLink z)=z/2 ∧ coeff 2 (halfLink z)=3*z^2/8:=by
  let H:=halfLink z
  have h:H*H=1+H*H*PowerSeries.X*PowerSeries.C z:=by
    have e:=inverse_square_root_link z;change H^2*(1-PowerSeries.C z*PowerSeries.X)=1 at e
    linear_combination e
  have c1:=congrArg (coeff 1) h
  rw [map_add,coeff_one,if_neg (by decide),extend_source z 0,zero_add,coeff_one_mul,←coeff_zero_eq_constantCoeff_apply] at c1
  have c0:constantCoeff H=1:=one_half_link z
  simp only [coeff_zero_eq_constantCoeff_apply,map_mul,c0,mul_one,one_mul] at c1
  have j1:coeff 1 H=z/2:=by linarith
  have c2:=congrArg (coeff 2) h
  rw [map_add,coeff_one,if_neg (by decide),zero_add,extend_source z 1,two_source_cauchy,coeff_one_mul] at c2
  simp only [c0,mul_one,one_mul,j1] at c2
  exact ⟨j1,by linarith⟩

theorem two_extracted_contacts {I:Type*}(S:Finset I)(h:I→ℝ):
    constantCoeff (∏i∈S,halfLink (h i))=1 ∧
    coeff 1 (∏i∈S,halfLink (h i))=(∑i∈S,h i)/2 ∧
    coeff 2 (∏i∈S,halfLink (h i))=(∑i∈S,h i)^2/8+(∑i∈S,(h i)^2)/4:=by
  induction S using Finset.induction_on with
  | empty=>simp
  | insert i S ne ih=>
    simp only [prod_insert ne,sum_insert ne,map_mul,one_half_link,ih.1,one_mul,coeff_one_mul,
      two_source_cauchy,(half_low_jets (h i)).1,(half_low_jets (h i)).2,ih.2.1,ih.2.2,mul_one]
    refine ⟨True.intro,?_,?_⟩ <;>first | trivial | ring

theorem first_grouped_is_literal_norm (x:Vec N):extremalMoment x 1=quadraticWick x:=by
  unfold extremalMoment extremalSeries
  rw [(two_extracted_contacts univ (thermalSquare x)).2.1,quadratic_integrand]
  simp [thermalSquare]

theorem second_grouped_exact (x:Vec N):extremalMoment x 2=
    2*quadraticWick x^2+∑p:Block N,(thermalSquare x p)^2:=by
  unfold extremalMoment extremalSeries;rw [(two_extracted_contacts univ (thermalSquare x)).2.2,quadratic_integrand]
  norm_num [thermalSquare] <;>ring

theorem thermal_contact_tame (p:Block N):Tame (fun x:Vec N=>(thermalSquare x p:ℂ)):=by
  have cont:Continuous (fun x:Vec N=>thermalSquare x p):=by
    unfold thermalSquare;apply Continuous.pow;apply sech_cont.comp;unfold pairGap;fun_prop
  refine ⟨Complex.continuous_ofReal.comp cont,1,by norm_num,fun x=>?_⟩
  simp only [Complex.norm_real,Real.norm_eq_abs,thermalSquare,abs_of_nonneg (sq_nonneg (sech (pairGap x p)))]
  exact pow_le_one₀ (sech_pos _).le (sech_at_most_one _)

theorem single_link_coeff_tame (m:ℕ)(p:Block N):
    Tame (fun x:Vec N=>((coeff m (halfLink (thermalSquare x p)):ℝ):ℂ)):=by
  have neg:Tame (fun x:Vec N=> -(thermalSquare x p:ℂ)):=by
    simpa only [neg_one_mul] using (tame_const (-1)).mul (thermal_contact_tame p)
  have h:= (neg.power m).mul (tame_const ((coeff m (binomialSeries ℝ (-(1/2:ℚ))):ℝ):ℂ))
  simpa only [halfLink,coeff_rescale,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg] using h

theorem arbitrary_source_grade_tame (S:Finset (Block N))(m:ℕ):
    Tame (fun x:Vec N=>((coeff m (∏p∈S,halfLink (thermalSquare x p)):ℝ):ℂ)):=by
  induction S using Finset.induction_on generalizing m with
  | empty=>simp only [prod_empty,coeff_one];apply tame_const
  | insert j S ne ih=>
    simp only [prod_insert ne,coeff_mul,Complex.ofReal_sum,Complex.ofReal_mul]
    exact tame_sum _ _ (fun a _=>(single_link_coeff_tame a.1 j).mul (ih a.2))

theorem grouped_extremal_convergence (N m:ℕ)(ζ:ℝ):
    MeasureTheory.Integrable (fun x:Vec N=>gasWeight ζ x*(extremalMoment x m:ℂ)):=by
  apply absolute_convergence ζ
  simp only [extremalMoment,Complex.ofReal_mul]
  exact (tame_const _).mul (arbitrary_source_grade_tame univ m)

/-- All fixed-FI grouped correlators are defined by termwise extraction
on the genuine finite-N variance determinant. -/
def groupedReadout (N m:ℕ)(ζ:ℝ):ℂ:=normalized ζ (fun x:Vec N=>(extremalMoment x m:ℂ))

theorem original_two_leg_readout (N:ℕ)(ζ:ℝ):groupedReadout N 1 ζ=
    normalized ζ (fun x:Vec N=>(quadraticWick x:ℂ)):=by simp only [groupedReadout,first_grouped_is_literal_norm]

#print axioms second_grouped_exact
#print axioms grouped_extremal_convergence
end AdS4CFT3.M2AllRankOrdered
