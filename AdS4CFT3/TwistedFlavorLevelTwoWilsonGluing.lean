import AdS4CFT3.TwistedFlavorLevelTwoWilsonSpectrum
/-! # Genuine Wilson insertions and gluing on the complete rank-two spectrum
Powers of W below are products of fundamentals, not single loops of
higher winding. The four free vacua are evaluated with the full
original handles. h=1 corresponds to the equal genus-three index;
arbitrary h denotes only powers of this same handle. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Polynomial Abelian Physical DoubleCover

local instance orbitFinite :Fintype EqualOrbit:=@Fintype.ofFinite _ (finite_support (by decide:0<2) (phase_nz equal_phase))
def insertion (f:ℂ→ℂ)(h:ℤ):ℂ:=
  withInsertion (N:=2) (τ:=1) (by decide:0<2) (phase_nz equal_phase) (fun z=>f (lowerWilson 1 z)) h

theorem actual_five_point_gluing (f:ℂ→ℂ)(h:ℤ):
    insertion f h=f 0*(2304:ℂ)^h+(36864:ℂ)^h*∑p:Bool×Bool,f (freeCode p).x:=by
  change (∑o:EqualOrbit,f (W o)*(weight o)^h)=_
  rw [←Equiv.sum_comp completeLabel (fun o=>f (W o)*(weight o)^h),Fintype.sum_option]
  simp only [fixed_node_traces.1,single_fixed_weight,four_free_weights,fun p=>(free_node_traces p).1]
  rw [Finset.mul_sum];apply congrArg _;apply sum_congr rfl;intro p _;ring

theorem full_weight_powers (h:ℤ):insertion (fun _=>1) h=(2304:ℂ)^h+4*(36864:ℂ)^h:=by
  rw [actual_five_point_gluing];simp;ring

def freePower (n:ℕ):ℂ:=∑p:Bool×Bool,(freeCode p).x^n
theorem free_power_zero :freePower 0=4:=by simp [freePower]
theorem free_power_two :freePower 2= -24:=by
  have x(p:Bool×Bool):(freeCode p).x^2= -2*dCode p.1-8:=by
    change (freeCode p).x^2= -2*(freeCode p).d-8
    have s:=(freeCode p).gap;have q:=(freeCode p).quad;linear_combination s+q
  simp only [freePower,x,Fintype.sum_prod_type,Fintype.sum_bool,dCode,signedSquare,ite_true,ite_false,Bool.false_eq_true]
  ring
theorem free_power_recurrence (n:ℕ):freePower (n+4)+12*freePower (n+2)+48*freePower n=0:=by
  unfold freePower;simp only [Finset.mul_sum,←sum_add_distrib]
  apply sum_eq_zero;intro q _
  have g:=spectral_wilson_quartic (freeCode q)
  rw [pow_add,pow_add];linear_combination (freeCode q).x^n*g
theorem free_power_four :freePower 4=96:=by
  have h:=free_power_recurrence 0
  norm_num only [zero_add,free_power_two,free_power_zero] at h;linear_combination h

theorem actual_squared_wilson :insertion (fun x=>x^2) 1= -884736:=by
  rw [actual_five_point_gluing];change 0^2*(2304:ℂ)^(1:ℤ)+(36864:ℂ)^(1:ℤ)*freePower 2=_
  rw [free_power_two];norm_num
theorem actual_fourth_wilson :insertion (fun x=>x^4) 1=3538944:=by
  rw [actual_five_point_gluing];change 0^4*(2304:ℂ)^(1:ℤ)+(36864:ℂ)^(1:ℤ)*freePower 4=_
  rw [free_power_four];norm_num

theorem physical_normalized_traces :
    insertion (fun x=>x^2) 1/signedTotal 2 2 1 equalFlavors (by decide) (phase_nz equal_phase)= -384/65 ∧
    insertion (fun x=>x^4) 1/signedTotal 2 2 1 equalFlavors (by decide) (phase_nz equal_phase)=1536/65:=by
  rw [actual_squared_wilson,actual_fourth_wilson,complete_signed_index];norm_num

theorem physical_two_node_insertions (f g:Polynomial ℂ)(h:ℤ):
    withInsertion (N:=2) (τ:=1) (by decide:0<2) (phase_nz equal_phase)
      (fun z=>f.eval (lowerWilson 1 z)*g.eval (upperWilson 1 z)) h=
    insertion (fun x=>f.eval x*g.eval (I*(x^3+4*x)/4)) h:=by
  change (∑o:EqualOrbit,f.eval (W o)*g.eval (V o)*(weight o)^h)=_
  apply sum_congr rfl;intro q _;rw [(actual_two_node_ring_relation q).2];rfl

#print axioms actual_five_point_gluing
#print axioms physical_normalized_traces
#print axioms physical_two_node_insertions
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
