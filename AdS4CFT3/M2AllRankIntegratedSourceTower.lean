import AdS4CFT3.M2AllRankThermalSourceRecursion
import AdS4CFT3.M2AllRankQuarticMeasureControl
/-! # Original finite-rank two-source partition: complete integrated derivative tower
For every finite derivative order, the real thermal contact variables
stay in the compact cube. Every response polynomial therefore has a
uniform Cartan and real-mass bound; the original positive zero-shift
minor provides the integrable majorant, even with the independent,
oscillatory real-FI source. All differentiations are at fixed rank;
this entails no uniform interchange with a large-rank limit. -/
noncomputable section
open scoped Classical ContDiff
namespace AdS4CFT3.M2AllRankOrdered
open Finset Real Oscillatory MvPolynomial
variable {N:ℕ}

theorem thermal_axis_control (p:PairAxis N):JControl (fun b (x:Vec N)=>highContact b x p):=by
  have ct:Continuous tanh:=continuous_iff_continuousAt.mpr (fun u=>(M2FIRankTwo.tanh_gap_deriv u).continuousAt)
  refine ⟨fun b=>?_,1,by norm_num,fun b x=>(abs_tanh_lt_one _).le⟩
  apply ct.comp;unfold pairGap;fun_prop

theorem bounded_all_polynomials (P:ContactPoly N):JControl (evalContact P):=by
  induction P using MvPolynomial.induction_on with
  | C c=>
    change JControl (fun b (x:Vec N)=>eval (highContact b x) (C c))
    simpa only [eval_C] using (jc_const (N:=N) c)
  | add P Q p q=>
    change JControl (fun b (x:Vec N)=>eval (highContact b x) (P+Q))
    simpa only [evalContact,map_add] using p.add q
  | mul_X P j p=>
    change JControl (fun b (x:Vec N)=>eval (highContact b x) (P*X j))
    simpa only [evalContact,map_mul,eval_X] using p.mul (thermal_axis_control j)

theorem all_order_majorants (d:ℕ):JControl (weightedContact (N:=N) d):=
  clock_mask.mul (bounded_all_polynomials (thermalPolynomial N d))

theorem mass_recursion_integrable (d:ℕ)(b ζ:ℝ):
    MeasureTheory.Integrable (fun x:Vec N=>gasWeight ζ x*(weightedContact d b x:ℂ)):=by
  exact absolute_convergence ζ ((all_order_majorants d).toTame b)

theorem integrated_step (d:ℕ)(ζ b:ℝ):
    HasDerivAt (fun t=>unnormalized ζ (fun x:Vec N=>(weightedContact d t x:ℂ)))
      (unnormalized ζ (fun x:Vec N=>(weightedContact (d+1) b x:ℂ))) b:=
  integral_controlled_jet (all_order_majorants d) (all_order_majorants (d+1))
    (fun t x=>every_configuration_jet d x t) ζ b

theorem original_partition_all_orders (d:ℕ)(ζ:ℝ):
    iteratedDeriv d (shiftedPartition N ζ)=
      (fun b=>unnormalized ζ (fun x:Vec N=>(mirrorMask b x*evalContact (thermalPolynomial N d) b x:ℝ))):=by
  change iteratedDeriv d (shiftedPartition N ζ)=
    (fun b=>unnormalized ζ (fun x:Vec N=>(weightedContact d b x:ℂ)))
  induction d with
  | zero=>funext b;simp only [iteratedDeriv_zero,weight_at_zero_degree,integral_uses_original_kernel]
  | succ d ih=>rw [iteratedDeriv_succ,ih];exact funext (fun b=>(integrated_step d ζ b).deriv)

theorem original_partition_is_smooth (ζ:ℝ):(ContDiff ℝ ∞ (shiftedPartition N ζ)):=by
  apply contDiff_of_differentiable_iteratedDeriv;intro d _
  rw [original_partition_all_orders]
  exact fun b=>(integrated_step d ζ b).differentiableAt

#print axioms mass_recursion_integrable
#print axioms original_partition_all_orders
end AdS4CFT3.M2AllRankOrdered
