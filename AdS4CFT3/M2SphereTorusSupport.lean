import AdS4CFT3.M2TwoMassLaplaceStrip
/-! # Full-dimensional support of the actual undeformed finite-rank mass law
At positive level the original Fredholm minor is nonzero throughout the
strict Weyl chamber. A single ordered point and continuity suffice to
normalize the angular electric observables at every finite rank, including
the empty chamber of rank zero; no large-deviation or free-energy
lower asymptotics enter this construction. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open Oscillatory QuantumGas MassGas Real MeasureTheory Finset
variable {N:ℕ}
theorem strict_ordered_Cartan_density {k:ℕ}(hk:0<k)(x:Vec N)(ordered:StrictMono x):0<minor k x:=by
  rw [minor_eq_reduced hk,reducedIntegrand]
  apply mul_pos (prod_pos (fun i _=>weight_pos hk (x i)))
  apply sq_pos_of_pos
  unfold pairProd
  apply prod_pos;intro i _
  apply prod_pos;intro j hj
  have a:0<(x j-x i)/(2*(k:ℝ)):=div_pos (sub_pos.mpr (ordered (mem_filter.mp hj).2)) (by positivity)
  change 0<Real.tanh ((x j-x i)/(2*(k:ℝ)))
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr a) (Real.cosh_pos _)

theorem absolute_chamber_mass_positive {k:ℕ}(hk:0<k)(N:ℕ):0<(∫w:Vec N,minor k w):=by
  let x (i:Fin N):ℝ:=(i.val:ℝ)+1
  have S:StrictMono x:=by intro i j hij;dsimp [x]; gcongr;exact_mod_cast hij
  exact integral_pos_of_integrable_nonneg_ne_zero (continuous_minor hk) (minor_integrable hk)
    (fun w=>(minor_bounds hk w).1) (strict_ordered_Cartan_density hk x S).ne'

theorem original_sphere_at_zero (k n:ℕ):
    (partition k n 0).re=(∫x:Vec n,minor k x)/(n.factorial:ℝ):=by
  simp only [partition,neg_zero,zero_div,twist,char,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,
    integral_complex_ofReal]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re];ring

theorem original_zero_mass_strictly_positive {k:ℕ}(hk:0<k)(N:ℕ):0<(partition k N 0).re:=by
  rw [original_sphere_at_zero]
  exact div_pos (absolute_chamber_mass_positive hk N) (by positivity)

#print axioms original_zero_mass_strictly_positive
end AdS4CFT3.M2AllRankOrdered
