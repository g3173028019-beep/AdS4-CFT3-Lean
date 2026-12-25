import AdS4CFT3.M2TopologicalFIFourierMoments
import AdS4CFT3.M2BiflavoredConnectedWardJet
/-! # Exact finite-rank Hessian in the diagonal topological mass direction
Use the *same* signed rank-N Fourier integral for arbitrary rays in the
two mass plane. Its quadratic response obeys the parallelogram identity
by a pointwise identity between actual charges, before any large-N limit.
Independent evenness makes the two diagonal responses equal and exchange
makes the axial responses equal. Thus the diagonal susceptibility is
twice a single-axis susceptibility; treating the topological source as
one matter mass would miss exactly this factor. -/
noncomputable section
open scoped Classical Topology ContDiff
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset M2ConnectedMass
variable {n:ℕ}

def rayGrade (k n:ℕ)(A B:ℝ)(j:ℕ)(u:ℝ):ℂ:=
  ((n.factorial:ℂ)*(k:ℂ)^n)⁻¹*rayMoment n (csLevel k) (-π*B) (-π*A) j u

theorem bare_signed_ray (a:ℝ)(ρ:Perm n)(d t s:ℝ):
    (∫w:DVec n,rayTerm a ρ d t 0 s w)=∫q:Vec n,entry a (d*s) (t*s) ρ q:=by
  have exactPhi(w:DVec n):rayTerm a ρ d t 0 s w=joint a (d*s) (t*s) ρ w.1 w.2:=by
    have phase:char s (probe d t w)=twist (d*s) w.1*twist (t*s) w.2:=by
      simp only [twist,char,probe];rw [←Complex.exp_add];congr 1;push_cast;ring
    simp only [rayTerm,pairKernel,phase,joint,dualW,pow_zero,mul_one];ring
  simp_rw [exactPhi];rw [Measure.volume_eq_prod (Vec n) (Vec n)]
  change (∫w,Function.uncurry (joint a (d*s) (t*s) ρ) w ∂volume.prod volume)=_
  rw [integral_prod _ (joint_integrable a (d*s) (t*s) ρ)]
  change (∫q:Vec n,∫p:Vec n,joint a (d*s) (t*s) ρ q p)=_
  exact integral_congr_ae (.of_forall (first_slice a (d*s) (t*s) ρ))

theorem canonical_zero_ray (k n:ℕ)(A B u:ℝ):rayGrade k n A B 0 u=spectralTwoMass k n (A*u) (B*u):=by
  unfold rayGrade rayMoment spectralTwoMass
  simp_rw [bare_signed_ray,mul_assoc]
  rfl

theorem true_ray_derivative (k n:ℕ)(A B:ℝ)(j:ℕ)(u:ℝ):
    HasDerivAt (rayGrade k n A B j) (rayGrade k n A B (j+1) u) u:=
  (integrated_directional_moments (csLevel k) (-π*B) (-π*A) j u).const_mul _

theorem physical_ray_hessian (k n:ℕ)(A B:ℝ)(u:ℝ):
    deriv (deriv (fun t=>spectralTwoMass k n (A*t) (B*t))) u=rayGrade k n A B 2 u:=by
  have E:(fun t=>spectralTwoMass k n (A*t) (B*t))=rayGrade k n A B 0:=funext (fun t=>(canonical_zero_ray k n A B t).symm)
  rw [E,show deriv (rayGrade k n A B 0)=rayGrade k n A B 1 from funext (fun t=>(true_ray_derivative k n A B 0 t).deriv)]
  exact (true_ray_derivative k n A B 1 u).deriv

theorem quadratic_fourier_identity (a:ℝ)(ρ:Perm n)(A B:ℝ):
    (∫w:DVec n,rayTerm a ρ A B 2 0 w)+(∫w:DVec n,rayTerm a ρ A (-B) 2 0 w)=
    2*((∫w:DVec n,rayTerm a ρ A 0 2 0 w)+(∫w:DVec n,rayTerm a ρ 0 B 2 0 w)):=by
  rw [←integral_add (actual_ray_absolute _ _ _ _ _ _) (actual_ray_absolute _ _ _ _ _ _),
    ←integral_add (actual_ray_absolute _ _ _ _ _ _) (actual_ray_absolute _ _ _ _ _ _),←integral_const_mul]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro w
  simp only [rayTerm,probe,char,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,neg_mul,add_zero,zero_add]
  push_cast;ring

theorem finite_rank_parallelogram (k n:ℕ)(A B:ℝ):
    rayGrade k n A B 2 0+rayGrade k n (-A) B 2 0=
      2*(rayGrade k n A 0 2 0+rayGrade k n 0 B 2 0):=by
  let c:=((n.factorial:ℂ)*(k:ℂ)^n)⁻¹
  let F(ρ:Perm n)(p q:ℝ):ℂ:=∫w:DVec n,rayTerm (csLevel k) ρ p q 2 0 w
  change c*(∑ρ:Perm n,sgn ρ*F ρ (-π*B) (-π*A))+c*(∑ρ:Perm n,sgn ρ*F ρ (-π*B) (-π* -A))=
    2*(c*(∑ρ:Perm n,sgn ρ*F ρ (-π*0) (-π*A))+c*(∑ρ:Perm n,sgn ρ*F ρ (-π*B) (-π*0)))
  rw [mul_zero,show -π* -A= -(-π*A) by ring,←mul_add,←mul_add,mul_left_comm 2 c]
  congr 1;rw [←sum_add_distrib,←sum_add_distrib,mul_sum];apply sum_congr rfl;intro ρ _
  rw [←mul_add,←mul_add,mul_left_comm 2 (sgn ρ)]
  have H:=quadratic_fourier_identity (csLevel k) ρ (-π*B) (-π*A)
  change F ρ (-π*B) (-π*A)+F ρ (-π*B) (-(-π*A))=2*(F ρ (-π*B) 0+F ρ 0 (-π*A)) at H
  rw [H,add_comm (F ρ _ 0)]

theorem diagonal_true_hessian (k n:ℕ)(v:ℝ):
    rayGrade k n v v 2 0=2*rayGrade k n v 0 2 0:=by
  have reflected:(fun u=>spectralTwoMass k n ((-v)*u) (v*u))=(fun u=>spectralTwoMass k n (v*u) (v*u)):=by
    funext u;rw [neg_mul];exact (independent_even_masses k n _ _).1
  have exchanged:(fun u=>spectralTwoMass k n (0*u) (v*u))=(fun u=>spectralTwoMass k n (v*u) (0*u)):=
    funext (fun u=>exact_level_mass_transposition k n _ _)
  have anti:=congrArg (fun f:ℝ→ℂ=>deriv (deriv f) 0) reflected
  have equal:=congrArg (fun f:ℝ→ℂ=>deriv (deriv f) 0) exchanged
  simp only [physical_ray_hessian] at anti equal
  have H:=finite_rank_parallelogram k n v v
  rw [anti,equal] at H;linear_combination H/2

theorem physical_real_ray_step (k n:ℕ)(A B:ℝ)(j:ℕ)(u:ℝ):
    HasDerivAt (fun t=>(rayGrade k n A B j t).re) (rayGrade k n A B (j+1) u).re u:=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (true_ray_derivative k n A B j u)

theorem log_ray_second (k n:ℕ)(A B:ℝ)(nz:(spectralTwoMass k n 0 0).re≠0):
    deriv (deriv (fun t=> -log (spectralTwoMass k n (A*t) (B*t)).re)) 0=
      -(rayGrade k n A B 2 0).re/(spectralTwoMass k n 0 0).re:=by
  let F(u:ℝ):ℝ:=(rayGrade k n A B 0 u).re
  have even(t:ℝ):F (-t)=F t:=by
    unfold F;rw [canonical_zero_ray,canonical_zero_ray,mul_neg,mul_neg,
      (independent_even_masses k n _ _).1,(independent_even_masses k n _ _).2]
  have k0:F 0=(spectralTwoMass k n 0 0).re:=by simp only [F,canonical_zero_ray,mul_zero]
  have D:=log_second_at_stationary (fun u=>physical_real_ray_step k n A B 0 u) (physical_real_ray_step k n A B 1 0)
    (derivative_of_even_at_origin even (physical_real_ray_step k n A B 0 0)) (by change F 0≠0;rwa [k0])
  have eq:(fun t=> -log (spectralTwoMass k n (A*t) (B*t)).re)=fun t=> -log (F t):=by
    funext t;dsimp only [F];rw [canonical_zero_ray]
  rw [eq];simp only [deriv.fun_neg',deriv.fun_neg,neg_div]
  have dval:deriv (deriv (fun t=>log (F t))) 0=(rayGrade k n A B 2 0).re/(spectralTwoMass k n 0 0).re:=by
    change deriv (deriv (fun t=>log (F t))) 0=(rayGrade k n A B 2 0).re/F 0 at D
    rwa [k0] at D
  rw [dval]

#print axioms physical_ray_hessian
#print axioms finite_rank_parallelogram
#print axioms diagonal_true_hessian
end AdS4CFT3.MassGas.TwoSource

