import AdS4CFT3.M2AllLevelElectricMultipointWard
/-! # Fourth order of the genuine unit-GNO FI partition before taking log
Microscopic Fourier charges are summed *before* taking their fourth
power on the diagonal. Independent mass reflection kills odd multinomial
terms; the surviving coefficient six multiplies the genuine two-by-two
mixed charge contraction. This is a fourth derivative of Z, not an
incorrect identification with the fourth connected correlator of log Z. -/
noncomputable section
open scoped Classical ContDiff Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset
variable {n:ℕ}

theorem iterated_along_genuine_ray (k n:ℕ)(a b:ℝ)(j:ℕ):
    iteratedDeriv j (fun t=>spectralTwoMass k n (a*t) (b*t))=rayGrade k n a b j:=by
  induction j with
  | zero=>exact funext (fun t=>(canonical_zero_ray k n a b t).symm)
  | succ j ih=>rw [iteratedDeriv_succ,ih];exact funext (fun t=>(true_ray_derivative k n a b j t).deriv)

theorem origin_quartic_polynomial (l:ℝ)(ρ:Perm n)(a b:ℝ)(w:DVec n):
    rayTerm l ρ (-π*b) (-π*a) 4 0 w+rayTerm l ρ (-π*b) (-π*(-a)) 4 0 w=
      2*((a:ℂ)^4*doubleInsertion l ρ 4 0 0 0 w+
        6*(a:ℂ)^2*(b:ℂ)^2*doubleInsertion l ρ 2 2 0 0 w+
        (b:ℂ)^4*doubleInsertion l ρ 0 4 0 0 w):=by
  simp only [rayTerm,doubleInsertion,jointMassPhase,oneElectric,twist,char,probe,mul_zero,zero_mul,
    Complex.ofReal_zero,Complex.exp_zero,pow_zero,mul_one,one_mul]
  push_cast;ring

theorem integrated_quartic_polynomial (l:ℝ)(ρ:Perm n)(a b:ℝ):
    (∫w:DVec n,rayTerm l ρ (-π*b) (-π*a) 4 0 w)+(∫w:DVec n,rayTerm l ρ (-π*b) (-π*(-a)) 4 0 w)=
      2*((a:ℂ)^4*(∫w:DVec n,doubleInsertion l ρ 4 0 0 0 w)+
        6*(a:ℂ)^2*(b:ℂ)^2*(∫w:DVec n,doubleInsertion l ρ 2 2 0 0 w)+
        (b:ℂ)^4*(∫w:DVec n,doubleInsertion l ρ 0 4 0 0 w)):=by
  let X:=doubleInsertion l ρ 4 0 0 0
  let W:=doubleInsertion l ρ 2 2 0 0
  let Y:=doubleInsertion l ρ 0 4 0 0
  have xi:Integrable X:=double_insertion_integrable _ _ _ _ _ _
  have wi:Integrable W:=double_insertion_integrable _ _ _ _ _ _
  have yi:Integrable Y:=double_insertion_integrable _ _ _ _ _ _
  let F(w:DVec n):ℂ:=(a:ℂ)^4*X w
  let G(w:DVec n):ℂ:=6*(a:ℂ)^2*(b:ℂ)^2*W w
  let H(w:DVec n):ℂ:=(b:ℂ)^4*Y w
  have FI:Integrable F:=xi.const_mul _
  have GI:Integrable G:=wi.const_mul _
  have HI:Integrable H:=yi.const_mul _
  have p:=integral_congr_ae (μ:=volume) (.of_forall (origin_quartic_polynomial l ρ a b))
  rw [integral_add (actual_ray_absolute _ _ _ _ _ _) (actual_ray_absolute _ _ _ _ _ _),integral_const_mul] at p
  change _=2*(∫w:DVec n,(F+G) w+H w) at p
  rw [integral_add (FI.add GI) HI] at p
  change _=2*((∫w:DVec n,F w+G w)+(∫w:DVec n,H w)) at p
  rw [integral_add FI GI] at p
  simpa only [F,G,H,X,W,Y,integral_const_mul] using p

theorem true_mass_fourth_rays (k n:ℕ)(a b:ℝ):
    rayGrade k n a b 4 0=(a:ℂ)^4*fullMassMoment k n 4 0 0 0+
      6*(a:ℂ)^2*(b:ℂ)^2*fullMassMoment k n 2 2 0 0+(b:ℂ)^4*fullMassMoment k n 0 4 0 0:=by
  let C:=((n.factorial:ℂ)*(k:ℂ)^n)⁻¹
  have ro:(fun t=>spectralTwoMass k n ((-a)*t) (b*t))=(fun t=>spectralTwoMass k n (a*t) (b*t)):=by
    funext t;rw [neg_mul];exact (independent_even_masses k n _ _).1
  have inv:=congrArg (fun f:ℝ→ℂ=>iteratedDeriv 4 f 0) ro
  simp only [iterated_along_genuine_ray] at inv
  have twice:rayGrade k n a b 4 0+rayGrade k n (-a) b 4 0=
      2*((a:ℂ)^4*fullMassMoment k n 4 0 0 0+6*(a:ℂ)^2*(b:ℂ)^2*fullMassMoment k n 2 2 0 0+
        (b:ℂ)^4*fullMassMoment k n 0 4 0 0):=by
    unfold rayGrade rayMoment fullMassMoment
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl;intro ρ _
    linear_combination C*sgn ρ*(integrated_quartic_polynomial (csLevel k) ρ a b)
  rw [inv] at twice;linear_combination twice/2

theorem unit_GNO_fourth_original_partition (k n:ℕ):
    iteratedDeriv 4 (fun ξ=>spectralTwoMass k n ((2/(k:ℝ))*ξ) ((2/(k:ℝ))*ξ)) 0=
      (((2/(k:ℝ))^4:ℝ):ℂ)*(2*fullMassMoment k n 4 0 0 0+6*fullMassMoment k n 2 2 0 0):=by
  rw [iterated_along_genuine_ray,true_mass_fourth_rays,integrated_current_transposition k n 0 4 0 0]
  push_cast;ring

#print axioms true_mass_fourth_rays
#print axioms unit_GNO_fourth_original_partition
end AdS4CFT3.MassGas.TwoSource
