import AdS4CFT3.M2AllRankTwoMassMirrorFourier
/-! # Two genuine chiral displacements in the Abel-regulated ABJM integral
The two hyperbolic Cauchy determinants are displaced independently, not
by defining a new free energy from the mirror after the fact. Each
determinant gives its own unit-modulus character on its own Fourier
copy. All interchanges below use an L¹ bound with the physical
Fresnel regulator ε>0, for every finite rank. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset
variable {n:ℕ}

def dualPair (t d:ℝ)(w:DVec n):ℂ:=dualW w*(twist t w.1*twist d w.2)
def rawTermPair (a ε t d:ℝ)(σ τ:Perm n):ℂ:=
  ∫z:DVec n,posW a ε z*(links σ (move t z)*links τ (move d z))
def doubleAbel (k n:ℕ)(t d ε:ℝ):ℂ:=originalPref n *
  ∫z:DVec n,posW (csLevel k) ε z*((hyperRatio (move t z).1 z.2:ℂ)*(hyperRatio (move d z).1 z.2:ℂ))

theorem same_zero_first (k n:ℕ)(d ε:ℝ):doubleAbel k n 0 d ε=abel k n d ε:=by
  simp only [doubleAbel,abel,move,add_zero]
theorem original_flavor_exchange (k n:ℕ)(t d ε:ℝ):doubleAbel k n t d ε=doubleAbel k n d t ε:=by
  have exchange(z:DVec n):(hyperRatio (move t z).1 z.2:ℂ)*(hyperRatio (move d z).1 z.2:ℂ)=
      (hyperRatio (move d z).1 z.2:ℂ)*(hyperRatio (move t z).1 z.2:ℂ):=mul_comm _ _
  simp only [doubleAbel,exchange]

theorem true_pair_cont (t d:ℝ):Continuous (dualPair (n:=n) t d):=
  dualW_cont.mul (((twist_cont t).comp continuous_fst).mul ((twist_cont d).comp continuous_snd))
theorem precise_dual_norm (t d:ℝ)(w:DVec n):‖dualPair t d w‖=‖dualW w‖:=by simp [dualPair]
theorem true_pair_integrable (t d:ℝ):Integrable (dualPair (n:=n) t d):=
  dualW_integrable.norm.mono' (true_pair_cont _ _).aestronglyMeasurable (.of_forall (fun w=>(precise_dual_norm _ _ w).le))

theorem original_pair_integrable (a d t:ℝ){ε:ℝ}(he:0<ε)(σ τ:Perm n):
    Integrable (fun z:DVec n=>posW a ε z*(links σ (move t z)*links τ (move d z))):=by
  apply (posW_integrable a he).norm.mono'
  · have cont:Continuous (fun z:DVec n=>posW a ε z*(links σ (move t z)*links τ (move d z))):=by
      unfold links link boltz move;fun_prop (disch:=intros;positivity)
    exact cont.aestronglyMeasurable
  · exact .of_forall (fun z=>by
      simp only [norm_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (mul_le_one₀ (links_bound σ (move t z)) (norm_nonneg _) (links_bound τ (move d z))) (norm_nonneg (posW a ε z)))

theorem two_independent_fourier_inversions (t d:ℝ)(σ τ:Perm n)(z:DVec n):
    (∫w:DVec n,dualPair t d w*phase σ τ z w)=links σ (move t z)*links τ (move d z):=by
  have scale(w:DVec n):dualPair t d w*phase σ τ z w=
      (dualSingle w.1*singlePhase σ (move t z) w.1)*(dualSingle w.2*singlePhase τ (move d z) w.2):=by
    rw [←twist_phase,←twist_phase]
    change ((dualSingle w.1*dualSingle w.2)*(twist t w.1*twist d w.2))*(singlePhase σ z w.1*singlePhase τ z w.2)=_
    ring
  simp_rw [scale]
  rw [Measure.volume_eq_prod (Vec n) (Vec n),
    integral_prod_mul (μ:=volume) (ν:=volume) (fun p=>dualSingle p*singlePhase σ (move t z) p)
      (fun q=>dualSingle q*singlePhase τ (move d z) q),link_inverse,link_inverse]

theorem regulator_Fourier_kernel (a t d:ℝ){ε:ℝ}(he:0<ε)(σ τ:Perm n):
    rawTermPair a ε t d σ τ=∫w:DVec n,dualPair t d w*∏i:Fin n,paired a ε (plusFreq w i) (minusFreq σ τ w i):=by
  let H(z w:DVec n):ℂ:=posW a ε z*(dualPair t d w*phase σ τ z w)
  have good:Integrable (Function.uncurry H) (volume.prod volume):=by
    apply ((posW_integrable (n:=n) a he).norm.mul_prod (true_pair_integrable (n:=n) t d).norm).mono'
    · have c:Continuous (Function.uncurry H):=by
        unfold Function.uncurry H
        exact ((posW_cont a ε).comp continuous_fst).mul (((true_pair_cont t d).comp continuous_snd).mul (phase_cont σ τ))
      exact c.aestronglyMeasurable
    · exact .of_forall (fun v=>by simp [Function.uncurry,H,phase_norm])
  calc rawTermPair a ε t d σ τ=∫z:DVec n,∫w:DVec n,H z w:=by
        unfold rawTermPair H;simp_rw [integral_const_mul,two_independent_fourier_inversions]
       _=∫w:DVec n,∫z:DVec n,H z w:=integral_integral_swap good
       _=_:=by
         apply integral_congr_ae;apply Filter.Eventually.of_forall;intro w
         unfold H;simp_rw [mul_left_comm (posW a ε _) (dualPair t d _),integral_const_mul,pos_transform he]

theorem exact_original_permutation_sum (k n:ℕ)(t d:ℝ){ε:ℝ}(he:0<ε):
    doubleAbel k n t d ε=originalPref n*∑σ:Perm n,∑τ:Perm n,(sgn σ*sgn τ)*rawTermPair (csLevel k) ε t d σ τ:=by
  let G(σ τ:Perm n)(z:DVec n):ℂ:=(sgn σ*sgn τ)*(posW (csLevel k) ε z*(links σ (move t z)*links τ (move d z)))
  have good(σ τ:Perm n):Integrable (G σ τ):=(original_pair_integrable (csLevel k) d t he σ τ).const_mul _
  have inside(z:DVec n):posW (csLevel k) ε z*((hyperRatio (move t z).1 z.2:ℂ)*(hyperRatio (move d z).1 z.2:ℂ))=
      ∑σ:Perm n,∑τ:Perm n,G σ τ z:=by
    have leg(s:ℝ):(hyperRatio (move s z).1 z.2:ℂ)=
        ∑σ:Perm n,sgn σ*links σ (move s z):=hyperRatio_sum (move s z)
    rw [leg t,leg d,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply sum_congr rfl;intro σ _;apply sum_congr rfl;intro τ _;unfold G;ring
  unfold doubleAbel;simp_rw [inside]
  rw [integral_finsetSum _ (fun σ _=>integrable_finsetSum _ (fun τ _=>good σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _=>good _ τ)]
  simp only [G,integral_const_mul,rawTermPair]

#print axioms regulator_Fourier_kernel
#print axioms exact_original_permutation_sum
end AdS4CFT3.MassGas.TwoSource
