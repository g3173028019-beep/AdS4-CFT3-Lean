import AdS4CFT3.TwistedABJMPhysicalEdgeReflection
/-! # Exact radial real-part formula and quantitative compact-edge bound
The microscopic chiral slope satisfies
Re[z/(1−z)]+1/2=(1−|z|²)/(2|1−z|²).
For unit physical fugacities all four normalized letters have
the same modulus |r|. The constants cancel in the two-plus,
two-minus oriented edge, giving an exact radial-imbalance
formula and a uniform bound on its real part when every
actual letter remains at least δ>0 away from its pole. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

theorem chiral_slope_real_shift(z:ℂ)(safe:z≠1):
    (chiralSlope z).re+1/2=(1-‖z‖^2)/(2*‖1-z‖^2):=by
  have NZ:Complex.normSq (1-z)≠0:=by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr safe.symm))
  rw [chiralSlope,Complex.div_re,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  field_simp [NZ]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem normalizedLetter_unit_modulus(Y:Flavors)(r:ℂ)
    (U:∀a,‖Y a‖=1)(a:Fin 4):‖normalizedLetter Y r a‖=‖r‖:=by
  fin_cases a <;> simp [normalizedLetter,norm_mul,norm_div,U]

theorem shifted_chiral_slope_real_bound(z:ℂ){δ:ℝ}(dp:0<δ)(gap:δ≤‖1-z‖):
    |(chiralSlope z).re+1/2|≤|1-‖z‖^2|/(2*δ^2):=by
  have S:z≠1:=fun e=>by rw [e,sub_self,norm_zero] at gap;linarith
  rw [chiral_slope_real_shift z S,abs_div,abs_of_nonneg (by positivity:0≤2*‖1-z‖^2)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity:0<2*δ^2)
  gcongr

theorem actual_edge_real_radial_formula(Y:Flavors)(r:ℂ)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(R:regular Y r):
    (tangentEdge Y r).re=(1-‖r‖^2)/2*
      (1/‖1-normalizedLetter Y r 0‖^2+1/‖1-normalizedLetter Y r 1‖^2-
       1/‖1-normalizedLetter Y r 2‖^2-1/‖1-normalizedLetter Y r 3‖^2):=by
  have safe(a:Fin 4):normalizedLetter Y r a≠1:=by
    have P:powered 1 Y=Y:=funext (fun a=>pow_one (Y a))
    have Q:regular (powered 1 Y) (r^1):=by rw [P,pow_one];exact R
    simpa only [pow_one] using protected_letters_safe (d:=1) Y r Q ny a
  have h(a:Fin 4): (chiralSlope (normalizedLetter Y r a)).re+1/2=
      (1-‖r‖^2)/(2*‖1-normalizedLetter Y r a‖^2):=by
    rw [chiral_slope_real_shift _ (safe a),normalizedLetter_unit_modulus Y r U a]
  rw [actual_slope_orientations Y r R ny]
  simp only [fourSlope,orientationDifference,Complex.sub_re,Complex.add_re]
  linear_combination h 0+h 1-h 2-h 3

theorem four_signed_abs_bound(a b c d M:ℝ)
    (A:|a|≤M)(B:|b|≤M)(C:|c|≤M)(D:|d|≤M):|a+b-c-d|≤4*M:=by
  have h₁:|a+b-c-d|≤|a+b-c|+|d|:=abs_sub (a+b-c) d
  have h₂:|a+b-c|≤|a+b|+|c|:=abs_sub (a+b) c
  have h₃:|a+b|≤|a|+|b|:=abs_add_le a b
  linarith

theorem actual_edge_real_radial_bound(Y:Flavors)(r:ℂ)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(R:regular Y r)
    {δ:ℝ}(dp:0<δ)(gap:∀a,δ≤‖1-normalizedLetter Y r a‖):
    |(tangentEdge Y r).re|≤2*|1-‖r‖^2|/δ^2:=by
  let f(a:Fin 4):ℝ:=(chiralSlope (normalizedLetter Y r a)).re+1/2
  let b:=|1-‖r‖^2|/(2*δ^2)
  have A(a:Fin 4):|f a|≤b:=by
    have H:=shifted_chiral_slope_real_bound _ dp (gap a)
    rw [normalizedLetter_unit_modulus Y r U a] at H
    exact H
  have E:(tangentEdge Y r).re=f 0+f 1-f 2-f 3:=by
    rw [actual_slope_orientations Y r R ny]
    simp only [fourSlope,orientationDifference,Complex.add_re,Complex.sub_re,f]
    ring
  have M:=four_signed_abs_bound (f 0) (f 1) (f 2) (f 3) b (A 0) (A 1) (A 2) (A 3)
  have K:4*b=2*|1-‖r‖^2|/δ^2:=by unfold b;ring
  rw [E,←K]
  exact M

#print axioms actual_edge_real_radial_formula
#print axioms actual_edge_real_radial_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
