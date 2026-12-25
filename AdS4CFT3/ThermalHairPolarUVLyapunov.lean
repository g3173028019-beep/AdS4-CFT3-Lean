import AdS4CFT3.ThermalHairPolarUVIndicial

/-!
# A dissipative energy for the logarithmic AdS Euler flow

The coupled metric source has zero exponent while the scalar has a
nontrivial BF Jordan block. In the correct Jordan coordinates the Euclidean
quadratic energy is nevertheless dissipative. An integrable matrix error
cannot produce a growing UV solution. This argument does not assume the
solution itself has a bound at infinity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Hamilton Set Filter
open scoped Topology

def restore (y : Vec) : Vec := ![y 0,y 1,y 2-y 0/2,y 3,y 4-(3/2)*y 3]
def damp (y : Vec) : Vec := ![-y 0,-2*y 1,0,-(3/2)*y 3+y 4,-(3/2)*y 4]

theorem restore_jordan (x : Vec) : restore (jordan x)=x ∧ jordan (restore x)=x := by
  constructor <;> funext i <;> fin_cases i <;> dsimp [jordan,restore] <;> ring

def onePair (u v : ℂ) := u.re*v.re+u.im*v.im
def pairing (x y : Vec) : ℝ := ∑ i : Fin 5,onePair (x i) (y i)
def energy (x : Vec) : ℝ := ∑ i : Fin 5,Complex.normSq (x i)

theorem onePair_upper (a b : ℂ) : onePair a b≤‖a‖*‖b‖ := by
  have h:onePair a b=(star a*b).re:=by simp [onePair,Complex.mul_re]
  rw [h,←norm_star (x:=a),←norm_mul];exact Complex.re_le_norm _

theorem pairing_upper (a b : Vec) : pairing a b≤5*‖a‖*‖b‖ := by
  calc
    _ ≤ ∑ _i : Fin 5,‖a‖*‖b‖:=by
      apply Finset.sum_le_sum;intro i _
      exact (onePair_upper _ _).trans (mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i) (norm_nonneg _) (norm_nonneg _))
    _ = _:=by simp;ring

theorem energy_nonneg (y : Vec) : 0≤energy y:=Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _)

theorem sup_sq_le_energy (y : Vec) : ‖y‖^2≤energy y := by
  have b (i : Fin 5) : ‖y i‖^2≤energy y:=by
    rw [Complex.sq_norm];exact Finset.single_le_sum (fun j _=>Complex.normSq_nonneg (y j)) (Finset.mem_univ i)
  have q:‖y‖≤Real.sqrt (energy y):=(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun i=>Real.le_sqrt_of_sq_le (b i))
  exact (pow_le_pow_left₀ (norm_nonneg _) q 2).trans_eq (Real.sq_sqrt (energy_nonneg y))

theorem dissipative (y : Vec) : pairing y (damp y)≤0 := by
  classical
  simp [pairing,damp,onePair,Fin.sum_univ_succ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  nlinarith [sq_nonneg (y 0).re,sq_nonneg (y 0).im,sq_nonneg (y 1).re,sq_nonneg (y 1).im,
    sq_nonneg (y 3).re,sq_nonneg (y 3).im,sq_nonneg (y 4).re,sq_nonneg (y 4).im,
    sq_nonneg ((y 3).re-(y 4).re),sq_nonneg ((y 3).im-(y 4).im)]

theorem pairing_add (a b c : Vec) : pairing a (b+c)=pairing a b+pairing a c:=by
  unfold pairing;rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _
  simp only [onePair,Pi.add_apply,Complex.add_re,Complex.add_im];ring

theorem pairing_real (c : ℝ) (a b : Vec) : pairing a ((c:ℂ) • b)=c*pairing a b:=by
  unfold pairing;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
  simp [onePair,Complex.mul_re,Complex.mul_im];ring

theorem quadratic_jet {r : ℝ} {y : ℝ→Vec} {v : Vec} (J : HasDerivAt y v r) :
    HasDerivAt (fun t=>energy (y t)) (2*pairing (y r) v) r := by
  have j (i : Fin 5):=hasDerivAt_pi.mp J i
  have h (i : Fin 5):HasDerivAt (fun t=>Complex.normSq (y t i)) (2*onePair (y r i) (v i)) r:=by
    have re:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (j i)
    have im:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (j i)
    apply ((re.fun_mul re).fun_add (im.fun_mul im)).congr_deriv
    simp [onePair];ring
  unfold energy pairing;rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun i _=>h i)

theorem energy_control {R K : ℝ} (rp : 0<R) (k : 0≤K) {y e : ℝ→Vec}
    (J : ∀ r,R<r → HasDerivAt y (((r:ℂ)⁻¹) • (damp (y r)+e r)) r)
    (B : ∀ r,R<r → ‖e r‖≤K/r*‖y r‖) {c t : ℝ} (cc : R<c) (ct : c≤t) :
    energy (y t)≤Real.exp (10*K/c)*energy (y c) := by
  let U:=fun r=>energy (y r)
  have bound (r : ℝ) (h : R<r) : HasDerivAt U (2/r*(pairing (y r) (damp (y r))+pairing (y r) (e r))) r:=by
    apply (quadratic_jet (J r h)).congr_deriv
    rw [←Complex.ofReal_inv,pairing_real,pairing_add];ring
  have slope (r : ℝ) (h : R<r) :
      2/r*(pairing (y r) (damp (y r))+pairing (y r) (e r))≤10*K/r^2*U r:=by
    have rr:=rp.trans h
    have h1:pairing (y r) (e r)≤5*(K/r)*‖y r‖^2:=(pairing_upper _ _).trans
      (calc 5*‖y r‖*‖e r‖ ≤ 5*‖y r‖*(K/r*‖y r‖):=mul_le_mul_of_nonneg_left (B r h) (by positivity)
            _=5*(K/r)*‖y r‖^2:=by ring)
    have h2:5*(K/r)*‖y r‖^2≤5*(K/r)*U r:=mul_le_mul_of_nonneg_left (sup_sq_le_energy _) (by positivity)
    calc
      _ ≤ (2/r)*(5*(K/r)*U r):=mul_le_mul_of_nonneg_left ((add_le_of_nonpos_left (dissipative _)).trans (h1.trans h2)) (by positivity)
      _ = _:=by ring
  let I:=fun r=>Real.exp (10*K/r)*U r
  have jet (r : ℝ) (h : R<r) :=
    ((((hasDerivAt_const r (10*K)).fun_div (hasDerivAt_id' r) (rp.trans h).ne').exp).fun_mul (bound r h))
  have dec:AntitoneOn I (Ioi R):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi R)
    · exact fun r h=>(jet r h).continuousAt.continuousWithinAt
    · intro r h;rw [interior_Ioi] at h;exact (jet r h).differentiableAt.differentiableWithinAt
    · intro r h
      rw [interior_Ioi] at h
      have j:=jet r h
      change deriv (fun r=>Real.exp (10*K/r)*U r) r≤0
      rw [j.deriv]
      calc
        _ = Real.exp (10*K/r)*(2/r*(pairing (y r) (damp (y r))+pairing (y r) (e r))-10*K/r^2*U r):=by
          field_simp [(rp.trans h).ne'] <;> ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (slope r h))
  have d:=dec cc (cc.trans_le ct) ct
  exact (le_mul_of_one_le_left (energy_nonneg _) (Real.one_le_exp (by have := rp.trans (cc.trans_le ct);positivity : 0≤10*K/t))).trans d

#print axioms energy_control
end AdS4CFT3.Scalar.Thermal.Polar.UV
