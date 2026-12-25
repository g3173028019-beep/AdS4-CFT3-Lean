import AdS4CFT3.BallUniqueness
import AdS4CFT3.BallSpacetime
import AdS4CFT3.RadialCompleteness

/-! # Normalization from PBW trace harmonics to hypergeometric AdS modes
Unlike a weight-compatible arbitrary basis matching, all amplitudes are
fixed by the action of the geometric noncompact generators. -/
namespace AdS4CFT3.BallJacobi
open CartesianHarmonics BoundaryFischer BallGenerators BallPBW BallRank BallEquation BallUniqueness MvPolynomial
open scoped BigOperators
noncomputable section

def a (Δ : ℝ) (l n j : ℕ) := GlobalSpectrum.coeff (-(n:ℝ)) (Δ+l+n) ((l:ℝ)+3/2) j
def freq (l n : ℕ) := 2*n+l
def slope (l j : ℕ) : ℝ := 4*(j+1)*((l:ℝ)+3/2+j)
def diff (Δ : ℝ) (l n j : ℕ) : ℝ :=
    (freq l n:ℝ)*(2*Δ+freq l n)-(freq l j:ℝ)*(2*Δ+freq l j)

theorem recursion (Δ : ℝ) (l n j : ℕ) :
    slope l j*a Δ l n (j+1)= -diff Δ l n j*a Δ l n j := by
  have h := GlobalSpectrum.coefficient_equation (-(n:ℝ)) (Δ+l+n) ((l:ℝ)+3/2)
    (by positivity) j
  unfold a slope diff freq;push_cast;linear_combination 4*h

theorem coeff_ne {Δ : ℝ} (hΔ : 0<Δ) (l n j : ℕ) (hj : j≤n) : a Δ l n j≠0 := by
  induction j with
  | zero => simp [a,GlobalSpectrum.coeff_zero]
  | succ j ih =>
    have h1 : -(n:ℝ)+j≠0 := by
      have h : (j:ℝ)<n := by exact_mod_cast (show j<n by omega)
      linarith
    have h2 : Δ+l+n+j≠0 := by positivity
    rw [a,GlobalSpectrum.coeff_succ]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero h1 h2) (by positivity)) (ih (by omega))

def radialSum (Δ : ℝ) (l n : ℕ) (H : CPoly) (J : ℕ) : CPoly :=
  ∑ j∈Finset.range (J+1),C ((a Δ l n j:ℝ):ℂ)*(radius^j*H)

private theorem radius_hom : radius.IsHomogeneous 2 :=
  ((isHomogeneous_X_pow (0:Fin 3) 2).add (isHomogeneous_X_pow 1 2)).add (isHomogeneous_X_pow 2 2)
private theorem radius_nz : radius≠0 := by
  intro h
  have he := congrArg (eval (![1,0,0]: Fin 3→ℂ)) h
  norm_num [radius] at he

private theorem EH {p : CPoly} {d : ℕ} (h : p.IsHomogeneous d) : E p=C (d:ℂ)*p := by
  rw [map_natCast];simpa only [E,nsmul_eq_mul] using h.sum_X_mul_pderiv

theorem lap_power_succ (l j : ℕ) (H : CPoly) (hh : H.IsHomogeneous l) (hz : lap H=0) :
    lap (radius^(j+1)*H)=C ((slope l j:ℝ):ℂ)*(radius^j*H) := by
  have ht := RotationIntertwiner.trace_harmonic H l hh hz (j+1)
  change radius*lap (radius^(j+1)*H)=_ at ht
  rw [←C_mul'] at ht
  apply mul_left_cancel₀ radius_nz
  rw [ht,pow_succ']
  have he : RotationIntertwiner.eigen (2*(j+1)+l) l=((slope l j:ℝ):ℂ) := by
    unfold RotationIntertwiner.eigen slope;push_cast;ring
  rw [he];ring

private theorem on_hom (Δ : ℝ) (k d : ℕ) (p : CPoly) (hp : p.IsHomogeneous d) :
    reduced (Δ:ℂ) (k:ℂ) p=lap p+C (((k:ℂ)*(2*(Δ:ℂ)+k)-(d:ℂ)*(2*(Δ:ℂ)+d)))*p := by
  simp only [reduced,EH hp,E_C_mul,map_sub,map_mul,map_add];ring

/-- All intermediate coefficients cancel in the polynomial radial equation. -/
theorem partial_equation (Δ : ℝ) (l n : ℕ) (H : CPoly) (hh : H.IsHomogeneous l) (hz : lap H=0) (j : ℕ) :
    reduced (Δ:ℂ) (freq l n:ℂ) (radialSum Δ l n H j)=
      C (((diff Δ l n j*a Δ l n j:ℝ):ℂ))*(radius^j*H) := by
  induction j with
  | zero =>
    simp only [radialSum,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,reduced_C,on_hom Δ (freq l n) l H hh,hz,
      zero_add]
    simp [diff,freq,map_mul,map_sub,map_add];ring
  | succ j ih =>
    rw [show radialSum Δ l n H (j+1)=radialSum Δ l n H j+C ((a Δ l n (j+1):ℝ):ℂ)*(radius^(j+1)*H) by
      unfold radialSum;rw [Finset.sum_range_succ]]
    rw [reduced_add,ih,reduced_C,on_hom Δ (freq l n) (freq l (j+1)) _ ((radius_hom.pow _).mul hh),
      lap_power_succ l j H hh hz]
    have hh' : ((diff Δ l n (j+1):ℝ):ℂ)=(freq l n:ℂ)*(2*(Δ:ℂ)+freq l n)-
        (freq l (j+1):ℂ)*(2*(Δ:ℂ)+freq l (j+1)) := by unfold diff;push_cast;rfl
    rw [←hh']
    have hstep : (C (((slope l j*a Δ l n (j+1):ℝ):ℂ)):CPoly)=C (((-diff Δ l n j*a Δ l n j:ℝ):ℂ)) := by
      rw [recursion]
    push_cast at hstep ⊢
    simp only [map_mul,map_neg] at hstep ⊢
    linear_combination (radius^j*H)*hstep

theorem full_equation (Δ : ℝ) (l n : ℕ) (H : CPoly) (hh : H.IsHomogeneous l) (hz : lap H=0) :
    reduced (Δ:ℂ) (freq l n:ℂ) (radialSum Δ l n H n)=0 := by
  rw [partial_equation Δ l n H hh hz];simp [diff]

theorem radial_top (Δ : ℝ) (l n : ℕ) (H : CPoly) (hh : H.IsHomogeneous l) (e : Fin 3→₀ℕ)
    (he : freq l n≤e.degree) : (radialSum Δ l n H n).coeff e=
    (a Δ l n n:ℂ)*(radius^n*H).coeff e := by
  rw [radialSum,Finset.sum_range_succ,AddMonoidAlgebra.coeff_add,add_apply,coeff_C_mul]
  have hzero : (∑ j∈Finset.range n,C ((a Δ l n j:ℝ):ℂ)*(radius^j*H)).coeff e=0 := by
    rw [coeff_sum];apply Finset.sum_eq_zero;intro j hj
    have hdeg : e.degree≠freq l j := by
      have hlt := Finset.mem_range.mp hj
      unfold freq at *;omega
    have hH : (radius^j*H).IsHomogeneous (freq l j) := (radius_hom.pow _).mul hh
    rw [coeff_C_mul,coeff_zero_off_degree hH e hdeg,mul_zero]
  rw [hzero,zero_add]

/-- Explicit all-(n,ℓ) normalization. The leading symbol was fixed by
the true noncompact action, and the radial ODE fixes every coefficient. -/
theorem canonical_pbw_jacobi {Δ : ℝ} (hΔ : 0<Δ) (l n : ℕ) (H : CPoly)
    (hh : H.IsHomogeneous l) (hz : lap H=0) :
    embed (Δ:ℂ) (radius^n*H) (freq l n:ℤ)=
      C (topFactor (Δ:ℂ) (freq l n)/(a Δ l n n:ℂ))*radialSum Δ l n H n := by
  have hn : (a Δ l n n:ℂ)≠0 := by exact_mod_cast coeff_ne hΔ l n n le_rfl
  apply sub_eq_zero.mp;apply zero_of_lower hΔ (freq l n)
  · rw [reduced_sub,reduced_C,full_equation Δ l n H hh hz,mul_zero,sub_zero]
    simpa using embed_on_shell (Δ:ℂ) (radius^n*H) (freq l n:ℤ)
  · intro e he
    rw [AddMonoidAlgebra.coeff_sub,sub_apply,top_symbol _ _ _ _ he,coeff_C_mul,radial_top Δ l n H hh e he]
    by_cases h : e.degree=freq l n
    · rw [ite_eq_left h];field_simp;ring
    · have hH : (radius^n*H).IsHomogeneous (freq l n) := (radius_hom.pow _).mul hh
      simp [h,coeff_zero_off_degree hH e h]


/-- A finite product notation for the rising Pochhammer symbol. -/
def rising (x : ℝ) (n : ℕ) : ℝ := ∏ j∈Finset.range n,(x+j)

theorem hyper_coeff_prod (u v w : ℝ) (j : ℕ) :
    GlobalSpectrum.coeff u v w j=(rising u j*rising v j)/(rising 1 j*rising w j) := by
  induction j with
  | zero => simp [rising,GlobalSpectrum.coeff_zero]
  | succ j ih =>
    rw [GlobalSpectrum.coeff_succ,ih]
    simp only [rising,Finset.prod_range_succ]
    simp only [div_eq_mul_inv,mul_inv_rev,add_comm (1:ℝ)];ring

/-- Reversal of the descending product (−n)_n avoids any analytic
continuation of the gamma function at negative integers. -/
theorem negative_rising (n : ℕ) : rising (-(n:ℝ)) n=(-1:ℝ)^n*rising 1 n := by
  have hf : (∏ j∈Finset.range n,(-(n:ℝ)+j))=
      ∏ j∈Finset.range n,((-1:ℝ)*(1+((n-1-j:ℕ):ℝ))) := by
    apply Finset.prod_congr rfl; intro j hj
    have h : j<n := Finset.mem_range.mp hj
    have ha : (n-1-j)+1+j=n := by omega
    have hb : ((n-1-j:ℕ):ℝ)+1+(j:ℝ)=n := by exact_mod_cast ha
    linarith
  unfold rising
  rw [hf,Finset.prod_mul_distrib,Finset.prod_range_reflect (fun i => 1+(i:ℝ)) n]
  simp

/-- Explicit leading hypergeometric coefficient, sign included. -/
theorem leading_coeff (Δ : ℝ) (l n : ℕ) :
    a Δ l n n=(-1:ℝ)^n*rising (Δ+l+n) n/rising ((l:ℝ)+3/2) n := by
  have h : rising 1 n≠0 := by unfold rising;apply Finset.prod_ne_zero_iff.mpr;intro j hj;positivity
  have hc : rising ((l:ℝ)+3/2) n≠0 := by unfold rising;apply Finset.prod_ne_zero_iff.mpr;intro j hj;positivity
  rw [a,hyper_coeff_prod,negative_rising];field_simp

/-- The polynomial inside the standard separated global AdS mode. -/
def hyperPoly (Δ : ℝ) (l n : ℕ) : Polynomial ℝ :=
  GlobalSpectrum.truncPoly (-(n:ℝ)) (Δ+l+n) ((l:ℝ)+3/2) n

theorem radialSum_eval (Δ : ℝ) (l n : ℕ) (H : CPoly) (hh : H.IsHomogeneous l)
    (ρ : ℝ) (x : TwoSphere) :
    BallSpacetime.evalR (radialSum Δ l n H n) ρ x=
      (((hyperPoly Δ l n).eval (Real.sin ρ^2):ℝ):ℂ)*(Real.sin ρ:ℂ)^l*restrictSphere H x := by
  have hr : BallSpacetime.evalR radius ρ x=(Real.sin ρ:ℂ)^2 := by
    have h := BallSpacetime.norm_ballPoint ρ x
    simp only [BallBoost.normSq,Fin.sum_univ_three] at h
    simpa [BallSpacetime.evalR,BallBoost.atY,radius] using congrArg Complex.ofReal h
  have hH : BallSpacetime.evalR H ρ x=(Real.sin ρ:ℂ)^l*restrictSphere H x := by
    have hv : (fun j=>(BallSpacetime.ballPoint ρ x j:ℂ))=(Real.sin ρ:ℂ) • (fun j => (x.val j:ℂ)) := by
      funext j;simp [BallSpacetime.ballPoint]
    unfold BallSpacetime.evalR BallBoost.atY restrictSphere
    rw [hv,hh.eval_smul]
  change eval _ radius=_ at hr
  change eval _ H=_ at hH
  unfold BallSpacetime.evalR BallBoost.atY
  simp only [radialSum,map_sum,map_mul,map_pow,eval_C,hr,hH,hyperPoly,GlobalSpectrum.truncPoly,
    Polynomial.eval_finsetSum,Polynomial.eval_monomial,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j hj
  unfold a;ring

/-- Equality of actual wave functions, with normalization fixed by the
generator orbit and no freely chosen scale on each radial excitation. -/
theorem canonical_wave_jacobi {Δ : ℝ} (hΔ : 0<Δ) (l n : ℕ) (H : CPoly)
    (hh : H.IsHomogeneous l) (hz : lap H=0) (t ρ : ℝ) (x : TwoSphere) :
    BallSpacetime.field Δ (freq l n) (embed (Δ:ℂ) (radius^n*H) (freq l n:ℤ)) t ρ x=
    (topFactor (Δ:ℂ) (freq l n)/(a Δ l n n:ℂ))*
    GlobalWave.separated (Δ+freq l n)
      (fun r=>(Real.cos r)^Δ * (Real.sin r)^l * (hyperPoly Δ l n).eval (Real.sin r^2))
      (restrictSphere H) t ρ x := by
  rw [canonical_pbw_jacobi hΔ l n H hh hz]
  have hh' := radialSum_eval Δ l n H hh ρ x
  simp only [BallSpacetime.evalR,BallBoost.atY] at hh'
  simp only [BallSpacetime.field,BallSpacetime.rad,BallSpacetime.evalR,BallBoost.atY,map_mul,eval_C,
    hh',GlobalWave.separated,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

#print axioms canonical_wave_jacobi

#print axioms canonical_pbw_jacobi
end
end AdS4CFT3.BallJacobi

