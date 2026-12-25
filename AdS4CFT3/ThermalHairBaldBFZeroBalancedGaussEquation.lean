import AdS4CFT3.ThermalHairBaldBFZeroBalancedSeriesJets

/-!
# The convergent scalar series satisfies the original Gauss equation

Use the exact weighted recurrence and absolutely convergent series
at every ordinary radius x in (0,1). This establishes the regular
master's differential equation with its genuine two derivatives,
rather than adopting a special-function name as a boundary solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Real
open scoped Topology

theorem n_weighted_summable {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (hx : |x|<1) :
    Summable (fun n : ℕ=>(n:ℝ)*weighted c q n*x^n):=by
  have s:=summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖|x|‖<1 by simpa [Real.norm_eq_abs] using hx)
  have B:Summable (fun n : ℕ=>logCoefficient c q*((n:ℝ)*|x|^n)):=by simpa only [pow_one] using s.mul_left (logCoefficient c q)
  apply B.of_norm_bounded
  intro n
  simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (show 0≤(n:ℝ) by positivity),
    abs_of_nonneg (weighted_positive (by linarith : 0<c) qp n).le]
  have e:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coefficient_bound cp qp n) (show 0≤(n:ℝ) by positivity))
    (pow_nonneg (abs_nonneg x) n)
  convert e using 1 <;> ring

theorem x_power_dd_term {x : ℝ} (xn : x≠0) (n : ℕ) (v : ℝ):
    x*((n:ℝ)*v*x^(n-1))=(n:ℝ)*v*x^n:=by
  cases n with
  | zero=>simp
  | succ n=>simp only [Nat.succ_sub_one,pow_succ];ring

theorem waveDD_summable {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (hx : |x|<1) (xn : x≠0):
    Summable (fun n : ℕ=>(n:ℝ)*weighted c q n*x^(n-1)):=by
  apply ((n_weighted_summable cp qp hx).mul_left x⁻¹).congr
  intro n
  have E:=x_power_dd_term xn n (weighted c q n)
  apply (mul_left_cancel₀ xn)
  rw [←mul_assoc,mul_inv_cancel₀ xn,one_mul,E]

theorem weightedGaussRecurrence {c q : ℝ} (cp : 1≤c) (n : ℕ):
    (((n+1:ℕ):ℝ)+c)*weighted c q (n+1)=
      (((n+1:ℕ):ℝ)+c)*weighted c q n+q*coeff c q (n+1):=by
  rw [weighted,coeff]
  have a:0<((n+1:ℕ):ℝ):=by positivity
  have b:0<((n+1:ℕ):ℝ)+c:=by linarith
  field_simp [a.ne',b.ne'] <;> ring

theorem gauss_series_equation {c q x : ℝ} (cp : 1≤c) (qp : 0<q) (xp : 0<x) (x1 : x<1):
    x*(1-x)*waveDD c q x+(c-(c+1)*x)*waveD c q x-q*wave c q x=0:=by
  have hx:|x|<1:=by simpa [abs_of_pos xp] using x1
  have G:=waveD_summable cp qp hx
  have H:=n_weighted_summable cp qp hx
  have D:=waveDD_summable cp qp hx xp.ne'
  have U:=wave_summable cp qp hx
  have A:Summable (fun n : ℕ=>((n:ℝ)+c)*weighted c q n*x^n):=by
    apply (H.add (G.mul_left c)).congr
    intro n;ring
  have T(a : ℝ):HasSum (fun n : ℕ=>((n:ℝ)+a)*weighted c q n*x^n) (x*waveDD c q x+a*waveD c q x):=by
    have eq:(fun n : ℕ=>x*((n:ℝ)*weighted c q n*x^(n-1))+a*(weighted c q n*x^n))=
        (fun n : ℕ=>((n:ℝ)+a)*weighted c q n*x^n):=by
      funext n;rw [x_power_dd_term xp.ne'];ring
    rw [←eq]
    exact (D.hasSum.mul_left x).add (G.hasSum.mul_left a)
  have total:=(T c).tsum_eq
  have shiftSum : HasSum (fun n : ℕ=>(((n+1:ℕ):ℝ)+c)*weighted c q n*x^(n+1))
      (x*(x*waveDD c q x+(c+1)*waveD c q x)):=by
    have eq:(fun n : ℕ=>x*(((n:ℝ)+(c+1))*weighted c q n*x^n))=
        (fun n : ℕ=>(((n+1:ℕ):ℝ)+c)*weighted c q n*x^(n+1)):=by
      funext n;push_cast;rw [pow_succ];ring
    rw [←eq];exact (T (c+1)).mul_left x
  have S:HasSum (fun n : ℕ=>((n+1:ℕ):ℝ)*0+(((n+1:ℕ):ℝ)+c)*weighted c q (n+1)*x^(n+1))
      (x*(x*waveDD c q x+(c+1)*waveD c q x)+q*(∑'n : ℕ,coeff c q (n+1)*x^(n+1))):=by
    have eq:(fun n : ℕ=>(((n+1:ℕ):ℝ)+c)*weighted c q n*x^(n+1)+q*(coeff c q (n+1)*x^(n+1)))=
      (fun n : ℕ=>((n+1:ℕ):ℝ)*0+(((n+1:ℕ):ℝ)+c)*weighted c q (n+1)*x^(n+1)):=by
      funext n;rw [weightedGaussRecurrence cp];ring
    rw [←eq];exact shiftSum.add (U.hasSum.mul_left q)
  have E: (∑'n : ℕ,((n:ℝ)+c)*weighted c q n*x^n)=
    q+(x*(x*waveDD c q x+(c+1)*waveD c q x)+q*(∑'n : ℕ,coeff c q (n+1)*x^(n+1))):=by
    have j:=A.tsum_eq_zero_add
    have first:((0:ℝ)+c)*weighted c q 0*x^0=q:=by dsimp [weighted];field_simp [show c≠0 by linarith] <;> ring
    have tail: (∑'n : ℕ,(((n+1:ℕ):ℝ)+c)*weighted c q (n+1)*x^(n+1))=
      x*(x*waveDD c q x+(c+1)*waveD c q x)+q*(∑'n : ℕ,coeff c q (n+1)*x^(n+1)):=by
      simpa only [mul_zero,zero_add] using S.tsum_eq
    simp only [Nat.cast_zero] at j
    rw [first,tail] at j;exact j
  rw [total] at E
  unfold wave
  linear_combination (norm:=ring) E 

theorem true_scalar_Gauss {lam z x : ℝ} (lp : 0<lam) (zp : 0≤z) (xp : 0<x) (x1 : x<1):
    x*(1-x)*waveDD (cpar z) (productPar lam z) x+(z+1-(z+2)*x)*waveD (cpar z) (productPar lam z) x-
      ((z+1)^2+lam-1/4)/4*wave (cpar z) (productPar lam z) x=0:=by
  have p:=physical_params lp zp
  have e:=gauss_series_equation p.1 p.2 xp x1
  dsimp [cpar,productPar] at e ⊢
  linear_combination (norm:=ring) e

#print axioms true_scalar_Gauss
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
