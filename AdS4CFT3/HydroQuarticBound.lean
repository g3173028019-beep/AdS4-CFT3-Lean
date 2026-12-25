import AdS4CFT3.HydroQuarticQuadrature
/-! # Uniform subtraction of the near-extremal charged shear logarithm
The true quartic integrand differs by a bounded amount from the simple
horizon model (1/36)/((3-a)+6(1-u)). No interchange of divergent integrals. -/
noncomputable section
set_option maxHeartbeats 580000
open Real Set
namespace AdS4CFT3.Planar.Hydro.Variation.Extremal
def z(u:ℝ):=1-u
def δ(a:ℝ):=3-a
def model(a u:ℝ):=δ a+6*z u
def q(a u:ℝ):= -a^2*u^4+2*a*(1+u+u^2+u^3)-(2+2*u+u^2)
lemma ndec{a:ℝ}(h:2≤a)(u:ℝ):num a u-1/36= -z u*q a u/(c a)^2-(δ a)^2/(36*(1+a)^2):=by
 unfold num c z q δ;field_simp[show 1+a≠0 by linarith] <;> ring
lemma gdec(a u:ℝ):normF a u=z u*(1+2*u+3*u^2)+δ a*u^3:=by unfold normF z δ;ring
lemma gdif(a u:ℝ):model a u-normF a u=z u^2*(5+3*u)+δ a*z u*(1+u+u^2):=by unfold model normF z δ;ring
lemma qbound{a u:ℝ}(a0:2≤a)(a1:a<3)(hu:u∈Icc (0:ℝ) 1):|q a u|≤38:=by
 have un(n:ℕ):0≤u^n:=pow_nonneg hu.1 _
 have ul(n:ℕ):u^n≤1:=pow_le_one₀ hu.1 hu.2
 have A:0≤a:=by linarith
 have a2:a^2≤9:=by nlinarith[sq_nonneg (3-a),mul_nonneg (sub_nonneg.mpr a1.le) (show 0≤3+a by linarith)]
 have U:a^2*u^4≤9:=by simpa using mul_le_mul a2 (ul 4) (un 4) (by norm_num:0≤(9:ℝ))
 have V:2*a*(1+u+u^2+u^3)≤24:=by
   have m:=mul_le_mul (show 2*a≤6 by linarith) (show 1+u+u^2+u^3≤4 by linarith[ul 2,ul 3,hu.2]) (show 0≤1+u+u^2+u^3 by linarith[hu.1,un 2,un 3]) (by norm_num:0≤(6:ℝ))
   linarith
 rw[abs_le];unfold q;constructor <;> nlinarith[U,V,un 2,un 4,hu.1,hu.2,ul 2,mul_nonneg (sq_nonneg a) (un 4),mul_nonneg (show 0≤2*a by positivity) (show 0≤1+u+u^2+u^3 by linarith[hu.1,un 2,un 3])]
lemma num_bound{a u:ℝ}(a0:2≤a)(a1:a<3)(hu:u∈Icc (0:ℝ) 1):|num a u-1/36|≤z u+δ a:=by
 have zp:0≤z u:=sub_nonneg.mpr hu.2
 have dp:0<δ a:=sub_pos.mpr a1
 have dl:δ a≤1:=by unfold δ;linarith
 have c1:9≤c a:=by unfold c;linarith
 have C:0<(c a)^2:=sq_pos_of_pos (by linarith)
 have b:|q a u|≤(c a)^2:=(qbound a0 a1 hu).trans (by nlinarith[sq_nonneg (c a-9)])
 have b2:1≤36*(1+a)^2:=by nlinarith[sq_nonneg (a-2)]
 rw[ndec a0 u]
 calc _≤abs (-z u*q a u/(c a)^2)+abs ((δ a)^2/(36*(1+a)^2)):=by simpa only[sub_eq_add_neg,abs_neg] using abs_add_le (-z u*q a u/(c a)^2) (-((δ a)^2/(36*(1+a)^2)))
      _≤z u+δ a:=by
        apply add_le_add
        · rw[abs_div,abs_mul,abs_neg,abs_of_nonneg zp,abs_of_pos C];exact (div_le_iff₀ C).mpr (mul_le_mul_of_nonneg_left b zp)
        · rw[abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
          apply (div_le_iff₀ (by linarith:0<36*(1+a)^2)).mpr
          rw[pow_two];exact mul_le_mul_of_nonneg_left (dl.trans b2) dp.le
lemma lower{a u:ℝ}(a0:2≤a)(a1:a<3)(hu:u∈Icc (0:ℝ) 1):δ a+z u≤8*normF a u:=by
 have zp:0≤z u:=sub_nonneg.mpr hu.2
 have dp:0<δ a:=sub_pos.mpr a1
 have dl:δ a≤1:=by unfold δ;linarith
 rw[gdec]
 have H:z u≤z u*(1+2*u+3*u^2):=by nlinarith[mul_nonneg zp hu.1,mul_nonneg zp (sq_nonneg u)]
 by_cases b:u≤1/2
 · have z0:1/2≤z u:=by unfold z;linarith
   nlinarith[H,mul_nonneg dp.le (pow_nonneg hu.1 3)]
 · have ub:(1/2:ℝ)^3≤u^3:=by gcongr;linarith
   have d:δ a*(1/8)≤δ a*u^3:=by apply mul_le_mul_of_nonneg_left _ dp.le;norm_num at ub;exact ub
   linarith
lemma modelB{a u:ℝ}(a0:2≤a)(a1:a<3)(hu:u∈Icc (0:ℝ) 1):0≤model a u-normF a u ∧ model a u-normF a u≤8*z u*(δ a+z u):=by
 have zp:0≤z u:=sub_nonneg.mpr hu.2;have dp:0≤δ a:=(sub_pos.mpr a1).le
 have un:=hu.1
 rw[gdif];constructor
 · positivity
 · have e1:z u^2*(5+3*u)≤z u^2*8:=mul_le_mul_of_nonneg_left (by linarith[hu.2]) (sq_nonneg _)
   have e2:δ a*z u*(1+u+u^2)≤δ a*z u*3:=mul_le_mul_of_nonneg_left (by linarith[hu.2,pow_le_one₀ hu.1 hu.2 (n:=2)]) (mul_nonneg dp zp)
   nlinarith[mul_nonneg zp dp]
theorem pointwise{a u:ℝ}(a0:2≤a)(a1:a<3)(hu:u∈Icc (0:ℝ) 1):
 |num a u/normF a u-(1/36)/model a u|≤10:=by
 have zp:0≤z u:=sub_nonneg.mpr hu.2;have dp:0<δ a:=sub_pos.mpr a1
 have gp:0<normF a u:=Hor.RN.Core.gpos a1 hu
 have lp:0<model a u:=by unfold model;linarith
 have lm:z u≤model a u:=by unfold model;linarith
 have gx:=lower a0 a1 hu
 have xn:|(num a u-1/36)/normF a u|≤8:=by rw[abs_div,abs_of_pos gp];apply (div_le_iff₀ gp).mpr;linarith[num_bound a0 a1 hu]
 obtain ⟨dn,dd⟩:=modelB a0 a1 hu
 have g64:model a u-normF a u≤64*(normF a u*model a u):=by
   apply dd.trans
   calc _≤(8*model a u)*(8*normF a u):=mul_le_mul (mul_le_mul_of_nonneg_left lm (by norm_num)) gx (by linarith) (by positivity)
        _=_:=by ring
 have inv:|1/normF a u-1/model a u|≤64:=by
   rw[show 1/normF a u-1/model a u=(model a u-normF a u)/(normF a u*model a u) by field_simp]
   rw[abs_of_nonneg (div_nonneg dn (mul_nonneg gp.le lp.le))];exact (div_le_iff₀ (mul_pos gp lp)).mpr g64
 rw[show num a u/normF a u-(1/36)/model a u=(num a u-1/36)/normF a u+(1/36)*(1/normF a u-1/model a u) by ring]
 apply (abs_add_le _ _).trans;rw[abs_mul,abs_of_pos (by norm_num:0<(1/36:ℝ))]
 linarith
end AdS4CFT3.Planar.Hydro.Variation.Extremal
