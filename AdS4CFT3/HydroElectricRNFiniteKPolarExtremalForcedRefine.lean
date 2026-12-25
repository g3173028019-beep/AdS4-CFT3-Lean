import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalForcedBounds
/-!
# Arbitrary-order weak-to-strong extremal refinement

The first weighted p^n residual improves x^r |T| to
x^(r−1)|T| for r=2,1, using the exact double-zero lower bound
and nonzero causal frequency. The proof applies unchanged at
every differentiated radial order n≥2.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

lemma forced_weak_refine {n r:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ} {M:ℝ}
    (n0:2≤n) (r1:1≤r) (r2:r≤2) (S:0≤s.re) (s0:s≠0)
    (A:ForcedControl n s T Td G Gd Gdd) (M0:0≤M)
    (B:∀x∈Ioo (0:ℝ) 1,x^r*‖T x‖≤M):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^(r-1)*‖T x‖≤C:=by
  obtain ⟨B0,B0n,B0b⟩:=A.gBound
  obtain ⟨C,C0,Cb⟩:=forced_L_weak n0 r1 r2 A M0 B
  have sN:0<‖s‖:=norm_pos_iff.mpr s0
  refine ⟨(B0+C)/(2*‖s‖),by positivity,?_⟩
  intro x X
  have W:=weighted_primitive_bound (s:=w 3 s) (F:=forcedResidual n s T G)
    (G:=forcedL n G Gd) (n:=2*n-r) X C0
    ((ext_weight_order S).mono Ioo_subset_Ioc_self)
    (fun y V=>forced_residualD (by omega:1≤n) A.jet V) Cb (forced_residual_tip n0 S A)
  have w0:0<‖w 3 s x‖:=norm_pos_iff.mpr (w_nonzero 3 s x)
  have eq:forcedResidual n s T G x=w 3 s x*(extP x)^n*(G x-2*s*T x):=by
    unfold forcedResidual forcedWeighted;ring
  rw [eq,norm_mul,norm_mul] at W
  have p: x^(2*n)≤‖(extP x)^n‖:=(forced_power_bounds n X).1
  have bound:x^(2*n)*‖G x-2*s*T x‖≤C*x^(2*n-r+1):=by
    apply le_of_mul_le_mul_left ?_ w0
    calc
      _=(‖w 3 s x‖*x^(2*n))*‖G x-2*s*T x‖:=by ring
      _≤_:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p w0.le) (norm_nonneg _)).trans (W.trans_eq (by ring))
  have R:x^(r-1)*‖G x-2*s*T x‖≤C:=by
    apply le_of_mul_le_mul_left ?_ (pow_pos X.1 (2*n))
    calc
      _=x^(r-1)*(x^(2*n)*‖G x-2*s*T x‖):=by ring
      _≤x^(r-1)*(C*x^(2*n-r+1)):=mul_le_mul_of_nonneg_left bound (pow_nonneg X.1.le _)
      _=x^(2*n)*C:=by rw [←mul_assoc,mul_comm (x^(r-1)) C,mul_assoc,←pow_add,
        show r-1+(2*n-r+1)=2*n by omega,mul_comm]
  have F:x^(r-1)*‖G x‖≤B0:=by
    simpa only [one_mul] using mul_le_mul (pow_le_one₀ X.1.le X.2.le) (B0b x X) (norm_nonneg _) zero_le_one
  have d:=norm_sub_le (G x) (G x-2*s*T x)
  rw [show G x-(G x-2*s*T x)=2*s*T x by ring,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at d
  apply (le_div_iff₀ (mul_pos (by norm_num) sN)).mpr
  calc
    _=x^(r-1)*(2*‖s‖*‖T x‖):=by ring
    _≤x^(r-1)*(‖G x‖+‖G x-2*s*T x‖):=mul_le_mul_of_nonneg_left d (pow_nonneg X.1.le _)
    _≤_:=by rw [mul_add];exact add_le_add F R

theorem forced_T_bounded {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0)
    (A:ForcedControl n s T Td G Gd Gdd):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖T x‖≤C:=by
  obtain ⟨B,B0,Bd⟩:=A.weak2
  obtain ⟨C,C0,Cd⟩:=forced_weak_refine n0 (r:=2) (by norm_num) (by norm_num) S s0 A B0 Bd
  obtain ⟨D,D0,Dd⟩:=forced_weak_refine n0 (r:=1) (by norm_num) (by norm_num) S s0 A C0 Cd
  exact ⟨D,D0,by simpa using Dd⟩

lemma forced_Td_weak2 {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^2*‖Td x‖≤C:=by
  obtain ⟨B,B0,Bb⟩:=A.gBound
  obtain ⟨M,M0,Mb⟩:=forced_T_bounded n0 S s0 A
  refine ⟨B+((n:ℝ)*12+2*‖s‖)*M,by positivity,?_⟩
  intro x X
  have PD:‖extPD x‖≤12:=(extP_norm_bounds X).2.2.trans (by linarith [X.2.le])
  have coeff:‖(n:ℂ)*extPD x+2*s‖≤(n:ℝ)*12+2*‖s‖:=by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖=2 by norm_num]
    exact add_le_add (mul_le_mul_of_nonneg_left PD (Nat.cast_nonneg n)) le_rfl
  have E:extP x*Td x=G x-((n:ℂ)*extPD x+2*s)*T x:=by linear_combination A.jet.equation x X
  calc
    _≤‖extP x‖*‖Td x‖:=mul_le_mul_of_nonneg_right (extP_norm_bounds X).1 (norm_nonneg _)
    _=‖G x-((n:ℂ)*extPD x+2*s)*T x‖:=by rw [←norm_mul,E]
    _≤_:=by
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add (Bb x X) (mul_le_mul coeff (Mb x X) (norm_nonneg _) (by positivity))

lemma forced_Gd_bounded {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,‖Gd x‖≤C:=by
  obtain ⟨M,M0,Mb⟩:=forced_T_bounded n0 S s0 A
  obtain ⟨D,D0,Db⟩:=A.gdBound
  exact ⟨D*(1+M),by positivity,fun x X=>(Db x X).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Mb x X)) D0)⟩

lemma forced_Gdd_weak2 {n:ℕ} {s:ℂ} {T Td G Gd Gdd:ℝ→ℂ}
    (n0:2≤n) (S:0≤s.re) (s0:s≠0) (A:ForcedControl n s T Td G Gd Gdd):
    ∃C:ℝ,0≤C∧∀x∈Ioo (0:ℝ) 1,x^2*‖Gdd x‖≤C:=by
  obtain ⟨M,M0,Mb⟩:=forced_T_bounded n0 S s0 A
  obtain ⟨N,N0,Nb⟩:=forced_Td_weak2 n0 S s0 A
  obtain ⟨D,D0,Db⟩:=A.gddBound
  refine ⟨D*(1+M+N),by positivity,?_⟩
  intro x X
  calc
    _≤x^2*(D*(1+‖T x‖+‖Td x‖)):=mul_le_mul_of_nonneg_left (Db x X) (sq_nonneg x)
    _=D*(x^2+x^2*‖T x‖+x^2*‖Td x‖):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (add_le_add (add_le_add (pow_le_one₀ X.1.le X.2.le)
      (by simpa only [one_mul] using mul_le_mul (pow_le_one₀ X.1.le X.2.le) (Mb x X) (norm_nonneg _) zero_le_one))
      (Nb x X)) D0

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
