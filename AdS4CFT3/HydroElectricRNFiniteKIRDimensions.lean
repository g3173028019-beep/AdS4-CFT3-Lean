import AdS4CFT3.HydroElectricRNFiniteKAdSTwoThroat
/-!
# Extremal RN AdS₂ axial IR dimensions, BF bound, and small-momentum lift

In inverse-radius units the two hot-master branches continue to a=3.
Their AdS₂ masses are
  m₊²L₂²=(sqrt(1+K/3)−1)²/2,
  m₋²L₂²=(sqrt(1+K/3)+1)²/2.
Consequently neither branch violates the BF bound at real momentum.
The neutral shear-dimension lift starts at k⁴ and the other at k².
These are the exact axial IR exponents, not a statement of
near-extremal global UV/IR matching.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def t (K:ℝ):ℝ:=Real.sqrt (1+K/3)
def massP (K:ℝ):ℝ:=V 3 K (rootP 3 K) 1/6
def massM (K:ℝ):ℝ:=V 3 K (rootM 3 K) 1/6
def νP (K:ℝ):ℝ:=Real.sqrt (1/4+massP K)
def νM (K:ℝ):ℝ:=Real.sqrt (1/4+massM K)
def dimP (K:ℝ):ℝ:=1/2+νP K
def dimM (K:ℝ):ℝ:=1/2+νM K

lemma t_sq {K:ℝ} (hK:0≤K):(t K)^2=1+K/3:=Real.sq_sqrt (by positivity)
lemma t_ge_one {K:ℝ} (hK:0≤K):1≤t K:=by
  unfold t
  calc (1:ℝ)=Real.sqrt 1:=Real.sqrt_one.symm
    _≤_:=Real.sqrt_le_sqrt (by linarith)

theorem extremal_roots {K:ℝ} (hK:0≤K):
    rootP 3 K=6*(1+t K) ∧ rootM 3 K=6*(1-t K):=by
  have d:(c0 3)^2+16*3*K=144*(1+K/3):=by unfold c0;ring
  have R:Real.sqrt ((c0 3)^2+16*3*K)=12*t K:=by
    rw [d,Real.sqrt_mul (by norm_num:(0:ℝ)≤144)]
    norm_num [t]
  unfold rootP rootM;rw [R];unfold c0;constructor <;>ring

theorem effective_masses {K:ℝ} (hK:0≤K):
    massP K=(t K-1)^2/2 ∧ massM K=(t K+1)^2/2:=by
  obtain ⟨P,M⟩:=extremal_roots hK
  have q:=t_sq hK
  unfold massP massM V;rw [P,M]
  constructor <;>nlinarith

theorem no_BF_violation {K:ℝ} (hK:0≤K):
    0≤massP K ∧ 2≤massM K ∧ -(1/4:ℝ)<massP K ∧ -(1/4:ℝ)<massM K:=by
  obtain ⟨P,M⟩:=effective_masses hK
  have n:0≤massP K:=by rw [P];positivity
  have q:=pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) (show (2:ℝ)≤t K+1 by linarith [t_ge_one hK]) 2
  have m:2≤massM K:=by rw [M];linarith
  exact ⟨n,m,by linarith,by linarith⟩

theorem dimensions_real {K:ℝ} (hK:0≤K):
    1≤dimP K ∧ 2≤dimM K ∧ dimP K*(dimP K-1)=massP K ∧ dimM K*(dimM K-1)=massM K:=by
  obtain ⟨p,m,_,_⟩:=no_BF_violation hK
  have P:(νP K)^2=1/4+massP K:=Real.sq_sqrt (by linarith)
  have M:(νM K)^2=1/4+massM K:=Real.sq_sqrt (by linarith)
  have nP:0≤νP K:=Real.sqrt_nonneg _
  have nM:0≤νM K:=Real.sqrt_nonneg _
  have p0:1/2≤νP K:=by nlinarith
  have m0:3/2≤νM K:=by nlinarith
  unfold dimP dimM
  exact ⟨by linarith,by linarith,by nlinarith,by nlinarith⟩

theorem zero_momentum :massP 0=0 ∧ massM 0=2 ∧ dimP 0=1 ∧ dimM 0=2:=by
  obtain ⟨P,M⟩:=effective_masses (show (0:ℝ)≤0 by rfl)
  have z:t 0=1:=by norm_num [t]
  rw [z] at P M
  norm_num at P M
  exact ⟨P,M,by unfold dimP νP;rw [P];norm_num,by unfold dimM νM;rw [M];norm_num⟩

lemma displacement {K:ℝ} (hK:0≤K):t K-1=K/(3*(t K+1)):=by
  have d:3*(t K+1)≠0:=by nlinarith [t_ge_one hK]
  apply (eq_div_iff d).mpr
  nlinarith [t_sq hK]

theorem massP_quartic {K:ℝ} (hK:0≤K):massP K=K^2/(18*(t K+1)^2):=by
  rw [(effective_masses hK).1,displacement hK]
  have n:t K+1≠0:=by linarith [t_ge_one hK]
  field_simp [n] <;>ring

theorem dimP_exact_lift {K:ℝ} (hK:0≤K):
    dimP K-1=K^2/(18*(t K+1)^2*(νP K+1/2)):=by
  have p:= (no_BF_violation hK).1
  have q:(νP K)^2=1/4+massP K:=Real.sq_sqrt (by linarith)
  have d:νP K+1/2≠0:=by have z:0≤νP K:=Real.sqrt_nonneg _;linarith
  have B:(dimP K-1)*(νP K+1/2)=massP K:=by unfold dimP;nlinarith
  have t0:t K+1≠0:=by linarith [t_ge_one hK]
  rw [massP_quartic hK] at B
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 t0)) d)).mpr
  field_simp [t0] at B
  nlinarith [B]

theorem dimM_exact_lift {K:ℝ} (hK:0≤K):
    dimM K-2=K*(t K+3)/(6*(t K+1)*(νM K+3/2)):=by
  have m:2≤massM K:=(no_BF_violation hK).2.1
  have q:(νM K)^2=1/4+massM K:=Real.sq_sqrt (by linarith)
  have d:νM K+3/2≠0:=by have z:0≤νM K:=Real.sqrt_nonneg _;linarith
  have t0:t K+1≠0:=by linarith [t_ge_one hK]
  have B:(dimM K-2)*(νM K+3/2)=massM K-2:=by unfold dimM;nlinarith
  have A:massM K-2=(t K-1)*(t K+3)/2:=by rw [(effective_masses hK).2];ring
  rw [A,displacement hK] at B
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) t0) d)).mpr
  field_simp [t0] at B
  nlinarith only [B]

/-- Unit inverse-radius momentum K=k²/h². The small-k lift in the
shear branch has coefficient 1/72 in K², i.e. order k⁴. -/
theorem shear_quartic_limit:Tendsto (fun K:ℝ=>(dimP K-1)/K^2) (𝓝[>](0:ℝ)) (𝓝 (1/72)):=by

  have t0:t 0=1:=by norm_num [t]
  have n0:νP 0=1/2:=by unfold νP;rw [zero_momentum.1];norm_num
  have C:Continuous (fun K=>18*(t K+1)^2*(νP K+1/2)):=by unfold t νP massP V rootP c0;fun_prop
  have v:18*(t 0+1)^2*(νP 0+1/2)=72:=by rw [t0,n0];norm_num
  have A:=C.continuousAt.inv₀ (a:=0) (show (18*(t 0+1)^2*(νP 0+1/2))≠0 by rw [v];norm_num)
  have B:Tendsto (fun K:ℝ=>(18*(t K+1)^2*(νP K+1/2))⁻¹) (𝓝[>](0:ℝ)) (𝓝 (1/72)):=by
    have Q:=A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    change Tendsto (fun K:ℝ=>(18*(t K+1)^2*(νP K+1/2))⁻¹) _ (𝓝 ((18*(t 0+1)^2*(νP 0+1/2))⁻¹)) at Q
    rw [v] at Q;simpa only [one_div] using Q
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin] with K (hK:0<K)
  rw [dimP_exact_lift hK.le]
  field_simp [hK.ne']

theorem photon_quadratic_limit:Tendsto (fun K:ℝ=>(dimM K-2)/K) (𝓝[>](0:ℝ)) (𝓝 (1/9)):=by
  have t0:t 0=1:=by norm_num [t]
  have n0:νM 0=3/2:=by unfold νM;rw [zero_momentum.2.1];norm_num
  have N:Continuous (fun K=>t K+3):=by unfold t;fun_prop
  have C:Continuous (fun K=>6*(t K+1)*(νM K+3/2)):=by unfold t νM massM V rootM c0;fun_prop
  have v:6*(t 0+1)*(νM 0+3/2)=36:=by rw [t0,n0];norm_num
  have A:=N.continuousAt.div (a:=0) C.continuousAt (show (6*(t 0+1)*(νM 0+3/2))≠0 by rw [v];norm_num)
  have B:Tendsto (fun K:ℝ=>(t K+3)/(6*(t K+1)*(νM K+3/2))) (𝓝[>](0:ℝ)) (𝓝 (1/9)):=by
    have Q:=A.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    change Tendsto (fun K:ℝ=>(t K+3)/(6*(t K+1)*(νM K+3/2))) _ (𝓝 ((t 0+3)/(6*(t 0+1)*(νM 0+3/2)))) at Q
    rw [v,t0] at Q;norm_num at Q ⊢;exact Q
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin] with K (hK:0<K)
  rw [dimM_exact_lift hK.le]
  field_simp [hK.ne']

end AdS4CFT3.Planar.Hydro.FiniteKStability
