import AdS4CFT3.ThermalHairPolarFiniteBielecki

/-!
# Actual finite-radius transfer of the full coupled frequency pencil

Every compact, nonsingular radial interval admits a common analytic
solution family in the path norm. Choosing the auxiliary decay σ larger
than the *one center* coefficient norm removes any short-interval
restriction, and the exponential reweighting is undone exactly in the
propagated ODE. This does not by itself take a conformal boundary limit.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Filter Set Frequency
open scoped Topology ContDiff

variable {a b : ℝ}

def act (A : Coeff a b) (u : Traj a b) : Traj a b :=
  ⟨fun x=>A x (u x),A.continuous.clm_apply u.continuous⟩

theorem act_bound (A : Coeff a b) (u : Traj a b) : ‖act A u‖≤‖A‖*‖u‖ := by
  apply (ContinuousMap.norm_le (act A u) (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
  intro x;exact ((A x).le_opNorm _).trans
    (mul_le_mul (A.norm_coe_le_norm x) (u.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

def times (A : Coeff a b) : Op (Traj a b) :=
  (show Traj a b→ₗ[ℂ]Traj a b from
    { toFun:=act A,map_add':=fun u v=>ContinuousMap.ext (fun x=>(A x).map_add ..),
      map_smul':=fun c u=>ContinuousMap.ext (fun x=>(A x).map_smul ..) }).mkContinuous ‖A‖ (act_bound A)

theorem times_bound (A : Coeff a b) : ‖times A‖≤‖A‖ :=
  (times A).opNorm_le_bound (norm_nonneg A) (act_bound A)

def multiplyMatrixLinear : Coeff a b→ₗ[ℂ]Op (Traj a b) where
  toFun:=times
  map_add' A B:=by ext x r i;rfl
  map_smul' c A:=by ext x r i;rfl

theorem multiplyMatrixLinear_bound (A : Coeff a b) : ‖multiplyMatrixLinear A‖≤1*‖A‖:=by rw [one_mul];exact times_bound A

def expMatrix (σ : ℝ) : Coeff a b :=
  ⟨fun r=>(Real.exp (σ*(r:ℝ)):ℂ) • (1:Mat),
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))).smul continuous_const⟩

def freeState (σ : ℝ) : V→L[ℂ]Traj a b :=
  (times (expMatrix (-σ))).comp (ContinuousLinearMap.const ℂ (Icc a b))

def restored (σ : ℝ) : Op (Traj a b) := times (expMatrix σ)

theorem exp_action (σ : ℝ) (u : Traj a b) (x : Icc a b) :
    restored σ u x=(Real.exp (σ*(x:ℝ)):ℂ) • u x := rfl

theorem restore_free (σ : ℝ) (v : V) :
    restored σ (freeState (a:=a) (b:=b) σ v)=ContinuousMap.const _ v := by
  ext x i
  change (((Real.exp (σ*(x:ℝ)):ℂ) • ((Real.exp (-σ*(x:ℝ)):ℂ) • v)) i)=v i
  rw [smul_smul,neg_mul,Real.exp_neg,Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),one_smul]

def integralTeam (ab : a≤b) {σ : ℝ} (sp : 0<σ) (M : ℂ→Coeff a b) (z : ℂ) : Op (Traj a b) :=
  (dampIntegral ab sp).comp (times (M z))

theorem small_center (ab : a≤b) {σ : ℝ} (sp : 0<σ) (M : ℂ→Coeff a b) (z₀ : ℂ) (h : ‖M z₀‖<σ) :
    ‖integralTeam ab sp M z₀‖<1 := by
  apply ((dampIntegral ab sp).opNorm_comp_le (times (M z₀))).trans_lt
  apply (mul_le_mul (dampIntegral_norm ab sp) (times_bound _) (norm_nonneg _) (inv_nonneg.mpr sp.le)).trans_lt
  rwa [inv_mul_lt_iff₀ sp,mul_one]

theorem integralTeam_analytic (ab : a≤b) {σ : ℝ} (sp : 0<σ) {M : ℂ→Coeff a b} {z₀ : ℂ} (m : AnalyticAt ℂ (fun z=>times (M z)) z₀) :
    AnalyticAt ℂ (integralTeam ab sp M) z₀ := by
  exact (contDiffAt_const.clm_comp m.contDiffAt).analyticAt

theorem restored_jet (ab : a≤b) {σ : ℝ} (sp : 0<σ) {M : Coeff a b} {v : V} {u : Traj a b}
    (eq : u=freeState σ v+dampIntegral ab sp (times M u)) :
    let W:=restored σ u
    W ⟨a,⟨le_rfl,ab⟩⟩=v ∧ ∀ r : ℝ,∀e : r∈Ioo a b,
      HasDerivAt (extRad ab W) (M ⟨r,Ioo_subset_Icc_self e⟩ (W ⟨r,Ioo_subset_Icc_self e⟩)) r := by
  let f:=times M u
  have E:restored σ u=ContinuousMap.const _ v+restored σ (dampIntegral ab sp f):=by
    calc restored σ u=restored σ (freeState σ v+dampIntegral ab sp f):=congrArg _ eq
         _= _ :=by rw [map_add,restore_free]
  constructor
  · rw [E];change v+(Real.exp (σ*a):ℂ) • ((Real.exp (-σ*a):ℂ) • ∫t in a..a,multExp σ (extRad ab f) t)=v
    simp
  · intro r er
    have J:=physical_primitive_jet ab sp f er
    have L:(fun t=>extRad ab (restored σ u) t)=ᶠ[𝓝 r] fun t=>v+weightedValue ab σ (dampIntegral ab sp f) t:=by
      filter_upwards [Ioo_mem_nhds er.1 er.2] with t h
      rw [E,extRad_at _ (Ioo_subset_Icc_self h)]
      change v+(Real.exp (σ*t):ℂ) • _=v+(Real.exp (σ*t):ℂ) • extRad ab _ t
      rw [extRad_at _ (Ioo_subset_Icc_self h)];rfl
    apply ((J.const_add v).congr_of_eventuallyEq L).congr_deriv
    change (Real.exp (σ*r):ℂ) • extRad ab f r=(M _) ((Real.exp (σ*r):ℂ) • _)
    rw [extRad_at _ (Ioo_subset_Icc_self er),map_smul];rfl

theorem finite_exterior_germ {z₀ : ℂ} (ab : a≤b) {M : ℂ→Coeff a b} {v : ℂ→V}
    (m : AnalyticAt ℂ (fun z=>times (M z)) z₀) (p : AnalyticAt ℂ v z₀) :
    ∃ W : ℂ→Traj a b,AnalyticAt ℂ W z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      W z ⟨a,⟨le_rfl,ab⟩⟩=v z ∧ ∀r : ℝ,∀e : r∈Ioo a b,
        HasDerivAt (extRad ab (W z)) (M z ⟨r,Ioo_subset_Icc_self e⟩ (W z ⟨r,Ioo_subset_Icc_self e⟩)) r := by
  let σ:=‖M z₀‖+1
  have sp:0<σ:=by dsimp [σ];positivity
  let T:=integralTeam ab sp M;let g:=fun z=>freeState (a:=a) (b:=b) σ (v z)
  have t:AnalyticAt ℂ T z₀:=integralTeam_analytic ab sp m
  have force:AnalyticAt ℂ g z₀:=((freeState σ).analyticAt _).comp p
  have sm:‖T z₀‖<1:=small_center ab sp M z₀ (lt_add_one _)
  have au:=analytic_selected t force (IsUnit.one_sub_of_norm_lt_one sm)
  refine ⟨fun z=>restored σ (selected T g z),((restored σ).analyticAt _).comp au,?_⟩
  filter_upwards [center_bound_window t sm] with z h
  exact restored_jet ab sp (resolves_equation h (g z))

#print axioms finite_exterior_germ
#print axioms restored_jet
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
