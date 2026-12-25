import AdS4CFT3.ThermalHairPolarFiniteTransfer

/-!
# Identifying the analytic finite transfer with any pre-existing exterior wave

The genuine Cauchy trajectory need not be selected by our weighted
integral construction. Its classical derivative and initial value imply
the same bounded fixed-point equation, hence uniqueness and analytic
dependence even for a family constructed separately at each frequency.
The differentiability premises are purely in radius.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Set Filter Complex MeasureTheory Frequency
open scoped Topology Interval

variable {a b : ℝ}

structure RadialSolution (ab : a≤b) (M : Coeff a b) (v : V) (P : Traj a b) : Prop where
  initial : P ⟨a,⟨le_rfl,ab⟩⟩=v
  radial : ∀ r : ℝ,∀e : r∈Ioo a b,HasDerivAt (extRad ab P) (M ⟨r,Ioo_subset_Icc_self e⟩ (P ⟨r,Ioo_subset_Icc_self e⟩)) r

theorem RadialSolution.volterra {ab : a≤b} {M : Coeff a b} {v : V} {P : Traj a b}
    (W : RadialSolution ab M v P) (x : Icc a b) :
    P x=v+∫t in a..(x:ℝ),extRad ab (act M P) t := by
  let f:=extRad ab P;let g:=extRad ab (act M P)
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a:=a) (b:=x.val) (f:=f) (f':=g)
    x.2.1 (extRad_cont ab P).continuousOn
    (fun r e=>(W.radial r ⟨e.1,e.2.trans_le x.2.2⟩).congr_deriv
      (extRad_at (h:=ab) (act M P) (show r∈Icc a b from ⟨e.1.le,e.2.le.trans x.2.2⟩)).symm)
    ((extRad_cont ab (act M P)).intervalIntegrable ..)
  change (∫t in a..(x:ℝ),extRad ab (act M P) t)=extRad ab P x-extRad ab P a at e
  rw [extRad_at P x.property,extRad_at P (show a∈Icc a b from ⟨le_rfl,ab⟩),W.initial] at e
  rw [e];abel

theorem gauge_inverse (σ : ℝ) (P : Traj a b) : restored σ (restored (-σ) P)=P := by
  ext x i
  change ((Real.exp (σ*(x:ℝ)):ℂ) • ((Real.exp (-σ*(x:ℝ)):ℂ) • P x)) i=P x i
  rw [smul_smul,neg_mul,Real.exp_neg,Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),one_smul]

theorem RadialSolution.gauged_fixed {ab : a≤b} {M : Coeff a b} {v : V} {P : Traj a b}
    (W : RadialSolution ab M v P) {σ : ℝ} (sp : 0<σ) :
    restored (-σ) P=freeState σ v+dampIntegral ab sp (times M (restored (-σ) P)) := by
  ext x i
  let F:=times M (restored (-σ) P)
  have eq (t : ℝ) (et : t∈uIcc a (x:ℝ)) :
      multExp σ (extRad ab F) t=extRad ab (act M P) t:=by
    rw [uIcc_of_le x.2.1] at et
    let e : t∈Icc a b:=⟨et.1,et.2.trans x.2.2⟩
    dsimp [multExp];rw [extRad_at F e,extRad_at _ e]
    change (Real.exp (σ*t):ℂ) • M ⟨t,e⟩ ((Real.exp (-σ*t):ℂ) • P ⟨t,e⟩)=M ⟨t,e⟩ (P ⟨t,e⟩)
    rw [map_smul,smul_smul,neg_mul,Real.exp_neg,Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),one_smul]
  have j:=intervalIntegral.integral_congr (μ:=volume) (fun t e=>eq t e)
  change ((Real.exp (-σ*(x:ℝ)):ℂ) • P x) i=
    ((Real.exp (-σ*(x:ℝ)):ℂ) • v) i+((Real.exp (-σ*(x:ℝ)):ℂ) • (∫t in a..(x:ℝ),multExp σ (extRad ab F) t)) i
  rw [j,W.volterra x,smul_add];rfl

theorem RadialSolution.unique {ab : a≤b} {M : Coeff a b} {v : V} {P Q : Traj a b}
    (p : RadialSolution ab M v P) (q : RadialSolution ab M v Q) : P=Q := by
  let σ:=‖M‖+1
  have sp:0<σ:=by dsimp [σ];positivity
  let T:=integralTeam ab sp (fun _=>M) 0
  have h:IsUnit (1-T):=IsUnit.one_sub_of_norm_lt_one (small_center ab sp (fun _=>M) 0 (lt_add_one _))
  have fp:restored (-σ) P=freeState σ v+T (restored (-σ) P):=p.gauged_fixed sp
  have fq:restored (-σ) Q=freeState σ v+T (restored (-σ) Q):=q.gauged_fixed sp
  have eq:restored (-σ) P=restored (-σ) Q:=(no_other_fixed h fp).trans (no_other_fixed h fq).symm
  exact (gauge_inverse σ P).symm.trans ((congrArg (restored σ) eq).trans (gauge_inverse σ Q))

theorem true_family_analytic {ab : a≤b} {M : ℂ→Coeff a b} {v : ℂ→V} {z₀ : ℂ} {P : ℂ→Traj a b}
    (m : AnalyticAt ℂ (fun z=>times (M z)) z₀) (u : AnalyticAt ℂ v z₀) (p : ∀ᶠ z in 𝓝 z₀,RadialSolution ab (M z) (v z) (P z)) :
    AnalyticAt ℂ P z₀ := by
  obtain ⟨W,h,ODE⟩:=finite_exterior_germ ab m u
  apply h.congr;filter_upwards [p,ODE] with z s t
  exact (s.unique ⟨t.1,t.2⟩).symm

#print axioms RadialSolution.unique
#print axioms true_family_analytic
end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
