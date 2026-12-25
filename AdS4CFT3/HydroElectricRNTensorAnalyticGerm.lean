import AdS4CFT3.HydroElectricRNTensorSlopeOperator
import AdS4CFT3.HorizonRNJointGreen
/-! # Source-normalized ingoing tensor germ and its controlled quadratic jet
The slope equation is solved as a genuine complex Banach-space resolvent
near ℓ=0. There is one continuous subtracted slope in its explicit
contraction disk. Its quadratic approximation has a uniform cubic error.
-/
noncomputable section
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Germ
open Kernel
abbrev EndX:=X→L[ℂ]X

def S {a:ℝ} (hot:a<3) (l:ℂ):EndX:=1-l • op hot
def slope {a:ℝ} (hot:a<3) (l:ℂ):X:=(Ring.inverse (S hot l)) (l • seed hot)

private theorem neumann {Z:Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {A:Z→L[ℂ]Z} (p:‖A‖<1):IsUnit (1-A):=isUnit_one_sub_of_norm_lt_one (R:=Z→L[ℂ]Z) p

private theorem inverse_analytic {Z:Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {A:Z→L[ℂ]Z} (p:IsUnit A):AnalyticAt ℂ Ring.inverse A:=by
  obtain ⟨v,e⟩:=p;rw [←e];exact analyticAt_inverse (𝕜:=ℂ) v

private theorem scaled_norm {Z:Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (l:ℂ) (A:Z→L[ℂ]Z):‖l • A‖≤‖l‖*‖A‖:=norm_smul_le l A

private theorem matrix_analytic {Z:Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A:Z→L[ℂ]Z) (l:ℂ):AnalyticAt ℂ (fun z:ℂ=>1-z • A) l:=
  analyticAt_const.fun_sub (analyticAt_id.fun_smul analyticAt_const)

theorem good {a:ℝ} (hot:a<3) {l:ℂ} (small:‖l‖*cost hot<1):IsUnit (S hot l) := by
  unfold S;apply neumann
  exact (scaled_norm l (op hot)).trans_lt ((mul_le_mul_of_nonneg_left (op_norm hot) (norm_nonneg _)).trans_lt small)

theorem germ_analytic {a:ℝ} (hot:a<3) {l:ℂ} (un:IsUnit (S hot l)):AnalyticAt ℂ (slope hot) l := by
  have s:AnalyticAt ℂ (S hot) l:=matrix_analytic (op hot) l
  exact Hor.RN.JointGreen.appA ((inverse_analytic un).comp s)
    (analyticAt_id.fun_smul analyticAt_const)

theorem fixed_slope {a:ℝ} (hot:a<3) {l:ℂ} (un:IsUnit (S hot l)) :
    slope hot l=l • seed hot+l • op hot (slope hot l) := by
  have E:S hot l (slope hot l)=l • seed hot:=by
    change (S hot l*Ring.inverse (S hot l)) (l • seed hot)=l • seed hot
    rw [Ring.mul_inverse_cancel _ un];rfl
  change slope hot l-l • op hot (slope hot l)=l • seed hot at E
  exact sub_eq_iff_eq_add.mp E

theorem unique_slope {a:ℝ} (hot:a<3) {l:ℂ} (un:IsUnit (S hot l)) (W:X)
    (eq:W=l • seed hot+l • op hot W):W=slope hot l := by
  have e:S hot l W=l • seed hot:=sub_eq_iff_eq_add.mpr eq
  unfold slope;rw [←e];change W=(Ring.inverse (S hot l)*S hot l) W
  rw [Ring.inverse_mul_cancel _ un];rfl

theorem slope_bound {a:ℝ} (hot:a<3) {l:ℂ} (small:‖l‖*cost hot≤1/2) :
    ‖slope hot l‖≤2*‖l‖*‖seed hot‖ := by
  have F:=fixed_slope hot (good hot (small.trans_lt (by norm_num)))
  have e:=le_trans (le_of_eq (congrArg norm F)) (norm_add_le ..)
  rw [norm_smul,norm_smul] at e
  have B:‖op hot (slope hot l)‖≤cost hot*‖slope hot l‖:=(op hot).le_opNorm _|>.trans
    (mul_le_mul_of_nonneg_right (op_norm hot) (norm_nonneg _))
  linarith only [e,mul_le_mul_of_nonneg_left B (norm_nonneg l),mul_le_mul_of_nonneg_right small (norm_nonneg (slope hot l))]

theorem quadratic_jet {a:ℝ} (hot:a<3) {l:ℂ} (un:IsUnit (S hot l)) :
    slope hot l-(l • seed hot+l^2 • op hot (seed hot))=l^2 • op hot (op hot (slope hot l)) := by
  have F:=fixed_slope hot un
  have E:op hot (slope hot l)=l • op hot (seed hot)+l • op hot (op hot (slope hot l)):=by
    calc _=op hot (l • seed hot+l • op hot (slope hot l)):=congrArg (op hot) F
         _=_:=by rw [map_add,map_smul,map_smul]
  ext u
  have f:(slope hot l) u=l*(seed hot u)+l*(op hot (slope hot l)) u:=congrArg (fun Q:X=>Q u) F
  have e:(op hot (slope hot l)) u=l*(op hot (seed hot)) u+l*(op hot (op hot (slope hot l))) u:=congrArg (fun Q:X=>Q u) E
  change (slope hot l) u-(l*seed hot u+l^2*(op hot (seed hot)) u)=l^2*(op hot (op hot (slope hot l))) u
  rw [f,e];ring

theorem uniform_cubic {a:ℝ} (hot:a<3) {l:ℂ} (small:‖l‖*cost hot≤1/2) :
    ‖slope hot l-(l • seed hot+l^2 • op hot (seed hot))‖≤
      2*‖seed hot‖*(cost hot)^2*‖l‖^3 := by
  rw [quadratic_jet hot (good hot (small.trans_lt (by norm_num))),norm_smul,norm_pow]
  have one (V:X):‖op hot V‖≤cost hot*‖V‖:=(op hot).le_opNorm _|>.trans
    (mul_le_mul_of_nonneg_right (op_norm hot) (norm_nonneg _))
  have c:0≤cost hot:=by unfold cost;positivity
  calc _≤‖l‖^2*(cost hot*(cost hot*(2*‖l‖*‖seed hot‖))):=by
          gcongr
          exact (one _).trans (mul_le_mul_of_nonneg_left ((one _).trans
            (mul_le_mul_of_nonneg_left (slope_bound hot small) c)) c)
       _=_:=by ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Germ
