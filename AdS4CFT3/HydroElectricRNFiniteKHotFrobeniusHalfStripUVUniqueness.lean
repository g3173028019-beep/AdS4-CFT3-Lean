import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripGlobal
/-!
# Noncancellation of a genuine physical Robin pole

The UV is an ordinary, nonsingular endpoint of the exact polar
ODE. A regular polar solution with zero UV value and Robin
source necessarily has zero value and derivative there. Actual
linear Cauchy uniqueness then gives the zero field all the way
to the horizon. This excludes cancellation in the meromorphic
response at every true incoming root with nonzero normalized
Darboux horizon amplitude.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar ComponentCompat HotDarboux

def polarOrdinaryPairMap (a K c:ℝ) (s:ℂ) (u:ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)+
    ((f a u:ℂ)⁻¹*(potential a K c u:ℂ)) •
      (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)+
    ((f a u:ℂ)⁻¹*(2*s-(fp a u:ℂ))) •
      (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)

lemma ordinary_polar_potential_continuous {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c):
    ContinuousOn (fun u:ℝ=>(potential a K c u:ℂ)) (Ico 0 1):=by
  intro u U
  have N:=denom_positive ha hot.le K0 Rt (Ico_subset_Icc_self U)
  exact (potential_differentiable (a:=a) (N.1.trans_le N.2).ne').ofReal_comp.continuousAt.continuousWithinAt

lemma polar_pair_map_continuous {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c) (s:ℂ):
    ContinuousOn (polarOrdinaryPairMap a K c s) (Ico 0 1):=by
  have N:∀u∈Ico (0:ℝ) 1,(f a u:ℂ)≠0:=
    fun u U=>ofReal_ne_zero.mpr (exterior_positive ha hot U).ne'
  have F:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) (Ico 0 1):=by unfold f;fun_prop
  have P:ContinuousOn (fun u:ℝ=>(fp a u:ℂ)) (Ico 0 1):=by unfold fp;fun_prop
  have Q:=ordinary_polar_potential_continuous ha hot K0 Rt
  have R:=F.inv₀ N
  unfold polarOrdinaryPairMap
  exact (continuousOn_const.add ((R.mul Q).smul continuousOn_const)).add
    ((R.mul (continuousOn_const.sub P)).smul continuousOn_const)

lemma polar_pair_accel {a K c:ℝ} (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):
    polarOrdinaryPairMap a K c s u (Y u,D u)=(D u,masterAccel a K c s Y D u):=by
  apply Prod.ext <;> simp [polarOrdinaryPairMap,masterAccel,div_eq_mul_inv] <;> ring

lemma polar_master_accel_UV_continuous {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} {Y D:ℝ→ℂ} (A:Regular a K c s Y D):
    ContinuousOn (masterAccel a K c s Y D) (Ico 0 1):=by
  have N:∀u∈Ico (0:ℝ) 1,(f a u:ℂ)≠0:=
    fun u U=>ofReal_ne_zero.mpr (exterior_positive ha hot U).ne'
  have F:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) (Ico 0 1):=by unfold f;fun_prop
  have P:ContinuousOn (fun u:ℝ=>(fp a u:ℂ)) (Ico 0 1):=by unfold fp;fun_prop
  have Q:=ordinary_polar_potential_continuous ha hot K0 Rt
  exact ((Q.mul (A.fieldC.mono Ico_subset_Icc_self)).sub
    ((P.sub continuousOn_const).mul (A.slopeC.mono Ico_subset_Icc_self))).div F N

lemma polar_pair_derivative_UV {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} {Y D:ℝ→ℂ} (A:Regular a K c s Y D) {u:ℝ} (U:u∈Ico 0 1):
    HasDerivWithinAt (fun x=>(Y x,D x)) (polarOrdinaryPairMap a K c s u (Y u,D u)) (Ici u) u:=by
  rw [polar_pair_accel]
  rcases eq_or_lt_of_le U.1 with E|E
  · rw [←E]
    have F:=boundary_derivative (A.fieldC.mono Ico_subset_Icc_self) (A.slopeC.mono Ico_subset_Icc_self)
      (fun x X=>(A.equation x X).choose_spec.1)
    have G:=boundary_derivative (A.slopeC.mono Ico_subset_Icc_self)
      (polar_master_accel_UV_continuous ha hot K0 Rt A) (fun x X=>masterAccel_actual ha hot A X)
    exact F.prodMk G
  · exact (((A.equation u ⟨E,U.2⟩).choose_spec.1).prodMk
      (masterAccel_actual ha hot A ⟨E,U.2⟩)).hasDerivWithinAt

theorem polar_ordinary_UV_zero {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} {Y D:ℝ→ℂ} (A:Regular a K c s Y D) (Y0:Y 0=0) (D0:D 0=0):
    ∀u∈Icc (0:ℝ) 1,Y u=0:=by
  have E:∀u∈Ico (0:ℝ) 1,Y u=0:=by
    intro u U
    let L:=polarOrdinaryPairMap a K c s
    have C:Icc 0 u⊆Ico (0:ℝ) 1:=fun x X=>⟨X.1,X.2.trans_lt U.2⟩
    obtain ⟨v,V,M⟩:=isCompact_Icc.exists_isMaxOn
      (show (Icc 0 u).Nonempty from ⟨0,le_rfl,U.1⟩)
      ((polar_pair_map_continuous ha hot K0 Rt s).mono C).norm
    let B:NNReal:=‖L v‖₊
    have Lip:∀x∈Ico (0:ℝ) u,LipschitzOnWith B (L x) (univ:Set (ℂ × ℂ)):=by
      intro x X
      apply lipschitzOnWith_iff_norm_sub_le.mpr
      intro p _ q _
      rw [←map_sub]
      exact ((L x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (M (Ico_subset_Icc_self X)) (norm_nonneg _))
    have H:EqOn (fun x=>(Y x,D x)) (fun _=>(0:ℂ × ℂ)) (Icc 0 u):=
      ODE_solution_unique_of_mem_Icc_right (v:=fun x p=>L x p) Lip
        ((A.fieldC.prodMk A.slopeC).mono (C.trans Ico_subset_Icc_self))
        (fun x X=>polar_pair_derivative_UV ha hot K0 Rt A (C (Ico_subset_Icc_self X)))
        (fun _ _=>mem_univ _) continuousOn_const
        (fun x _=>by simpa using (hasDerivAt_const x (0:ℂ × ℂ)).hasDerivWithinAt)
        (fun _ _=>mem_univ _) (by simp [Y0,D0])
    exact congrArg Prod.fst (H ⟨U.1,le_rfl⟩)
  exact incoming_closed_eq A.fieldC continuousOn_const (fun u U=>E u ⟨U.1.le,U.2⟩)

theorem incoming_global_value_at_root {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {s:ℂ} (S:s∈incomingOpenHalfStrip a)
    (Z:incomingGlobalPolarSource a K c ha.le hot s=0)
    (N:(b K c:ℂ)+s≠0):
    incomingGlobalPolarValue a K c ha.le hot s≠0:=by
  obtain ⟨R,H,V,U⟩:=actual_incoming_global_polar ha hot K0 Rt S
  intro E
  have T:=V.trans E
  have D0:=U.trans Z
  unfold robin at D0
  rw [T,mul_zero,add_zero] at D0
  have Q:=polar_ordinary_UV_zero ha.le hot K0 Rt R T D0 (1:ℝ) (by norm_num)
  exact N (H.symm.trans Q)

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
