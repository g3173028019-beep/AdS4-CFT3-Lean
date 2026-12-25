import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusHalfStripBoundaryAnalytic
import Mathlib.Analysis.ODE.ExistUnique
/-!
# Chart independence from true radial Cauchy uniqueness

The enlarged local charts must be glued as actual physical solutions,
not merely as unrelated analytic functions. Their incoming series
agree on a genuine common radial interval. Ordinary exterior linear
IVP uniqueness propagates that equality to the entire open exterior,
and physical regular continuity fixes the UV and horizon traces.
-/
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def incomingPairMap (a K c : ℝ) (s : ℂ) (u : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)+
    ((f a u:ℂ)⁻¹*(V a K c u:ℂ)) •
      (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)+
    ((f a u:ℂ)⁻¹*(2*s-(fp a u:ℂ))) •
      (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)

lemma incoming_pair_map_continuous {a K c : ℝ} (ha:0≤a) (hot:a<3) (s:ℂ) :
    ContinuousOn (incomingPairMap a K c s) (Ioo 0 1) := by
  have N : ∀u∈Ioo (0:ℝ) 1,(f a u:ℂ)≠0 :=
    fun u U=>ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  unfold incomingPairMap
  have F:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) (Ioo 0 1):=by unfold f;fun_prop
  have P:ContinuousOn (fun u:ℝ=>(fp a u:ℂ)) (Ioo 0 1):=by unfold fp;fun_prop
  have Q:ContinuousOn (fun u:ℝ=>(V a K c u:ℂ)) (Ioo 0 1):=by unfold V;fun_prop
  have R:=F.inv₀ N
  exact (continuousOn_const.add ((R.mul Q).smul continuousOn_const)).add
    ((R.mul (continuousOn_const.sub P)).smul continuousOn_const)

lemma incoming_pair_differentiable {a K c : ℝ} (ha:0≤a) (hot:a<3)
    {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a K c s Y D) {u:ℝ} (U:u∈Ioo 0 1) :
    HasDerivAt (fun x=>(Y x,D x)) (incomingPairMap a K c s u (Y u,D u)) u := by
  obtain ⟨_,Yd,_,_⟩:=A.equation u U
  have DD:=slope_eq ha hot A U
  apply (Yd.prodMk DD).congr_deriv
  apply Prod.ext <;> simp [incomingPairMap,Complex.ofReal_inv] <;> ring

theorem incoming_regular_IVP_unique {a K c : ℝ} (ha:0≤a) (hot:a<3)
    {s:ℂ} {Y D X Q:ℝ→ℂ} (A:RegularEF a K c s Y D) (B:RegularEF a K c s X Q)
    {t:ℝ} (T:t∈Ioo 0 1) (H:Y t=X t) (J:D t=Q t):
    ∀u∈Ioo (0:ℝ) 1,Y u=X u ∧ D u=Q u := by
  intro u U
  let lo := min u t/2
  let hi := (1+max u t)/2
  have lo0:0<lo:=div_pos (lt_min U.1 T.1) (by norm_num)
  have hi1:hi<1:=by dsimp [hi];linarith [max_lt U.2 T.2]
  have A0:lo<u:=by dsimp [lo];linarith [min_le_left u t,U.1]
  have B0:lo<t:=by dsimp [lo];linarith [min_le_right u t,T.1]
  have A1:u<hi:=by dsimp [hi];linarith [le_max_left u t,U.2]
  have B1:t<hi:=by dsimp [hi];linarith [le_max_right u t,T.2]
  have C:Icc lo hi⊆Ioo (0:ℝ) 1:=fun x X=>⟨lo0.trans_le X.1,X.2.trans_lt hi1⟩
  let L:=incomingPairMap a K c s
  obtain ⟨v,V,M⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc lo hi).Nonempty from ⟨u,A0.le,A1.le⟩)
    ((incoming_pair_map_continuous (K:=K) (c:=c) ha hot s).mono C).norm
  let Lmax:NNReal:=‖L v‖₊
  have N:∀x∈Ioo lo hi,LipschitzOnWith Lmax (L x) (univ:Set (ℂ × ℂ)):=by
    intro x X
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro p _ q _
    rw [←map_sub]
    exact ((L x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (M (Ioo_subset_Icc_self X)) (norm_nonneg _))
  have E:(Y u,D u)=(X u,Q u):=ODE_solution_unique_of_mem_Ioo (v:=fun x p => L x p) N ⟨B0,B1⟩
    (fun x W=>⟨incoming_pair_differentiable ha hot A (C (Ioo_subset_Icc_self W)),mem_univ _⟩)
    (fun x W=>⟨incoming_pair_differentiable ha hot B (C (Ioo_subset_Icc_self W)),mem_univ _⟩)
    (Prod.ext H J) ⟨A0,A1⟩
  exact ⟨congrArg Prod.fst E,congrArg Prod.snd E⟩

lemma incoming_closed_eq {F G:ℝ→ℂ} (FC:ContinuousOn F (Icc 0 1))
    (GC:ContinuousOn G (Icc 0 1)) (E:EqOn F G (Ioo 0 1)):
    EqOn F G (Icc 0 1):=by
  intro u U
  rcases eq_or_lt_of_le U.1 with A|A
  · rw [←A]
    apply tendsto_nhds_unique (end_left FC)
    exact (end_left GC).congr' (by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
      exact (E X).symm)
  rcases eq_or_lt_of_le U.2 with B|B
  · rw [B]
    apply tendsto_nhds_unique (end_right FC)
    exact (end_right GC).congr' (by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
      exact (E X).symm)
  exact E ⟨A,B⟩

theorem incoming_chart_overlap {a K c:ℝ} {ha:0≤a} {hot:a<3}
    (A B:CrossingChart a ha hot) {s:ℂ}
    (P:s∈A.incomingDomain K c) (Q:s∈B.incomingDomain K c):
    EqOn (A.Y (K,c,s)) (B.Y (K,c,s)) (Icc 0 1) ∧
      EqOn (A.D (K,c,s)) (B.D (K,c,s)) (Icc 0 1):=by
  let t:=1-min A.r B.r/2
  have T:t∈Ioo (0:ℝ) 1:=by
    have M:=lt_min A.rpos B.rpos
    dsimp [t]
    exact ⟨by linarith [min_le_left A.r B.r,A.rlt],by linarith⟩
  have H:1-t≤A.r:=by
    dsimp [t];linarith [min_le_left A.r B.r,A.rpos]
  have J:1-t≤B.r:=by
    dsimp [t];linarith [min_le_right A.r B.r,B.rpos]
  have Y:A.Y (K,c,s) t=B.Y (K,c,s) t:=
    (A.Y_local (K,c,s) H).trans (B.Y_local (K,c,s) J).symm
  have D:A.D (K,c,s) t=B.D (K,c,s) t:=by
    unfold CrossingChart.D reverseSlope gluedHorizonSlope
    rw [joinRadial_eq_left H,joinRadial_eq_left J]
  have R:=(A.incoming_regular P).1
  have S:=(B.incoming_regular Q).1
  have X:=incoming_regular_IVP_unique ha hot R S T Y D
  exact ⟨incoming_closed_eq R.fieldC S.fieldC (fun x X0=>(X x X0).1),
    incoming_closed_eq R.slopeC S.slopeC (fun x X0=>(X x X0).2)⟩

theorem incoming_readouts_overlap {a K c:ℝ} {ha:0≤a} {hot:a<3}
    (A B:CrossingChart a ha hot) {s:ℂ}
    (P:s∈A.incomingDomain K c) (Q:s∈B.incomingDomain K c):
    A.source (K,c,s)=B.source (K,c,s) ∧ A.canon (K,c,s)=B.canon (K,c,s):=by
  obtain ⟨Y,D⟩:=incoming_chart_overlap A B P Q
  have Z:(0:ℝ)∈Icc 0 1:=by norm_num
  have E:=(A.incoming_regular P).2.2
  have F:=(B.incoming_regular Q).2.2
  refine ⟨E.1.symm.trans ((Y Z).trans F.1),?_⟩
  rw [←E.2,←F.2]
  unfold canonical
  rw [Y Z,D Z]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
