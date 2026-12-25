import AdS4CFT3.TwistedABJMActualSplitPairedCoercivity
import AdS4CFT3.TwistedABJMActualSplitNaturalSelfWall
import Mathlib.Topology.Sion
/-! # Genuine split paired saddle with cutoff independent radial bound

The radial compact box removes common real translation via sum x_i=0.
The angular box fixes mean δ=−d, forced by the physical total phase,
not odd reflection. True triangular capacities and Jensen's exact upper
bound yield a strict radial interior at a Sion saddle. Cutoffs can be
chosen with arbitrarily strong self forces while keeping the real matter
at the two compact interior comparison angles uniformly bounded.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Metric
variable {N k:ℕ}

def actualSplitMeanSet(N:ℕ)(m:ℝ):Set (ActualPairedRealPoint N):=
  {x|∑i:Fin N,x i=m}

def actualSplitRadialBox(N:ℕ)(R:ℝ):Set (ActualPairedRealPoint N):=
  closedBall 0 R∩actualSplitMeanSet N 0

def actualSplitAngleBox(N:ℕ)(d L U:ℝ):Set (ActualPairedRealPoint N):=
  Set.pi Set.univ (fun _:Fin N=>Icc L U)∩actualSplitMeanSet N (-(N:ℝ)*d)

theorem actual_split_mean_closed(N:ℕ)(m:ℝ):IsClosed (actualSplitMeanSet N m):=
  isClosed_eq (continuous_finsetSum _ (fun i _=>continuous_apply i)) continuous_const

theorem actual_split_mean_convex(N:ℕ)(m:ℝ):Convex ℝ (actualSplitMeanSet N m):=by
  intro x X y Y a b _ _ H
  change ∑i:Fin N,(a • x+b • y) i=m
  change ∑i:Fin N,x i=m at X
  change ∑i:Fin N,y i=m at Y
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum,X,Y,←add_mul,H,one_mul]

theorem actual_split_radial_box_mem(R:ℝ)(x:ActualPairedRealPoint N):
    x∈actualSplitRadialBox N R↔‖x‖≤R∧∑i:Fin N,x i=0:=by
  simp [actualSplitRadialBox,actualSplitMeanSet,Metric.mem_closedBall,dist_zero_right]

theorem actual_split_angle_box_mem(d L U:ℝ)(δ:ActualPairedRealPoint N):
    δ∈actualSplitAngleBox N d L U↔(∀i,L≤δ i∧δ i≤U)∧∑i:Fin N,δ i= -(N:ℝ)*d:=by
  constructor
  · rintro ⟨T,M⟩
    exact ⟨fun i=>T i (mem_univ i),M⟩
  · rintro ⟨T,M⟩
    exact ⟨fun i _=>T i,M⟩

theorem actual_split_radial_compact(N:ℕ)(R:ℝ):IsCompact (actualSplitRadialBox N R):=
  (isCompact_closedBall (0:ActualPairedRealPoint N) R).inter_right (actual_split_mean_closed N 0)

theorem actual_split_radial_convex(N:ℕ)(R:ℝ):Convex ℝ (actualSplitRadialBox N R):=
  (convex_closedBall _ _).inter (actual_split_mean_convex N 0)

theorem actual_split_angle_compact(N:ℕ)(d L U:ℝ):IsCompact (actualSplitAngleBox N d L U):=
  (isCompact_univ_pi (fun _=>isCompact_Icc)).inter_right (actual_split_mean_closed N _)

theorem actual_split_angle_convex(N:ℕ)(d L U:ℝ):Convex ℝ (actualSplitAngleBox N d L U):=
  (convex_pi (fun _ _=>convex_Icc L U)).inter (actual_split_mean_convex N _)

theorem actual_split_angle_box_allowed(A B d L U:ℝ)(L0:-B<L)(U0:U<A):
    actualSplitAngleBox N d L U⊆actualSplitPairedAllowed N A B:=by
  intro δ DD i
  have H:=((actual_split_angle_box_mem d L U δ).mp DD).1 i
  exact ⟨L0.trans_le H.1,H.2.trans_lt U0⟩

theorem actual_split_real_row_comparison_bound(A B d R:ℝ)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(R0:0≤R):
    ∃M:ℝ,0≤M∧∀t,|t|≤2*R→
      -M≤actualSplitRealMatter A B t ((-B-d)/2)∧actualSplitRealMatter A B t ((A-d)/2)≤M:=by
  have L:(-B-d)/2∈actualSplitAllowedAngles A B:=⟨by linarith [D.1],by linarith [D.1,D.2]⟩
  have U:(A-d)/2∈actualSplitAllowedAngles A B:=⟨by linarith [D.1,D.2],by linarith [D.2]⟩
  have C1:Continuous (fun t=>actualSplitRealMatter A B t ((-B-d)/2)):=
    Complex.continuous_re.comp (actual_split_joint_matter_allowed_horizontal_continuous A B P L)
  have C2:Continuous (fun t=>actualSplitRealMatter A B t ((A-d)/2)):=
    Complex.continuous_re.comp (actual_split_joint_matter_allowed_horizontal_continuous A B P U)
  obtain ⟨t1,T1,H1⟩:=(isCompact_Icc (a:= -2*R) (b:=2*R)).exists_isMinOn
    ⟨0,by constructor <;>linarith⟩ C1.continuousOn
  obtain ⟨t2,T2,H2⟩:=(isCompact_Icc (a:= -2*R) (b:=2*R)).exists_isMaxOn
    ⟨0,by constructor <;>linarith⟩ C2.continuousOn
  let M:=max |actualSplitRealMatter A B t1 ((-B-d)/2)| |actualSplitRealMatter A B t2 ((A-d)/2)|
  refine ⟨M,(abs_nonneg _).trans (le_max_left _ _),fun t T=>?_⟩
  have TT:t∈Icc (-2*R) (2*R):=⟨by linarith [(abs_le.mp T).1],(abs_le.mp T).2⟩
  have H:=H1 TT
  have J:=H2 TT
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans H),
    J.trans ((le_abs_self _).trans (le_max_right _ _))⟩

structure ActualSplitControlledSaddle(N k:ℕ)(A B d:ℝ) where
  radialBox:ℝ
  lowerCut:ℝ
  upperCut:ℝ
  realBound:ℝ
  x:ActualPairedRealPoint N
  δ:ActualPairedRealPoint N
  radial_pos:0<radialBox
  lower_interior:-B<lowerCut
  lower_mean:lowerCut< -d
  upper_mean:-d<upperCut
  upper_interior:upperCut<A
  bound_nonneg:0≤realBound
  comparison:∀t,|t|≤2*radialBox→
    -realBound≤actualSplitRealMatter A B t ((-B-d)/2)∧
      actualSplitRealMatter A B t ((A-d)/2)≤realBound
  lower_wall:actualSplitRealMatter A B 0 lowerCut< -(2*(k:ℝ)*radialBox+2*(N:ℝ)*realBound)
  upper_wall:2*(k:ℝ)*radialBox+2*(N:ℝ)*realBound<actualSplitRealMatter A B 0 upperCut
  x_mem:x∈actualSplitRadialBox N radialBox
  δ_mem:δ∈actualSplitAngleBox N d lowerCut upperCut
  x_interior:‖x‖<radialBox
  saddle:IsSaddlePointOn (actualSplitRadialBox N radialBox) (actualSplitAngleBox N d lowerCut upperCut)
    (actualSplitPairedEnergy k A B d) x δ

set_option maxHeartbeats 650000 in
theorem actual_split_controlled_saddle_exists(A B d:ℝ)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(hk:0<k)(hN:0<N):
    Nonempty (ActualSplitControlledSaddle N k A B d):=by
  obtain ⟨mix,L,U,Trial⟩:=actual_split_paired_trial_exists (N:=N) A B d D hk hN
  let δ0:=actualSplitPairedTrialAngle (N:=N) k d mix
  let F:=actualSplitPairedEnergy (N:=N) k A B d
  let C:ℝ:=(N:ℝ)^2*actualSplitJointPairPotential A B 0 (-d)
  let H:ℝ:=8*(N:ℝ)^2+C-F 0 δ0
  let R:ℝ:=2*max H 0/mix+1
  have R0:0<R:=by unfold R;linarith [div_nonneg (show 0≤2*max H 0 by positivity) L.le]
  obtain ⟨M,M0,Comp⟩:=actual_split_real_row_comparison_bound A B d R P D R0.le
  let T:Finset ℝ:=insert (-d) (univ.image δ0)
  have T0:T.Nonempty:=⟨-d,by simp [T]⟩
  have Tinside(t:ℝ)(Ht:t∈T):t∈actualSplitAllowedAngles A B:=by
    change t∈insert (-d) ((univ:Finset (Fin N)).image δ0) at Ht
    rcases Finset.mem_insert.mp Ht with H|H
    · rw [H];exact D
    · obtain ⟨i,_,E⟩:=Finset.mem_image.mp H
      rw [←E];exact Trial i
  let cL:=T.min' T0
  let cU:=T.max' T0
  have cL0:-B<cL:=(Tinside _ (T.min'_mem T0)).1
  have cU0:cU<A:=(Tinside _ (T.max'_mem T0)).2
  obtain ⟨lo,loB,loIn,loWall⟩:=actual_split_natural_self_lower_unbounded A B P (-(2*(k:ℝ)*R+2*(N:ℝ)*M)) cL cL0
  obtain ⟨hi,hiB,hiIn,hiWall⟩:=actual_split_natural_self_upper_unbounded A B P (2*(k:ℝ)*R+2*(N:ℝ)*M) cU cU0
  let X:=actualSplitRadialBox N R
  let Y:=actualSplitAngleBox N d lo hi
  have X0:(0:ActualPairedRealPoint N)∈X:=(actual_split_radial_box_mem R 0).mpr ⟨by simpa using R0.le,by simp⟩
  have Tmem(t:ℝ)(Ht:t∈T):lo<t∧t<hi:=
    ⟨loB.trans_le (T.min'_le t Ht),(T.le_max' t Ht).trans_lt hiB⟩
  have Da:=Tmem (-d) (by simp [T])
  have Y0:δ0∈Y:=by
    apply (actual_split_angle_box_mem d lo hi δ0).mpr
    refine ⟨fun i=>?_,actual_split_paired_trial_sum k d mix⟩
    have HH:=Tmem (δ0 i) (by simp [T])
    exact ⟨HH.1.le,HH.2.le⟩
  have CX:=actual_split_radial_convex N R
  have CY:=actual_split_angle_convex N d lo hi
  have KX:=actual_split_radial_compact N R
  have KY:=actual_split_angle_compact N d lo hi
  have AY:Y⊆actualSplitPairedAllowed N A B:=actual_split_angle_box_allowed A B d lo hi loIn.1 hiIn.2
  have LY(y:ActualPairedRealPoint N)(Hy:y∈Y):
      LowerSemicontinuousOn (fun x=>F x y) X:=
    (actual_split_paired_energy_radial_continuous k A B d P y (AY Hy)).continuousOn.lowerSemicontinuousOn
  have QY(y:ActualPairedRealPoint N)(Hy:y∈Y):
      QuasiconvexOn ℝ X (fun x=>F x y):=
    ((actual_split_paired_energy_radial_convex k A B d P y (AY Hy)).subset (subset_univ _) CX).quasiconvexOn
  have LX(x:ActualPairedRealPoint N)(_Hx:x∈X):
      UpperSemicontinuousOn (F x) Y:=
    ((actual_split_paired_energy_angle_continuous k A B d P x).mono AY).upperSemicontinuousOn
  have QX(x:ActualPairedRealPoint N)(_Hx:x∈X):
      QuasiconcaveOn ℝ Y (F x):=
    ((actual_split_paired_energy_angle_concave k A B d P x).subset AY CY).quasiconcaveOn
  obtain ⟨x,XX,δ,DD,S⟩:=Sion.exists_isSaddlePointOn (f:=F) ⟨0,X0⟩ CX KX LY QY CY ⟨δ0,Y0⟩ KY LX QX
  have E:F x δ0≤C:=(S 0 X0 δ0 Y0).trans
    (actual_split_paired_zero_energy_bound A B d P hN δ (AY DD) ((actual_split_angle_box_mem d lo hi δ).mp DD).2)
  have Xmean:=((actual_split_radial_box_mem R x).mp XX).2
  have W:=actual_split_paired_trial_energy_coercive A B d P hk L (show mix≤1 by linarith) x Trial
  have V:=mul_le_mul_of_nonneg_left (actual_split_paired_mean_norm_variation hN x Xmean) (show 0≤mix/2 by positivity)
  have bound:‖x‖≤2*max H 0/mix:=by
    apply (le_div_iff₀ L).mpr
    change (mix/2)*actualPairedRadialVariation x-8*(N:ℝ)^2+F 0 δ0≤F x δ0 at W
    have HH:H≤max H 0:=le_max_left _ _
    dsimp [H] at HH
    nlinarith [E,W,V,HH]
  exact ⟨⟨R,lo,hi,M,x,δ,R0,loIn.1,Da.1,Da.2,hiIn.2,M0,Comp,loWall,hiWall,XX,DD,by unfold R;linarith,S⟩⟩

#print axioms actual_split_controlled_saddle_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
