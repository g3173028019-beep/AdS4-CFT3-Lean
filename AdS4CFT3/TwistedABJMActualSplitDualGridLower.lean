import AdS4CFT3.TwistedABJMActualSplitUniformCellLower
import AdS4CFT3.TwistedABJMActualSplitContinuumStrictGap
import AdS4CFT3.TwistedABJMActualSplitPhysicalMultiCellLower
import AdS4CFT3.TwistedABJMActualSplitPhysicalProfileGrid
import AdS4CFT3.TwistedABJMActualSplitContinuumVoltageLipschitz
/-! # Global discrete lower certificate on the actual split original saddle

Finite grid intervals cover the real physical continuum support.
Each interval receives one strictly trimmed physical Euler voltage.
The positive microscopic kernel retains its sharp population squared
coefficient uniformly in the occupied fraction. Outside the grid,
the actual trimmed Euler voltage gives the exact chemical-price lower
bound. All roots, including exterior roots, contribute to the price.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

def actualSplitScaledOriginalEnergy(θ:Fin 4→ℝ){N k:ℕ}(hN:0<N)
    (S:ActualSplitControlledSaddle N k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ)):ℝ:=
  actualSplitPhysicalRenorm k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
    (actualSplitAngleCenter θ) (actualSplitPhysicalRadialPoint hN S) S.δ/
      ((N:ℝ)*Real.sqrt (N:ℝ))

/-- Original shifted particle population in a physical half-open cell. -/
def actualSplitGridFiber {N M:ℕ}(D:Charges)(k:ℝ)(x:Fin N→ℝ)(c:Fin M):Finset (Fin N):=
  univ.filter fun i=>x i/Real.sqrt (N:ℝ)∈actualSplitRawGridCell D k c

def actualSplitGridMass {N M:ℕ}(D:Charges)(k:ℝ)(x:Fin N→ℝ)(c:Fin M):ℝ:=
  ((actualSplitGridFiber D k x c).card:ℝ)/(N:ℝ)

/-- The actual finite dual test used in the lower comparison. -/
def actualSplitGridTrial {N M:ℕ}(θ:Fin 4→ℝ)(k ε:ℝ)(x:Fin N→ℝ)(s:Fin M→ℝ)(i:Fin N):ℝ:=
  if h:∃c:Fin M,i∈actualSplitGridFiber (actualSplitOrderedCharges θ) k x c then
    actualSplitTrimmedNaturalVoltage θ k ε (s (Classical.choose h))
  else actualSplitTrimmedNaturalVoltage θ k ε (x i/Real.sqrt (N:ℝ))

def actualSplitGridDensityLoss {N M:ℕ}(θ:Fin 4→ℝ)(k ε:ℝ)(x:Fin N→ℝ)(s:Fin M→ℝ):ℝ:=
  let D:=actualSplitOrderedCharges θ
  let w:=actualSplitRawGridStep D k M
  (1-ε)*∑c:Fin M,w*actualSplitContinuumDensityGap D k (s c)
    (actualSplitGridMass D k x c/w)

def actualSplitGridCellEnergy {N M:ℕ}(θ:Fin 4→ℝ)(k ε:ℝ)(x:Fin N→ℝ)(s:Fin M→ℝ)(c:Fin M):ℝ:=
  let J:=actualSplitGridFiber (actualSplitOrderedCharges θ) k x c
  (∑i∈J,∑j∈J,actualSplitPhysicalKernel (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
    (actualSplitTrimmedNaturalVoltage θ k ε (s c)) (x i-x j))/((N:ℝ)*Real.sqrt (N:ℝ))

def actualSplitGridCellSlack {N M:ℕ}(θ:Fin 4→ℝ)(k ε η:ℝ)(x:Fin N→ℝ)(s:Fin M→ℝ)(c:Fin M):ℝ:=
  let D:=actualSplitOrderedCharges θ
  let w:=actualSplitRawGridStep D k M
  actualSplitGridCellEnergy θ k ε x s c+η-
    (actualSplitGridMass D k x c)^2*
      (bethePoly D ((1-ε)*actualSplitUncenteredVoltage D k (s c))/(2*Real.pi))/w

def actualSplitGridCrossLoss {N M:ℕ}(θ:Fin 4→ℝ)(k ε:ℝ)(x:Fin N→ℝ)(s:Fin M→ℝ):ℝ:=
  actualSplitPhysicalPairEnergy (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x
    (actualSplitGridTrial θ k ε x s)/((N:ℝ)*Real.sqrt (N:ℝ))-
    ∑c:Fin M,actualSplitGridCellEnergy θ k ε x s c

def actualSplitGridAngleLoss {N M k:ℕ}(θ:Fin 4→ℝ)(ε:ℝ)(x:Fin N→ℝ)(s:Fin M→ℝ)(δ:Fin N→ℝ):ℝ:=
  (actualSplitPhysicalRenorm k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
      (actualSplitAngleCenter θ) x δ-
    actualSplitPhysicalRenorm k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
      (actualSplitAngleCenter θ) x (actualSplitGridTrial θ k ε x s))/((N:ℝ)*Real.sqrt (N:ℝ))

theorem actual_split_actual_dual_grid_strict_lower(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    {M:ℕ}(hm:0<M)(s:Fin M→ℝ)
    (Sample:∀c,s c∈actualSplitRawGridCell (actualSplitOrderedCharges θ) k c)
    {ε η:ℝ}(E:ε∈Set.Ioo 0 1)(η0:0<η):
    let D:=actualSplitOrderedCharges θ
    let w:=actualSplitRawGridStep D k M
    ∀ᶠ n:ℕ in atTop,
      let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
      let G:=actualSplitGridDensityLoss θ k ε x s
      let L:=actualSplitGridCrossLoss θ k ε x s
      let A:=actualSplitGridAngleLoss (k:=k) θ ε x s (S n).δ
      let C:=actualSplitGridCellSlack θ k ε η x s
      0≤G ∧ 0≤L ∧ 0≤A ∧ (∀c,0≤C c) ∧
      (1-ε)*(actualSplitContinuumDualPrice D k-
        (∑c:Fin M,w*actualSplitContinuumDualPenalty D k (s c)))-
        (k:ℝ)/(2*Real.pi)*w*max D.a D.c-(M:ℝ)*η+
        G+L+A+(∑c:Fin M,C c)≤
        actualSplitScaledOriginalEnergy θ (Nat.succ_pos n) (S n):=by
  dsimp only
  let D:=actualSplitOrderedCharges θ
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  let w:=actualSplitRawGridStep D k M
  let l(c:Fin M):=actualSplitRawGridBase D k c
  let q:ℝ:=(k:ℝ)/(2*Real.pi)
  let B:=max D.a D.c
  let C:=actualSplitContinuumDualPrice D k
  let f:=actualSplitTrimmedNaturalVoltage θ k ε
  let v(t:ℝ):=(1-ε)*actualSplitUncenteredVoltage D k t
  let penalty:=actualSplitContinuumDualPenalty D k
  have K0:0<(k:ℝ):=by exact_mod_cast hk
  have ⟨H,O,BalD⟩:=actual_split_ordered_charges θ P Bal
  have Par:=actual_split_centered_parameters θ P Bal
  have w0:0<w:=actual_split_raw_grid_step_pos H O K0 hm
  have q0:0≤q:=by unfold q;positivity
  have B0:0≤B:=(H.1.le.trans (le_max_left _ _))
  have Ecl:ε∈Set.Icc 0 1:=⟨E.1.le,E.2.le⟩
  have Allowed(t:ℝ):f t∈actualSplitAllowedAngles a b:=actual_split_trimmed_natural_voltage_allowed θ P Bal K0 E t
  have AbsV(t:ℝ):|v t|≤B:=by
    have V:actualSplitUncenteredVoltage D k t∈Set.Icc (-D.c) D.a:=
      (actual_split_uncentered_profile_angle H K0 t).2
    have T:|actualSplitUncenteredVoltage D k t|≤B:=abs_le.mpr
      ⟨by linarith [V.1,le_max_right D.a D.c],V.2.trans (le_max_left _ _)⟩
    unfold v
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr E.2.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [E.1])).trans T
  have DV(t:ℝ):d+f t=v t:=by unfold f actualSplitTrimmedNaturalVoltage v;ring
  have Event(c:Fin M):∀ᶠ n:ℕ in atTop,∀(x:Fin (n+1)→ℝ)(J:Finset (Fin (n+1))),
      (∀i∈J,x i∈Set.Icc (Real.sqrt ((n+1:ℕ):ℝ)*l c) (Real.sqrt ((n+1:ℕ):ℝ)*(l c+w)))→
        ((J.card:ℝ)/((n+1:ℕ):ℝ))^2*(bethePoly D (v (s c))/(2*Real.pi))/w≤
          (∑i∈J,∑j∈J,actualSplitPhysicalKernel a b (f (s c)) (x i-x j))/
            (((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ))+η:=by
    have F:=actual_split_physical_cell_uniform_lower Par.1 (Allowed (s c))
      (show l c<l c+w by linarith) η0
    rw [←actual_split_centered_bethe_polynomial θ Bal (f (s c)),DV,
      show l c+w-l c=w by ring] at F
    exact F
  filter_upwards [eventually_all.mpr Event] with n en
  let N:=n+1
  let hN:0<N:=Nat.succ_pos n
  let r:ℝ:=N
  let R:=Real.sqrt r
  let x:=actualSplitPhysicalRadialPoint hN (S n)
  let t(i:Fin N):=x i/R
  let J(c:Fin M):Finset (Fin N):=actualSplitGridFiber D k x c
  let U:=univ.biUnion J
  let Out:= (univ:Finset (Fin N))\U
  let p(c:Fin M):ℝ:=actualSplitGridMass D k x c
  let fTrial(i:Fin N):ℝ:=actualSplitGridTrial θ k ε x s i
  let g(i:Fin N):ℝ:= -q*t i*(d+fTrial i)
  let Kcell(c:Fin M):ℝ:=(∑i∈J c,∑j∈J c,actualSplitPhysicalKernel a b (f (s c)) (x i-x j))/(r*R)
  have r0:0<r:=by unfold r N;positivity
  have R0:0<R:=Real.sqrt_pos.mpr r0
  have Q0:0<r*R:=mul_pos r0 R0
  have Dis:((univ:Finset (Fin M)):Set (Fin M)).PairwiseDisjoint J:=by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (actual_split_raw_grid_pairwise w0 ne)
      (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have OK:fTrial∈actualSplitPairedAllowed N a b:=by
    intro i
    unfold fTrial actualSplitGridTrial
    split
    · exact Allowed _
    · exact Allowed _
  have FTrial(c:Fin M)(i:Fin N)(hi:i∈J c):fTrial i=f (s c):=by
    let h:∃j:Fin M,i∈J j:=⟨c,hi⟩
    unfold fTrial actualSplitGridTrial
    rw [dif_pos h]
    congr 2
    by_contra ne
    exact Finset.disjoint_left.mp (Dis (mem_univ _) (mem_univ _) ne) (Classical.choose_spec h) hi
  have Tout(i:Fin N)(hi:i∈Out):fTrial i=f (t i):=by
    have h:¬∃j:Fin M,i∈J j:=by
      rintro ⟨j,hj⟩
      exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
    unfold fTrial actualSplitGridTrial
    rw [dif_neg h]
  have ROut(i:Fin N)(hi:i∈Out):actualSplitUncenteredRho D k (t i)=0:=by
    apply actual_split_raw_profile_outside H O K0
    by_contra! h
    obtain ⟨c,hc⟩:=actual_split_raw_grid_cover hm w0 ⟨h.1,h.2⟩
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,hc⟩⟩)
  have Ext(i:Fin N)(hi:i∈Out):(1-ε)*C≤g i:=by
    unfold g
    rw [Tout i hi,DV]
    exact actual_split_continuum_trim_exterior_price H BalD K0 Ecl (ROut i hi)
  have CellBound(c:Fin M):p c^2*(bethePoly D (v (s c))/(2*Real.pi))/w≤Kcell c+η:=by
    apply en c x (J c)
    intro i hi
    have Uc: t i∈Set.Ico (l c) (l c+w):=(mem_filter.mp hi).2
    change x i∈Set.Icc (R*l c) (R*(l c+w))
    exact ⟨by linarith [(le_div_iff₀ R0).mp Uc.1],by linarith [(div_lt_iff₀ R0).mp Uc.2]⟩
  have CellMoment(c:Fin M):
      -q*s c*v (s c)*p c-q*w*B*p c≤(∑i∈J c,g i)/r:=by
    have F(i:Fin N)(hi:i∈J c):-q*s c*v (s c)-q*w*B≤g i:=by
      have Uc: t i∈Set.Ico (l c) (l c+w):=(mem_filter.mp hi).2
      have S0:s c∈Set.Ico (l c) (l c+w):=Sample c
      have A:|t i-s c|≤w:=abs_le.mpr ⟨by linarith [Uc.1,S0.2],by linarith [Uc.2,S0.1]⟩
      have Z:(t i-s c)*v (s c)≤w*B:=calc
        _≤|(t i-s c)*v (s c)|:=le_abs_self _
        _=|t i-s c| * |v (s c)|:=abs_mul _ _
        _≤w*B:=mul_le_mul A (AbsV _) (abs_nonneg _) w0.le
      unfold g
      rw [FTrial c i hi,DV]
      nlinarith [mul_le_mul_of_nonneg_left Z q0]
    have G:=Finset.sum_le_sum (s:=J c) F
    simp only [Finset.sum_const,nsmul_eq_mul] at G
    apply (le_div_iff₀ r0).mpr
    unfold p actualSplitGridMass
    convert G using 1 <;>field_simp [r0.ne'] <;>ring
  let gap(c:Fin M):ℝ:=w*actualSplitContinuumDensityGap D k (s c) (p c/w)
  let slack(c:Fin M):ℝ:=actualSplitGridCellSlack θ k ε η x s c
  have Slack(c:Fin M):0≤slack c:=by
    change 0≤Kcell c+η-p c^2*(bethePoly D (v (s c))/(2*Real.pi))/w
    linarith only [CellBound c]
  have Gap(c:Fin M):0≤gap c:=
    mul_nonneg w0.le (actual_split_continuum_density_gap_nonneg H O BalD K0 _ _)
  have Core(c:Fin M):
      (1-ε)*(C*p c-w*penalty (s c)+gap c)-q*w*B*p c+slack c≤Kcell c+η+(∑i∈J c,g i)/r:=by
    have p0:0≤p c:=by unfold p actualSplitGridMass;positivity
    have T:=actual_split_continuum_trim_dual_strict_lower H O BalD K0 Ecl (s c) (p c/w)
      (div_nonneg p0 w0.le)
    change (1-ε)*(C*(p c/w)-penalty (s c)+actualSplitContinuumDensityGap D k (s c) (p c/w))≤actualSplitContinuumLocal D k (s c) (p c/w) (v (s c)) at T
    have Z:=mul_le_mul_of_nonneg_left T w0.le
    have Z1:w*((1-ε)*(C*(p c/w)-penalty (s c)+actualSplitContinuumDensityGap D k (s c) (p c/w)))=
        (1-ε)*(C*p c-w*penalty (s c)+gap c):=by
      unfold gap
      field_simp [w0.ne'] <;>ring
    have Z2:w*actualSplitContinuumLocal D k (s c) (p c/w) (v (s c))=
        p c^2*(bethePoly D (v (s c))/(2*Real.pi))/w-q*s c*v (s c)*p c:=by
      unfold actualSplitContinuumLocal q
      field_simp [w0.ne',Real.pi_ne_zero] <;>ring
    rw [Z1,Z2] at Z
    have Sl:slack c=Kcell c+η-p c^2*(bethePoly D (v (s c))/(2*Real.pi))/w:=rfl
    linarith only [Z,CellMoment c,Sl]
  have SumCore:=Finset.sum_le_sum (s:=univ) (fun c _=>Core c)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at SumCore
  have Cards: (∑c:Fin M,(J c).card)=U.card:=by
    rw [Finset.card_biUnion Dis]
  have SumP:(∑c:Fin M,p c)=(U.card:ℝ)/r:=by
    change (∑c:Fin M,((J c).card:ℝ)/r)=(U.card:ℝ)/r
    rw [←Finset.sum_div,←Nat.cast_sum,Cards]
  have Sg:(∑c:Fin M,∑i∈J c,g i)=∑i∈U,g i:=by rw [Finset.sum_biUnion]; exact Dis
  have Part:(U.card:ℝ)+(Out.card:ℝ)=r:=by
    have Z:Out.card+U.card=(univ:Finset (Fin N)).card:=Finset.card_sdiff_add_card_eq_card (subset_univ _)
    rw [Finset.card_univ,Fintype.card_fin] at Z
    change (U.card:ℝ)+(Out.card:ℝ)=(N:ℝ)
    exact_mod_cast (show U.card+Out.card=N by omega)
  have TotalSum:(∑i∈U,g i)+(∑i∈Out,g i)=∑i:Fin N,g i:=by
    rw [add_comm]
    exact Finset.sum_sdiff (subset_univ _)
  have Psum:(∑c:Fin M,p c)≤1:=by
    rw [SumP]
    exact (div_le_one r0).mpr (by linarith [show 0≤(Out.card:ℝ) by positivity])
  have VExt:(1-ε)*C*(Out.card:ℝ)/r≤(∑i∈Out,g i)/r:=by
    apply div_le_div_of_nonneg_right _ r0.le
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using
      (Finset.sum_le_sum (s:=Out) (fun i hi=>Ext i hi))
  have QBound:(∑c:Fin M,Kcell c)≤actualSplitPhysicalPairEnergy a b x fTrial/(r*R):=by
    simp only [Kcell,←Finset.sum_div]
    exact div_le_div_of_nonneg_right
      (actual_split_physical_disjoint_cell_energy_lower Par.1 x fTrial OK univ J Dis
        (fun c=>f (s c)) (fun c _ i hi=>FTrial c i hi)) Q0.le
  let cross:=actualSplitGridCrossLoss θ k ε x s
  have Cross:cross=actualSplitPhysicalPairEnergy a b x fTrial/(r*R)-(∑c:Fin M,Kcell c):=rfl
  have Cross0:0≤cross:=by linarith only [Cross,QBound]
  have All:(1-ε)*(C-∑c:Fin M,w*penalty (s c))-q*w*B-(M:ℝ)*η+
      (1-ε)*(∑c:Fin M,gap c)+cross+(∑c:Fin M,slack c)≤
      actualSplitPhysicalPairEnergy a b x fTrial/(r*R)+(∑i:Fin N,g i)/r:=by
    rw [SumP,Sg] at SumCore
    have L:(U.card:ℝ)/r+(Out.card:ℝ)/r=1:=by rw [←add_div,Part,div_self r0.ne']
    have L':(1-ε)*C*((U.card:ℝ)/r)+(1-ε)*C*((Out.card:ℝ)/r)=(1-ε)*C:=by
      rw [←mul_add,L,mul_one]
    have Err:q*w*B*((U.card:ℝ)/r)≤q*w*B:=by
      have Z:=mul_le_mul_of_nonneg_left (show (U.card:ℝ)/r≤1 by rwa [SumP] at Psum)
        (mul_nonneg (mul_nonneg q0 w0.le) B0)
      simpa only [mul_one] using Z
    have SumCS:(∑i∈U,g i)/r+(∑i∈Out,g i)/r=(∑i:Fin N,g i)/r:=by rw [←add_div,TotalSum]
    rw [←Finset.mul_sum]
    rw [mul_div_assoc] at VExt
    nlinarith only [SumCore,VExt,Cross,L',Err,SumCS]
  have RTest:actualSplitPhysicalRenorm k a b d x fTrial≤
      actualSplitPhysicalRenorm k a b d x (S n).δ:=
    (actual_split_physical_original_global_saddle hN hk Par.1 Par.2 (S n)).2 fTrial OK
  have A:=actual_split_physical_renorm_exact (d:=d) k Par.1 x fTrial OK
  have Step:=actual_equal_step_defect_nonneg x
  have CS:(∑i:Fin N,g i)/r=
      (-q*(∑i:Fin N,(d+fTrial i)*x i))/(r*R):=by
    unfold g t
    simp_rw [show ∀i:Fin N,-q*(x i/R)*(d+fTrial i)=(-q*((d+fTrial i)*x i))/R by
      intro i;ring,←Finset.sum_div,←Finset.mul_sum]
    ring
  let angle:=actualSplitGridAngleLoss (k:=k) θ ε x s (S n).δ
  have Ang:angle=(actualSplitPhysicalRenorm k a b d x (S n).δ-
    actualSplitPhysicalRenorm k a b d x fTrial)/(r*R):=rfl
  have Ang0:0≤angle:=by rw [Ang]; exact div_nonneg (sub_nonneg.mpr RTest) Q0.le
  have G0:0≤(1-ε)*(∑c:Fin M,gap c):=
    mul_nonneg (sub_nonneg.mpr E.2.le) (Finset.sum_nonneg (fun c _=>Gap c))
  refine ⟨G0,Cross0,Ang0,Slack,?_⟩
  rw [CS,←add_div] at All
  have RBound:(actualSplitPhysicalPairEnergy a b x fTrial+
      -q*(∑i:Fin N,(d+fTrial i)*x i))/(r*R)≤actualSplitPhysicalRenorm k a b d x fTrial/(r*R):=by
    apply div_le_div_of_nonneg_right _ Q0.le
    change actualSplitPhysicalRenorm k a b d x fTrial=actualEqualRadialStepDefect x+
      actualSplitPhysicalPairEnergy a b x fTrial-q*(∑i:Fin N,(d+fTrial i)*x i) at A
    linarith
  have Last:actualSplitPhysicalRenorm k a b d x fTrial/(r*R)+angle=
      actualSplitScaledOriginalEnergy θ hN (S n):=by
    rw [Ang,←add_div,actualSplitScaledOriginalEnergy]
    congr 1
    ring
  change (1-ε)*(C-∑c:Fin M,w*penalty (s c))-q*w*B-(M:ℝ)*η+
      (1-ε)*(∑c:Fin M,gap c)+cross+angle+(∑c:Fin M,slack c)≤
      actualSplitScaledOriginalEnergy θ hN (S n)
  linarith only [All,RBound,Last]

/-- Original CP70 weak floor, retained at exactly its original type. -/
theorem actual_split_actual_dual_grid_lower(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    {M:ℕ}(hm:0<M)(s:Fin M→ℝ)
    (Sample:∀c,s c∈actualSplitRawGridCell (actualSplitOrderedCharges θ) k c)
    {ε η:ℝ}(E:ε∈Set.Ioo 0 1)(η0:0<η):
    let D:=actualSplitOrderedCharges θ
    let w:=actualSplitRawGridStep D k M
    ∀ᶠ n:ℕ in atTop,
      (1-ε)*(actualSplitContinuumDualPrice D k-
        (∑c:Fin M,w*actualSplitContinuumDualPenalty D k (s c)))-
        (k:ℝ)/(2*Real.pi)*w*max D.a D.c-(M:ℝ)*η≤
        actualSplitScaledOriginalEnergy θ (Nat.succ_pos n) (S n):=by
  dsimp only
  filter_upwards [actual_split_actual_dual_grid_strict_lower θ P Bal hk S hm s Sample E η0] with n hn
  obtain ⟨G,L,A,C,B⟩:=hn
  have Z:=Finset.sum_nonneg (s:=univ) (fun c _=>C c)
  linarith only [G,L,A,Z,B]

#print axioms actual_split_actual_dual_grid_strict_lower
#print axioms actual_split_actual_dual_grid_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
