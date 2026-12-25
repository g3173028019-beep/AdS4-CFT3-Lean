import AdS4CFT3.TwistedABJMActualSplitDualGridLower
import AdS4CFT3.TwistedABJMActualSplitPhysicalProfileRecoveryLimit
/-! # Actual microscopic defect saturation from the sharp upper bound

The original microscopic saddle was proved independently to have the
continuum upper bound. The strengthened, exact dual grid inequality
therefore squeezes *four actual nonnegative deficits* simultaneously:
weighted occupancy error, off-cell kernel energy, the true angular
comparison loss, and the sharp in-cell kernel excess. The tolerances
are adjustable at fixed grid before taking rank to infinity.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

def actualSplitGridTotalLoss {N M k:ℕ}(θ:Fin 4→ℝ)(ε η:ℝ)(x:Fin N→ℝ)
    (s:Fin M→ℝ)(δ:Fin N→ℝ):ℝ:=
  actualSplitGridDensityLoss θ k ε x s+actualSplitGridCrossLoss θ k ε x s+
    actualSplitGridAngleLoss (k:=k) θ ε x s δ+∑c:Fin M,actualSplitGridCellSlack θ k ε η x s c

theorem actual_split_physical_grid_saturation(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    {M:ℕ}(hm:0<M){ε η τ:ℝ}(E:ε∈Set.Ioo 0 1)(η0:0<η)
    (Budget:ε*(Real.sqrt (2*(k:ℝ)*(actualSplitOrderedCharges θ).prod)/(3*Real.pi))+
      (k:ℝ)/(2*Real.pi)*actualSplitRawGridStep (actualSplitOrderedCharges θ) k M*
        max (actualSplitOrderedCharges θ).a (actualSplitOrderedCharges θ).c+
      2*(M:ℝ)*η<τ):
    ∃s:Fin M→ℝ,(∀c,s c∈actualSplitRawGridCell (actualSplitOrderedCharges θ) k c)∧
      ∀ᶠ n:ℕ in atTop,
        let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
        0≤actualSplitGridDensityLoss θ k ε x s∧
        0≤actualSplitGridCrossLoss θ k ε x s∧
        0≤actualSplitGridAngleLoss (k:=k) θ ε x s (S n).δ∧
        (∀c,0≤actualSplitGridCellSlack θ k ε η x s c)∧
        actualSplitGridTotalLoss (k:=k) θ ε η x s (S n).δ<τ:=by
  let D:=actualSplitOrderedCharges θ
  let V:=Real.sqrt (2*(k:ℝ)*D.prod)/(3*Real.pi)
  let C:=actualSplitContinuumDualPrice D k
  let φ:=actualSplitContinuumDualPenalty D k
  let φmass:=Real.sqrt (2*(k:ℝ)*D.prod)/(6*Real.pi)
  let w:=actualSplitRawGridStep D k M
  let b:=max D.a D.c
  let B:=ε*V+(k:ℝ)/(2*Real.pi)*w*b+2*(M:ℝ)*η
  have Bt:B<τ:=Budget
  have ⟨H,O,BalD⟩:=actual_split_ordered_charges θ P Bal
  have K0:0<(k:ℝ):=by exact_mod_cast hk
  have w0:0<w:=actual_split_raw_grid_step_pos H O K0 hm
  have Price:C-φmass=V:=by
    have T:Real.sqrt (2*(k:ℝ)*D.prod)=Real.sqrt (k:ℝ)*price D:=by
      unfold price
      rw [show 2*(k:ℝ)*D.prod=(k:ℝ)*(2*D.prod) by ring,Real.sqrt_mul K0.le]
    unfold C φmass V actualSplitContinuumDualPrice
    rw [T]
    ring
  have Int:Integrable φ:=actual_split_continuum_penalty_integrable H O BalD K0
  have Samp(c:Fin M):∃s∈actualSplitRawGridCell D k c,
      w*φ s≤(∫t in actualSplitRawGridCell D k c,φ t)+η:=
    actual_split_dual_cell_sample φ Int w0 η0
  choose s hs hφ using Samp
  have Sum:=Finset.sum_le_sum (s:=univ) (fun i _=>hφ i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Sum
  have I:(∑i:Fin M,∫t in actualSplitRawGridCell D k i,φ t)=φmass:=by
    have Z:∀t,actualSplitUncenteredRho D k t=0→φ t=0:=by
      intro t ht
      unfold φ actualSplitContinuumDualPenalty
      rw [ht]
      ring
    rw [actual_split_raw_grid_integral_partition H O K0 hm φ Int Z]
    exact actual_split_continuum_penalty_mass H O BalD K0
  rw [I] at Sum
  let q:=V+(τ-B)/2
  have Vq:V<q:=by dsimp only [q];linarith only [Bt]
  have U:=actual_split_physical_original_energy_limsup k hk θ P Bal q Vq
  have L:=actual_split_actual_dual_grid_strict_lower θ P Bal hk S hm s hs E η0
  refine ⟨s,hs,?_⟩
  filter_upwards [U,L] with n un ln
  obtain ⟨G0,L0,A0,S0,Lower⟩:=ln
  refine ⟨G0,L0,A0,S0,?_⟩
  let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
  let T:=actualSplitGridTotalLoss (k:=k) θ ε η x s (S n).δ
  have LL:(1-ε)*(C-∑c:Fin M,w*φ (s c))-(k:ℝ)/(2*Real.pi)*w*b-(M:ℝ)*η+T≤
      actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n):=by
    change (1-ε)*(C-∑c:Fin M,w*φ (s c))-(k:ℝ)/(2*Real.pi)*w*b-(M:ℝ)*η+
      actualSplitGridDensityLoss θ k ε x s+actualSplitGridCrossLoss θ k ε x s+
      actualSplitGridAngleLoss (k:=k) θ ε x s (S n).δ+
      (∑c:Fin M,actualSplitGridCellSlack θ k ε η x s c)≤
        actualSplitPhysicalNormalizedEnergy (Nat.succ_pos n) (S n) at Lower
    unfold T actualSplitGridTotalLoss
    linarith only [Lower]
  have SS:=mul_le_mul_of_nonneg_left Sum (sub_nonneg.mpr E.2.le)
  have P0:0≤(M:ℝ)*η:=by positivity
  have Ebound:0≤ε*((M:ℝ)*η):=mul_nonneg E.1.le P0
  have BB:B=ε*V+(k:ℝ)/(2*Real.pi)*w*b+2*(M:ℝ)*η:=rfl
  have QQ:q=V+(τ-B)/2:=rfl
  have PP:(1-ε)*(C-φmass)=(1-ε)*V:=congrArg (fun u:ℝ=>(1-ε)*u) Price
  change T<τ
  nlinarith only [LL,un (S n),SS,PP,Ebound,BB,QQ,Bt]

/-- The previous full-rank proof implies this actual occupancy error bound,
not just a weak subsequential tightness statement. -/
theorem actual_split_actual_density_loss_bound {N M:ℕ}(θ:Fin 4→ℝ)
    (P:∀i,0<θ i∧θ i<Real.pi)(Bal:∑i:Fin 4,θ i=2*Real.pi)
    {k:ℝ}(K:0<k)(hm:0<M){ε:ℝ}(E:ε∈Set.Ioo 0 1)
    (x:Fin N→ℝ)(s:Fin M→ℝ)
    (AB:(actualSplitOrderedCharges θ).a<(actualSplitOrderedCharges θ).b)
    (CD:(actualSplitOrderedCharges θ).c<(actualSplitOrderedCharges θ).d):
    ∃m:ℝ,0<m∧m*(1-ε)*
      (∑c:Fin M,((actualSplitGridMass (actualSplitOrderedCharges θ) k x c-
        actualSplitRawGridStep (actualSplitOrderedCharges θ) k M*
          actualSplitUncenteredRho (actualSplitOrderedCharges θ) k (s c))^2/
          actualSplitRawGridStep (actualSplitOrderedCharges θ) k M))≤
      actualSplitGridDensityLoss θ k ε x s:=by
  let D:=actualSplitOrderedCharges θ
  let w:=actualSplitRawGridStep D k M
  obtain ⟨H,O,BalD⟩:=actual_split_ordered_charges θ P Bal
  obtain ⟨m,m0,L⟩:=actual_split_continuum_kernel_mass_strict_uniform H O BalD AB CD K
  have w0:0<w:=actual_split_raw_grid_step_pos H O K hm
  refine ⟨m,m0,?_⟩
  have F(c:Fin M):m*((actualSplitGridMass D k x c-w*actualSplitUncenteredRho D k (s c))^2/w)≤
      w*actualSplitContinuumDensityGap D k (s c) (actualSplitGridMass D k x c/w):=by
    have Z:=mul_le_mul_of_nonneg_right (L (s c))
      (div_nonneg (sq_nonneg (actualSplitGridMass D k x c-w*actualSplitUncenteredRho D k (s c))) w0.le)
    refine Z.trans_eq ?_
    unfold actualSplitContinuumDensityGap
    field_simp [w0.ne']
    <;>ring
  have A:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=univ) (fun c _=>F c))
    (sub_nonneg.mpr E.2.le)
  rw [←Finset.mul_sum,←mul_assoc,mul_comm (1-ε) m] at A
  exact A

#print axioms actual_split_physical_grid_saturation
#print axioms actual_split_actual_density_loss_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
