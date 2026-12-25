import AdS4CFT3.TwistedABJMActualSplitGramCellSaturation
import AdS4CFT3.TwistedABJMActualSplitActualGridSaturation
/-! # Actual microscopic grid Gram excess vanishes at exact saddle value

Using the physical test mark on every cell, retain not just its
total local energy but also the entire integrated window-count
variance. The same actual upper/lower on-shell energy comparison
therefore makes this sum as small as desired on sufficiently
fine physical grids with small trim. This is a two-color
microscopic statement even if the macroscopic particle density
was not previously constructed.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

def actualSplitActualGridGramExcess{N M:ℕ}(θ:Fin 4→ℝ)(k:ℝ)(x:Fin N→ℝ)(R:ℝ):ℝ:=
  ∑c:Fin M,actualSplitScaledGramExcess
    (actualSplitGridFiber (actualSplitOrderedCharges θ) k x c) x
    (actualSplitRawGridStep (actualSplitOrderedCharges θ) k M) R

theorem actual_split_actual_grid_gram_slack(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (AS:actualSplitLowerAngle θ<Real.pi/2)(BS:actualSplitUpperAngle θ<Real.pi/2)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    {M:ℕ}(hm:0<M)(s:Fin M→ℝ){ε η R:ℝ}(E:ε∈Set.Ioo 0 1)(η0:0<η)(R0:0≤R):
    ∀ᶠ n:ℕ in atTop,
      let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
      0≤actualSplitActualGridGramExcess (M:=M) θ k x R∧
      actualSplitUniformSlopeFloor (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)*Real.exp (-R)*
        actualSplitActualGridGramExcess (M:=M) θ k x R≤
      ∑c:Fin M,actualSplitGridCellSlack θ k ε η x s c:=by
  let D:=actualSplitOrderedCharges θ
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  let f:=actualSplitTrimmedNaturalVoltage θ k ε
  let v(t:ℝ):=(1-ε)*actualSplitUncenteredVoltage D k t
  let w:=actualSplitRawGridStep D k M
  let l(c:Fin M):=actualSplitRawGridBase D k c
  have K0:0<(k:ℝ):=by exact_mod_cast hk
  have ⟨H,O,BalD⟩:=actual_split_ordered_charges θ P Bal
  have Par:=actual_split_centered_parameters θ P Bal
  have w0:0<w:=actual_split_raw_grid_step_pos H O K0 hm
  have Allowed(t:ℝ):f t∈actualSplitAllowedAngles a b:=actual_split_trimmed_natural_voltage_allowed θ P Bal K0 E t
  have DV(t:ℝ):d+f t=v t:=by unfold f actualSplitTrimmedNaturalVoltage v;ring
  have Event(c:Fin M):∀ᶠ n:ℕ in atTop,∀(x:Fin (n+1)→ℝ)(J:Finset (Fin (n+1))),
      (∀i∈J,x i∈Set.Icc (Real.sqrt ((n+1:ℕ):ℝ)*l c) (Real.sqrt ((n+1:ℕ):ℝ)*(l c+w)))→
      actualSplitUniformSlopeFloor a b*Real.exp (-R)*actualSplitScaledGramExcess J x w R+
        ((J.card:ℝ)/((n+1:ℕ):ℝ))^2*(bethePoly D (v (s c))/(2*Real.pi))/w≤
          (∑i∈J,∑j∈J,actualSplitPhysicalKernel a b (f (s c)) (x i-x j))/
            (((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ))+η:=by
    have F:=actual_split_physical_cell_gram_uniform_lower Par.1 (Allowed (s c)) AS BS
      (show l c<l c+w by linarith) R0 η0
    rw [←actual_split_centered_bethe_polynomial θ Bal (f (s c)),DV,
      show l c+w-l c=w by ring] at F
    exact F
  filter_upwards [eventually_all.mpr Event] with n en
  let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
  let J(c:Fin M):=actualSplitGridFiber D k x c
  let p(c:Fin M):=actualSplitGridMass D k x c
  have r0:0<((n+1:ℕ):ℝ):=by positivity
  have Rb:=Real.sqrt_pos.mpr r0
  have X(c:Fin M)(i:Fin (n+1))(hi:i∈J c):
      x i∈Set.Icc (Real.sqrt ((n+1:ℕ):ℝ)*l c) (Real.sqrt ((n+1:ℕ):ℝ)*(l c+w)):=by
    have T: x i/Real.sqrt ((n+1:ℕ):ℝ)∈Set.Ico (l c) (l c+w):=(mem_filter.mp hi).2
    exact ⟨by linarith [(le_div_iff₀ Rb).mp T.1],by linarith [(div_lt_iff₀ Rb).mp T.2]⟩
  have Gram0(c:Fin M):0≤actualSplitScaledGramExcess (J c) x w R:=by
    have Z:=actual_split_scaled_gram_excess_nonneg (Nat.succ_pos n) (J c) x
      (show l c<l c+w by linarith) R0 (X c)
    rwa [show l c+w-l c=w by ring] at Z
  have L(c:Fin M):actualSplitUniformSlopeFloor a b*Real.exp (-R)*actualSplitScaledGramExcess (J c) x w R≤
      actualSplitGridCellSlack θ k ε η x s c:=by
    have U:=en c x (J c) (X c)
    change _+p c^2*(bethePoly D (v (s c))/(2*Real.pi))/w≤actualSplitGridCellEnergy θ k ε x s c+η at U
    change _≤actualSplitGridCellEnergy θ k ε x s c+η-p c^2*(bethePoly D (v (s c))/(2*Real.pi))/w
    linarith only [U]
  constructor
  · exact Finset.sum_nonneg (fun c _=>Gram0 c)
  · have U:=Finset.sum_le_sum (s:=univ) (fun c _=>L c)
    rw [←Finset.mul_sum] at U
    exact U

theorem actual_split_actual_grid_gram_saturation(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (AS:actualSplitLowerAngle θ<Real.pi/2)(BS:actualSplitUpperAngle θ<Real.pi/2)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    {M:ℕ}(hm:0<M){ε η τ R:ℝ}(E:ε∈Set.Ioo 0 1)(η0:0<η)(R0:0≤R)
    (Budget:ε*(Real.sqrt (2*(k:ℝ)*(actualSplitOrderedCharges θ).prod)/(3*Real.pi))+
      (k:ℝ)/(2*Real.pi)*actualSplitRawGridStep (actualSplitOrderedCharges θ) k M*
        max (actualSplitOrderedCharges θ).a (actualSplitOrderedCharges θ).c+
      2*(M:ℝ)*η<τ):
    ∃s:Fin M→ℝ,(∀c,s c∈actualSplitRawGridCell (actualSplitOrderedCharges θ) k c)∧
      ∀ᶠ n:ℕ in atTop,
        let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
        0≤actualSplitActualGridGramExcess (M:=M) θ k x R∧
        actualSplitUniformSlopeFloor (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)*Real.exp (-R)*
          actualSplitActualGridGramExcess (M:=M) θ k x R<τ:=by
  obtain ⟨s,hs,L⟩:=actual_split_physical_grid_saturation θ P Bal hk S hm E η0 Budget
  refine ⟨s,hs,?_⟩
  have G:=actual_split_actual_grid_gram_slack θ P Bal hk AS BS S hm s E η0 R0
  filter_upwards [L,G] with n ln gn
  obtain ⟨G0,L0,A0,_,T⟩:=ln
  obtain ⟨N0,C⟩:=gn
  refine ⟨N0,?_⟩
  unfold actualSplitGridTotalLoss at T
  linarith only [G0,L0,A0,C,T]

#print axioms actual_split_actual_grid_gram_saturation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
