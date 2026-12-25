import AdS4CFT3.TwistedABJMActualTripledComplementaryPhysicalRelative
import AdS4CFT3.TwistedABJMActualTripledComplementaryPhysicalBlocks
import AdS4CFT3.TwistedABJMActualTripledMixedOneSidedPressure

/-! # Actual complementary three-sheet competitors: one-sided pressure join.
The two physical relative block losses preserve the dominant base
determinant to extensive LOWER pressure accuracy. The proof retains the
actual neutral factor 3^(2N), both nonzero character determinants and
the true base on-shell Jacobian. The only pressure hypothesis left here
is the actual chosen base handle limit. No upper estimate, generic
all-source modulus estimate or complete signed-index statement.
-/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal (block)
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
variable {N κ:ℕ}

private theorem triple_product_abstract {J:Type*}[Fintype J](ω:ℂ)(κ:ℕ)(Y:Flavors)(u v:J→ℂ):
    transverseProduct (d:=3) ω κ Y u v=
      (block ω ((3*κ:ℕ):ℂ) Y u v 1).det*(block ω ((3*κ:ℕ):ℂ) Y u v 2).det:=by
  unfold transverseProduct
  rw [show (Finset.univ:Finset (Fin 3)).erase 0={1,2} by decide,prod_insert (by decide: (1:Fin 3)∉({2}:Finset (Fin 3))),prod_singleton]
  rfl

attribute [local irreducible] block transverseProduct Matrix.det in
theorem triple_product_concrete(ω:ℂ)(κ:ℕ)(Y:Flavors)(u v:Fin N→ℂ):
    transverseProduct (d:=3) ω κ Y u v=
      (block ω ((3*κ:ℕ):ℂ) Y u v 1).det*(block ω ((3*κ:ℕ):ℂ) Y u v 2).det:=by
  let d0:DecidableEq (Fin N⊕Fin N):=@instDecidableEqSum _ _ (fun a b=>Classical.propDecidable (a=b)) (fun a b=>Classical.propDecidable (a=b))
  let d1:DecidableEq (Fin N⊕Fin N):=@instDecidableEqSum _ _ (instDecidableEqFin N) (instDecidableEqFin N)
  let P(d:DecidableEq (Fin N⊕Fin N)):Prop:=
    transverseProduct (d:=3) ω κ Y u v=
      (@Matrix.det _ d _ ℂ _ (block ω ((3*κ:ℕ):ℂ) Y u v 1))*
      (@Matrix.det _ d _ ℂ _ (block ω ((3*κ:ℕ):ℂ) Y u v 2))
  have E:P d0:=triple_product_abstract (J:=Fin N) ω κ Y u v
  exact (congrArg P (Subsingleton.elim d0 d1)).mp E

theorem actual_quadratic_log_over_sqrt (K:ℝ)(hK:0≤K):
    Tendsto (fun n:ℕ=>Real.log (1+K*(n:ℝ)^2)/Real.sqrt n) atTop (𝓝 0):=by
  have hs:Tendsto (fun n:ℕ=>Real.sqrt (n:ℝ)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have U:=((tendsto_const_nhds (x:=Real.log (1+K))).div_atTop hs).add
    (actual_log_rank_plus_one_over_sqrt.const_mul 2)
  have U':Tendsto (fun n:ℕ=>Real.log (1+K)/Real.sqrt n+
    2*(Real.log ((n:ℝ)+1)/Real.sqrt n)) atTop (𝓝 0):=by simpa using U
  apply squeeze_zero' (.of_forall (fun n=>div_nonneg (Real.log_nonneg (by linarith [mul_nonneg hK (sq_nonneg (n:ℝ))])) (Real.sqrt_nonneg _))) _ U'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have P:0<(1+K)*((n:ℝ)+1)^2:=by positivity
  have Q:1+K*(n:ℝ)^2≤(1+K)*((n:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) n, mul_nonneg hK (Nat.cast_nonneg (α:=ℝ) n)]
  have E:=div_le_div_of_nonneg_right (Real.log_le_log (by positivity) Q) (Real.sqrt_nonneg (n:ℝ))
  rw [Real.log_mul (by positivity:1+K≠0) (by positivity:((n:ℝ)+1)^2≠0),Real.log_pow,add_div] at E
  simpa only [Nat.cast_ofNat,mul_div_assoc] using E

theorem actual_complementary_relative_loss_negligible(a c:ℝ)(A:0<a)(C':c<Real.pi)(AC:a<c):
    Tendsto (fun n:ℕ=>actualComplementaryRelativeLoss n a c/physicalExtensiveScale n) atTop (𝓝 0):=by
  let K:=32*actualComplementarySafeSlopeConstant a c/(3*‖twistPhase (actualComplementaryB a c) 0-
      twistPhase (actualComplementaryB a c) 1‖^2)
  have hK:0≤K:=by
    unfold K
    have P:0<actualComplementarySafeSlopeConstant a c:=actual_complementary_safe_constant_pos a c A C' AC
    positivity
  have E:Tendsto (fun n:ℕ=>2*(Real.log (1+K*(n:ℝ)^2)/Real.sqrt n)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (actual_quadratic_log_over_sqrt K hK).const_mul 2
  refine E.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  unfold actualComplementaryRelativeLoss physicalExtensiveScale K
  have Q:1+8*(n:ℝ)/(3*‖twistPhase (actualComplementaryB a c) 0-twistPhase (actualComplementaryB a c) 1‖^2)*
      (4*(n:ℝ)*actualComplementarySafeSlopeConstant a c)=1+
      (32*actualComplementarySafeSlopeConstant a c/(3*‖twistPhase (actualComplementaryB a c) 0-twistPhase (actualComplementaryB a c) 1‖^2))*(n:ℝ)^2:=by ring
  rw [Q]
  field_simp [hn0.ne',(Real.sqrt_pos.2 hn0).ne']

attribute [local irreducible] block originalJacobian Matrix.det transverseProduct in
theorem actual_complementary_total_transverse_loss(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(hκ:0<κ)
    (a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)(AC:a<c)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle (actualComplementaryAngles a c))
      (actualSplitUpperAngle (actualComplementaryAngles a c)))
    (u v:Fin N→ℂ)
    (V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity (actualComplementaryAngles a c))
      (actualExpCartanLogPoint (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint (actualSplitPairedCartan κ
      (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ)))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint (actualSplitPairedCartan κ
      (actualSplitAngleCenter (actualComplementaryAngles a c)) x δ))):
    let φ:=actualComplementaryAngles a c
    let z:=actualExpCartanLogPoint (actualSplitPairedCartan κ (actualSplitAngleCenter φ) x δ)
    actualTripledTransverseDet ω κ φ u v≠0∧
      2*Real.log ‖actualTripledBaseJacobian κ φ z‖-Real.log ‖actualTripledTransverseDet ω κ φ u v‖≤
        2*actualComplementaryRelativeLoss N a c:=by
  dsimp only
  let φ:=actualComplementaryAngles a c
  let w:=actualSplitPairedCartan κ (actualSplitAngleCenter φ) x δ
  let z:=actualExpCartanLogPoint w
  let F:=actualPhysicalAngleFugacity (actualTripledMixedAngles φ)
  let D:=actualTripledBaseJacobian κ φ z
  let b(s:Fin 3):ℂ:=(block ω ((3*κ:ℕ):ℂ) F u v s).det
  have S:=actual_split_paired_cartan_in_strip κ φ x δ OK
  obtain ⟨H1,H2⟩:=actual_complementary_split_blocks_nonzero ω hω hκ a c A A' C C' w S u v X Y
  obtain ⟨E1,E2⟩:=actual_complementary_physical_relative_blocks ω hω hκ a c A A' C C' AC x δ OK u v X Y
  have T:actualTripledTransverseDet ω κ φ u v=b 1*b 2:=triple_product_concrete ω κ F u v
  have P:powered 3 F=actualPhysicalAngleFugacity φ:=actual_tripled_mixed_powered_fugacities φ
  have R:∀i j,regular (powered 3 F) ((v j/u i)^3):=by
    intro i j
    rw [div_pow,P,show v j^3=upperTuple z j from congrFun Y j,show u i^3=lowerTuple z i from congrFun X i]
    exact V.1.2.2.1.2.2 i j
  have M:block ω ((3*κ:ℕ):ℂ) F u v 0=(3:ℂ) •
      originalJacobian κ 1 (actualPhysicalAngleFugacity φ) (lowerTuple z) (upperTuple z):=by
    unfold block
    rw [true_constant_sector hω (by decide) κ F u v (fun _=>Complex.exp_ne_zero _) R,P,X,Y,original_on_solutions V.1.2.2.2]
    norm_num only [Nat.cast_ofNat]
    rfl
  have B0:b 0=(3:ℂ)^(2*N)*D:=by
    unfold b D actualTripledBaseJacobian
    rw [M,Matrix.det_smul,Fintype.card_sum,Fintype.card_fin,two_mul]
  have dn:D≠0:=actual_tripled_base_det_nonzero φ z V
  have log0:Real.log ‖b 0‖=2*(N:ℝ)*Real.log 3+Real.log ‖D‖:=by
    rw [B0,norm_mul,norm_pow,Complex.norm_ofNat,Real.log_mul (pow_ne_zero _ (by norm_num)) (norm_ne_zero_iff.mpr dn),Real.log_pow]
    push_cast
    ring
  have logT:Real.log ‖actualTripledTransverseDet ω κ φ u v‖=Real.log ‖b 1‖+Real.log ‖b 2‖:=by
    rw [T,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr H1) (norm_ne_zero_iff.mpr H2)]
  refine ⟨by rw [T];exact mul_ne_zero H1 H2,?_⟩
  change Real.log ‖b 0‖-Real.log ‖b 1‖≤_ at E1
  change Real.log ‖b 0‖-Real.log ‖b 2‖≤_ at E2
  rw [log0] at E1 E2
  change 2*Real.log ‖D‖-Real.log ‖actualTripledTransverseDet ω κ φ u v‖≤_
  rw [logT]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Real.log_nonneg (by norm_num:1≤(3:ℝ)))]

theorem actual_complementary_mixed_pressure_lower(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(hκ:0<κ)
    (a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)(AC:a<c)
    (x δ:∀m:ℕ,ActualPairedRealPoint m)
    (OK:∀m,δ m∈actualSplitPairedAllowed m (actualSplitLowerAngle (actualComplementaryAngles a c))
      (actualSplitUpperAngle (actualComplementaryAngles a c)))
    (u v:∀m:ℕ,Fin m→ℂ)
    (V:∀m,ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity (actualComplementaryAngles a c))
      (actualExpCartanLogPoint (actualSplitPairedCartan κ (actualSplitAngleCenter (actualComplementaryAngles a c)) (x m) (δ m))))
    (X:∀m,quotientPoint 3 (u m)=lowerTuple (actualExpCartanLogPoint (actualSplitPairedCartan κ
      (actualSplitAngleCenter (actualComplementaryAngles a c)) (x m) (δ m))))
    (Y:∀m,quotientPoint 3 (v m)=upperTuple (actualExpCartanLogPoint (actualSplitPairedCartan κ
      (actualSplitAngleCenter (actualComplementaryAngles a c)) (x m) (δ m))))
    (L:ℝ)
    (P:Tendsto (fun m:ℕ=>Real.log ‖handleElement κ 1 (actualPhysicalAngleFugacity (actualComplementaryAngles a c))
      (lowerTuple (actualExpCartanLogPoint (actualSplitPairedCartan κ
        (actualSplitAngleCenter (actualComplementaryAngles a c)) (x m) (δ m))))
      (upperTuple (actualExpCartanLogPoint (actualSplitPairedCartan κ
        (actualSplitAngleCenter (actualComplementaryAngles a c)) (x m) (δ m))))‖/physicalExtensiveScale m) atTop (𝓝 L))
    (γ:ℝ)(G:γ<L/Real.sqrt 3):
    ∀ᶠm:ℕ in atTop,γ<
      Real.log ‖handleElement (3*κ) 1 (actualPhysicalAngleFugacity (actualTripledMixedAngles (actualComplementaryAngles a c)))
        (lowerTuple (actualTripledMixedPoint ω (u m) (v m)))
        (upperTuple (actualTripledMixedPoint ω (u m) (v m)))‖/physicalExtensiveScale (m*3):=by
  let φ:=actualComplementaryAngles a c
  let z(m:ℕ):CoeffPoint m:=actualExpCartanLogPoint (actualSplitPairedCartan κ (actualSplitAngleCenter φ) (x m) (δ m))
  have E(m:ℕ):actualTripledTransverseDet ω κ φ (u m) (v m)≠0∧
      2*Real.log ‖actualTripledBaseJacobian κ φ (z m)‖-Real.log ‖actualTripledTransverseDet ω κ φ (u m) (v m)‖≤
        2*actualComplementaryRelativeLoss m a c:=
    actual_complementary_total_transverse_loss ω hω hκ a c A A' C C' AC (x m) (δ m) (OK m) (u m) (v m) (V m) (X m) (Y m)
  apply actual_tripled_mixed_physical_pressure_one_sided ω hω κ φ z u v V X Y (.of_forall fun m=>(E m).1) L P _ γ G
  intro ε hε
  have K:Tendsto (fun m:ℕ=>2*(actualComplementaryRelativeLoss m a c/physicalExtensiveScale m)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (actual_complementary_relative_loss_negligible a c A C' AC).const_mul 2
  filter_upwards [K.eventually (gt_mem_nhds hε),eventually_ge_atTop (1:ℕ)] with m H hm
  have pp:0<physicalExtensiveScale m:=mul_pos (by exact_mod_cast (show 0<m by omega)) (Real.sqrt_pos.2 (by exact_mod_cast (show 0<m by omega)))
  have J:=div_le_div_of_nonneg_right (E m).2 pp.le
  simp only [sub_div,mul_div_assoc] at J ⊢
  linarith

#print axioms actual_complementary_total_transverse_loss
#print axioms actual_complementary_mixed_pressure_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
