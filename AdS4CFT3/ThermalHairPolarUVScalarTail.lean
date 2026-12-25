import AdS4CFT3.ThermalHairPolarUVTransient

/-!
# The BF wave cannot be forced directly by the undamped metric source

The last two exact Euler rows involve H, v and L only; in particular C
and J are absent even at nonzero compact angular eigenvalue. This actual
constraint cancellation improves their perturbative remainder from
O(1/r) to O(r⁻⁷ᐟ⁴). It is exactly the extra quarter power required to
separate both scalar BF data after multiplication by r³ᐟ².
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Hamilton Filter Set
open scoped Topology

def matterInputs (y : Vec) : Vec := ![y 0,0,0,y 3,y 4]

theorem physical_scalar_channels (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) (y : Vec) :
    remainder g γ lam D S φ z r y 3=remainder g γ lam D S φ z r (matterInputs y) 3 ∧
    remainder g γ lam D S φ z r y 4=remainder g γ lam D S φ z r (matterInputs y) 4 := by
  constructor <;> dsimp [remainder,radiusLinear,eulerLinear,jordanLinear,restoreLinear,dampLinear,euler,jordan,restore,damp,matterInputs]

theorem matter_input_bound {K r : ℝ} (rp : 0<r) (k : 0≤K) (y : Vec)
    (B : ∀i : Fin 5,i≠2 → ‖y i‖≤K/r^rateExponent) : ‖matterInputs y‖≤K/r^rateExponent := by
  have n:=div_nonneg k (Real.rpow_nonneg rp.le rateExponent)
  apply (pi_norm_le_iff_of_nonneg n).mpr;intro j;fin_cases j
  · exact B 0 (by decide)
  · simpa [matterInputs] using n
  · simpa [matterInputs] using n
  · exact B 3 (by decide)
  · exact B 4 (by decide)

structure ScalarTail (R : ℝ) (S : ℝ→ℝ) (v l : ℝ→ℂ) : Prop where
  controlled : ∃ c : ℝ,1<c ∧ R<c ∧ ∃ K : ℝ,0≤K ∧ ∃ e h : ℝ→ℂ,
    (∀ r,c≤r → HasDerivAt v ((-(3/2)*v r+l r+e r)/(r:ℂ)) r ∧ HasDerivAt l ((-(3/2)*l r+h r)/(r:ℂ)) r) ∧
    (∀ r,c≤r → ‖e r‖≤K/r^(7/4:ℝ) ∧ ‖h r‖≤K/r^(7/4:ℝ))

theorem true_scalar_tail {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    ScalarTail R S (fun r=>coordinates w r 3) (fun r=>coordinates w r 4) := by
  let y:=coordinates w;let e:=fun r=>remainder g γ lam D S φ z r (y r)
  have Bd:=true_bounded A F Z W
  obtain ⟨c,mc,rc,K,k,H⟩:=(all_transients Bd).bound
  obtain ⟨M,m,b,rb,op⟩:=remainder_operator_bound (lam:=lam) A F z
  let d:=max c (b+1)
  have cd:c≤d:=le_max_left ..
  have bd:b<d:=(lt_add_one _).trans_le (le_max_right ..)
  have boot (r : ℝ) (h : d≤r) : ‖remainder g γ lam D S φ z r (matterInputs (y r))‖≤(M*K)/r^(7/4:ℝ):=by
    have rp:=A.radius.trans (rb.trans (bd.trans_le h))
    calc
      _ ≤ M/r*‖matterInputs (y r)‖:=op r (bd.trans_le h) _
      _ ≤ M/r*(K/r^rateExponent):=mul_le_mul_of_nonneg_left (matter_input_bound rp k _ (H r (cd.trans h))) (div_nonneg m rp.le)
      _ = _ := by
        rw [show (7/4:ℝ)=1+rateExponent by norm_num [rateExponent],Real.rpow_add rp,Real.rpow_one];ring
  refine ⟨d,mc.trans_le cd,rc.trans_le cd,M*K,mul_nonneg m k,fun r=>e r 3,fun r=>e r 4,?_,?_⟩
  · intro r h
    have J:=Bd.velocity r (rc.trans_le (cd.trans h))
    constructor
    · apply (hasDerivAt_pi.mp J 3).congr_deriv
      change (r:ℂ)⁻¹*(-(3/2)*y r 3+y r 4+e r 3)=_;ring
    · apply (hasDerivAt_pi.mp J 4).congr_deriv
      change (r:ℂ)⁻¹*(-(3/2)*y r 4+e r 4)=_;ring
  · intro r h
    have t:=physical_scalar_channels g γ lam D S φ z r (y r)
    have bound (i : Fin 5) :=(norm_le_pi_norm (remainder g γ lam D S φ z r (matterInputs (y r))) i).trans (boot r h)
    change ‖remainder g γ lam D S φ z r (y r) 3‖≤_ ∧ ‖remainder g γ lam D S φ z r (y r) 4‖≤_
    rw [t.1,t.2];exact ⟨bound 3,bound 4⟩

#print axioms true_scalar_tail
end AdS4CFT3.Scalar.Thermal.Polar.UV
