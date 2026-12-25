import AdS4CFT3.ThermalHairPolarDynamicFrequencyReducedChart
import AdS4CFT3.ThermalHairPolarDynamicKineticEnergy

/-!
# Positive spectral weight of the finite-hair polar master system

After the exact z² momentum shift, the reduced original area and
normal velocities have linear frequency dependence. Recombining them
with the physical canonical coefficients at algebraic z²=0 gives
a symmetric z² potential block. Its exact value is K⁻¹/s², not an
independent stability assumption. The sign of the frequency-independent
potential remains separate.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

open Complex ComplexConjugate

def weight11 (r d s Z p γ lam:ℂ):ℂ:=
  2*d^2*lam*(γ*lam*p^2*r^2+lam+2)/(s*(ell r d s Z lam)^2)
def weight12 (r d s Z p γ lam:ℂ):ℂ:=
  2*d*γ*lam*p*r^2/(s*ell r d s Z lam)
def weight22 (r s γ:ℂ):ℂ:=2*γ*r^2/s

theorem spectral_weight_entries {r d s Z p b γ lam:ℂ}
    (rn:r≠0) (sn:s≠0) (Tn:total r d s Z p γ lam≠0) (en:ell r d s Z lam≠0):
    formA r d s Z p b γ lam*2/(s*ell r d s Z lam)+
      formC r d s Z p γ lam*freqNormalX r d s Z p b γ lam=
      weight11 r d s Z p γ lam ∧
    formC r d s Z p γ lam*freqNormalW r d s Z p γ lam=weight12 r d s Z p γ lam ∧
    formK r d s Z p γ lam*freqNormalX r d s Z p b γ lam-
      formD r d s Z p b γ lam*2/(s*ell r d s Z lam)=weight12 r d s Z p γ lam ∧
    formK r d s Z p γ lam*freqNormalW r d s Z p γ lam=weight22 r s γ:=by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [formA,formC,freqNormalX,normalShiftJet,normalFreqShift,weight11]
    rw [ellJet_simplification rn]
    dsimp [scalarGradientJet,lapseJet]
    field_simp [rn,sn,Tn,en]
    dsimp [total,ell];ring
  · dsimp [formC,freqNormalW,weight12]
    field_simp [sn,Tn,en] <;> ring
  · dsimp [formK,formD,freqNormalX,normalShiftJet,normalFreqShift,weight12]
    rw [ellJet_simplification rn]
    dsimp [scalarGradientJet,lapseJet]
    field_simp [rn,sn,Tn,en]
    dsimp [total,ell];ring
  · dsimp [formK,freqNormalW,weight22]
    field_simp [sn,Tn,en] <;> ring

theorem kinetic_spectral_inverse {r d s Z p γ lam:ℂ}
    (rn:r≠0) (dn:d≠0) (sn:s≠0) (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) (en:ell r d s Z lam≠0):
    k11 r d s Z lam*weight11 r d s Z p γ lam+k12 r d s Z p lam*weight12 r d s Z p γ lam=1/s^2 ∧
    k11 r d s Z lam*weight12 r d s Z p γ lam+k12 r d s Z p lam*weight22 r s γ=0 ∧
    k12 r d s Z p lam*weight11 r d s Z p γ lam+k22 r s p γ lam*weight12 r d s Z p γ lam=0 ∧
    k12 r d s Z p lam*weight12 r d s Z p γ lam+k22 r s p γ lam*weight22 r s γ=1/s^2:=by
  refine ⟨?_,?_,?_,?_⟩ <;>
    dsimp [k11,k12,k22,weight11,weight12,weight22] <;>
    field_simp [rn,dn,sn,gn,ln,l2,en] <;> ring

open Complex ComplexConjugate

def weight11R (r d s Z p γ lam:ℝ):ℝ:=
  2*d^2*lam*(γ*lam*p^2*r^2+lam+2)/(s*(ellR r d s Z lam)^2)
def weight12R (r d s Z p γ lam:ℝ):ℝ:=2*d*γ*lam*p*r^2/(s*ellR r d s Z lam)
def weight22R (r s γ:ℝ):ℝ:=2*γ*r^2/s

theorem weight_cast (r d s Z p γ lam:ℝ):
    weight11 r d s Z p γ lam=(weight11R r d s Z p γ lam:ℂ) ∧
    weight12 r d s Z p γ lam=(weight12R r d s Z p γ lam:ℂ) ∧
    weight22 r s γ=(weight22R r s γ:ℂ):=by
  refine ⟨?_,?_,?_⟩ <;>
    dsimp [weight11,weight12,weight22,weight11R,weight12R,weight22R,ellR,ell] <;> push_cast <;> rfl

theorem weight_schur_scalar {r d s Z p γ lam:ℝ}
    (rn:r≠0) (sn:s≠0) (gn:γ≠0) (en:ellR r d s Z lam≠0):
    weight11R r d s Z p γ lam-
      (weight12R r d s Z p γ lam)^2/weight22R r s γ=
      2*d^2*lam*(lam+2)/(s*(ellR r d s Z lam)^2):=by
  dsimp [weight11R,weight12R,weight22R]
  field_simp [rn,sn,gn,en] <;> ring

def spectralWeightEnergy (r d s Z p γ lam:ℝ) (X W:ℂ):ℝ:=
  weight11R r d s Z p γ lam*Complex.normSq X+
    2*weight12R r d s Z p γ lam*(conj X*W).re+
    weight22R r s γ*Complex.normSq W

theorem spectral_weight_positive {r d s Z p γ lam:ℝ}
    (rp:0<r) (dp:0<d) (sp:0<s) (gp:0<γ) (lp:0<lam) (ep:0<ellR r d s Z lam)
    (X W:ℂ):
    0≤spectralWeightEnergy r d s Z p γ lam X W ∧
      (spectralWeightEnergy r d s Z p γ lam X W=0 ↔ X=0 ∧ W=0):=by
  have B:0<weight22R r s γ:=by unfold weight22R;positivity
  have l2:0<lam+2:=by linarith
  have h:0<weight11R r d s Z p γ lam-weight12R r d s Z p γ lam^2/weight22R r s γ:=by
    rw [weight_schur_scalar rp.ne' sp.ne' gp.ne' ep.ne'];positivity
  have E:spectralWeightEnergy r d s Z p γ lam X W=
      weight22R r s γ*Complex.normSq (W+(weight12R r d s Z p γ lam/weight22R r s γ:ℝ)*X)+
      (weight11R r d s Z p γ lam-(weight12R r d s Z p γ lam)^2/weight22R r s γ)*Complex.normSq X:=by
    unfold spectralWeightEnergy
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,add_zero,sub_zero]
    field_simp [B.ne'] <;> ring
  rw [E]
  have A0:=mul_nonneg B.le (Complex.normSq_nonneg (W+(weight12R r d s Z p γ lam/weight22R r s γ:ℝ)*X))
  have B0:=mul_nonneg h.le (Complex.normSq_nonneg X)
  refine ⟨add_nonneg A0 B0,?_⟩
  constructor
  · intro e
    have x:=Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (show
      (weight11R r d s Z p γ lam-(weight12R r d s Z p γ lam)^2/weight22R r s γ)*Complex.normSq X=0 by
        linarith)).resolve_left h.ne')
    have w:=Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (show
      weight22R r s γ*Complex.normSq (W+(weight12R r d s Z p γ lam/weight22R r s γ:ℝ)*X)=0 by
        linarith)).resolve_left B.ne')
    rw [x,mul_zero,add_zero] at w
    exact ⟨x,w⟩
  · rintro ⟨rfl,rfl⟩;simp

#print axioms spectral_weight_entries
#print axioms kinetic_spectral_inverse
#print axioms spectral_weight_positive
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
