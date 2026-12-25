import AdS4CFT3.TwistedFlavorPhysicalIndexCoefficient
/-! # A non-round degeneracy of the measured selected-handle/round-sphere ratio
Once both independently normalized microscopic observables are known,
the sign of their deviation from the round value two can be read off
from the two geometric means and the two within-doublet splittings.
There is no universal strict enhancement away from the round point.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate Baryonic Physical
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def pairMean (a b:ℝ):=sqrt (a*b)
def pairAnisotropy (a b:ℝ):=(a+b)/pairMean a b

theorem measured_shape_split {D:Charges}(H:D.positive) :
    normalizedHandleShape D-(D.a+D.b+D.c+D.d)/Real.pi=
      (pairMean D.a D.b-pairMean D.c D.d)*(pairAnisotropy D.c D.d-pairAnisotropy D.a D.b)/Real.pi:=by
  let u:=pairMean D.a D.b;let v:=pairMean D.c D.d
  obtain ⟨ha,hb,hc,hd⟩:=H
  have up:0<u:=sqrt_pos.mpr (mul_pos ha hb);have vp:0<v:=sqrt_pos.mpr (mul_pos hc hd)
  have u2:u^2=D.a*D.b:=sq_sqrt (mul_nonneg ha.le hb.le)
  have v2:v^2=D.c*D.d:=sq_sqrt (mul_nonneg hc.le hd.le)
  have root:sqrt D.prod=u*v:=by unfold Charges.prod;rw [mul_assoc (D.a*D.b),sqrt_mul (mul_pos ha hb).le];rfl
  have left:(1/D.a+1/D.b)*u=(D.a+D.b)/u:=by
    rw [eq_div_iff up.ne'];field_simp [ha.ne',hb.ne'];linear_combination (D.a+D.b)*u2
  have right:(1/D.c+1/D.d)*v=(D.c+D.d)/v:=by
    rw [eq_div_iff vp.ne'];field_simp [hc.ne',hd.ne'];linear_combination (D.c+D.d)*v2
  have m:u*v*inverseChargeSum D=v*((D.a+D.b)/u)+u*((D.c+D.d)/v):=by
    rw [←left,←right];unfold inverseChargeSum;ring
  unfold normalizedHandleShape;rw [root,m]
  change (v*((D.a+D.b)/u)+u*((D.c+D.d)/v))/Real.pi-(D.a+D.b+D.c+D.d)/Real.pi=
    (u-v)*((D.c+D.d)/v-(D.a+D.b)/u)/Real.pi
  field_simp [up.ne',vp.ne',Real.pi_ne_zero];ring

theorem degeneracy_without_roundness {p:Region} {η:ℝ} (h:Independent.allowed p η) :
    let D:=sortedD p η
    normalizedHandleShape D=2 ↔ pairMean D.a D.b=pairMean D.c D.d ∨
      pairAnisotropy D.a D.b=pairAnisotropy D.c D.d := by
  let D:=sortedD p η;have e:=measured_shape_split (sorted_pos h)
  have s:D.a+D.b+D.c+D.d=2*Real.pi:=by dsimp [D,sortedD];ring
  change normalizedHandleShape D-(D.a+D.b+D.c+D.d)/Real.pi=_ at e
  rw [s,mul_div_cancel_right₀ _ Real.pi_ne_zero] at e
  constructor
  · intro eq;rw [eq,sub_self] at e
    have pr: (pairMean D.a D.b-pairMean D.c D.d)*(pairAnisotropy D.c D.d-pairAnisotropy D.a D.b)=0:=
      (div_eq_zero_iff.mp e.symm).resolve_right Real.pi_ne_zero
    exact (mul_eq_zero.mp pr).imp sub_eq_zero.mp (fun h=>(sub_eq_zero.mp h).symm)
  · rintro (m|m)
    · rw [m,sub_self,zero_mul,zero_div] at e;exact sub_eq_zero.mp e
    · rw [m,sub_self,mul_zero,zero_div] at e;exact sub_eq_zero.mp e

/-- A whole strictly split physical line, not just the completely round
point: the original selected microscopic handle over the independent round
sphere free energy has exactly the universal value two. -/
theorem physical_equal_doublet_flat_line {p:Region} {k:ℕ} (hk:0<k)
    (split:0<p.α) (equalSplit:p.α=p.β) :
    Tendsto (fun n:ℕ=>Real.log ‖physicalHandle k p 0 (chosen n hk p 0)‖/
      (-Real.log (QuantumGas.reducedPartition k n))) atTop (𝓝 2) := by
  have h:Independent.allowed p 0:=by
    unfold Independent.allowed lower upper;constructor <;>linarith only [p.total,equalSplit]
  have b:0<p.β:=equalSplit ▸ split
  have E:normalizedHandleShape (sortedD p 0)=2:=(degeneracy_without_roundness h).mpr (Or.inl (by
    simp only [sortedD,add_zero,sub_zero,equalSplit]))
  rw [←E]
  exact genuine_selected_handle_over_round hk split b h _ (fun n=>chosen_state n hk h)

#print axioms physical_equal_doublet_flat_line
#print axioms degeneracy_without_roundness
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
