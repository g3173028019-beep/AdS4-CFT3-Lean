import AdS4CFT3.MellinOddKKFifthSpinEightRay
import AdS4CFT3.MellinOddKKResolvedMixingInvariants
/-!
# Finite-sign reversal in the first radial spin-eight primary

At fixed spin J=8 divide the first radial weight by its threshold
weight, both obtained from independent levels of the Barnes–Mack
triangular reconstruction. Leading large-charge factorization would
replace that ratio by p. The sign of this leading-order error changes
exactly between the odd charges p=523 and p=525.
-/
namespace AdS4CFT3.MellinOddKKSpinEightRadialScan
open MellinOddKKPhysicalBlockRecovery (Expansion recovery)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKResolvedMixingInvariants (regular)
noncomputable section

def numerator (p:ℝ):ℝ:=p^3-515*p^2-4888*p+13952
def shift (g:ℕ→ℕ→ℝ) (p:ℝ):ℝ:=g 1 4/g 0 4-p

theorem exact_shift {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g):
    shift g p= -numerator p/(19*p*(p+17)*(2*p+23)) := by
  unfold shift
  rw [recovery hp H, recovery hp H,MellinOddKKFifthSpinEightRay.primary hp,
    MellinOddKKFourthUniversalPrimary.complete hp 0 4 (by decide)]
  have ppos:0<(p:ℝ):=by exact_mod_cast (zero_lt_one.trans hp)
  simp [MellinOddKKFifthTriangle.table,MellinOddKKFourthTriangle.table,MellinOddKKFifthTriangle.spin8,
    MellinOddKKFourthTriangle.spin8,numerator]
  field_simp (disch:=positivity);ring

theorem early {p:ℝ} (lo:3≤p) (hi:p≤523):numerator p<0 := by
  let u:=p-3
  have z:0≤u:=sub_nonneg.mpr lo
  have top:u≤520:=by dsimp [u];linarith
  have a:u^3≤520*u^2:=by simpa only [pow_succ' u 2] using mul_le_mul_of_nonneg_right top (sq_nonneg u)
  have c:u*u≤520*u:=mul_le_mul_of_nonneg_right top z
  have E:numerator p=u^3-506*u^2-7951*u-5320:=by unfold numerator u;ring
  rw [E];nlinarith only [z,a,c]

theorem late {p:ℝ} (lo:525≤p):0<numerator p := by
  let u:=p-525
  have z:0≤u:=sub_nonneg.mpr lo
  have E:numerator p=u^3+1060*u^2+281237*u+204002:=by unfold numerator u;ring
  rw [E];positivity

theorem physical {b:ℕ} {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g):
    (b≤260→0<shift g (oddCharge b)) ∧ (261≤b→shift g (oddCharge b)<0) := by
  rw [exact_shift (regular b) H]
  let p:ℝ:=(oddCharge b:ℝ)
  have P:p=2*(b:ℝ)+3:=by unfold p oddCharge;push_cast;rfl
  have z:3≤p:=by rw [P];linarith [Nat.cast_nonneg (α:=ℝ) b]
  have d:0<19*p*(p+17)*(2*p+23):=by positivity
  constructor
  · intro small
    have c:(b:ℝ)≤260:=by exact_mod_cast small
    exact div_pos (neg_pos.mpr (early z (by linarith [P]))) d
  · intro large
    have c:261≤(b:ℝ):=by exact_mod_cast large
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (late (by linarith [P]:525≤p))) d

/-- The sign switch comes from a nonzero asymptotic offset. Its
next correction is fixed by the same fifth-diagonal data. -/
def scaledError (u:ℝ):ℝ:=(1087+10167*u-27904*u^2)/(38*(1+17*u)*(2+23*u))

theorem next_term {b:ℕ} {g:ℕ→ℕ→ℝ} (H:Expansion (oddCharge b) g):
    let p:=MellinOddKKLargeChargeObservables.charge b
    p*(shift g p+1/38)=scaledError p⁻¹ := by
  let p:=MellinOddKKLargeChargeObservables.charge b
  have P:0<p:=MellinOddKKLargeChargeObservables.charge_positive b
  change p*(shift g (oddCharge b)+1/38)=scaledError p⁻¹
  rw [exact_shift (regular b) H]
  change p*(-numerator p/(19*p*(p+17)*(2*p+23))+1/38)=_
  unfold numerator scaledError
  field_simp (disch:=positivity) <;> ring

open Filter
open scoped Topology

theorem limiting_correction {g:ℕ→ℕ→ℕ→ℝ} (H:∀b,Expansion (oddCharge b) (g b)):
    Tendsto (fun b=>MellinOddKKLargeChargeObservables.charge b*
      (shift (g b) (oddCharge b)+1/38)) atTop (𝓝 (1087/76)) := by
  have C:ContinuousAt scaledError 0:=by unfold scaledError;fun_prop (disch:=norm_num)
  have v:scaledError 0=1087/76:=by norm_num [scaledError]
  have E (b:ℕ):MellinOddKKLargeChargeObservables.charge b*(shift (g b) (oddCharge b)+1/38)=
      scaledError (MellinOddKKLargeChargeObservables.charge b)⁻¹:=next_term (H b)
  simpa only [E,Function.comp_def,v] using C.tendsto.comp
    (MellinOddKKLargeChargeObservables.inverse_charge.mono_right nhdsWithin_le_nhds)

#print axioms limiting_correction
#print axioms physical
end
end AdS4CFT3.MellinOddKKSpinEightRadialScan
