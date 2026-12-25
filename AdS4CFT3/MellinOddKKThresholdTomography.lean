import AdS4CFT3.MellinOddKKThresholdChargeRank
import AdS4CFT3.MellinOddKKResolvedMixingInvariants
/-!
# Charge-scan tomography and degeneration at large external charge

Full rank is a statement at each finite charge. Measuring at six
different exterior charges exactly determines six spin weights, but
does not guarantee a uniformly well-conditioned experiment. The actual
0,2,4 spin subscan already has determinant of order p⁻⁶, with an exact
coefficient and an explicit finite-p expression.
-/
namespace AdS4CFT3.MellinOddKKThresholdTomography
open Matrix Real Filter
open scoped Topology
open MellinOddKKThresholdChargeRank (data full_det)
open MellinOddKKPhysicalBlockRecovery (Expansion recovery)
open MellinOddKKLargeChargeObservables (charge charge_positive inverse_charge)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
noncomputable section
set_option maxHeartbeats 5000000

def observations {k:ℕ} (b:ℕ) (l:Fin k→ℕ) (g:ℕ→ℕ→ℕ→ℝ):Matrix (Fin k) (Fin k) ℝ:=
  fun i j=>g (b+2*l i) 0 (l j)

theorem readout {k:ℕ} (b:ℕ) (l:Fin k→ℕ) {g:ℕ→ℕ→ℕ→ℝ}
    (H:∀n,Expansion (oddCharge n) (g n)):observations b l g=data b l := by
  ext i j;unfold observations data
  exact recovery (MellinOddKKResolvedMixingInvariants.regular _) (H _) _ _

theorem injective_scan {k:ℕ} (b:ℕ) {l:Fin k→ℕ} (inj:Function.Injective l) (range:∀j,l j≤5)
    {g:ℕ→ℕ→ℕ→ℝ} (H:∀n,Expansion (oddCharge n) (g n)):
    Function.Injective (observations b l g).mulVec := by
  rw [readout _ _ H];exact Matrix.mulVec_injective_of_det_ne_zero (full_det b inj range).ne'

def L1 (p:ℝ):ℝ:=8*p*(p+2)/(3*(p+1)*(p+3))
def L2 (p:ℝ):ℝ:=128*p*(p+2)*(p+4)*(p+6)/(35*(p+1)*(p+3)*(p+5)*(p+7))
def closed (p:ℝ):ℝ:=1048576*(p^6+45*p^5+805*p^4+7275*p^3+34609*p^2+80385*p+67725)/
  (35*(p+1)*(p+3)*(p+5)^2*(p+7)^2*(p+9)^2*(p+11)^2*(p+13)*(p+15))

theorem determinant (b:ℕ):(data b (fun i:Fin 3=>i.val)).det=closed (charge b) := by
  let p:=charge b
  have entry (i j:ℕ) (small:j≤2):(spectrum (oddCharge (b+2*i)) 0 j:ℝ)=
      (match j with |0=>1|1=>L1 (p+4*i)|_=>L2 (p+4*i)) := by
    rw [MellinOddKKFourthUniversalPrimary.complete (MellinOddKKResolvedMixingInvariants.regular (b+2*i)) 0 j (by omega)]
    have t:((oddCharge (b+2*i)):ℝ)=p+4*i:=by unfold p charge oddCharge;push_cast;ring
    rcases j with _|_|_|j
    any_goals omega
    all_goals norm_num [MellinOddKKFourthTriangle.table,MellinOddKKTriangularReplay.proposed,L1,L2,t]
  rw [Matrix.det_fin_three]
  simp only [data,Fin.val_zero,Fin.val_one,show ((2:Fin 3):ℕ)=2 by decide]
  change _=closed p
  rw [entry 0 0 (by decide),entry 1 1 (by decide),entry 2 2 (by decide),entry 1 2 (by decide),
    entry 2 1 (by decide),entry 0 1 (by decide),entry 1 0 (by decide),entry 2 0 (by decide),entry 0 2 (by decide)]
  have hp:0<p:=charge_positive b
  norm_num [L1,L2,closed,add_assoc]
  field_simp (disch:=positivity);ring

def germ (u:ℝ):ℝ:=1048576*(1+45*u+805*u^2+7275*u^3+34609*u^4+80385*u^5+67725*u^6)/
  (35*(1+u)*(1+3*u)*(1+5*u)^2*(1+7*u)^2*(1+9*u)^2*(1+11*u)^2*(1+13*u)*(1+15*u))

theorem chart {p:ℝ} (hp:0<p):p^6*closed p=germ p⁻¹ := by
  unfold closed germ;field_simp (disch:=positivity) <;> ring

theorem large_charge {g:ℕ→ℕ→ℕ→ℝ} (H:∀n,Expansion (oddCharge n) (g n)):
    Tendsto (fun b=>charge b^6*(observations b (fun i:Fin 3=>i.val) g).det) atTop (𝓝 (1048576/35)) := by
  have cont:ContinuousAt germ 0:=by unfold germ;fun_prop (disch:=norm_num)
  have v:germ 0=1048576/35:=by norm_num [germ]
  simpa only [readout _ _ H,determinant,chart (charge_positive _),Function.comp_def,v] using
    cont.tendsto.comp (inverse_charge.mono_right nhdsWithin_le_nhds)

#print axioms injective_scan
#print axioms large_charge
end
end AdS4CFT3.MellinOddKKThresholdTomography
