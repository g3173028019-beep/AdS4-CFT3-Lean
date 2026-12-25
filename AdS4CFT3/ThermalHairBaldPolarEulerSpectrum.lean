import AdS4CFT3.ThermalHairBaldPolarEulerGammaDivisor
import AdS4CFT3.ThermalHairBaldPolarEulerRetarded
import AdS4CFT3.ThermalHairBaldPolarOvertoneBoundary

/-!
# Pole loci, orders, and nontrivial Einstein modes at the same frequencies

The meromorphic continuation meant here is the explicit continuation
of the unit physical metric-pressure response from Re z>0, *not* a
choice to define the response by continuation before solving the radial
problem. Every listed frequency also has a regular future-ingoing
source-free Einstein metric from the independently terminated polynomial
construction. At the compact threshold the pressure really has a
double pole; we do not infer two independent eigenvectors from that.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open Set Filter Complex
open scoped Topology

def weightP (lam : ℝ) : ℂ :=(lam:ℂ)*((lam:ℂ)+2)/8

theorem weightP_positive {lam : ℝ} (lp : 0<lam) : weightP lam≠0 :=by
  apply div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr lp.ne') _) (by norm_num)
  exact_mod_cast (show lam+2≠0 by linarith)

theorem pressure_as_continuation (lam : ℝ) (z : ℂ) :
    pressureCoefficient lam z=weightP lam*gammaWave (rootShift lam) z :=by
  rw [pressureCoefficient,quotient_branch];rfl

theorem upper_identification {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0<z.re)
    (γ : ℂ) (M : ℝ→ℂ) :
    ∃X : Driven lam z γ M 1,metricPressure lam z X.h X.j=weightP lam*gammaWave (rootShift lam) z :=by
  have n:z≠0:=fun e=>by simpa [e] using zp
  obtain ⟨X,_,_,P,_⟩:=source_driven lp zp.le n γ 1 M
  exact ⟨X,by simpa only [mul_one,pressure_as_continuation] using P⟩

theorem regular_pressure_elsewhere {lam : ℝ} {z : ℂ}
    (h : ∀n : ℕ,z≠poleAt n (rootShift lam) ∧ z≠poleAt n (-(rootShift lam))) :
    AnalyticAt ℂ (pressureCoefficient lam) z :=by
  have c:AnalyticAt ℂ (fun _ : ℂ=>weightP lam) z:=analyticAt_const
  have e:pressureCoefficient lam=(fun q=>weightP lam*gammaWave (rootShift lam) q):=funext (pressure_as_continuation lam)
  rw [e];exact c.mul (regular_off_tower h)

theorem at_branch_zero {lam : ℝ} (δ : ℂ) (sq : δ^2=1/4-(lam:ℂ)) (n : ℕ) :
    (poleAt n δ+2*(n:ℂ))*(poleAt n δ+2*(n:ℂ)+1)+(lam:ℂ)=0 :=by
  dsimp [poleAt];linear_combination (norm:=ring) sq

theorem shifted_regular_metric {lam : ℝ} (lp : 0<lam) {δ : ℂ} (sq : δ^2=1/4-(lam:ℂ))
    (n : ℕ) (γ : ℂ) (M : ℝ→ℂ) :
    let z:=poleAt n δ
    let w:=Overtone.overtoneMetric n lam z
    z.re<0 ∧ Einstein M γ lam z w ∧
    Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z w (phase z)
      (Overtone.ingoing n lam z) (Overtone.ingoing n lam z 1) ∧
    MetricTrace z w 0 (Overtone.boundaryH lam z) (Overtone.boundaryJ lam z) ∧
    -(Overtone.boundaryJ lam z+z*Overtone.boundaryH lam z)/2=z ∧ z≠0 :=by
  have h:=Overtone.physical_tower n lp (at_branch_zero δ sq n) γ M
  exact ⟨by linarith [h.1,Nat.cast_nonneg (α:=ℝ) n],h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩

theorem simple_pressure_both_towers {lam : ℝ} (lp : 0<lam) (l : lam≠1/4) (n : ℕ) :
    ∀δ∈({rootShift lam,-rootShift lam}:Set ℂ),∃c : ℂ,c≠0 ∧
    Tendsto (fun z=>(z-poleAt n δ)*pressureCoefficient lam z) (𝓝[≠]poleAt n δ) (𝓝 c) :=by
  have δ:=rootShift lam
  have nn:rootShift lam≠0:=by
    intro e
    have s:=root_square lam;rw [e,zero_pow (by decide : 2≠0)] at s
    have v:(lam:ℂ)=1/4:=by linear_combination (norm:=ring) s
    apply l;have q:=congrArg Complex.re v;simpa using q
  have S:|(rootShift lam).re|<1/2:=by rw [abs_of_nonneg (compact_range lp).1];exact (compact_range lp).2
  intro q hq
  rcases (show q=rootShift lam ∨ q= -rootShift lam by simpa using hq) with e|e
  · subst q;obtain ⟨c,cn,T⟩:=simple_quotient S nn n
    exact ⟨_,mul_ne_zero (weightP_positive lp) cn,(T.const_mul (weightP lam)).congr' (Eventually.of_forall (fun z=>by dsimp only;rw [pressure_as_continuation];ring))⟩
  · subst q
    have s:|(-rootShift lam).re|<1/2:=by simpa only [Complex.neg_re,abs_neg] using S
    obtain ⟨c,cn,T⟩:=simple_quotient s (neg_ne_zero.mpr nn) n
    exact ⟨_,mul_ne_zero (weightP_positive lp) cn,(T.const_mul (weightP lam)).congr' (Eventually.of_forall (fun z=>by dsimp only;rw [pressure_as_continuation,branch_symmetry];ring))⟩

theorem threshold_second_order (n : ℕ) :
    ∃c : ℂ,c≠0 ∧ Tendsto (fun z=>(z-poleAt n 0)^2*pressureCoefficient (1/4) z)
      (𝓝[≠]poleAt n 0) (𝓝 c) :=by
  obtain ⟨c,nc,t⟩:=double_quotient n
  have h:rootShift (1/4)=0:=by norm_num [rootShift]
  refine ⟨_,mul_ne_zero (weightP_positive (by norm_num : 0<(1/4:ℝ))) nc,(t.const_mul (weightP (1/4))).congr' ?_⟩
  filter_upwards with z;rw [pressure_as_continuation,h];ring

#print axioms regular_pressure_elsewhere
#print axioms shifted_regular_metric
#print axioms simple_pressure_both_towers
#print axioms threshold_second_order
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
