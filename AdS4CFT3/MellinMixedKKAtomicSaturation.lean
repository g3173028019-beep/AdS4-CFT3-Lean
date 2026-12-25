import AdS4CFT3.MellinMixedKKSixMomentAngularEnvelope
/-!
# When is a finite-moment optical enclosure attained?

A finite collection of allowed internal angles and positive weights is
an ordinary probability measure, not merely a formal linear functional.
If it reproduces six angular moments and places its support at the
zeros of a signed Hermite residual, its transform *saturates* the
corresponding rational KK envelope, simultaneously at every x.
-/
namespace AdS4CFT3.MellinMixedKKAtomicSaturation
open MeasureTheory Finset Real Set
open MellinMixedKKSixMomentHermite (moments Side poly reverse cut response hermite lower upper
  gden_pos lden_pos reverse_gauss reverse_lobatto lower_recovered upper_recovered)
open MellinMixedKKSixMomentAngularEnvelope (Supported Six signal evaluate denominator)
noncomputable section

structure Rule (n:ℕ) where
  node:Fin n→ℝ
  weight:Fin n→ℝ
  positive:∀i,0<weight i
  allowed:∀i,node i∈Icc (1/2:ℝ) 1
  reproduce:∀j:ℕ,j≤5→∑i,weight i*node i^j=moments j

namespace Rule
variable {n:ℕ} (r:Rule n)
def law:Measure (Fin n):=∑i,ENNReal.ofReal (r.weight i) • Measure.dirac i

theorem unit_mass:∑i,r.weight i=1:=by simpa [moments] using r.reproduce 0 (by decide)

instance probability:IsProbabilityMeasure r.law:=by
  constructor
  unfold law;rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>(r.positive i).le),r.unit_mass,ENNReal.ofReal_one]

theorem integrate (f:Fin n→ℝ):(∫i,f i ∂r.law)=∑i,r.weight i*f i :=by
  unfold law
  have h (i:Fin n):Integrable f (ENNReal.ofReal (r.weight i) • Measure.dirac i):=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure (fun i _=>h i)]
  apply sum_congr rfl;intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (r.positive i).le];rfl

theorem supported:Supported r.node r.law:=Filter.Eventually.of_forall r.allowed

theorem data:Six r.node r.law:=by
  intro j small;rw [r.integrate];exact r.reproduce j small

theorem attained (s:Side) (root:∀i,poly s (r.node i)=0) {x:ℝ} (hx:0<x) (hu:x≤1):
    signal r.node r.law x=response s (1-x)/reverse s (1-x) :=by
  let z:=1-x
  have D:0<reverse s z:=by
    cases s
    · rw [reverse_gauss];positivity [gden_pos hx.le]
    · rw [reverse_lobatto];positivity [lden_pos hx.le]
  have e (i:Fin n):cut s z (r.node i)=reverse s z*(1/(1-z*r.node i)):=by
    have R:=hermite s z (r.node i)
    rw [root,mul_zero,sub_zero] at R
    rw [mul_one_div];exact (eq_div_iff (hx.trans_le (denominator (r.allowed i) hu)).ne').2 R
  have a:=evaluate (measurable_of_countable r.node) r.supported r.data s z
  simp only [e,integral_const_mul] at a
  change signal r.node r.law x=response s z/reverse s z
  apply (eq_div_iff D.ne').2
  simpa only [signal,z,mul_comm (reverse s _) _] using a

theorem lower_law (root:∀i,poly .gauss (r.node i)=0) {x:ℝ} (hx:0<x) (hu:x≤1):
    signal r.node r.law x=lower x :=(r.attained _ root hx hu).trans (lower_recovered hx.le)

theorem upper_law (root:∀i,poly .lobatto (r.node i)=0) {x:ℝ} (hx:0<x) (hu:x≤1):
    signal r.node r.law x=upper x :=(r.attained _ root hx hu).trans (upper_recovered hx)
end Rule

#print axioms Rule.attained
end
end AdS4CFT3.MellinMixedKKAtomicSaturation
