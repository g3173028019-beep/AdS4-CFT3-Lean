import AdS4CFT3.DistantDiskFLMScalarNormalizedGreen
import AdS4CFT3.DistantDiskFLMBulkExchange

/-!
# Generic physical free massive scalar leading FLM mutual information

The normalized arbitrary real Δ>1/2 kernel supplies the actual
bulk propagator in the separated-disk exchange; no arbitrary
regular factor remains. We retain the standard physical replica
bilinear/OPE input (and rigorously stated little-o remainder),
then derive the same leading scalar coefficient for both admissible
quantization branches including the BF dimension.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

def exchangeNormalization (d L : ℝ) := greenNormalization d L*(2:ℝ)^d

def actualSeparatedGreen (d L z a x : ℝ) := normalizedGreen d L (chord a (1/x) z)

theorem half_chord_pos {z a x : ℝ} (Z : 0<z) (A : 0<a) (X : 0<x) :
    0<DistantDiskFLM.halfChord z a x := by
  unfold DistantDiskFLM.halfChord DistantDiskFLM.chordCore; positivity

theorem inverse_chord_exchange {z a x : ℝ} (Z : 0<z) (A : 0<a) (X : 0<x) :
    (chord a (1/x) z)⁻¹=2*DistantDiskFLM.halfChord z a x := by
  have N:1+(z^2+a^2)*x^2≠0:=by positivity
  have Q:1/x^2+z^2+a^2≠0:=by positivity
  unfold chord DistantDiskFLM.halfChord DistantDiskFLM.chordCore
  field_simp [Z.ne',A.ne',X.ne',N,Q] <;>ring

theorem exact_physical_distant_propagator {d L z a x : ℝ} (Z : 0<z) (A : 0<a) (X : 0<x):
    actualSeparatedGreen d L z a x=
      DistantDiskFLM.propagator d (exchangeNormalization d L) z a (hyperSeries d 0) x := by
  have E:=inverse_chord_exchange Z A X
  have T:invariantArgument (chord a (1/x) z)=(2*DistantDiskFLM.halfChord z a x)^2:=by
    unfold invariantArgument
    rw [←E,inv_pow,one_div]
  unfold actualSeparatedGreen normalizedGreen invariantGreen monomialSeries DistantDiskFLM.propagator exchangeNormalization
  rw [T,Real.rpow_neg_eq_inv_rpow,E,
    Real.mul_rpow (by norm_num : (0:ℝ)≤2) (half_chord_pos Z A X).le]
  ring

def physicalExchange (N : ℕ) (d L r R z a x : ℝ) :=
  (N:ℝ)/2*(∫s:ℝ,DistantDiskFLM.kernel d s)*
  DistantDiskFLM.twistFactor d (exchangeNormalization d L) r z*
  DistantDiskFLM.twistFactor d (exchangeNormalization d L) R a*
  (actualSeparatedGreen d L z a x)^2

theorem physical_exchange_eq {N : ℕ} {d L r R z a x : ℝ}
    (Z : 0<z) (A : 0<a) (X : 0<x) :
    physicalExchange N d L r R z a x=
      DistantDiskFLM.exchange N d (exchangeNormalization d L) r R z a (hyperSeries d 0) x := by
  unfold physicalExchange DistantDiskFLM.exchange
  rw [exact_physical_distant_propagator Z A X]

theorem massive_scalar_FLM {d L r R z a : ℝ} (D : 1/2<d) (P : 0<L)
    (rP : 0<r) (RP : 0<R) (Z : 0<z) (A : 0<a) (N : ℕ) {I : ℝ→ℝ}
    (OPE : Tendsto (fun x=>(I x-physicalExchange N d L r R z a x)/x^(4*d))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x=>I x/x^(4*d)) (𝓝[>] 0)
      (𝓝 ((N:ℝ)*(sqrt π*Gamma (2*d+1)/(4*Gamma (2*d+3/2)))*(r*R)^(2*d))) := by
  have V:0<exchangeNormalization d L:=mul_pos (normalized_constant_pos D P) (by positivity)
  have H:ContinuousAt (hyperSeries d 0) 0:=(hyper_derivative D 0 (by norm_num : |(0:ℝ)|<1)).continuousAt
  apply DistantDiskFLM.leading_scalar_FLM (by linarith only [D]) V.ne' rP RP Z A H (hyper_at_zero d) N
  apply OPE.congr'
  filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
  rw [physical_exchange_eq Z A X]

#print axioms massive_scalar_FLM
end AdS4CFT3.DistantDiskFLM.ScalarGreen
