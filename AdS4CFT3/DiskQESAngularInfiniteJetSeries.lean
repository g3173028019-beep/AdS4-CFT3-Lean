import AdS4CFT3.DiskQESAngularInfiniteModeJetBounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Actual termwise differentiability of the infinite physical Fourier graph

For summable continuous source amplitudes and a common compact
rim support gap, all six spatial Fourier jet series converge
absolutely and locally uniformly. The derivative-series
theorem is applied on genuine open compact subintervals
of the physical radial chart and the entire angle line.
This establishes the actual first and second derivatives
of the summed graph, including the mixed derivative, rather
than merely writing formal differentiated Fourier series.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
variable {ι : Type*}

def infinitePhysicalGraph (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  positiveInfiniteLeading n α j (t,φ)
def infiniteModeR (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑'i,realModeR (n i) (α i) (positiveLeadingResponse (n i) (j i)) t φ
def infiniteModeA (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑'i,realModeA (n i) (α i) (positiveLeadingResponse (n i) (j i)) t φ
def infiniteModeRR (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑'i,realModeRR (n i) (α i) (positiveLeadingResponse (n i) (j i)) t φ
def infiniteModeRA (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑'i,realModeRA (n i) (α i) (positiveLeadingResponse (n i) (j i)) t φ
def infiniteModeAA (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑'i,realModeAA (n i) (α i) (positiveLeadingResponse (n i) (j i)) t φ

structure InfiniteJetIdentities (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) : Prop where
  heightRadial : HasDerivAt (fun x=>infinitePhysicalGraph n α j x φ) (infiniteModeR n α j t φ) t
  heightAngular : HasDerivAt (infinitePhysicalGraph n α j t) (infiniteModeA n α j t φ) φ
  radialRadial : HasDerivAt (fun x=>infiniteModeR n α j x φ) (infiniteModeRR n α j t φ) t
  angularRadial : HasDerivAt (fun x=>infiniteModeA n α j x φ) (infiniteModeRA n α j t φ) t
  radialAngular : HasDerivAt (infiniteModeR n α j t) (infiniteModeRA n α j t φ) φ
  angularAngular : HasDerivAt (infiniteModeA n α j t) (infiniteModeAA n α j t φ) φ

theorem sum_deriv_on_interval {M : ι→ℝ} (MS : Summable M) {b c t : ℝ} (T : t∈Ioo b c)
    {f g : ι→ℝ→ℝ} (D : ∀i,∀x∈Ioo b c,HasDerivAt (f i) (g i x) x)
    (B : ∀i,∀x∈Ioo b c,‖g i x‖≤M i) (S : Summable (fun i=>f i t)):
    HasDerivAt (fun x=>∑'i,f i x) (∑'i,g i t) t :=
  hasDerivAt_tsum_of_isPreconnected MS isOpen_Ioo (convex_Ioo b c).isPreconnected D B T S T

theorem positive_infinite_jet_identities_subchart {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ)
    {b c d t : ℝ} (B : 0<b) (BC : b≤c) (CD : c<d) (D : d<1) (T : t∈Ioo b c) (φ : ℝ):
    InfiniteJetIdentities n α j t φ := by
  let u:=fun i=>positiveLeadingResponse (n i) (j i)
  let E:=fun i=>M i*interiorJetEnvelope b c d a
  have ES:Summable E:=H.amplitude_summable.mul_right _
  have U (i:ι) (x:ℝ) (X:x∈Icc b c):radialC2 (u i):=
    (actual_positive_leading_mode (H.uniform.positive i) (H.uniform.source i)).physical.equation.jets
  have W (x:ℝ) (X:x∈Ioo b c):x∈Ioo (0:ℝ) 1:=⟨B.trans X.1,X.2.trans (CD.trans D)⟩
  have C (i:ι) (x:ℝ) (X:x∈Icc b c) (θ:ℝ):
      ‖u i x*cos ((n i:ℝ)*θ+α i)‖≤E i ∧ ‖realModeR (n i) (α i) (u i) x θ‖≤E i ∧
      ‖realModeA (n i) (α i) (u i) x θ‖≤E i ∧ ‖realModeRR (n i) (α i) (u i) x θ‖≤E i ∧
      ‖realModeRA (n i) (α i) (u i) x θ‖≤E i ∧ ‖realModeAA (n i) (α i) (u i) x θ‖≤E i :=
    positive_mode_all_interior_jets_bound (H.uniform.positive i) (α i) (H.uniform.source i)
      H.uniform.gap (H.amplitude_nonneg i) B BC CD D (H.amplitude_bound i) (H.uniform.rim_gap i) X θ
  have SH:Summable (fun i=>u i t*cos ((n i:ℝ)*φ+α i)):=
    Summable.of_norm_bounded ES (fun i=>(C i t (Ioo_subset_Icc_self T) φ).1)
  have SR:Summable (fun i=>realModeR (n i) (α i) (u i) t φ):=
    Summable.of_norm_bounded ES (fun i=>(C i t (Ioo_subset_Icc_self T) φ).2.1)
  have SA:Summable (fun i=>realModeA (n i) (α i) (u i) t φ):=
    Summable.of_norm_bounded ES (fun i=>(C i t (Ioo_subset_Icc_self T) φ).2.2.1)
  constructor
  · apply sum_deriv_on_interval ES T (f:=fun i x=>u i x*cos ((n i:ℝ)*φ+α i))
      (g:=fun i x=>realModeR (n i) (α i) (u i) x φ) _ _ SH
    · intro i x X
      exact (((U i x (Ioo_subset_Icc_self X)) x (W x X)).1.hasDerivAt).mul_const _
    · intro i x X;exact (C i x (Ioo_subset_Icc_self X) φ).2.1
  · apply hasDerivAt_tsum ES (g:=fun i θ=>u i t*cos ((n i:ℝ)*θ+α i))
      (g':=fun i θ=>realModeA (n i) (α i) (u i) t θ) _ _ SH
    · intro i θ
      apply ((((hasDerivAt_id' θ).const_mul (n i:ℝ)).add_const (α i)).cos.const_mul (u i t)).congr_deriv
      unfold realModeA;ring
    · intro i θ;exact (C i t (Ioo_subset_Icc_self T) θ).2.2.1
  · apply sum_deriv_on_interval ES T (f:=fun i x=>realModeR (n i) (α i) (u i) x φ)
      (g:=fun i x=>realModeRR (n i) (α i) (u i) x φ) _ _ SR
    · intro i x X
      exact (((U i x (Ioo_subset_Icc_self X)) x (W x X)).2.hasDerivAt).mul_const _
    · intro i x X;exact (C i x (Ioo_subset_Icc_self X) φ).2.2.2.1
  · apply sum_deriv_on_interval ES T (f:=fun i x=>realModeA (n i) (α i) (u i) x φ)
      (g:=fun i x=>realModeRA (n i) (α i) (u i) x φ) _ _ SA
    · intro i x X
      exact (((U i x (Ioo_subset_Icc_self X)) x (W x X)).1.hasDerivAt.const_mul (-(n i:ℝ))).mul_const _
    · intro i x X;exact (C i x (Ioo_subset_Icc_self X) φ).2.2.2.2.1
  · apply hasDerivAt_tsum ES (g:=fun i θ=>realModeR (n i) (α i) (u i) t θ)
      (g':=fun i θ=>realModeRA (n i) (α i) (u i) t θ) _ _ SR
    · intro i θ
      apply ((((hasDerivAt_id' θ).const_mul (n i:ℝ)).add_const (α i)).cos.const_mul (deriv (u i) t)).congr_deriv
      unfold realModeRA;ring
    · intro i θ;exact (C i t (Ioo_subset_Icc_self T) θ).2.2.2.2.1
  · apply hasDerivAt_tsum ES (g:=fun i θ=>realModeA (n i) (α i) (u i) t θ)
      (g':=fun i θ=>realModeAA (n i) (α i) (u i) t θ) _ _ SA
    · intro i θ
      apply ((((hasDerivAt_id' θ).const_mul (n i:ℝ)).add_const (α i)).sin.const_mul (-(n i:ℝ)*u i t)).congr_deriv
      unfold realModeAA;ring
    · intro i θ;exact (C i t (Ioo_subset_Icc_self T) θ).2.2.2.2.2

theorem positive_infinite_jet_identities {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    InfiniteJetIdentities n α j t φ :=
  positive_infinite_jet_identities_subchart H α (b:=t/2) (c:=(t+1)/2) (d:=(t+3)/4)
    (by linarith only [T.1]) (by linarith) (by linarith only [T.2]) (by linarith only [T.2])
    ⟨by linarith only [T.1],by linarith only [T.2]⟩ φ

#print axioms positive_infinite_jet_identities
end AdS4CFT3.DiskQES.Angular
