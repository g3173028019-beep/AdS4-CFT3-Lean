import AdS4CFT3.DiskQESAngularInfiniteJetSeries

/-!
# Actual sourced Jacobi PDE for a convergent infinite Fourier response

The true summed graph has all six spatial derivative jets.
The Jacobi equation is obtained by termwise differentiation
of the actual convergent series and exact cancellation of
the radial w n² potential against the angular second
derivative for every physical Green mode. The source is the
actual absolutely convergent Fourier series of the supplied
continuous compact-interior coefficients. No formal series
differentiation or finite cutoff remains in this interior
PDE theorem.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk
variable {ι : Type*}

def infiniteAffineForce (n : ι→ℕ) (α : ι→ℝ) (j : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑'i,j i t*cos ((n i:ℝ)*φ+α i)

theorem infinite_fourier_force_summable {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Icc (0:ℝ) 1) (φ : ℝ):
    Summable (fun i=>j i t*cos ((n i:ℝ)*φ+α i)) := by
  apply Summable.of_norm_bounded H.amplitude_summable
  intro i;rw [Real.norm_eq_abs,abs_mul]
  exact ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)).trans
    (H.amplitude_bound i t T)

theorem infinite_radial_graph_eq {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (infinitePhysicalGraph n α j) t φ=infiniteModeR n α j t φ :=
  (positive_infinite_jet_identities H α T φ).heightRadial.deriv

theorem infinite_angular_graph_eq {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphAngular (infinitePhysicalGraph n α j) t φ=infiniteModeA n α j t φ :=
  (positive_infinite_jet_identities H α T φ).heightAngular.deriv

theorem infinite_graph_actual_jets {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ):
    InteriorGraphJets (infinitePhysicalGraph n α j) := by
  constructor
  · intro t T φ;exact (positive_infinite_jet_identities H α T φ).heightRadial.differentiableAt
  · intro t T φ;exact (positive_infinite_jet_identities H α T φ).heightAngular.differentiableAt
  · intro t T φ
    apply (positive_infinite_jet_identities H α T φ).radialRadial.differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using infinite_radial_graph_eq H α X φ
  · intro t T φ
    apply (positive_infinite_jet_identities H α T φ).angularRadial.differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using infinite_angular_graph_eq H α X φ
  · intro t T φ
    apply (positive_infinite_jet_identities H α T φ).radialAngular.differentiableAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun θ=>infinite_radial_graph_eq H α T θ
  · intro t T φ
    apply (positive_infinite_jet_identities H α T φ).angularAngular.differentiableAt.congr_of_eventuallyEq
    exact Eventually.of_forall fun θ=>infinite_angular_graph_eq H α T θ

theorem infinite_mode_jet_summable {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    let u:=fun i=>positiveLeadingResponse (n i) (j i)
    Summable (fun i=>realModeR (n i) (α i) (u i) t φ) ∧
    Summable (fun i=>realModeA (n i) (α i) (u i) t φ) ∧
    Summable (fun i=>realModeRR (n i) (α i) (u i) t φ) ∧
    Summable (fun i=>realModeRA (n i) (α i) (u i) t φ) ∧
    Summable (fun i=>realModeAA (n i) (α i) (u i) t φ) := by
  dsimp only
  let b:=t/2
  let c:=(t+1)/2
  let d:=(t+3)/4
  have B:0<b:=by unfold b;linarith only [T.1]
  have BC:b≤c:=by unfold b c;linarith
  have CD:c<d:=by unfold c d;linarith only [T.2]
  have D:d<1:=by unfold d;linarith only [T.2]
  have X:t∈Icc b c:=⟨by unfold b;linarith only [T.1],by unfold c;linarith only [T.2]⟩
  let E:=fun i=>M i*interiorJetEnvelope b c d a
  have ES:Summable E:=H.amplitude_summable.mul_right _
  have A (i:ι):let u:=positiveLeadingResponse (n i) (j i);
    ‖u t*cos ((n i:ℝ)*φ+α i)‖≤E i ∧ ‖realModeR (n i) (α i) u t φ‖≤E i ∧
      ‖realModeA (n i) (α i) u t φ‖≤E i ∧ ‖realModeRR (n i) (α i) u t φ‖≤E i ∧
      ‖realModeRA (n i) (α i) u t φ‖≤E i ∧ ‖realModeAA (n i) (α i) u t φ‖≤E i :=
    positive_mode_all_interior_jets_bound (H.uniform.positive i) (α i) (H.uniform.source i)
      H.uniform.gap (H.amplitude_nonneg i) B BC CD D (H.amplitude_bound i) (H.uniform.rim_gap i) X φ
  exact ⟨Summable.of_norm_bounded ES (fun i=>(A i).2.1),
    Summable.of_norm_bounded ES (fun i=>(A i).2.2.1),
    Summable.of_norm_bounded ES (fun i=>(A i).2.2.2.1),
    Summable.of_norm_bounded ES (fun i=>(A i).2.2.2.2.1),
    Summable.of_norm_bounded ES (fun i=>(A i).2.2.2.2.2)⟩

theorem actual_infinite_jacobi_equation {n : ι→ℕ} {j : ι→ℝ→ℝ} {a C : ℝ} {M : ι→ℝ}
    (H : SummableInteriorFourierData n j a C M) (α : ι→ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (infinitePhysicalGraph n α j) t φ=infiniteAffineForce n α j t φ := by
  let h:=infinitePhysicalGraph n α j
  let r:=infiniteModeR n α j
  let rr:=infiniteModeRR n α j
  let aa:=infiniteModeAA n α j
  have D:=positive_infinite_jet_identities H α T φ
  have P:=jacobi_radial_weight_d T
  have A:HasDerivAt (fun x=>linearRadial h x φ) ((-2/t^3)*r t φ+radialWeight t*rr t φ) t:=by
    apply (P.fun_mul D.radialRadial).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold linearRadial h
    rw [infinite_radial_graph_eq H α X φ]
    rfl
  have B:HasDerivAt (linearAngular h t) (angularWeight t*aa t φ) φ:=by
    apply (D.angularAngular.const_mul (angularWeight t)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>by unfold linearAngular h;rw [infinite_angular_graph_eq H α T x]
  rw [jacobi_divergence h t φ,A.deriv,B.deriv]
  obtain ⟨SR,SA,SRR,SRA,SAA⟩:=infinite_mode_jet_summable H α T φ
  unfold r rr aa infiniteModeR infiniteModeRR infiniteModeAA infiniteAffineForce
  rw [←tsum_mul_left,←tsum_mul_left,←tsum_mul_left,←Summable.tsum_add (SR.mul_left _) (SRR.mul_left _),
    ←Summable.tsum_add ((SR.mul_left _).add (SRR.mul_left _)) (SAA.mul_left _)]
  apply tsum_congr
  intro i
  let u:=positiveLeadingResponse (n i) (j i)
  have S:=(actual_positive_leading_mode (H.uniform.positive i) (H.uniform.source i)).physical.equation
  have E:=((jacobi_radial_weight_d T).fun_mul (S.jets t T).2.hasDerivAt).unique (S.equation t T)
  change -2/t^3*deriv u t+radialWeight t*deriv (deriv u) t=(n i:ℝ)^2*angularWeight t*u t+j i t at E
  unfold realModeR realModeRR realModeAA
  change (-2/t^3)*(deriv u t*cos ((n i:ℝ)*φ+α i))+radialWeight t*(deriv (deriv u) t*cos ((n i:ℝ)*φ+α i))+
      angularWeight t*(-(n i:ℝ)^2*u t*cos ((n i:ℝ)*φ+α i))=_
  linear_combination cos ((n i:ℝ)*φ+α i)*E

#print axioms infinite_graph_actual_jets
#print axioms actual_infinite_jacobi_equation
end AdS4CFT3.DiskQES.Angular
