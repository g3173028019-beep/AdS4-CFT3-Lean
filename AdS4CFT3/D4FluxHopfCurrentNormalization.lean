import AdS4CFT3.D4FluxGraviphotonPhysicalEquations
import AdS4CFT3.Gravity

/-! # Absolute classical response of the integer-normalized ABJM topological current

The quotient fiber angle is ψ=kθ (period 2π); the corresponding Killing
field is iz/k, of physical squared length R₇²/k² everywhere. Insert
this into the standard Einstein-Hilbert circle reduction, which gives
R₇²/(16πG₄ k²) for the metric contribution to 1/g₄². The already
diagonalized 11d equations *prove* that the four/six-form contributes
three times the metric kinetic term along the genuine massless field.
With the electric Dirichlet quantization of AdS Maxwell,
<J_i(x)J_j(0)>=C_J I_ij(x)/|x|⁴ and C_J=2/(π²g₄²)
(Freedman–Mathur–Matusis–Rastelli, hep-th/9804058, §3.2).
We leave parity-odd scheme-dependent contact terms out. The integer
current couples with charge q/k, not q; its two-point coefficient
therefore has the k^-2 conversion relative to the covering U(1).
Result is tree supergravity, not an exact finite-N FI Hessian. -/
noncomputable section
namespace AdS4CFT3.D4FluxHopfCurrentNormalization
open Gravity Real
open D4FluxGraviphotonPhysicalEquations (flux_kinetic)
def generator (k:ℕ) (z:Transverse):Transverse:=(Complex.I/(k:ℂ)) • z
theorem orbit_length (k:ℕ) (K:0<k) (R:ℝ) (z:SevenSphere):
    R^2*‖generator k z.val‖^2=R^2/(k:ℝ)^2 :=by
  rw [generator,norm_smul,norm_div,Complex.norm_I,mem_sphere_zero_iff_norm.mp z.property,mul_one]
  simp [div_pow,div_eq_mul_inv]
/-- Einstein-Hilbert metric contribution, for an actual coordinate
connection dψ+A. This uses the scalar-curvature term −|K|²F²/4.
An arbitrary gauge field rescaling is NOT allowed afterwards. -/
def metricPiece (G normSq:ℝ):ℝ:=normSq/(16*π*G)
def metricInv (G R:ℝ) (k:ℕ):ℝ:=metricPiece G (R^2/(k:ℝ)^2)
def totalInv (G R:ℝ) (k:ℕ):ℝ:=4*metricInv G R k
/-- Apply the derived field-strength ratio to the same canonical
metric mode. The coefficients are compared at the actual pulled-back
Killing norm, not by varying a background metric alone. -/
theorem full_action (G R:ℝ) (k:ℕ) (K:0<k) (z:SevenSphere) (B C:ℝ)
    (L:D4FluxGraviphotonMixedMass.heavy 0 B C=0):
    metricPiece G (R^2*‖generator k z.val‖^2)*(B^2+C^2)=totalInv G R k*B^2 :=by
  rw [orbit_length k K,(flux_kinetic B C L).2,totalInv,metricInv];ring
theorem total (G R:ℝ) (k:ℕ):totalInv G R k=R^2/(4*π*G*(k:ℝ)^2) :=by
  unfold totalInv metricInv metricPiece;ring
def CJ (gInv:ℝ):ℝ:=2*gInv/π^2
def tau (gInv:ℝ):ℝ:=4*π^2*CJ gInv
theorem quantized {k N:ℕ} {R ell:ℝ} (K:0<k) (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N):
    totalInv (reducedNewton ell R k) R k=2*sqrt (2*(k:ℝ)*(N:ℝ)^3)/(3*π*(k:ℝ)^2) :=by
  have h:=m2_classical_coefficient K U E F
  have G:=(reducedNewton_pos E U K).ne'
  have a:(k:ℝ)≠0:=by positivity
  rw [total];field_simp [G,pi_ne_zero,a] at h ⊢
  nlinarith only [h]
theorem two_point {k N:ℕ} {R ell:ℝ} (K:0<k) (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N):
    CJ (totalInv (reducedNewton ell R k) R k)=4*sqrt (2*(k:ℝ)*(N:ℝ)^3)/(3*π^3*(k:ℝ)^2) ∧
    tau (totalInv (reducedNewton ell R k) R k)=16*sqrt (2*(k:ℝ)*(N:ℝ)^3)/(3*π*(k:ℝ)^2) :=by
  rw [quantized K U E F];unfold tau CJ
  constructor <;>field_simp [pi_ne_zero] <;>ring
theorem consistent_cover (G R:ℝ) (k:ℕ) (K:0<k):
    (k:ℝ)^2*CJ (totalInv G R k)=CJ (totalInv G R 1) :=by
  have a:(k:ℝ)≠0:=by positivity
  simp only [CJ,total,Nat.cast_one,one_pow,mul_one]
  by_cases h:G=0
  · simp [h]
  · field_simp [a,h,pi_ne_zero] <;>ring
end AdS4CFT3.D4FluxHopfCurrentNormalization
#print axioms AdS4CFT3.D4FluxHopfCurrentNormalization.two_point
