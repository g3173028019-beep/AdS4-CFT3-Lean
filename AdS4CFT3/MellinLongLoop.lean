import AdS4CFT3.MellinCrossedChannels
import AdS4CFT3.MellinR4Data
/-! # Unprotected twist-two anomalous dimensions from the one-loop R|R⁴ cut
The z³ log z coefficient of the crossed [0040] dDisc is independent of the
protected z coefficient. The common SL₂ kernel is k_h(z̄) dz̄/z̄² with
h=ℓ+3. In a twist-six ordinary conformal block this is z̄² times its
power-stripped lightcone block under dz̄/z̄. The source normalization is
−512·2^(2/3)·3^(1/3)/π^(8/3)=−1536·scale.
Use the physical inversion prescription and GFFT normalization as inputs;
the spectral values, coordinate conversion and integration are derived. -/
namespace AdS4CFT3.MellinLongLoop
open Real MeasureTheory Set MellinInversionZeta MellinInversionTower MellinCrossedChannels
open MellinProtectedLoop (scale)
open MellinTwistFourOPE (hf halfG a2)
noncomputable section
def source (z:ℝ):= -(1536*scale*logCut z)
def invNorm (j:ℕ):ℝ:=let x:ℝ:=j;512*(x+1)*(x+2)*(2*x+3)*Gamma (x+1)^4/
  (Gamma (x+1/2)^2*Gamma (((j+2:ℕ):ℝ)+1/2)^2)
def kerNorm (j:ℕ):ℝ:=let n:=j+2;Gamma ((j:ℝ)+1/2)/(4^(j+6)*sqrt π*j.factorial)*
  (Gamma (((2*n+1:ℕ):ℝ)+1)/Gamma ((n:ℝ)+1)^2)
def kSL (j:ℕ)(z:ℝ):ℝ:=kerNorm j*(z*block (j+2) z)
/-- Double-pole residue in the projected, nondegenerate channel. -/
def residue (j:ℕ):ℝ:=invNorm j*∫z,kSL j z/z^2*source z ∂mu
/-- Four times the residue divided by the generalized-free squared OPE. -/
def shift (j:ℕ):ℝ:=4*residue j/(a2 j:ℝ)
def normQ (j:ℕ):ℚ:=let n:=j+2;let x:ℚ:=j;
    (-4*1536*512)*(x+1)*(x+2)*(2*x+3)*j.factorial^4/(a2 j*hf j^2*hf n^2)*
    (hf j/(4^(j+6)*j.factorial))*((2*n+1).factorial/(n.factorial:ℚ)^2)
theorem a2_pos (j:ℕ):0<(a2 j:ℝ):=by
  unfold a2;push_cast;have a:=MellinProtectedTower.hf_pos (j+4);have b:=MellinProtectedTower.hf_pos (j+1);positivity
theorem norm (j:ℕ):(-4*1536)*invNorm j*kerNorm j/(a2 j:ℝ)=(normQ j:ℝ)/π^2:=by
  unfold invNorm kerNorm normQ;dsimp only
  rw [Gamma_nat_eq_factorial j,Gamma_nat_eq_factorial (2*(j+2)+1),Gamma_nat_eq_factorial (j+2),halfG j,halfG (j+2)]
  push_cast
  have ss:=sq_sqrt pi_nonneg;have sp:=sqrt_pos.mpr pi_pos
  generalize ev:sqrt π=y at ss sp ⊢
  rw [←ss];field_simp [sp.ne',(MellinProtectedTower.hf_pos j).ne',(MellinProtectedTower.hf_pos (j+2)).ne',
    (a2_pos j).ne',Nat.factorial_ne_zero] <;>ring
def A (j:ℕ):ℚ:=normQ j*aa (j+2) a₃ b₃
def B (j:ℕ):ℚ:=normQ j*bb (j+2) b₃
theorem all_spins (j:ℕ)(hj:6≤j):shift j=scale*((A j:ℝ)/π^2+(B j:ℝ)):=by
  have e:(fun z=>kSL j z/z^2*source z)=ᵐ[mu] fun z=>(kerNorm j*(-1536)*scale)*(block (j+2) z/z*logCut z):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hp:0<z:=hz.1;unfold kSL source;field_simp <;>ring
  unfold shift residue;rw [integral_congr_ae e,integral_const_mul,physical a₃ b₃ (by omega) logCut (fun _ hx=>anomalous hx)]
  rw [show 4*(invNorm j*(kerNorm j*(-1536)*scale*((aa (j+2) a₃ b₃:ℝ)+(bb (j+2) b₃:ℝ)*π^2)))/(a2 j:ℝ)=
    ((-4*1536)*invNorm j*kerNorm j/(a2 j:ℝ))*((aa (j+2) a₃ b₃:ℝ)+(bb (j+2) b₃:ℝ)*π^2)*scale by ring,norm]
  unfold A B;push_cast;field_simp [pi_ne_zero] <;>ring
/-- A spectral shift obeying pole matching is uniquely measured. The preceding
R⁴ contact has no tree anomalous dimension at these spins, by its Barnes projection. -/
theorem identify (j:ℕ)(hj:6≤j)(he:Even j)(γR4 γ:ℝ)
    (tree:MellinLongSpectrum.conversion j*γR4=(MellinR4Barnes.raw .lead j:ℝ))
    (pole:(a2 j:ℝ)*γ=4*residue j):
    γR4=0 ∧ γ=scale*((A j:ℝ)/π^2+(B j:ℝ)):=by
  constructor
  · rw [MellinR4Data.leading j he γR4 tree];simp [MellinR4Data.low,show j≠0 by omega]
  · rw [←all_spins j hj];unfold shift;apply (eq_div_iff (a2_pos j).ne').2;linear_combination pole
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem examples:A 6= -512640462848/693 ∧ B 6= -110655386419200/2956811 ∧
    A 8= -50546259423232/495495 ∧ B 8= -1016976113664/198679 ∧
    A 10= -425920256000/13013 ∧ B 10= -911631974400/565471:=by decide +kernel
#print axioms identify
#print axioms examples
end
end AdS4CFT3.MellinLongLoop
