import AdS4CFT3.TwistedIndex
import AdS4CFT3.QuantumLimit
/-! # The universal twist: genus-three normalizations on both sides
Azzurli et al., arXiv:1707.04257, (2.5)--(2.9), (3.2)--(3.7).
The higher-genus master relation is a large-N localization input, not an
identity between finite-rank twisted and round-sphere partition functions. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Filter Charges
open scoped Topology
def equalCharges (u:ℝ):Charges:=⟨u,u,u,u⟩
def genusKernel (g:ℕ)(D n dV:Charges)(V:ℝ):ℝ:=
  ((g:ℝ)-1)*(2/Real.pi*V+(n.a/(1-g)-D.a/Real.pi)*dV.a+
    (n.b/(1-g)-D.b/Real.pi)*dV.b+(n.c/(1-g)-D.c/Real.pi)*dV.c+
    (n.d/(1-g)-D.d/Real.pi)*dV.d)
theorem universal_cancellation {g:ℕ}(hg:g≠1)(dV:Charges)(V:ℝ):
  genusKernel g (equalCharges (Real.pi/2)) (equalCharges ((1-(g:ℝ))/2)) dV V=
    ((g:ℝ)-1)*(2/Real.pi*V):=by
  have hg':1-(g:ℝ)≠0:=sub_ne_zero.mpr (by exact_mod_cast Ne.symm hg)
  unfold genusKernel equalCharges
  field_simp [hg',Real.pi_ne_zero] <;>ring
/-- Genus multiplier times the already integrated three-chamber saddle at
unit CS level. Angular R-fugacity π/2, dimensionless R-charge 1/2. -/
def genusThreeSaddle (N:ℕ):ℝ:=(-2)*leadingIndex (equalCharges (Real.pi/2)) (equalCharges (1/2)) N
theorem genus_three_integrated (N:ℕ):genusThreeSaddle N=
    2*(Real.pi/3*Real.sqrt 2)*((N:ℝ)*Real.sqrt N):=by
  have hp:0<Real.pi/2:=by positivity
  rw [genusThreeSaddle,twisted_index ⟨hp,hp,hp,hp⟩ (by unfold Charges.sum equalCharges;ring)
    (by unfold Charges.sum equalCharges;norm_num)]
  unfold weighted Charges.prod equalCharges
  rw [show 2*(Real.pi/2*(Real.pi/2)*(Real.pi/2)*(Real.pi/2))=
    2*((Real.pi/2)^2)^2 by ring, Real.sqrt_mul (by norm_num),Real.sqrt_sq (sq_nonneg _)]
  field_simp [Real.pi_ne_zero] <;>ring
/-- Independent comparison with the proven limit of the original reduced round-S³
integral: the integrated genus-three saddle divided by the sphere free energy → 2. -/
theorem genus_three_over_round :
    Tendsto (fun N:ℕ=>genusThreeSaddle N / (-Real.log (QuantumGas.reducedPartition 1 N)))
      atTop (𝓝 2) := by
  let C:ℝ:=Real.pi/3*Real.sqrt 2
  have hC:0<C:=by dsimp [C];positivity
  have hF:Tendsto (fun N:ℕ=> -Real.log (QuantumGas.reducedPartition 1 N)/((N:ℝ)*Real.sqrt N))
      atTop (𝓝 C):=by simpa [C] using QuantumGas.reduced_partition_large_N (k:=1) (by decide)
  have h:=tendsto_const_nhds (x:=2*C) |>.div hF hC.ne'
  rw [show 2*C/C=2 by field_simp [hC.ne']] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [genus_three_integrated]
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  simp only [Pi.div_apply];dsimp only [C];by_cases hb:Real.log (QuantumGas.reducedPartition 1 N)=0
  · simp [hb]
  · field_simp [hNr.ne',(Real.sqrt_pos.mpr hNr).ne',hb] <;>ring
/-- Romans BPS lapse before squaring. A finite-area negative-curvature horizon
is a degenerate zero of the blackening factor, not the S² STU solution. -/
def romansLapse (L r:ℝ):ℝ:=r/L-L/(2*r)
theorem romans_horizon {L:ℝ}(hL:0<L):
    let r:=L/Real.sqrt 2
    0<r ∧ romansLapse L r=0 ∧ HasDerivAt (fun t=>romansLapse L t^2) 0 r := by
  dsimp only
  have hs:0<Real.sqrt 2:=by positivity
  have hq:Real.sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
  have hr:0<L/Real.sqrt 2:=by positivity
  have hz:romansLapse L (L/Real.sqrt 2)=0:=by
    unfold romansLapse;field_simp [hL.ne',hs.ne'] <;>nlinarith [hq]
  refine ⟨hr,hz,?_⟩
  have hd:DifferentiableAt ℝ (romansLapse L) (L/Real.sqrt 2):=by
    unfold romansLapse;fun_prop (disch:=positivity)
  convert hd.hasDerivAt.pow 2 using 1;simp [hz]
/-- Gauss-Bonnet unit-curvature area 4π(g−1) times the squared horizon radius
and the Bekenstein-Hawking 1/(4G) give the same (g−1) times round gravity action. -/
theorem universal_horizon_entropy (g:ℕ)(L G:ℝ):
    (4*Real.pi*((g:ℝ)-1)*(L/Real.sqrt 2)^2)/(4*G)=
      ((g:ℝ)-1)*(Real.pi*L^2/(2*G)):=by
  rw [div_pow,Real.sq_sqrt (by norm_num)];ring
#print axioms genus_three_over_round
#print axioms romans_horizon
end AdS4CFT3.Twisted

