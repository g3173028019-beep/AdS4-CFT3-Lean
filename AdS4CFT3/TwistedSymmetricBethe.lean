import AdS4CFT3.TwistedBethePotential
import AdS4CFT3.TwistedUniversal
/-! # Full finite Bethe potential on the symmetric ABJM saddle trial sequence
The endpoint phase touches the cut, but distinct finite pairs stay in its
open domain. The actual finite multidilogarithm sum, branch correction,
diagonal and CS terms all contribute with their original normalizations.
Only an identification of these sampled configurations with finite-rank
Bethe vacua is NOT asserted. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set MeasureTheory
open scoped Topology
def symQ:Charges:=equalCharges (Real.pi/2)
def symX (q:ℝ):ℝ:=Real.sqrt 2*Real.pi*(q-1/2)
def symD (_:ℝ):ℝ:=Real.sqrt 2*Real.pi
def symV (q:ℝ):ℝ:=Real.pi/2*(q-1/2)
def symU (q:ℝ):ℝ:= -symV q
def symMu:ℝ:=Real.pi^2/(2*Real.sqrt 2)
theorem symmetric_cloud:Cloud symX symD (Real.sqrt 2*Real.pi) 0:=by
  refine ⟨by positivity,le_rfl,fun _ _=>le_rfl,?_,continuousOn_const⟩
  intro q hq;constructor
  · intro r hr;unfold symX;apply le_of_eq;ring
  · intro r hr;unfold symX symD;rw [show Real.sqrt 2*Real.pi*(q+r-1/2)-Real.sqrt 2*Real.pi*(q-1/2)-Real.sqrt 2*Real.pi*r=0 by ring];simp
private theorem different {q r:ℝ}(hq:q∈Icc 0 1)(hr:r∈Icc 0 1)(hn:q≠r):
    0<q+r ∧ q+r<2:=by
  constructor
  · by_contra! h;exact hn (by linarith [hq.1,hr.1])
  · by_contra! h;exact hn (by linarith [hq.2,hr.2])
private theorem symmetric_angles {δ:ℝ}(hd:δ=Real.pi/2 ∨ δ=2*Real.pi-Real.pi/2):
    WeylWindow symU symV δ:=by
  have h (q r:ℝ):ang symU symV δ q r=Real.pi/2*(q+r)+(δ-Real.pi/2):=by unfold ang symU symV;ring
  constructor
  · intro q hq;rw [h];rcases hd with hδ|hδ <;>rw [hδ] <;>constructor <;>nlinarith [mul_nonneg Real.pi_pos.le hq.1,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hq.2),Real.pi_pos]
  · intro q r hq hr hn;obtain ⟨h1,h2⟩:=different hq hr hn
    rw [h];rcases hd with hδ|hδ <;>rw [hδ] <;>constructor <;>nlinarith [mul_pos Real.pi_pos h1,mul_pos Real.pi_pos (sub_pos.mpr h2),Real.pi_pos]
theorem symmetric_profile:BetheProfile symQ symU symV (Real.pi/2) (Real.pi/2):=by
  have h:0≤Real.pi/2:=by positivity
  have hv:rightLip symV (Real.pi/2):=by
    intro q r hq hr;unfold symV;rw [show Real.pi/2*(q+r-1/2)-Real.pi/2*(q-1/2)=Real.pi/2*r by ring,
      abs_of_nonneg (mul_nonneg h hr.1)]
  have hu:rightLip symU (Real.pi/2):=by
    intro q r hq hr;unfold symU;rw [neg_sub_neg,abs_sub_comm];exact hv _ _ hq hr
  exact ⟨⟨h,h⟩,by unfold symU symV;fun_prop,by unfold symV;fun_prop,hu,hv,
    symmetric_angles (Or.inl rfl),symmetric_angles (Or.inl rfl),symmetric_angles (Or.inr rfl),symmetric_angles (Or.inr rfl)⟩
theorem symmetric_solves_bae (q:ℝ):
    let t:=symX q;let r:=1/symD q;let w:=r*(symV q-symU q)
    firstBAE symQ symMu t r w ∧ residual symQ t r w=0:=by
  dsimp only;have hs:0<Real.sqrt 2:=by positivity
  have hQ:symQ.positive:=by unfold symQ equalCharges Charges.positive;exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  have hr:1/symD q=innerR symQ symMu (symX q):=by
    unfold symQ symD symMu innerR Charges.sum Charges.e Charges.den equalCharges symX
    field_simp [hs.ne',Real.pi_ne_zero];ring
  have hw:1/symD q*(symV q-symU q)=innerW symQ symMu (symX q):=by
    unfold symQ symD symMu innerW Charges.T Charges.e Charges.den equalCharges symX symU symV
    field_simp [hs.ne',Real.pi_ne_zero];ring_nf;norm_num [Real.sq_sqrt] <;>ring
  rw [hw,hr];exact interior_bae hQ _ _
private theorem integrands (q:ℝ):
    symX q*(symV q-symU q)+bethePoly symQ (symV q-symU q)/symD q=
      Real.sqrt 2*Real.pi^2*((q-1/2)^2/2+1/8):=by
  have hs:0<Real.sqrt 2:=by positivity
  unfold symX symU symV symQ symD equalCharges bethePoly g
  field_simp [hs.ne',Real.pi_ne_zero];ring_nf;norm_num [Real.sq_sqrt] <;>ring
theorem symmetric_finite_potential : Tendsto (finiteBethePotential symQ symX symU symV) atTop
    (𝓝 (Real.pi^2*Real.sqrt 2/6)):=by
  have hh:=full_functional symmetric_cloud (by unfold symX;fun_prop) symmetric_profile
  convert hh using 1;apply congrArg nhds
  have h₁:Continuous (fun q=>symX q*(symV q-symU q)):=by unfold symX symU symV;fun_prop
  have h₂:Continuous (fun q=>bethePoly symQ (symV q-symU q)/symD q):=by
    unfold bethePoly g symU symV symD;fun_prop
  rw [←integral_add (h₁.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    (h₂.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)]
  simp only [Pi.add_apply,integrands]
  rw [integral_Ico_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have hd (q:ℝ):HasDerivAt (fun x:ℝ=>Real.sqrt 2*Real.pi^2*((x-1/2)^3/6+x/8))
      (Real.sqrt 2*Real.pi^2*((q-1/2)^2/2+1/8)) q:=by
    convert (((((hasDerivAt_id' q).sub_const (1/2)).pow 3).div_const 6).add ((hasDerivAt_id' q).div_const 8)).const_mul (Real.sqrt 2*Real.pi^2) using 1;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) ((by fun_prop : Continuous (fun x:ℝ=>Real.sqrt 2*Real.pi^2*((x-1/2)^2/2+1/8))).intervalIntegrable ..)];ring
theorem symmetric_potential_over_round :
    Tendsto (fun N:ℕ=>(2/Real.pi*finiteBethePotential symQ symX symU symV N)/
      (-Real.log (QuantumGas.reducedPartition 1 N)/((N:ℝ)*Real.sqrt N))) atTop (𝓝 1):=by
  have h:=symmetric_finite_potential.const_mul (2/Real.pi)
  rw [show 2/Real.pi*(Real.pi^2*Real.sqrt 2/6)=Real.pi/3*Real.sqrt 2 by field_simp [Real.pi_ne_zero];ring] at h
  have hF:Tendsto (fun N:ℕ=> -Real.log (QuantumGas.reducedPartition 1 N)/((N:ℝ)*Real.sqrt N)) atTop
      (𝓝 (Real.pi/3*Real.sqrt 2)):=by simpa using QuantumGas.reduced_partition_large_N (k:=1) (by decide)
  simpa only [Pi.div_def,div_self (by positivity : Real.pi/3*Real.sqrt 2≠0)] using h.div hF (by positivity)
#print axioms symmetric_solves_bae
#print axioms symmetric_finite_potential
#print axioms symmetric_potential_over_round
end AdS4CFT3.Twisted.RadialBethe

