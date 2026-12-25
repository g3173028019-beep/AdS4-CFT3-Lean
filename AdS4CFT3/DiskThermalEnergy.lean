import AdS4CFT3.DiskThermalArea
/-! The planar mass energy from the actual Brown–York radial data.
The orientation has outward unit normal n^z=-z√f/L. Trace subtraction
and the local cosmological counterterm cancel the vacuum. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set Filter MeasureTheory
open scoped Topology
def hT (L m z:ℝ):ℝ:= -L^2*f m z/z^2
def hX (L z:ℝ):ℝ:=L^2/z^2
def normal (L m z:ℝ):ℝ:= -z*sqrt (f m z)/L
def kT (L m z:ℝ):ℝ:=sqrt (f m z)/L+3*m*z^3/(2*L*sqrt (f m z))
def kX (L m z:ℝ):ℝ:=sqrt (f m z)/L
def energyCut (L G m z:ℝ):ℝ:=L/z*((kT L m z+2*kX L m z)*hT L m z-kT L m z*hT L m z-2/L*hT L m z)/(8*Real.pi*G)

theorem hT_deriv {L m z:ℝ}(hz:0<z):
    HasDerivAt (hT L m) (2*L^2/z^3+L^2*m) z:=by
  have D:HasDerivAt (fun z:ℝ=> -L^2/z^2+L^2*m*z) (2*L^2/z^3+L^2*m) z:=by
    have a:HasDerivAt (fun z:ℝ=> -L^2/z^2) (2*L^2/z^3) z:=by
      convert (hasDerivAt_const z (-L^2)).fun_div ((hasDerivAt_id' z).pow 2) (pow_ne_zero _ hz.ne') using 1
      simp only [Pi.pow_apply];field_simp [hz.ne'];ring
    simpa only [mul_one] using a.fun_add ((hasDerivAt_id' z).const_mul (L^2*m))
  apply D.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz.ne'] with u hu
  unfold hT f
  field_simp [hu];ring

theorem hX_deriv {L z:ℝ}(hz:0<z):
    HasDerivAt (hX L) (-2*L^2/z^3) z:=by
  unfold hX
  convert (hasDerivAt_const z (L^2)).fun_div ((hasDerivAt_id' z).pow 2) (pow_ne_zero _ hz.ne') using 1
  simp only [Pi.pow_apply];field_simp [hz.ne'];ring

theorem extrinsic_eigenvalues {L m z:ℝ}(hL:0<L)(hz:0<z)(hf:0<f m z):
    normal L m z/2*deriv (hT L m) z/hT L m z=kT L m z ∧
    normal L m z/2*deriv (hX L) z/hX L z=kX L m z:=by
  rw [(hT_deriv hz).deriv,(hX_deriv hz).deriv]
  constructor
  · unfold normal hT kT
    set S:=sqrt (f m z)
    have s:S≠0:=(sqrt_pos.mpr hf).ne'
    have sq:S^2=f m z:=sq_sqrt hf.le
    field_simp [hL.ne',hz.ne',s,hf.ne']
    unfold f at *
    nlinarith [congrArg (fun x:ℝ=>x*z) sq]
  · unfold normal hX kX
    field_simp [hL.ne',hz.ne']

theorem cutoff_energy_exact {L G m z:ℝ}(hL:0<L)(hG:0<G)(hz:0<z)(hf:0<f m z):
    energyCut L G m z=L^2*m*f m z/(4*Real.pi*G*(1+sqrt (f m z))):=by
  have S:0<sqrt (f m z)+1:=by positivity
  have sq:=sq_sqrt hf.le
  set W:=sqrt (f m z)
  have eq:1-W=m*z^3/(1+W):=by
    apply (eq_div_iff (by positivity : 1+W≠0)).mpr
    unfold f at sq
    nlinarith
  have r:energyCut L G m z=L^2*f m z*(1-W)/(4*Real.pi*G*z^3):=by
    unfold energyCut kX hT
    field_simp [hL.ne',hG.ne',hz.ne',Real.pi_ne_zero];ring
  rw [r,eq]
  field_simp [hG.ne',hz.ne',Real.pi_ne_zero,show 1+W≠0 by positivity]
  <;>ring

theorem boundary_energy {L G:ℝ}(hL:0<L)(hG:0<G)(m:ℝ):
    Tendsto (energyCut L G m) (𝓝[>]0) (𝓝 (L^2*m/(8*Real.pi*G))):=by
  let H:=fun z:ℝ=>L^2*m*f m z/(4*Real.pi*G*(1+sqrt (f m z)))
  have c:ContinuousAt H 0:=by
    unfold H f
    fun_prop (disch:=first | positivity | norm_num [hG.ne',Real.pi_ne_zero])
  have l:=c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have h0:H 0=L^2*m/(8*Real.pi*G):=by unfold H f;norm_num;ring
  rw [h0] at l
  apply l.congr'
  have ev:∀ᶠ z:ℝ in 𝓝 0,0<f m z:=by
    have C:ContinuousAt (f m) 0:=by unfold f;fun_prop
    exact C.tendsto.eventually (eventually_gt_nhds (by norm_num [f]))
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hf hz
  exact (cutoff_energy_exact hL hG hz hf).symm

#print axioms extrinsic_eigenvalues
#print axioms boundary_energy
end AdS4CFT3.DiskThermal
