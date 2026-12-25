import AdS4CFT3.WilsonKK
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Paired wrapped-M2 determinant from individual AdS₂ spectral functions
The scalar and fermion mass-dependent ζ′(0) integrals from (2.21), (2.24)
are integrated here, rather than taking the complete paired tower formula as
input. The additive scalar/fermion constants can be arbitrary. A *single*
absolute reference value suffices for all levels kn≥3; the scale dependence
and all normalized ratios follow from the actual digamma recurrence. -/
noncomputable section
namespace AdS4CFT3.Wilson.Spectral
open Filter Set MeasureTheory Complex
open scoped Topology
def psi (y:ℝ):ℝ:=(Complex.digamma y).re
private theorem no_pole {z:ℂ}(hz:0<z.re)(j:ℕ):z≠-(j:ℂ):=by
  intro he
  have hh:=congrArg Complex.re he
  simp at hh
  have hj:0≤(j:ℝ):=by positivity
  linarith
theorem psi_cont {u:ℝ}(hu:0<u):ContinuousAt psi u:=by
  let S:Set ℂ:={z|0<z.re}
  have hs:IsOpen S:=isOpen_lt continuous_const Complex.continuous_re
  have hd:DifferentiableOn ℂ Complex.Gamma S:=fun z hz=>(Complex.differentiableAt_Gamma z (no_pole hz)).differentiableWithinAt
  have hk:AnalyticAt ℂ Complex.Gamma (u:ℂ):=hd.analyticAt (hs.mem_nhds hu)
  have hn:Complex.Gamma (u:ℂ)≠0:=Complex.Gamma_ne_zero (no_pole hu)
  exact Complex.continuous_re.continuousAt.comp ((hk.deriv.continuousAt.div hk.continuousAt hn).comp Complex.continuous_ofReal.continuousAt)
theorem psi_step {u:ℝ}(hu:0<u):psi (u+1)=psi u+1/u := by
  have hh:=congrArg Complex.re (Complex.digamma_apply_add_one (u:ℂ) (no_pole hu))
  simpa [psi,Complex.ofReal_add,←Complex.ofReal_inv,one_div] using hh
/-- Only positive arguments enter; this cutoff solely extends the mass
integrands to continuous functions on all of ℝ, including unphysical masses. -/
private def smoothPsi (z:ℝ):ℝ:=psi (max (1/8) z)
private theorem pcont:Continuous smoothPsi:=by
  apply continuous_iff_continuousAt.mpr;intro y
  exact (psi_cont (lt_of_lt_of_le (by norm_num:0<(1/8:ℝ)) (le_max_left _ _))).comp (continuousAt_const.max continuousAt_id)
def DB (y:ℝ):ℝ:= -2*y*smoothPsi (y+1/2)
def DF (y:ℝ):ℝ:= -1+2*y*smoothPsi (y+1)
private theorem bcont:Continuous DB:=continuous_const.mul continuous_id |>.mul (pcont.comp (continuous_id.add continuous_const))
private theorem fcont:Continuous DF:=continuous_const.add ((continuous_const.mul continuous_id).mul (pcont.comp (continuous_id.add continuous_const)))
def zb (b y:ℝ):ℝ:=b+∫v in 0..y,DB v
def zf (f y:ℝ):ℝ:=f+∫v in 0..y,DF v
private theorem db (b y:ℝ):HasDerivAt (zb b) (DB y) y:=by
  exact (intervalIntegral.integral_hasDerivAt_right (bcont.intervalIntegrable _ _) bcont.stronglyMeasurable.stronglyMeasurableAtFilter bcont.continuousAt).const_add b
private theorem df (f y:ℝ):HasDerivAt (zf f) (DF y) y:=by
  exact (intervalIntegral.integral_hasDerivAt_right (fcont.intervalIntegrable _ _) fcont.stronglyMeasurable.stronglyMeasurableAtFilter fcont.continuousAt).const_add f
/-- Sum over n and −n: √(m_B²+1/4) and |m_F| are all written out for kn≥3. -/
def paired (b f x:ℝ):ℝ:=2*(zb b (x+(-3/2))+zb b (x+3/2))+6*(zb b (x+1/2)+zb b (x+(-1/2)))+
    6*(zf f (x+1)+zf f (x+(-1)))+4*zf f x
private theorem paired_derivative (b f x:ℝ)(hx:5/4<x):
    HasDerivAt (paired b f) (-4*x/(x^2-1)) x := by
  have hb(c:ℝ):HasDerivAt (fun z=>zb b (z+c)) (DB (x+c)) x := by
    simpa [Function.comp_def] using (db b (x+c)).comp x ((hasDerivAt_id x).add_const c)
  have hf(c:ℝ):HasDerivAt (fun z=>zf f (z+c)) (DF (x+c)) x := by
    simpa [Function.comp_def] using (df f (x+c)).comp x ((hasDerivAt_id x).add_const c)
  have HB:=(((hb (-3/2)).add (hb (3/2))).const_mul 2).add (((hb (1/2)).add (hb (-1/2))).const_mul 6)
  have HF:=HB.add (((hf 1).add (hf (-1))).const_mul 6)
  have HH:=HF.add ((df f x).const_mul 4)
  change HasDerivAt (paired b f) _ x at HH
  have hm:0<x-1:=by linarith
  have hp:0<x:=by linarith
  have hs₁:=psi_step (u:=x-1) hm
  rw [show x-1+1=x by ring] at hs₁
  have hs₂:=psi_step (u:=x) hp
  have hs₃:=psi_step (u:=x+1) (by linarith)
  rw [show x+1+1=x+2 by ring] at hs₃
  have hEq:2*(DB (x+(-3/2))+DB (x+3/2))+6*(DB (x+1/2)+DB (x+(-1/2)))+
      6*(DF (x+1)+DF (x+(-1)))+4*DF x= -4*x/(x^2-1) := by
    unfold DB DF smoothPsi
    repeat rw [max_eq_right (by linarith)]
    rw [show x+(-3/2)+1/2=x-1 by ring,show x+3/2+1/2=x+2 by ring,
      show x+1/2+1/2=x+1 by ring,show x+(-1/2)+1/2=x by ring,
      show x+1+1=x+2 by ring,show x+(-1)+1=x by ring,
      show psi (x-1)=psi x-1/(x-1) by linarith,hs₃,hs₂]
    have hm':x^2-1≠0:=by nlinarith
    field_simp [hm.ne',hp.ne',show x+1≠0 by linarith,hm'];ring
  rw [←hEq];exact HH
theorem relative_spectral_pair (b f x y:ℝ)(hx:3/2≤x)(hy:3/2≤y):
    paired b f x-paired b f y= -2*(Real.log (x^2-1)-Real.log (y^2-1)) := by
  let H:=fun z:ℝ=>paired b f z+2*Real.log (z^2-1)
  have h(z:ℝ)(hz:5/4<z):HasDerivAt H 0 z:=by
    have hn:z^2-1≠0:=by nlinarith
    have dl:=((((hasDerivAt_id z).pow 2).sub_const 1).log hn).const_mul 2
    have hg:=(paired_derivative b f z hz).add dl
    change HasDerivAt H _ z at hg
    convert hg using 1 <;> simp <;> ring
  have he:=isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (5/4:ℝ)).isPreconnected
    (fun z hz=>(h z hz).differentiableAt.differentiableWithinAt) (fun z hz=>(h z hz).deriv)
    (show 5/4<x by linarith) (show 5/4<y by linarith)
  change paired b f x+2*Real.log (x^2-1)=paired b f y+2*Real.log (y^2-1) at he;linarith
theorem all_paired_from_anchor {b f:ℝ}(href:paired b f 2= -2*Real.log 3){k n:ℕ}(hkn:3≤k*n):
    paired b f ((k:ℝ)*n/2)= -2*Real.log (((k:ℝ)*n/2)^2-1) := by
  have h: (3:ℝ)≤k*n:=by exact_mod_cast hkn
  have hh:=relative_spectral_pair b f ((k:ℝ)*n/2) 2 (by linarith) (by norm_num)
  rw [href] at hh;norm_num at hh;linarith
/-- Two copies of the unshifted KK level, including the true multiplicities.
The absolute constants of the individual heat kernels need not be supplied:
all such constants cancel under the symmetric KK zeta prescription. -/
def twiceZero (b f:ℝ):ℝ:=4*zb b (3/2)+12*zb b (1/2)+12*zf f 1+4*zf f 0
private def cells (b f z:ℝ):ℝ:=10*zb b (z+1/2)+8*zb b (z+3/2)+2*zb b (z+5/2)+
  4*zf f z+10*zf f (z+1)+6*zf f (z+2)
private theorem cells_diff (b f z:ℝ)(hz:-(1/2)<z):
    HasDerivAt (cells b f) (-(2/(z+1))-2/(z+2)) z:=by
  have hb(c:ℝ):HasDerivAt (fun t=>zb b (t+c)) (DB (z+c)) z:=by
    simpa [Function.comp_def] using (db b (z+c)).comp z ((hasDerivAt_id z).add_const c)
  have hf(c:ℝ):HasDerivAt (fun t=>zf f (t+c)) (DF (z+c)) z:=by
    simpa [Function.comp_def] using (df f (z+c)).comp z ((hasDerivAt_id z).add_const c)
  have B:=(((hb (1/2)).const_mul 10).add ((hb (3/2)).const_mul 8)).add ((hb (5/2)).const_mul 2)
  have F:=((B.add ((df f z).const_mul 4)).add ((hf 1).const_mul 10)).add ((hf 2).const_mul 6)
  change HasDerivAt (cells b f) _ z at F
  have he:10*DB (z+1/2)+8*DB (z+3/2)+2*DB (z+5/2)+4*DF z+10*DF (z+1)+6*DF (z+2)=
      -(2/(z+1))-2/(z+2) := by
    have h1:0<z+1:=by linarith
    have h2:0<z+2:=by linarith
    have st1:=psi_step h1;have st2:=psi_step h2
    rw [show z+1+1=z+2 by ring] at st1
    rw [show z+2+1=z+3 by ring] at st2
    unfold DB DF smoothPsi
    repeat rw [max_eq_right (by linarith)]
    rw [show z+1/2+1/2=z+1 by ring,show z+3/2+1/2=z+2 by ring,show z+5/2+1/2=z+3 by ring,
      show z+1+1=z+2 by ring,show z+2+1=z+3 by ring,st2,st1]
    field_simp [h1.ne',h2.ne'];ring
  rw [←he];exact F
/-- The anchor itself is computed: on a single unit interval the six shifted
digamma integrands cancel down to −2/(t+1)−2/(t+2). No Glaisher, determinant,
or single-mode normalization enters this equality. -/
theorem anchor_from_zero (b f:ℝ):paired b f 2=twiceZero b f-2*Real.log 3 := by
  let H:=fun z:ℝ=>cells b f z + 2*Real.log (z+1)+2*Real.log (z+2)
  have h(z:ℝ)(hz:-(1/2)<z):HasDerivAt H 0 z:=by
    have d1:=(((hasDerivAt_id z).add_const 1).log (show z+1≠0 by linarith)).const_mul 2
    have d2:=(((hasDerivAt_id z).add_const 2).log (show z+2≠0 by linarith)).const_mul 2
    have hh:=((cells_diff b f z hz).add d1).add d2
    change HasDerivAt H _ z at hh
    convert hh using 1 <;> simp <;> ring
  have he:=isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (-(1/2):ℝ)).isPreconnected
    (fun z hz=>(h z hz).differentiableAt.differentiableWithinAt) (fun z hz=>(h z hz).deriv)
    (show (1:ℝ)∈Ioi (-(1/2:ℝ)) by norm_num) (show (0:ℝ)∈Ioi (-(1/2:ℝ)) by norm_num)
  dsimp [H,cells] at he
  unfold paired twiceZero
  norm_num at he ⊢
  linarith
theorem paired_from_individual {k n:ℕ}(b f:ℝ)(hkn:3≤k*n):
    paired b f ((k:ℝ)*n/2)=twiceZero b f-2*Real.log (((k:ℝ)*n/2)^2-1) := by
  have h:(3:ℝ)≤k*n:=by exact_mod_cast hkn
  have hh:=relative_spectral_pair b f ((k:ℝ)*n/2) 2 (by linarith) (by norm_num)
  rw [anchor_from_zero] at hh;norm_num at hh;linarith
theorem absolute_constant_cancels (b f:ℝ):
    ((twiceZero b f:ℂ)/2)+twiceZero b f*riemannZeta 0=0 := by
  rw [riemannZeta_zero];ring
#print axioms anchor_from_zero
#print axioms paired_from_individual
#print axioms absolute_constant_cancels
#print axioms psi_step
#print axioms relative_spectral_pair
#print axioms all_paired_from_anchor
end AdS4CFT3.Wilson.Spectral
