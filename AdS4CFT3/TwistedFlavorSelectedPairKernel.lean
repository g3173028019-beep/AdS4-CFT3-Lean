import AdS4CFT3.TwistedFlavorSelectorCSWork
import AdS4CFT3.TwistedFlavorTwoColorMarks
/-! # Single named disk observable for the selected handle
This is the original finite four-chiral pressure and the wall-selected
signed force, with their distinct vector and four matter phases.
The same observable on coincident profile marks has an elementary
one-dimensional Fourier mass. Its entire phase family has one L¹
majorant, including continuum voltages on the chamber boundary.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate RadialBethe
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def mixedDisk (p:Region) (η:ℝ) (z:(ℝ×ℝ)×ℝ) :=
  let q:=η-(z.1.1+z.1.2)/2
  let d:=(z.1.1-z.1.2)/2
  pairDiskKernel p q d z.2+wallSelector p (η-z.1.1)*signedDisk p q z.2

theorem mixed_disk_actual {n:ℕ} (p:Region) (η:ℝ) (w:Point n) (i j:Fin n) :
    mixedDisk p η ((voltage η w i,voltage η w j),diskDist w i j)=selectedPair p w i j := by
  unfold mixedDisk selectedPair genuineDiskPair signedPairAt voltage diskDist
  rw [abs_sub_comm (rpart w i) (rpart w j)]
  rw [show η-((η-2*apart w i)+(η-2*apart w j))/2=apart w i+apart w j by ring,
    show ((η-2*apart w i)-(η-2*apart w j))/2=apart w j-apart w i by ring,
    show η-(η-2*apart w i)=2*apart w i by ring]

theorem mixed_disk_diagonal (p:Region) (η x s:ℝ) :
    mixedDisk p η ((x,x),s)=pairDiskKernel p (η-x) 0 s+wallSelector p (η-x)*signedDisk p (η-x) s:=by
  simp [mixedDisk,show (x+x)/2=x by ring]

theorem pair_from_realLog (p:Region) (q d s:ℝ) :
    pairDiskKernel p q d s=4*realLog d (-s)-realLog (aMinus p q) (-s)-
      realLog (aPlus p q) (-s)-realLog (cPlus p q) (-s)-realLog (cMinus p q) (-s):=by
  unfold pairDiskKernel chiralLog realLog;ring

theorem mixed_disk_on_positive (p:Region) (η:ℝ) :
    ContinuousOn (mixedDisk p η) {z:(ℝ×ℝ)×ℝ|0<z.2} := by
  let q:=fun z:(ℝ×ℝ)×ℝ=>η-(z.1.1+z.1.2)/2
  let d:=fun z:(ℝ×ℝ)×ℝ=>(z.1.1-z.1.2)/2
  let x:=fun z:(ℝ×ℝ)×ℝ=>η-z.1.1
  have cq:Continuous q:=by dsimp [q];fun_prop
  have cd:Continuous d:=by dsimp [d];fun_prop
  have cx:Continuous x:=by dsimp [x];fun_prop
  intro z (sp:0<z.2)
  have hlog (f:(ℝ×ℝ)×ℝ→ℝ)(cf:Continuous f):ContinuousAt (fun y:(ℝ×ℝ)×ℝ=>realLog (f y) (-y.2)) z:=
    (joint_realLog (node_nonzero_radial (f z) (neg_ne_zero.mpr sp.ne'))).comp (f:=fun y:(ℝ×ℝ)×ℝ=>(-y.2,f y)) (continuous_snd.neg.prodMk cf).continuousAt
  have a':=hlog (fun y=>aMinus p (q y)) (by unfold aMinus;fun_prop)
  have b':=hlog (fun y=>aPlus p (q y)) (by unfold aPlus;fun_prop)
  have c':=hlog (fun y=>cPlus p (q y)) (by unfold cPlus;fun_prop)
  have d':=hlog (fun y=>cMinus p (q y)) (by unfold cMinus;fun_prop)
  have P:=(((((hlog d cd).const_mul 4).sub a').sub b').sub c').sub d'
  have S:=((c'.add d').sub a').sub b'
  unfold mixedDisk;simp only [pair_from_realLog,signedDisk,channels]
  exact (P.add (((wall_selector_cont p).comp cx).continuousAt.mul S)).continuousWithinAt

theorem mixed_disk_window (p:Region) (η:ℝ) (D:Charges) {u v:ℝ} (up:0<u) :
    ContinuousOn (mixedDisk p η) (windowBox D u v) :=
  (mixed_disk_on_positive p η).mono (fun _ hz=>up.trans_le hz.2.1)

def logMajorant (s:ℝ) := realLog 0 (-s)

theorem majorant_eq {s:ℝ} (sp:0<s):logMajorant s= -Real.log (1-Real.exp (-s)):=by
  have lp:0<1-Real.exp (-s):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr sp))
  have eq:node 0 (-s)=((1-Real.exp (-s):ℝ):ℂ):=by simp [node,RadialBethe.phase]
  rw [logMajorant,realLog,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp]

theorem all_angles_log_dominated (θ:ℝ) {s:ℝ} (sp:0<s) : |realLog θ (-s)|≤logMajorant s := by
  have et:=Real.exp_pos (-s)
  have ep:0<1-Real.exp (-s):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr sp))
  have both:=norm_disk_window θ s
  have pnorm:=ep.trans_le both.1
  have lo:=Real.log_le_log ep both.1
  have up:‖node θ (-s)‖≤(1-Real.exp (-s))⁻¹:=by
    apply both.2.trans
    rw [←one_div,le_div_iff₀ ep];nlinarith only [sq_nonneg (Real.exp (-s))]
  have hi:=Real.log_le_log pnorm up;rw [Real.log_inv] at hi
  rw [majorant_eq sp,realLog,abs_neg];exact abs_le.mpr ⟨by linarith,hi⟩

theorem majorant_radial_mass :
    (∫s:ℝ in Ioi 0,logMajorant s)=Real.pi^2/6 := by
  have eq:(fun s=>logMajorant s)=ᵐ[volume.restrict (Ioi 0)] damped 1 (fun n:ℕ=>Real.cos ((n:ℝ)*0)):=by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    have E:= (real_log_series (θ:=0) (s:= -s) (neg_lt_zero.mpr hs)).tsum_eq
    unfold logMajorant damped;rw [←E];apply tsum_congr;intro n;unfold dampTerm;ring_nf
  rw [integral_congr_ae eq]
  have h:=(microscopic_bethe_kernel (θ:=0) (le_refl _) (by positivity)).2
  dsimp [gp] at h;linarith

theorem majorant_integrable : IntegrableOn logMajorant (Ioi (0:ℝ)):=by
  apply Integrable.of_integral_ne_zero
  rw [majorant_radial_mass];positivity

theorem physical_disk_abs (p:Region) (q d:ℝ) {s:ℝ} (sp:0<s) :
    |pairDiskKernel p q d s|≤8*logMajorant s ∧ |signedDisk p q s|≤4*logMajorant s := by
  let G:=logMajorant s
  have A:=abs_le.mp (all_angles_log_dominated (aPlus p q) sp)
  have B:=abs_le.mp (all_angles_log_dominated (aMinus p q) sp)
  have C:=abs_le.mp (all_angles_log_dominated (cPlus p q) sp)
  have D:=abs_le.mp (all_angles_log_dominated (cMinus p q) sp)
  have V:=abs_le.mp (all_angles_log_dominated d sp)
  rw [pair_from_realLog,signedDisk,channels]
  constructor <;>apply abs_le.mpr <;>constructor <;>linarith

theorem mixed_disk_abs (p:Region) (η:ℝ) :
    ∃C:ℝ,0<C ∧ ∀x y:ℝ,∀s>0,|mixedDisk p η ((x,y),s)|≤C*logMajorant s:=by
  obtain ⟨B,bp,b⟩:=selector_global_cap p
  refine ⟨8+B*4,by positivity,?_⟩;intro x y s sp
  let q:=η-(x+y)/2;let d:=(x-y)/2
  have E:=physical_disk_abs p q d sp
  change |pairDiskKernel p q d s+wallSelector p (η-x)*signedDisk p q s|≤_
  apply (abs_add_le ..).trans
  rw [abs_mul,add_mul,mul_assoc];exact add_le_add E.1 (mul_le_mul (b _) E.2 (abs_nonneg _) bp.le)

#print axioms majorant_integrable
#print axioms mixed_disk_abs
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
