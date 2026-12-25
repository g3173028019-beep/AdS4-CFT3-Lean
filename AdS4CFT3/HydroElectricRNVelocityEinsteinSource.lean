import AdS4CFT3.HydroElectricRNVelocityMetricJets
/-!
# The promoted RN velocity supplies the tensor Einstein source

In a local rest patch, take the traceless symmetric velocity gradient to be
diag(σ,−σ). The seed in ingoing Eddington–Finkelstein coordinates has
h_vi=(U−r²)v_i, h_ri=−v_i. The *background* transformation
dv=dt+dr/U puts the zero-amplitude metric in Schwarzschild gauge; it does
not remove the second h_ri=−(r²/U)v_i in that chart. The tensor source
comes from the metric jets of this very perturbation. The mixed Ricci result
−2σ/r is independent of the RN charge or the derivatives of the blackening.
-/
noncomputable section
set_option maxHeartbeats 700000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Ricci.Source
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Off

def signI (a:I):ℝ := if a=2 then 1 else if a=3 then -1 else 0

/-- Non-spatial metric index of the boosted ingoing brane. -/
def tilt (r U:ℝ) (i:I):ℝ := if i=0 then -(r^2/U) else if i=1 then U-r^2 else 0
def tiltSlope (r U P:ℝ) (i:I):ℝ := if i=0 then -2*r/U+r^2*P/U^2 else if i=1 then P-2*r else 0

theorem from_ingoing {r U:ℝ} (un:U≠0) : -1+(U-r^2)/U=tilt r U 0 := by
  simp [tilt];field_simp [un];ring

theorem tilt_deriv {u:ℝ→ℝ} {r P:ℝ} (D:HasDerivAt u P r) (un:u r≠0) (i:I) :
    HasDerivAt (fun s=>tilt s (u s) i) (tiltSlope r (u r) P i) r := by
  by_cases i0:i=0
  · subst i;simp only [tilt,tiltSlope,ite_true]
    apply (((((hasDerivAt_id' r).fun_pow 2).fun_div D un)).neg).congr_deriv
    field_simp [un];ring
  · by_cases i1:i=1
    · subst i;simp [tilt,tiltSlope,i0]
      apply (D.fun_sub ((hasDerivAt_id' r).fun_pow 2)).congr_deriv;ring
    · simpa [tilt,tiltSlope,i0,i1] using (hasDerivAt_const r (0:ℝ))

def first (σ:ℝ) (T:I→ℝ) (a i j:I):ℝ :=
  σ*signI a*((if j=a then T i else 0)+(if i=a then T j else 0))

def jet (r U P σ:ℝ):H where
  d:=first σ (tilt r U)
  dd:=fun a b i j=>(if a=0 then first σ (tiltSlope r U P) b i j else 0)+
    (if b=0 then first σ (tiltSlope r U P) a i j else 0)

theorem covariant_source {r U:ℝ} (rn:r≠0) (un:U≠0) (P B σ:ℝ) :
    linearRicci (Base.metric r U P B) (jet r U P σ) 2 2= -2*r*σ := by
  norm_num [linearRicci,linearDΓ,linearΓ,Γ,pertInvSlope,baseInvSlope,di,lo,inv,lowerH,diffLowerH,
    Base.metric,radial,jet,first,tilt,tiltSlope,signI,Fin.sum_univ_four]
  field_simp [rn,un];ring

theorem actual_velocity_source {r U:ℝ} (rn:r≠0) (un:U≠0) (P B σ:ℝ) :
    let g:=Base.metric r U P B;let h:=jet r U P σ
    HasDerivAt (fun e=>inv g 2*ricci g h e 2 2) (-2*σ/r) 0 := by
  let g:=Base.metric r U P B;let h:=jet r U P σ
  apply ((actual_offdiagonal g h 2 2).const_mul (inv g 2)).congr_deriv
  rw [show linearRicci g h 2 2=_ from covariant_source rn un P B σ]
  norm_num [g,inv,Base.metric,radial] <;> field_simp [rn] <;> ring

/-- At the rest point the gauge-field tilt is proportional to v_i.
Its exterior derivative in the spatial plane vanishes for a symmetric
gradient; therefore this source is tensorial, not a Maxwell force. -/
theorem no_magnetic_strain (σ C:ℝ) (i j:I) :
    C*(if i=j then σ*signI i else 0)-C*(if j=i then σ*signI j else 0)=0 := by
  by_cases h:i=j
  · subst j;simp
  · simp [h,Ne.symm h]

end AdS4CFT3.Planar.Hydro.FluidGravity.Ricci.Source
