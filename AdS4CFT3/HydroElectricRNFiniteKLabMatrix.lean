import AdS4CFT3.HydroElectricRNFiniteKUVWard
import AdS4CFT3.HydroElectricRNFiniteKResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKMixedSpectrum
import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
/-!
# Actual pure-electric RN transverse CFT source matrix, modulo the explicit contact term

The lower-index stress cubic data yield the dimensionless noncontact
conjugate stress readout (−3 t₃+n a₀,3 x₃); the electric readout is
A₁ in the physical Schwarzschild UV frame. At fixed real k, their
three-source matrix is the pullback of the true symmetric master
response along Z₀=k h_t+ω h_x and a₀. The raw Ward contact is
retained separately, so the null direction is exactly the residual
boundary transverse diffeomorphism. Overall Newton/Maxwell
normalizations can be restored by the common earlier holographic
action conventions.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

structure LabSource where
  ty : ℂ
  xy : ℂ
  ay : ℂ

def invariantSource (k:ℝ) (s:ℂ) (J:LabSource):ℂ:=(k:ℂ)*J.ty+ω s*J.xy
def conjTime (k n:ℝ) (s:ℂ) (Y DY A:ℝ→ℂ):ℂ:=
  -3*timeCubic k n s Y DY A+(n:ℂ)*A 0
def conjSpace (s:ℂ) (Y DY:ℝ→ℂ):ℂ:=3*spaceCubic s Y DY

lemma conj_readouts (k n:ℝ) (s:ℂ) (Y DY A:ℝ→ℂ):
    conjTime k n s Y DY A=(k:ℂ)*canonical s Y DY ∧ conjSpace s Y DY=ω s*canonical s Y DY:=by
  unfold conjTime conjSpace timeCubic spaceCubic;constructor <;>ring

def matrixTime (a k n:ℝ) (s P M:ℂ) (J:LabSource):ℂ:=
  (k^2:ℝ)*YY a (k^2) P M*J.ty+(k:ℂ)*ω s*YY a (k^2) P M*J.xy+
  (k:ℂ)*YA a (k^2) (k*n) P M*J.ay
def matrixSpace (a k n:ℝ) (s P M:ℂ) (J:LabSource):ℂ:=
  (k:ℂ)*ω s*YY a (k^2) P M*J.ty+(ω s)^2*YY a (k^2) P M*J.xy+
  ω s*YA a (k^2) (k*n) P M*J.ay
def matrixElectric (a k n:ℝ) (s P M:ℂ) (J:LabSource):ℂ:=
  (k:ℂ)*YA a (k^2) (k*n) P M*J.ty+ω s*YA a (k^2) (k*n) P M*J.xy+
  AA a (k^2) P M*J.ay

theorem actual_lab_matrix {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0) (charge:n^2=4*a) (causal:0≤s.re)
    (B:MixedEF a (k^2) (k*n) s Y DY A DA) (J:LabSource)
    (src:Y 0=invariantSource k s J) (el:A 0=J.ay):
    let P:=plusResponse (K:=k^2) ha hot causal
    let M:=minusResponse (K:=k^2) ha hot causal
    conjTime k n s Y DY A=matrixTime a k n s P M J ∧
    conjSpace s Y DY=matrixSpace a k n s P M J ∧
    canonical s A DA=matrixElectric a k n s P M J:=by
  have cm:(k*n)^2=4*a*k^2:=by rw [mul_pow,charge];ring
  obtain ⟨e,t⟩:=actual_response_matrix ha hot (sq_pos_of_ne_zero hk) cm causal B
  dsimp only at e t ⊢
  rw [(conj_readouts k n s Y DY A).1,(conj_readouts k n s Y DY A).2,e,t,src,el]
  unfold matrixTime matrixSpace matrixElectric invariantSource
  push_cast
  exact ⟨by ring,by ring,by ring⟩

theorem raw_Ward_contact (k n:ℝ) (s:ℂ) (Y DY A:ℝ→ℂ):
    ω s*(3*timeCubic k n s Y DY A)+(k:ℂ)*(3*spaceCubic s Y DY)=
      (n:ℂ)*ω s*A 0:=by
  unfold timeCubic spaceCubic;ring

def labQuadratic (J:LabSource) (T X A:ℂ):ℝ:=
  cross J.ty T+cross J.xy X+cross J.ay A

lemma axis_cross_pullback (k w:ℝ) (J:LabSource) (Y A:ℂ):
    labQuadratic J ((k:ℂ)*Y) ((w:ℂ)*Y) A=
      cross ((k:ℂ)*J.ty+(w:ℂ)*J.xy) Y+cross J.ay A:=by
  unfold labQuadratic cross
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im];ring

theorem laboratory_spectral_flux {a k n w:ℝ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0) (charge:n^2=4*a)
    (B:MixedEF a (k^2) (k*n) (realAxis w) Y DY A DA) (J:LabSource)
    (src:Y 0=invariantSource k (realAxis w) J) (el:A 0=J.ay):
    labQuadratic J (conjTime k n (realAxis w) Y DY A) (conjSpace (realAxis w) Y DY)
      (canonical (realAxis w) A DA)=w*(normSq (Y 1)+normSq (A 1)):=by
  have s0:(realAxis w).re=0:=by simp [realAxis,Complex.mul_re]
  have ω0:ω (realAxis w)=(w:ℂ):=by unfold ω realAxis;linear_combination (norm:=ring) -(w:ℂ)*I_sq
  rw [(conj_readouts k n (realAxis w) Y DY A).1,(conj_readouts k n (realAxis w) Y DY A).2,ω0,
    axis_cross_pullback,←show invariantSource k (realAxis w) J=(k:ℂ)*J.ty+(w:ℂ)*J.xy by unfold invariantSource;rw [ω0],
    ←src,←el,mixed_axis_identity ha hot s0 B]
  simp [realAxis,Complex.mul_im]

theorem laboratory_spectral_kernel {a k n w:ℝ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hk:k≠0) (hw:w≠0) (charge:n^2=4*a)
    (B:MixedEF a (k^2) (k*n) (realAxis w) Y DY A DA) (J:LabSource)
    (src:Y 0=invariantSource k (realAxis w) J) (el:A 0=J.ay):
    0≤labQuadratic J (conjTime k n (realAxis w) Y DY A) (conjSpace (realAxis w) Y DY)
      (canonical (realAxis w) A DA)/w ∧
    (labQuadratic J (conjTime k n (realAxis w) Y DY A) (conjSpace (realAxis w) Y DY)
      (canonical (realAxis w) A DA)/w=0 ↔ invariantSource k (realAxis w) J=0 ∧ J.ay=0):=by
  have cm:(k*n)^2=4*a*k^2:=by rw [mul_pow,charge];ring
  have hK:=sq_pos_of_ne_zero hk
  have F:=laboratory_spectral_flux ha hot hk charge B J src el
  have C:=realAxis_mem w
  rw [F,mul_div_cancel_left₀ _ hw]
  refine ⟨add_nonneg (normSq_nonneg _) (normSq_nonneg _),?_⟩
  constructor
  · intro e
    by_contra H
    have h:Y 0≠0 ∨ A 0≠0:=by
      rw [src,el]
      by_cases Q:invariantSource k (realAxis w) J=0
      · right;intro q;exact H ⟨Q,q⟩
      · exact Or.inl Q
    have nz:=mixed_tip_nontrivial ha hot hK cm C B h
    rcases nz with z|z
    · have p:0<normSq (Y 1):=lt_of_le_of_ne (normSq_nonneg _) (fun h=>z (normSq_eq_zero.mp h.symm))
      exact (add_pos_of_pos_of_nonneg p (normSq_nonneg _)).ne' e
    · have p:0<normSq (A 1):=lt_of_le_of_ne (normSq_nonneg _) (fun h=>z (normSq_eq_zero.mp h.symm))
      exact (add_pos_of_nonneg_of_pos (normSq_nonneg _) p).ne' e
  · intro ⟨x,a0⟩
    have z:=no_mixed_dirichlet ha hot hK cm C B (src.trans x) (el.trans a0)
    have y0:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U using (z u U).1.symm
    have a0:Tendsto A (𝓝[<](1:ℝ)) (𝓝 0):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U using (z u U).2.symm
    rw [tendsto_nhds_unique (end_right B.fieldC) y0,tendsto_nhds_unique (end_right B.photonC) a0]
    simp

end AdS4CFT3.Planar.Hydro.FiniteKStability
