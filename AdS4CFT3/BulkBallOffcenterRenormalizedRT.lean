import AdS4CFT3.BulkBallInhomogeneousBalance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cutoff-independent RT variation of the true anisotropic hemisphere

The hypersurface is held at the vacuum extremal embedding, as is appropriate
to the first metric variation with fixed entangling curve. Vacuum-subtracted
area is taken pointwise before integration. Rationalizing the tangential
Gram square root removes the AdS z⁻² pole, including at the boundary. Compact
continuity gives one common parameter neighborhood where every Gram is positive.
This is not a finite-amplitude statement about the minimizing embedding.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS4CFT3.BulkBallGravity

abbrev Cut := Fin 2→ℝ
def tanDet (θ φ a b c : ℝ) :=
  tran a b c (mer θ φ) (mer θ φ)*tran a b c (az φ) (az φ)-tran a b c (mer θ φ) (az φ)^2
def tanTr (θ φ a b c : ℝ) := a+c-tran a b c (rad θ φ) (rad θ φ)
def detPolynomial (z t d η : ℝ) := 1+η*z^3*t+η^2*z^6*d

theorem cut_gram_exact (θ φ z a b c η : ℝ) :
    cutRoot θ φ z a b c η=sqrt (detPolynomial z (tanTr θ φ a b c) (tanDet θ φ a b c) η) := by
  obtain ⟨U,V,W⟩:=tangent_pair θ φ
  unfold cutRoot; congr 1
  simp only [chartInner,U,V,W,zero_add]
  unfold detPolynomial tanTr tanDet
  rw [←tangent_trace]; ring

def renKernel (w z t d η : ℝ) := w*z*(t+η*z^3*d)/(1+sqrt (detPolynomial z t d η))
def renRaw (w z t d η : ℝ) := w/z^2*(sqrt (detPolynomial z t d η)-1)

theorem remove_pole {z t d η : ℝ} (w : ℝ) (pos : 0≤detPolynomial z t d η) :
    renRaw w z t d η=η*renKernel w z t d η := by
  by_cases Z : z=0
  · simp [Z,renRaw,renKernel]
  let v:=sqrt (detPolynomial z t d η)
  have P : 0<1+v := by dsimp [v]; positivity
  have Q : v^2=1+η*z^3*t+η^2*z^6*d := sq_sqrt pos
  change w/z^2*(v-1)=η*(w*z*(t+η*z^3*d)/(1+v))
  field_simp [Z,P.ne']; linear_combination w*Q

def renSubtracted (S : Set Cut) (w z t d : Cut→ℝ) (η : ℝ) := ∫q in S,renRaw (w q) (z q) (t q) (d q) η

theorem compact_renormalized_derivative {S : Set Cut} (K : IsCompact S) {w z t d : Cut→ℝ}
    (W : Continuous w) (Z : Continuous z) (T : Continuous t) (D : Continuous d) :
    HasDerivAt (renSubtracted S w z t d) (∫q in S,w q*z q*t q/2) 0 := by
  have C : Continuous (fun p:ℝ×Cut=>detPolynomial (z p.2) (t p.2) (d p.2) p.1) := by unfold detPolynomial; fun_prop
  have good : ∀ᶠ η in 𝓝 (0:ℝ),∀q∈S,0<detPolynomial (z q) (t q) (d q) η := by
    apply K.eventually_forall_of_forall_eventually
    intro q _
    exact continuousAt_const.eventually_lt C.continuousAt (by simp [detPolynomial])
  let k:=fun (η:ℝ) (q:Cut)=>renKernel (w q) (z q) (t q) (d q) η
  have kc : Continuous k.uncurry := by
    dsimp [k,Function.uncurry,renKernel]
    fun_prop (disch:=intro p; positivity)
  have H : Continuous (fun η=>∫q in S,k η q) := continuous_parametric_integral_of_continuous kc K
  have B : renSubtracted S w z t d 0=0 := by simp [renSubtracted,renRaw,detPolynomial]
  have base : (∫q in S,k 0 q)=∫q in S,w q*z q*t q/2 := by
    apply integral_congr_ae; apply ae_of_all; intro p; norm_num [k,renKernel,detPolynomial]
  apply hasDerivAt_iff_tendsto_slope.mpr; rw [←base]
  apply (H.continuousAt (x:=(0:ℝ)) |>.continuousWithinAt (s:={0}ᶜ)).tendsto.congr'
  filter_upwards [good.filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ)),self_mem_nhdsWithin] with η E N
  have NZ : η≠0 := by simpa using N
  have eq : renSubtracted S w z t d η=η*∫q in S,k η q := by
    unfold renSubtracted; rw [←integral_const_mul]
    apply setIntegral_congr_fun K.measurableSet; intro q Q
    exact remove_pole _ (E q Q).le
  rw [_root_.slope_def_field,eq,B,sub_zero,sub_zero]; field_simp [NZ]

def capPt (a b R : ℝ) (q : Cut) := location a b R (q 0) (q 1)
def onCap (a b R : ℝ) (F : Field) (q : Cut) :=
  let p:=capPt a b R q; F (p 0) (p 1) (p 2)
def capFields (a b R : ℝ) (A B C : Field) (q : Cut) :=
  (tanTr (q 0) (q 1) (onCap a b R A q) (onCap a b R B q) (onCap a b R C q),
   tanDet (q 0) (q 1) (onCap a b R A q) (onCap a b R B q) (onCap a b R C q))

theorem actual_subtracted_area_d {L G R : ℝ} (gp : 0<G) (rp : 0<R) {A B C : Field} (a b : ℝ)
    (ca : Continuous (onCap a b R A)) (cb : Continuous (onCap a b R B)) (cc : Continuous (onCap a b R C)) :
    HasDerivAt (renSubtracted (faceBox R 0) (fun q=>L^2*R^2*sin (q 0)/(4*G)) (fun q=>capPt a b R q 2)
      (fun q=>(capFields a b R A B C q).1) (fun q=>(capFields a b R A B C q).2))
      (deltaRT L G A B C a b R) 0 := by
  have Z : Continuous (fun q:Cut=>capPt a b R q 2) := by simp [capPt,location,rad]; fun_prop
  have T : Continuous (fun q:Cut=>(capFields a b R A B C q).1) := by simp [capFields,tanTr,tran,rad]; fun_prop
  have D : Continuous (fun q:Cut=>(capFields a b R A B C q).2) := by simp [capFields,tanDet,tran,mer,az]; fun_prop
  apply (compact_renormalized_derivative (S:=faceBox R 0) isCompact_Icc (by fun_prop) Z T D).congr_deriv
  unfold deltaRT; rw [←integral_const_mul]
  apply integral_congr_ae; apply ae_of_all; intro q
  simp [capFields,onCap,capPt,diskRT,tanTr]
  field_simp [gp.ne',rp.ne'] <;> ring

#print axioms actual_subtracted_area_d
end AdS4CFT3.BulkBallGravity
