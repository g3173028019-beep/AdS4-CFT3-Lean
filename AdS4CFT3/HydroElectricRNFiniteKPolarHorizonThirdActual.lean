import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonHigherComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
/-!
# Actual third EF master derivative with its horizon extension

The regular polar master equation is differentiated once in the
light radius. Its highest second derivative Q has differentiated
coefficient 2p'+2s; the modified causal parameter comparison proves
a genuine third derivative through the horizon. The rational
physical potential has differentiable coefficients, and the true
first and second light derivatives determine the new forcing.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

lemma light_load_smooth {a K c x:ℝ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (X:x∈Icc 0 1):
    ContDiffAt ℝ 3 (loadP a K c) x:=by
  have H:=denom_positive ha hot.le K0 rt (reverse_maps X)
  have n:denom K c (1-x)≠0:=(H.1.trans_le H.2).ne'
  have C:ContDiffAt ℝ 3 (fun y:ℝ=>potential a K c (1-y)) x:=by
    unfold potential denom f fp
    fun_prop (disch:= first | exact n | exact pow_ne_zero 2 n)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x C

def lightLoadD (a K c:ℝ) (x:ℝ):ℂ:=deriv (loadP a K c) x
def lightLoadDD (a K c:ℝ) (x:ℝ):ℂ:=deriv (lightLoadD a K c) x

lemma light_load_D {a K c x:ℝ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (X:x∈Icc 0 1):
    HasDerivAt (loadP a K c) (lightLoadD a K c x) x:=
  ((light_load_smooth ha hot K0 rt X).differentiableAt (by norm_num)).hasDerivAt

lemma light_load_DD {a K c x:ℝ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (X:x∈Icc 0 1):
    HasDerivAt (lightLoadD a K c) (lightLoadDD a K c x) x:=
  ((((light_load_smooth ha hot K0 rt X).derivWithin (m:=2) (by norm_num)).differentiableAt
    (by norm_num))).hasDerivAt

def lightPdd (a x:ℝ):ℂ:=fppRN a (1-x)
def lightPddd (a x:ℝ):ℂ:=6*(1+(a:ℂ))-24*(a:ℂ)*(1-(x:ℂ))

lemma lightB_deriv (a:ℝ) (s:ℂ) (x:ℝ):
    HasDerivAt (lightB a s) (lightPdd a x) x:=by
  have H:HasDerivAt (fun y:ℝ=>fp a (lightReverse y))
      (fppRN a (1-x)*(-1)) x:=(fppRN_deriv a (1-x)).comp x (reverseD x)
  apply (H.ofReal_comp.neg.add_const (2*s)).congr_deriv
  unfold lightPdd
  push_cast
  ring

lemma lightPdd_D (a x:ℝ):HasDerivAt (lightPdd a) (lightPddd a x) x:=by
  have f:HasDerivAt (fun x:ℝ=>1-x) (-1) x:=reverseD x
  have D:HasDerivAt (fun x:ℝ=>-6*(1+a)*(1-x)+12*a*(1-x)^2)
      (-6*(1+a)*(-1)+12*a*(2*(1-x)*(-1))) x:=by
    apply ((f.const_mul (-6*(1+a))).add ((f.fun_pow 2).const_mul (12*a))).congr_deriv
    norm_num
  apply D.ofReal_comp.congr_deriv
  unfold lightPddd
  push_cast
  ring

def lightThirdSource (a K c:ℝ) (Y Q:ℝ→ℂ) (x:ℝ):ℂ:=
  lightLoadD a K c x*Y x+(loadP a K c x-lightPdd a x)*Q x

def lightThirdRaw (a K c:ℝ) (s:ℂ) (Y Q Z:ℝ→ℂ) (x:ℝ):ℂ:=
  (lightThirdSource a K c Y Q x-higherB a s 1 x*Z x)/(p a x:ℂ)

lemma lightThirdRaw_D {a K c:ℝ} {s:ℂ} {Y Q Z:ℝ→ℂ} {x:ℝ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (X:x∈Ioo 0 1)
    (YD:HasDerivAt Y (Q x) x) (QD:HasDerivAt Q (Z x) x)
    (E:Z=ᶠ[𝓝 x] fun y=>(loadP a K c y*Y y-lightB a s y*Q y)/(p a y:ℂ))
    (R:(p a x:ℂ)*Z x+lightB a s x*Q x=loadP a K c x*Y x):
    HasDerivAt Z (lightThirdRaw a K c s Y Q Z x) x:=by
  have n:=p_nonzero ha hot ⟨X.1,X.2.le⟩
  have P:= (pD a x).ofReal_comp
  have L:=light_load_D ha hot K0 rt ⟨X.1.le,X.2.le⟩
  have B:=lightB_deriv a s x
  apply ((((L.mul YD).sub (B.mul QD)).fun_div P n).congr_of_eventuallyEq E).congr_deriv
  unfold lightThirdRaw lightThirdSource higherB lightB at *
  simp only [Pi.sub_apply,Pi.mul_apply,ofReal_neg]
  push_cast
  field_simp [n]
  linear_combination (norm:=ring) -(fp a (1-x):ℂ)*R

/-- Third derivative value for a general strong light-second
solution. It is obtained from the exact derivative of the forced
highest-derivative equation, not from a Taylor series. -/
def lightThirdValue (a K c:ℝ) (s:ℂ) (Y Q Z:ℝ→ℂ):ℂ:=
  (lightLoadDD a K c 0*Y 0+(2*lightLoadD a K c 0-lightPddd a 0)*Q 0+
    (loadP a K c 0-3*lightPdd a 0)*Z 0)/(3*(tipK a:ℂ)+2*s)

theorem lightThirdLimit {a K c:ℝ} {s:ℂ} {Y Q Z:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (C:0≤s.re)
    (YC:ContinuousOn Y (Ico 0 1)) (QC:ContinuousOn Q (Ico 0 1))
    (ZC:ContinuousOn Z (Ico 0 1))
    (YD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Y (Q x) x)
    (QD:∀x∈Ioo (0:ℝ) 1,HasDerivAt Q (Z x) x)
    (E:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*Z x+lightB a s x*Q x=loadP a K c x*Y x):
    Tendsto (fun x=>(Z x-Z 0)/(x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 (lightThirdValue a K c s Y Q Z)) ∧
    Tendsto (lightThirdRaw a K c s Y Q Z) (𝓝[>](0:ℝ)) (𝓝 (lightThirdValue a K c s Y Q Z)):=by
  let W:=lightThirdRaw a K c s Y Q Z
  let G:=lightThirdSource a K c Y Q
  have L:ContinuousOn (loadP a K c) (Ico 0 1):=
    (load_continuous ha hot K0 rt).mono Ico_subset_Icc_self
  have Ld:ContinuousOn (lightLoadD a K c) (Ico 0 1):=by
    intro x X
    exact (light_load_DD ha hot K0 rt ⟨X.1,X.2.le⟩).continuousAt.continuousWithinAt
  have Pdd:ContinuousOn (lightPdd a) (Ico 0 1):=by
    intro x _
    exact (lightPdd_D a x).continuousAt.continuousWithinAt
  have GC:ContinuousOn G (Ico 0 1):=(Ld.mul YC).add ((L.sub Pdd).mul QC)
  have Y0:=boundary_derivative YC QC YD
  have Q0:=boundary_derivative QC ZC QD
  have G0:HasDerivWithinAt G
      (lightLoadDD a K c 0*Y 0+(2*lightLoadD a K c 0-lightPddd a 0)*Q 0+
        (loadP a K c 0-lightPdd a 0)*Z 0) (Ici 0) 0:=by
    have L0:HasDerivWithinAt (loadP a K c) (lightLoadD a K c 0) (Ici 0) 0:=
      (light_load_D ha hot K0 rt (by norm_num)).hasDerivWithinAt
    have LD0:HasDerivWithinAt (lightLoadD a K c) (lightLoadDD a K c 0) (Ici 0) 0:=
      (light_load_DD ha hot K0 rt (by norm_num)).hasDerivWithinAt
    apply ((LD0.mul Y0).add ((L0.sub (lightPdd_D a 0).hasDerivWithinAt).mul Q0)).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have actualW:∀x∈Ioo (0:ℝ) 1,HasDerivAt Z (W x) x:=by
    intro x X
    apply lightThirdRaw_D ha hot K0 rt X (YD x X) (QD x X) ?_ (E x X)
    filter_upwards [Ioo_mem_nhds X.1 X.2] with y Y0
    apply (eq_div_iff (p_nonzero ha hot ⟨Y0.1,Y0.2.le⟩)).2
    linear_combination (norm:=ring) E y Y0
  have WE:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*W x+higherB a s 1 x*Z x=G x:=by
    intro x X
    unfold W lightThirdRaw G
    field_simp [p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring
  obtain ⟨_,Qh,Wh⟩:=higher_horizon_comparison 1 ha hot C ZC GC actualW WE G0
  unfold lightThirdValue
  have e:(lightLoadDD a K c 0*Y 0+(2*lightLoadD a K c 0-lightPddd a 0)*Q 0+
      (loadP a K c 0-lightPdd a 0)*Z 0-(((1:ℕ):ℂ)+1)*(fppRN a 1:ℂ)*Z 0)/
      ((((1:ℕ):ℂ)+2)*(tipK a:ℂ)+2*s)=
      (lightLoadDD a K c 0*Y 0+(2*lightLoadD a K c 0-lightPddd a 0)*Q 0+
      (loadP a K c 0-3*lightPdd a 0)*Z 0)/(3*(tipK a:ℂ)+2*s):=by
    unfold lightPdd
    norm_num
    ring
  rw [e] at Qh Wh
  exact ⟨Qh,Wh⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
