import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialRegularInverse
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalForcedFinal
/-!
# Actual second differentiated axial extremal master

For the polynomial axial potential V=K−c(1−x)+12(1−x)²
the derivatives V''=24 and p''''=72 cancel one entire
forcing term in the differentiated second equation. The
same exact higher-order extremal estimate therefore yields
actual strong second derivative control at nonzero s.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

def axialZ (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (axialF K c Y x-(extPD x+2*s)*axialQ K c s Y x)/extP x
def axialZF (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  axialVD c x*Y x+(load 3 K c x-extPDD x)*axialQ K c s Y x
def axialW (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (axialZF K c s Y x-(2*extPD x+2*s)*axialZ K c s Y x)/extP x
def axialZFD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  24*Y x+(2*axialVD c x-extPDDD x)*axialQ K c s Y x+
    (load 3 K c x-extPDD x)*axialZ K c s Y x
def axialZFDD (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (x:ℝ):ℂ:=
  (3*axialVD c x-2*extPDDD x)*axialZ K c s Y x+
    (load 3 K c x-extPDD x)*axialW K c s Y x

lemma axial_Z_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (axialQ K c s Y) (axialZ K c s Y x) x:=by
  apply (axial_QD S A X).congr_deriv
  unfold axialZ axialF extPD extP;ring

lemma axial_Z_equation (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    extP x*axialZ K c s Y x+(extPD x+2*s)*axialQ K c s Y x=axialF K c Y x:=by
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  unfold axialZ;field_simp [p0] <;>ring

lemma axial_W_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (axialZ K c s Y) (axialW K c s Y x) x:=by
  have P:=extPD_actual x
  have PD:=ext_pDD x
  have V:=axial_VD K c x
  have Q:=axial_YD S s0 A X
  have Z:=axial_Z_actual S A X
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  apply ((((V.fun_mul Q).fun_sub ((PD.add_const (2*s)).fun_mul Z)).fun_div P p0)).congr_deriv
  unfold axialW axialZF
  have E:=axial_Z_equation K c s Y X
  unfold axialF at E
  field_simp [p0]
  linear_combination (norm:=ring) extPD x*E

lemma axial_W_equation (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) {x:ℝ} (X:x∈Ioo 0 1):
    extP x*axialW K c s Y x+(2*extPD x+2*s)*axialZ K c s Y x=axialZF K c s Y x:=by
  have p0:extP x≠0:=ext_p_nonzero ⟨X.1,X.2.le⟩
  unfold axialW;field_simp [p0] <;>ring

lemma axial_ZFD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (axialZF K c s Y) (axialZFD K c s Y x) x:=by
  have V:=axial_VD K c x
  have VD:=axial_VDD c x
  have PD:=ext_pDDD x
  have Q:=axial_YD S s0 A X
  have Z:=axial_Z_actual S A X
  apply ((VD.fun_mul Q).fun_add ((V.fun_sub PD).fun_mul Z)).congr_deriv
  unfold axialZFD;ring

lemma axial_ZFDD_actual {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (axialZFD K c s Y) (axialZFDD K c s Y x) x:=by
  have V:=axial_VD K c x
  have VD:=axial_VDD c x
  have P2:=ext_pDDD x
  have P3:=ext_pDDDD x
  have Q:=axial_YD S s0 A X
  have Z:=axial_Z_actual S A X
  have W:=axial_W_actual S s0 A X
  apply (((Q.const_mul 24).fun_add (((VD.const_mul 2).fun_sub P3).fun_mul Z)).fun_add
    ((V.fun_sub P2).fun_mul W)).congr_deriv
  unfold axialZFDD extPDDDD
  ring

lemma axial_second_jet {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:SingleSolves s (w 3 s) (load 3 K c) H Y):
    ForcedJet 2 s (axialZ K c s Y) (axialW K c s Y) (axialZF K c s Y)
      (axialZFD K c s Y) (axialZFDD K c s Y):=
  ⟨fun x X=>axial_W_actual S s0 A X,fun x X=>axial_ZFD_actual S s0 A X,
    fun x X=>axial_ZFDD_actual S s0 A X,fun x X=>by simpa using axial_W_equation K c s Y X⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
