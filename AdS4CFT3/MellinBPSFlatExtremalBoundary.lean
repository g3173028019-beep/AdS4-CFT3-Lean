import AdS4CFT3.MellinAllBPSPhysicalFlatPlane
import AdS4CFT3.MellinBPSPublishedFlatPolar
/-!
# Extremal and next-to-extremal half-BPS tree exchange

The E−2 expression in the eleven-dimensional tensor has a sharp left
boundary. At E=0 or E=1 it is the parity-selected spectrum itself
that is empty in all three channels. We verify the actual connected
Mellin exchange sum before invoking any high-energy limit. The
protected position-space pieces not in this dynamical Mellin amplitude
are not asserted to vanish.
-/
namespace AdS4CFT3.MellinBPSFlatExtremalBoundary
open Finset Filter
open scoped Topology
open MellinAllBPSExchangeSupport (Weights Chan allowed E pair complete)
open MellinAllBPSComplexShell (labels physical pane full)
open MellinBPSPublishedFlatPolar (numerator)
open MellinAllBPSChannelKinematics (degree degree_physical)
noncomputable section

theorem empty {k:Weights} (h:allowed k) (small:E k<2) (x:Chan):
    labels (pair k x)=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨r,H,_⟩:=(complete h x _).mp (physical ha)
  omega

theorem source {k:Weights} (h:allowed k) (small:E k<2) (N:ℝ) (s t X Y Z:ℂ):
    full N k s t X Y Z=0:=by
  have e:labels k=∅:=empty h small .s
  simp only [full,pane,e,empty h small,Finset.sum_empty,zero_add]

theorem target {k:Weights} (h:allowed k) (small:E k<2) (s t u X Y Z:ℂ):
    numerator k s t u X Y Z=0:=by
  have d:degree k=E k:=degree_physical h .s
  unfold numerator;rw [if_pos (by omega)]

theorem limit {k:Weights} (h:allowed k) (small:E k<2) (N:ℝ) (s t X Y Z:ℂ):
    Tendsto (fun e:ℝ=>(e:ℂ)*full N k (s/e) (t/e) X Y Z) (𝓝[≠] 0) (𝓝 0):=by
  simpa only [source h small,mul_zero] using
    (tendsto_const_nhds (x:=(0:ℂ)) (f:=𝓝[≠] (0:ℝ)))

#print axioms source
#print axioms target
end
end AdS4CFT3.MellinBPSFlatExtremalBoundary
