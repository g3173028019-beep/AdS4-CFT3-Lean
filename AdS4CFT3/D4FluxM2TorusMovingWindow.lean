import AdS4CFT3.D4FluxM2TorusFoldIntegrability
import Mathlib.Topology.Order.IntermediateValue

/-! # Continuity of the two equatorial radii as the family modulus varies

Their defining level has a negative derivative at the left endpoint
and a positive derivative at the right one. Strict inequalities on the
separate monotone branches therefore squeeze either inverse between
fixed test points. The proof gives both continuous functions on the
entire open supercritical family and does not suppose the full charge
itself is monotone. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusMovingWindow
open Real Set Filter
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusTopology (Window)
open D4FluxM2TorusFoldIntegrability (pivot_inside)
abbrev Modulus (w:ℝ):=Ioi (shape w (pivot w))
def shell {w:ℝ} (h:0<w) (c:Modulus w):Window w (c:ℝ):=
  Classical.choice (D4FluxM2TorusTopology.window h c.property)
theorem left_bounds {w C a b:ℝ} (h:0<w) (W:Window w C) :
    (a<pivot w→(a<W.lo ↔ C<shape w a)) ∧ (b<pivot w→(W.lo<b ↔ shape w b<C)) := by
  have m:=(branches h).1;have L:=(pivot_inside h W).1
  constructor
  · intro A;simpa only [W.low] using (m.lt_iff_gt (show W.lo≤pivot w from L.le) (show a≤pivot w from A.le)).symm
  · intro B;simpa only [W.low] using (m.lt_iff_gt (show b≤pivot w from B.le) (show W.lo≤pivot w from L.le)).symm
theorem right_bounds {w C a b:ℝ} (h:0<w) (W:Window w C) :
    (pivot w<a→(a<W.hi ↔ shape w a<C)) ∧ (pivot w<b→(W.hi<b ↔ C<shape w b)) := by
  have m:=(branches h).2;have U:=(pivot_inside h W).2
  constructor
  · intro A;simpa only [W.high] using (m.lt_iff_lt (show pivot w≤a from A.le) (show pivot w≤W.hi from U.le)).symm
  · intro B;simpa only [W.high] using (m.lt_iff_lt (show pivot w≤W.hi from U.le) (show pivot w≤b from B.le)).symm
theorem left_cont {w:ℝ} (h:0<w) : Continuous (fun c:Modulus w=>(shell h c).lo) := by
  rw [continuous_iff_continuousAt]
  intro c
  have tend:Tendsto (fun z:Modulus w=>(z:ℝ)) (nhds c) (nhds (c:ℝ)):=continuous_subtypeVal.continuousAt
  apply tendsto_order.mpr
  constructor
  · intro a A
    have ap:=A.trans (pivot_inside h (shell h c)).1
    have ac: (c:ℝ)<shape w a:=((left_bounds (b:=a) h (shell h c)).1 ap).mp A
    filter_upwards [(tendsto_order.mp tend).2 _ ac] with z Z
    exact ((left_bounds (b:=a) h (shell h z)).1 ap).mpr Z
  · intro b B;by_cases bp:b<pivot w
    · have bc:shape w b<(c:ℝ):=((left_bounds (a:=b) h (shell h c)).2 bp).mp B
      filter_upwards [(tendsto_order.mp tend).1 _ bc] with z Z
      exact ((left_bounds (a:=b) h (shell h z)).2 bp).mpr Z
    · exact Eventually.of_forall fun z=>(pivot_inside h (shell h z)).1.trans_le (not_lt.mp bp)
theorem right_cont {w:ℝ} (h:0<w) : Continuous (fun c:Modulus w=>(shell h c).hi) := by
  rw [continuous_iff_continuousAt]
  intro c
  have tend:Tendsto (fun z:Modulus w=>(z:ℝ)) (nhds c) (nhds (c:ℝ)):=continuous_subtypeVal.continuousAt
  apply tendsto_order.mpr
  constructor
  · intro a A;by_cases ap:pivot w<a
    · have ac:shape w a<(c:ℝ):=((right_bounds (b:=a) h (shell h c)).1 ap).mp A
      filter_upwards [(tendsto_order.mp tend).1 _ ac] with z Z
      exact ((right_bounds (b:=a) h (shell h z)).1 ap).mpr Z
    · exact Eventually.of_forall fun z=>(not_lt.mp ap).trans_lt (pivot_inside h (shell h z)).2
  · intro b B
    have bp:=(pivot_inside h (shell h c)).2.trans B
    have bc:(c:ℝ)<shape w b:=((right_bounds (a:=b) h (shell h c)).2 bp).mp B
    filter_upwards [(tendsto_order.mp tend).2 _ bc] with z Z
    exact ((right_bounds (a:=b) h (shell h z)).2 bp).mpr Z
theorem unique {w C:ℝ} (h:0<w) (U V:Window w C) : U.lo=V.lo ∧ U.hi=V.hi := by
  have L:=(pivot_inside h U);have R:=(pivot_inside h V)
  constructor
  · exact ((V.roots U.lo).mp U.low).resolve_right (ne_of_lt (L.1.trans R.2))
  · exact ((V.roots U.hi).mp U.high).resolve_left (ne_of_gt (R.1.trans L.2))
end AdS4CFT3.D4FluxM2TorusMovingWindow
#print axioms AdS4CFT3.D4FluxM2TorusMovingWindow.left_cont
#print axioms AdS4CFT3.D4FluxM2TorusMovingWindow.right_cont
