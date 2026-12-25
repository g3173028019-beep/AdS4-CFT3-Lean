import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Global measurability of the actual weighted Green integrals

Physical endpoint integrability is only needed on the real disk.
A measurable source nevertheless gives globally measurable
oriented primitives, even when the weighted function is not locally
integrable off the physical chart. This avoids artificially
extending or truncating the actual noncompact Green response when
forming a measurable physical height and its z-level subdomain.
-/
noncomputable section
open Set MeasureTheory
namespace AdS4CFT3.DiskQES.Angular

theorem measurable_from_fixed_Ioc {f : ℝ→ℝ} (F : Measurable f) (a : ℝ):
    Measurable (fun t:ℝ=>∫x in Ioc a t,f x) := by
  let s: Set (ℝ×ℝ):={z | a<z.2 ∧ z.2≤z.1}
  have S:MeasurableSet s:=(measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)
  have M:=((F.comp measurable_snd).indicator S).stronglyMeasurable.integral_prod_right' (ν:=volume)
  have E:(fun t:ℝ=>∫y:ℝ,s.indicator (f ∘ Prod.snd) (t,y))=(fun t:ℝ=>∫x in Ioc a t,f x):=by
    funext t
    rw [←integral_indicator measurableSet_Ioc]
    congr 1
  rw [←E];exact M.measurable

theorem measurable_to_fixed_Ioc {f : ℝ→ℝ} (F : Measurable f) (a : ℝ):
    Measurable (fun t:ℝ=>∫x in Ioc t a,f x) := by
  let s: Set (ℝ×ℝ):={z | z.1<z.2 ∧ z.2≤a}
  have S:MeasurableSet s:=(measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have M:=((F.comp measurable_snd).indicator S).stronglyMeasurable.integral_prod_right' (ν:=volume)
  have E:(fun t:ℝ=>∫y:ℝ,s.indicator (f ∘ Prod.snd) (t,y))=(fun t:ℝ=>∫x in Ioc t a,f x):=by
    funext t
    rw [←integral_indicator measurableSet_Ioc]
    congr 1
  rw [←E];exact M.measurable

theorem measurable_oriented_primitive {f : ℝ→ℝ} (F : Measurable f) (a : ℝ):
    Measurable (fun t:ℝ=>∫x in a..t,f x) := by
  exact (measurable_from_fixed_Ioc F a).sub (measurable_to_fixed_Ioc F a)

theorem measurable_oriented_tail {f : ℝ→ℝ} (F : Measurable f) (a : ℝ):
    Measurable (fun t:ℝ=>∫x in t..a,f x) := by
  exact (measurable_to_fixed_Ioc F a).sub (measurable_from_fixed_Ioc F a)

#print axioms measurable_oriented_primitive
end AdS4CFT3.DiskQES.Angular
