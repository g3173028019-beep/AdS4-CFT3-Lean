import AdS4CFT3.RenyiFlavorTails
/-! # Integrated linear pieces of the flavored ABJM density.
The two internal vertices give a hat decomposition. Zeroth and first
moments are proved for native Lebesgue integrals, including the tails. -/
noncomputable section
namespace AdS4CFT3.Renyi.FlavorMatrix
open Real Set MeasureTheory
/-- Ioc convention keeps every shared endpoint assigned exactly once. -/
def piece(l r A B:ℝ):ℝ→ℝ:=(Ioc l r).indicator (fun x=>(A+B*x))
def momentPiece(l r A B:ℝ):ℝ→ℝ:=(Ioc l r).indicator (fun x=>x*(A+B*x))
lemma piece_int(l r A B:ℝ):Integrable (piece l r A B):=by
  rw [piece,integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun x:ℝ=>A+B*x) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
lemma mass_piece {l r:ℝ}(h:l≤r)(A B:ℝ):∫x,piece l r A B x=(r-l)*((A+B*l)+(A+B*r))/2:=by
  rw [piece,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le h]
  have d(x:ℝ):HasDerivAt (fun u=>A*u+B*u^2/2) (A+B*x) x:=by
    apply (((hasDerivAt_id' x).const_mul A).fun_add ((((hasDerivAt_id' x).fun_pow 2).const_mul B).div_const 2)).congr_deriv;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>d u) ((show Continuous (fun x:ℝ=>A+B*x) by fun_prop).intervalIntegrable ..)];ring
lemma moment_int(l r A B:ℝ):Integrable (fun x=>x*piece l r A B x):=by
  have e:(fun x=>x*piece l r A B x)=momentPiece l r A B:=by funext x;by_cases h:x∈Ioc l r <;> simp [piece,momentPiece,h]
  rw [e,momentPiece,integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun x:ℝ=>x*(A+B*x)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
lemma first_piece {l r:ℝ}(h:l≤r)(A B:ℝ):
    (∫x,x*piece l r A B x)=(r-l)*((2*l+r)*(A+B*l)+(l+2*r)*(A+B*r))/6:=by
  have e:(fun x=>x*piece l r A B x)=momentPiece l r A B:=by funext x;by_cases h:x∈Ioc l r <;> simp [piece,momentPiece,h]
  rw [e,momentPiece,integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le h]
  have d(x:ℝ):HasDerivAt (fun u=>A*u^2/2+B*u^3/3) (x*(A+B*x)) x:=by
    apply (((((hasDerivAt_id' x).fun_pow 2).const_mul A).div_const 2).fun_add ((((hasDerivAt_id' x).fun_pow 3).const_mul B).div_const 3)).congr_deriv;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>d u) ((show Continuous (fun x:ℝ=>x*(A+B*x)) by fun_prop).intervalIntegrable ..)];ring
def hat(l m r:ℝ)(x:ℝ):=piece l m (-l/(m-l)) (1/(m-l)) x+piece m r (r/(r-m)) (-1/(r-m)) x
lemma hat_int(l m r:ℝ):Integrable (hat l m r):=(piece_int ..).add (piece_int ..)
lemma hat_moment_int(l m r:ℝ):Integrable (fun x=>x*hat l m r x):=by
  refine ((moment_int l m (-l/(m-l)) (1/(m-l))).add (moment_int m r (r/(r-m)) (-1/(r-m)))).congr (Filter.Eventually.of_forall (fun x=>?_))
  unfold hat;change _+_=x*(_+_);ring
lemma hat_mass {l m r:ℝ}(hl:l<m)(hr:m<r):∫x,hat l m r x=(r-l)/2:=by
  unfold hat;rw [integral_add (piece_int ..) (piece_int ..),mass_piece hl.le,mass_piece hr.le]
  field_simp [(sub_pos.mpr hl).ne',(sub_pos.mpr hr).ne'] <;> ring
lemma hat_moment {l m r:ℝ}(hl:l<m)(hr:m<r):(∫x,x*hat l m r x)=(r-l)*(l+m+r)/6:=by
  simp only [hat,mul_add];rw [integral_add (moment_int ..) (moment_int ..),first_piece hl.le,first_piece hr.le]
  field_simp [(sub_pos.mpr hl).ne',(sub_pos.mpr hr).ne'] <;> ring
lemma hat_left {l m r x:ℝ}(hl:l<m)(hr:m<r)(hx:l≤x)(hx':x≤m):hat l m r x=(x-l)/(m-l):=by
  have hm:x∉Ioc m r:=by intro h;linarith [h.1]
  rcases eq_or_lt_of_le hx with rfl|h
  · simp [hat,piece,hm]
  · simp [hat,piece,show x∈Ioc l m from ⟨h,hx'⟩,hm];ring
lemma hat_right {l m r x:ℝ}(hl:l<m)(hr:m<r)(hx:m≤x)(hx':x≤r):hat l m r x=(r-x)/(r-m):=by
  rcases eq_or_lt_of_le hx with rfl|h
  · rw [hat_left hl hr hl.le le_rfl];field_simp [(sub_pos.mpr hl).ne',(sub_pos.mpr hr).ne']
  · have h₀:x∉Ioc l m:=by intro hx;linarith [hx.2]
    simp [hat,piece,h₀,show x∈Ioc m r from ⟨h,hx'⟩];ring
lemma hat_out {l m r x:ℝ}(hl:l<m)(hr:m<r)(hx:x≤l ∨ r<x):hat l m r x=0:=by
  have a:x∉Ioc l m:=by intro h;rcases hx with h'|h' <;> linarith [h.1,h.2]
  have b:x∉Ioc m r:=by intro h;rcases hx with h'|h' <;> linarith [h.1,h.2]
  simp [hat,piece,a,b]
end AdS4CFT3.Renyi.FlavorMatrix
