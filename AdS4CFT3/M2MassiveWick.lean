import AdS4CFT3.M2TwistedTrace
import AdS4CFT3.DoubleRankChart
import AdS4CFT3.TwoSourceDictionary
/-! # The actual two-source protected matrix-word integral
d is the real shift of each Cauchy link; t is the independent insertion in
exp(-it Σx/2). No division at complex interference zeros is used. -/
namespace AdS4CFT3.M2MassiveWick
noncomputable section
open Finset MeasureTheory Real MvPolynomial M2GasLoopAlgebra M2GasLoopIBP M2FramingWick M2GaugeDiagonal M2FramedKMS M2ColorTestAlgebra M2GaugeCovariants M2GaugeReduction M2TwistedTrace
open M2FramingWick.Letter
open scoped BigOperators
variable {n:ℕ}
def flavor : Letter n→ℝ | adj _ _ false=>1 | adj _ _ true=> -1 | _=>0
def shiftedArg (u:ℝ)(z:Cfg n):Pair n→ℝ | .inl i=>z i | .inr (a,b)=>z a-z b+u
def ev (u:ℝ)(z:Cfg n):Pol n→ₐ[ℝ]ℝ:=aeval fun s=>tanh (shiftedArg u z s)
lemma ev0 (z:Cfg n)(p:Pol n):ev 0 z p=atPoint z p:=by
  have h:ev 0 z=atPoint z:=by apply MvPolynomial.algHom_ext;intro a;rcases a with i|⟨i,j⟩ <;>simp [ev,shiftedArg,atPoint,M2GasLoopIBP.vars,M2GasLoopIBP.eb,M2GasLoopIBP.tb,tij,t]
  exact DFunLike.congr_fun h p
lemma mpos (u:ℝ)(z:Cfg n)(s:Pair n):root z (pos s)+u*flavor (pos s)=shiftedArg u z s:=by
  rcases s with i|⟨i,j⟩ <;>simp [root,flavor,pos,shiftedArg]
lemma mneg (u:ℝ)(z:Cfg n)(s:Pair n):root z (M2GaugeDiagonal.neg s)+u*flavor (M2GaugeDiagonal.neg s)= -shiftedArg u z s:=by
  rcases s with i|⟨i,j⟩ <;>simp [root,flavor,M2GaugeDiagonal.neg,shiftedArg] <;>ring
lemma balance (u:ℝ)(z:Cfg n)(a:Letter n):ev u z (bias (mate a))=
    -exp (-(2*(root z a+u*flavor a)))*ev u z (bias a):=by
  rcases exhaustive a with ⟨s,rfl⟩|⟨s,rfl⟩
  · simp only [mate_pos,bias_pos,bias_neg,map_add,map_sub,map_one,mpos,ev,aeval_X];exact ebal _
  · simp only [mate_neg,bias_pos,bias_neg,map_add,map_sub,map_one,mneg,ev,aeval_X]
    rw [ebal,show -(2*(-shiftedArg u z s))=2*shiftedArg u z s by ring,exp_neg];field_simp [exp_ne_zero]
def weightM (u:ℝ)(a:Letter n):ℝ:= -exp (2*u*flavor a)
def rotation (u:ℝ):E n→ₐ[ℝ] E n:=chars (weightM u)
lemma step (u:ℝ)(z:Cfg n)(a:Letter n)(w:List (Letter n)):
    weightM u a*ev u z (W (w++[a]))=exp (-(2*root z a))*ev u z (W (a::w)):=by
  unfold W;rw [←right_word,symbol];simp only [right,L,map_add,map_mul,down_src,zero_mul,zero_add,down_up,balance,weightM]
  have e:exp (2*u*flavor a)*exp (-(2*(root z a+u*flavor a)))=exp (-(2*root z a)):=by rw [←exp_add];congr 1;ring
  linear_combination ev u z (down (ds (mate a) (symbol w)))*ev u z (bias a)*e
lemma mass_block (u:ℝ)(z:Cfg n)(v w:List (Letter n)):
    (w.map (weightM u)).prod*ev u z (W (v++w))=exp (energy z w)*ev u z (W (w++v)):=by
  induction w generalizing v with
  | nil=>simp [energy]
  | cons a w ih=>
    rw [show v++a::w=(v++[a])++w by simp,List.map_cons,List.prod_cons,mul_assoc,ih,←List.append_assoc w v [a]]
    rw [mul_left_comm (weightM ..),step];simp only [energy,List.map_cons,List.sum_cons,exp_add,List.cons_append];ring
theorem mass_open (u:ℝ)(z:Cfg n)(v w:E n):
    ev u z (val (v*rotation u w))=ev u z (val (boost z w*v)):=by
  induction w using MonoidAlgebra.induction_on with
  | of w=>
    induction v using MonoidAlgebra.induction_on with
    | of v=>
      change ev u z (val (mon v.toList*chars (weightM u) (mon w.toList)))=ev u z (val (boost z (mon w.toList)*mon v.toList))
      rw [chars_mon,boost_mon,mul_smul_comm,smul_mul_assoc,←mon_app,←mon_app,map_smul,map_smul,map_smul,map_smul,val_mon,val_mon]
      exact mass_block u z v.toList w.toList
    | add a b h k=>simp only [add_mul,mul_add,map_add,h,k]
    | smul r a h=>simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,h]
  | add a b h k=>simp only [map_add,add_mul,mul_add,h,k]
  | smul r a h=>simp only [map_smul,smul_mul_assoc,mul_smul_comm,smul_eq_mul,h]
theorem mass_fixed (u:ℝ)(z:Cfg n)(x:gauge n)(y:E n):
    ev u z (val (y*rotation u (x:E n)))=ev u z (val ((x:E n)*y)):=by
  rw [mass_open];change ev u z (readout (rep (boost z (x:E n)*y)))=ev u z (readout (rep ((x:E n)*y)))
  simp only [map_mul rep,freeze]
#print axioms mass_fixed
def mvar (u:ℝ)(s:Pair n):Cb n:=BoundedContinuousFunction.ofNormedAddCommGroup (fun z:Cfg n=>tanh (shiftedArg u z s))
  (M2OddGapFourier.tanh_cont.comp (by cases s with | inl i=>exact continuous_apply i | inr ab=>exact ((continuous_apply ab.1).sub (continuous_apply ab.2)).add continuous_const)) 1
  (fun _=>M2OddGapFourier.bounded_tanh _)
def bounded (u:ℝ):Pol n→ₐ[ℝ]Cb n:=aeval (mvar u)
lemma bounded_ev (u:ℝ)(p:Pol n)(z:Cfg n):bounded u p z=ev u z p:=by
  induction p using MvPolynomial.induction_on with
  | C r=>simp [bounded,ev]
  | add p q h k=>simp only [map_add,BoundedContinuousFunction.add_apply,h,k]
  | mul_X p j h=>simp only [map_mul,BoundedContinuousFunction.mul_apply,h];congr 1;simp [bounded,ev,mvar]
lemma half_cont (n:ℕ):Continuous (M2AllRankMomentMap.half (n:=n)):=by exact continuous_const_smul _ 
lemma fred_norm (d:ℝ)(t:ℂ)(x:Cfg n):‖MassGas.Mixed.fredIntegrand 1 d t x‖=MassGas.Mixed.mask t.im |d/2| 1 x:=by
  rw [MassGas.Double.parts (by decide:0<1),norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg (MassGas.RealMass.masked_nonneg (by decide:0<1) _ _)]
  simp only [MassGas.Mixed.mask,MassGas.RealMass.masked,MassGas.Tilt.maskedMinor,Complex.div_ofNat_re,Complex.mul_re,Complex.neg_re,Complex.I_re,
    Complex.I_im,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,neg_zero,neg_mul,one_mul,zero_sub,neg_neg]
  ring
lemma fred_cont (d:ℝ)(t:ℂ)(n:ℕ):Continuous (@MassGas.Mixed.fredIntegrand n 1 d t):=by
  change Continuous (fun x:Cfg n=>MassGas.Mixed.fredIntegrand 1 d t x)
  simp_rw [MassGas.Double.parts (by decide:0<1)]
  apply Continuous.mul
  · apply Complex.continuous_exp.comp
    exact (continuous_const.mul (Complex.continuous_ofReal.comp MassGas.total_cont)).div_const _
  · exact Complex.continuous_ofReal.comp (MassGas.RealMass.masked_cont (by decide:0<1) _ _)
def integrand (d:ℝ)(t:ℂ)(p:Pol n)(x:Cfg n):ℂ:=MassGas.Mixed.fredIntegrand 1 d t x*(ev (d/2) (M2AllRankMomentMap.half x) p:ℝ)
theorem absolute (d:ℝ){t:ℂ}(ht:|t.im|<1)(p:Pol n):Integrable (integrand d t p):=by
  have c:Continuous (fun x:Cfg n=>ev (d/2) (M2AllRankMomentMap.half x) p):=by
    simp_rw [←bounded_ev];exact (bounded (d/2) p).continuous.comp (half_cont n)
  apply ((MassGas.Mixed.mask_int (by decide:0<1) ht |d/2| n).mul_const ‖bounded (d/2) p‖).mono' ((fred_cont d t n).mul (Complex.continuous_ofReal.comp c)).aestronglyMeasurable
  apply Filter.Eventually.of_forall;intro x
  change ‖MassGas.Mixed.fredIntegrand 1 d t x*(ev (d/2) (M2AllRankMomentMap.half x) p:ℝ)‖≤_
  rw [norm_mul,fred_norm,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (by rw [←bounded_ev];exact BoundedContinuousFunction.norm_coe_le_norm ..) (MassGas.Mixed.nonneg (by decide:0<1) _ _ _)
def raw (d:ℝ)(t:ℂ)(x:E n):ℂ:=(∫v:Cfg n,integrand d t (val x) v)/(n.factorial:ℂ)
lemma val_one (n:ℕ):val (1:E n)=1:=by change down (rep (1:E n) 1)=_;rw [map_one rep];exact map_one down
lemma raw_unit (d:ℝ)(t:ℂ)(n:ℕ):raw d t (1:E n)=MassGas.Mixed.fredholm 1 n d t:=by
  simp [raw,integrand,val_one,MassGas.Mixed.fredholm]
theorem original_partition (m:ℝ){t:ℂ}(ht:|t.im|<1)(n:ℕ):raw (-π*m) t (1:E n)=MassGas.Mixed.sourceZ 1 n m t:=by rw [raw_unit,MassGas.Mixed.source_eq (by decide:0<1) _ _ ht]
theorem integrated (d:ℝ)(t:ℂ)(x:gauge n)(y:E n):raw d t (y*rotation (d/2) (x:E n))=raw d t ((x:E n)*y):=by
  simp only [raw,integrand,mass_fixed]
/-- Use explicit nonvanishing only where division really occurs. -/
def correlation (d:ℝ)(t:ℂ)(h:MassGas.Mixed.fredholm 1 n d t≠0)(x:E n):ℂ:=raw d t x/MassGas.Mixed.fredholm 1 n d t
theorem normalized_unit (d:ℝ)(t:ℂ){n:ℕ}(h:MassGas.Mixed.fredholm 1 n d t≠0):correlation d t h (1:E n)=1:=by rw [correlation,raw_unit,div_self h]
theorem integrated_normalized (d:ℝ)(t:ℂ)(h:MassGas.Mixed.fredholm 1 n d t≠0)(x:gauge n)(y:E n):
    correlation d t h (y*rotation (d/2) (x:E n))=correlation d t h ((x:E n)*y):=by rw [correlation,correlation,integrated]
#print axioms absolute
#print axioms original_partition
#print axioms integrated

end
end AdS4CFT3.M2MassiveWick
