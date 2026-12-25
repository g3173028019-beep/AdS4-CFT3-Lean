import AdS4CFT3.MellinOddMixedRatio
import AdS4CFT3.MellinFlatUnitarity
/-! # Odd KK Einstein×R⁴ optical weight meets independent eleven-dimensional gravity

The mixed branch, normalized to the actual adjacent even elastic GFFT,
grows as τ¹⁷ rather than the contact square's τ²³. The all-twist CFT
expression yields the absolute coefficient. The ratio after conversion
with the primary Planck dictionary ACR (1.3) is 24576/7, independently
computed by the nonpolynomial 11d Einstein propagator angular integral
and the two distinct vertex orderings. This is the integrated odd bin,
not an assertion of pointwise angular equality. -/
namespace AdS4CFT3.MellinOddMixedOptical
open Real Filter Finset MellinOddKKR4 MellinOddKKPhase MellinEvenKKR4Physical
open MellinOddMixedInversion MellinOddMixedRatio MellinUnorbifoldedOptical
open scoped Topology
noncomputable section
def X (m:ℕ):ℝ:=(o m)⁻¹
theorem grows:Tendsto o atTop atTop:=
  (tendsto_natCast_atTop_atTop (R:=ℝ) |>.const_mul_atTop (by norm_num:0<(2:ℝ))).atTop_add (tendsto_const_nhds (x:=(3:ℝ)))
theorem invlimit:Tendsto X atTop (𝓝 0):=tendsto_inv_atTop_zero.comp grows
theorem energy (m:ℕ):0<o m:=by unfold o;positivity
theorem rowmass (m:ℕ):massO m/(o m)^8=5/1024*(∏i∈range 8,(1+((i:ℝ)-1)*X m)):=by
  norm_num [massO,MellinEvenKKConvolution.closed,nO,prod_range_succ,X,o]
  field_simp [show 2*(m:ℝ)+3≠0 by positivity] <;>ring
theorem mass_limit:Tendsto (fun m=>massO m/(o m)^8) atTop (𝓝 (5/1024)):=by
  have term (v:ℝ):Tendsto (fun m=>1+v*X m) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (invlimit.const_mul v)
  have fin:=tendsto_finsetProd (s:=range 8) (fun i _=>term ((i:ℝ)-1))
  simp_rw [rowmass];simpa using (tendsto_const_nhds (x:=(5/1024:ℝ))).mul fin
theorem rownum (m:ℕ):(d m:ℝ)/(o m)^2=5/2+25/2*X m+3*(X m)^2:=by
  unfold d X o;push_cast
  field_simp [show 2*(m:ℝ)+3≠0 by positivity] <;>ring
theorem num_limit:Tendsto (fun m=>(d m:ℝ)/(o m)^2) atTop (𝓝 (5/2)):=by
  simp_rw [rownum]
  simpa using ((tendsto_const_nhds (x:=(5/2:ℝ))).add (invlimit.const_mul (25/2))).add ((invlimit.pow 2).const_mul 3)
def scaled (m:ℕ):ℝ:=((d m:ℝ)/(o m)^2)/(56*π^2*C₄ 1*(massO m/(o m)^8))
theorem cp:0<C₄ 1:=by unfold C₄;positivity
theorem scaled_limit:Tendsto scaled atTop (𝓝 (64/(7*π^2*C₄ 1))):=by
  have v:=num_limit.div ((tendsto_const_nhds (x:=(56*π^2*C₄ 1))).mul mass_limit) (by positivity [cp]:56*π^2*C₄ 1*(5/1024)≠0)
  change Tendsto scaled atTop (𝓝 ((5/2)/(56*π^2*C₄ 1*(5/1024)))) at v
  convert v using 2 <;>ring
def normalized (m:ℕ):ℝ:=2*mixed m/(freeΓ (ch 0) (ch m)*(o m)^17)
theorem finite (m:ℕ):normalized m=odd m 1*scaled m:=by
  unfold normalized odd scaled;rw [mixed_two_cuts]
  field_simp [(energy m).ne',(MellinOddKKPhase.positive m).ne'] <;>ring
theorem one:MellinKKPhaseDictionary.sphere 1=1:=by
  unfold MellinKKPhaseDictionary.sphere MellinKKPhaseSphere.mass
  simp only [ContinuousMap.one_apply,Nat.mul_zero,pow_zero]
  apply div_self;simpa [MellinKKPhaseSphere.mass] using MellinKKPhaseDictionary.mass_pos.ne'
theorem absolute:Tendsto normalized atTop (𝓝 (2*π*C₄ 1/63)):=by
  simp_rw [show normalized=fun m=>odd m 1*scaled m by funext m;exact finite m]
  have v:=(odd_limit 1).mul scaled_limit
  rw [halfcut,one] at v;convert v using 2
  field_simp [pi_ne_zero,cp.ne'] <;>ring
/-- Leading ℓ₁₁⁶ c_T^(2/3)/L⁶ in ACR units, at arbitrary positive k. -/
def unit (k:ℝ):ℝ:=((2:ℝ)^11/(3*π*k))^(2/3:ℝ)
theorem flux {k:ℝ}(hk:0<k):unit k=384*π^2*C₄ k:=by
  have a:((2:ℝ)^11)^(2/3:ℝ)=128*(2:ℝ)^(1/3:ℝ):=by
    rw [←Real.rpow_natCast (2:ℝ) 11,←Real.rpow_mul (by norm_num)]
    rw [show ((11:ℕ):ℝ)*(2/3)=7+(1/3:ℝ) by norm_num,Real.rpow_add (by norm_num)];norm_num
  have p:π^(8/3:ℝ)=π^2*π^(2/3:ℝ):=by rw [show (8/3:ℝ)=2+(2/3:ℝ) by norm_num,Real.rpow_add pi_pos];norm_num
  have q:(3:ℝ)^(5/3:ℝ)=3*(3:ℝ)^(2/3:ℝ):=by rw [show (5/3:ℝ)=1+(2/3:ℝ) by norm_num,Real.rpow_add (by norm_num),Real.rpow_one]
  unfold unit C₄;rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) hk.le,Real.mul_rpow (by norm_num) pi_nonneg,a,p,q]
  field_simp [pi_ne_zero] <;>ring
theorem eleven_dimensional {s ρ η:ℝ}(hs:0<s)(hρ:ρ∈Set.Ioo 0 π)(hη:η≠0):
    Tendsto (fun m=>unit 1*scaled m) atTop
    (𝓝 (2*s^3*η*MellinFlatUnitarity.angular s ρ η false/MellinFlatUnitarity.angular s ρ η true)):=by
  obtain ⟨l,r⟩:=MellinFlatUnitarity.measured hs hρ η
  have h:unit 1*(64/(7*π^2*C₄ 1))=24576/7:=by rw [flux (by norm_num:0<(1:ℝ))];field_simp [pi_ne_zero,cp.ne'] <;>ring
  have e:2*s^3*η*MellinFlatUnitarity.angular s ρ η false/MellinFlatUnitarity.angular s ρ η true=24576/7:=by
    rw [l,r];field_simp [hs.ne',hη,pi_ne_zero] <;>ring
  rw [e,←h];exact scaled_limit.const_mul _
#print axioms absolute
#print axioms eleven_dimensional
end
end AdS4CFT3.MellinOddMixedOptical
