import AdS4CFT3.MellinEvenOddFiniteCurvature
/-!
# Power, amplitude and finite bounds for the curvature-only even residue

The rational hypergeometric part of the even mixed inversion survives the
flat limit. The second (digamma) piece is not zero at any finite twist.
Dividing the latter by the former and keeping the physical twist scale
rather than its half-index, the first nonzero coefficient is 1152/(5π)
at relative order twist⁻⁷. This statement is about the specified
stripped Einstein×R⁴ [0040] master; it is not a power estimate for every
loop term or for the full correlator.
-/
namespace AdS4CFT3.MellinEvenDigammaFlatRate
open Real Filter
open scoped Topology
open MellinEvenOddFiniteCurvature (even d vertex shellWeight paired normalized flat)
open MellinOddKKChargeSpinHankelMeasure (h pos)
noncomputable section

def u (m:ℕ):ℝ:=1/((m:ℝ)+1)
def gamma (s:ℝ):ℝ:=9*(2+s)/(112*(1+s)^2*(1+2*s)*(1+3*s))
def relative (m:ℕ):ℝ:=(even m:ℝ)/((d m:ℝ)/112)
def twist (m:ℕ):ℝ:=2*((m:ℝ)+1)

theorem u_pos (m:ℕ):0<u m:=by unfold u;positivity
theorem gamma_pos {s:ℝ} (hs:0≤s):0<gamma s:=by unfold gamma;positivity

theorem compact (m:ℕ):((m:ℝ)+1)^5*(even m:ℝ)=shellWeight m*gamma (u m) :=by
  rw [paired];unfold vertex shellWeight gamma u;push_cast
  field_simp (disch:=positivity) <;> ring

theorem secondary (m:ℕ):((m:ℝ)+1)^7*relative m=
    (((m:ℝ)+1)^5*(even m:ℝ))*(112/(10+25*u m+3*u m^2)):=by
  unfold relative u d;push_cast
  field_simp (disch:=positivity) <;> ring

theorem positive (m:ℕ):0<(even m:ℝ) ∧ 0<relative m :=by
  have w:0<(h m:ℝ):=by exact_mod_cast pos m
  have v:0<(even m:ℝ):=by rw [paired];unfold vertex;push_cast;positivity
  exact ⟨v,by unfold relative d;push_cast;positivity⟩

theorem inverse:Tendsto u atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))

theorem vertex_limit:Tendsto (fun m=>gamma (u m)) atTop (𝓝 (9/56)) :=by
  have v:ContinuousAt gamma 0:=by unfold gamma;fun_prop (disch:=norm_num)
  have e:gamma 0=9/56:=by norm_num [gamma]
  simpa only [Function.comp_def,e] using v.tendsto.comp inverse

theorem first_absolute:Tendsto (fun m:ℕ=>((m:ℝ)+1)^5*(even m:ℝ)) atTop (𝓝 (9/(56*π))) :=by
  have t:=flat.mul vertex_limit
  rw [show 1/π*(9/56)=9/(56*π) by ring] at t
  exact t.congr' (.of_forall fun m=>(compact m).symm)

theorem first_relative:Tendsto (fun m:ℕ=>((m:ℝ)+1)^7*relative m) atTop (𝓝 (9/(5*π))) :=by
  let G (s:ℝ):ℝ:=112/(10+25*s+3*s^2)
  have c:ContinuousAt G 0:=by unfold G;fun_prop (disch:=norm_num)
  have g:G 0=56/5:=by norm_num [G]
  have v:=c.tendsto.comp inverse;rw [g] at v
  have t:=first_absolute.mul v
  rw [show (9/(56*π):ℝ)*(56/5)=9/(5*π) by ring] at t
  exact t.congr' (.of_forall fun m=>(secondary m).symm)

theorem physical_absolute:Tendsto (fun m:ℕ=>twist m^5*(even m:ℝ)) atTop (𝓝 (36/(7*π))) :=by
  have t:=first_absolute.const_mul 32
  rw [show 32*(9/(56*π))=36/(7*π) by ring] at t
  exact t.congr' (.of_forall fun m=>by dsimp only;unfold twist;ring)

theorem physical_relative:Tendsto (fun m:ℕ=>twist m^7*relative m) atTop (𝓝 (1152/(5*π))) :=by
  have t:=first_relative.const_mul 128
  rw [show 128*(9/(5*π))=1152/(5*π) by ring] at t
  exact t.congr' (.of_forall fun m=>by dsimp only;unfold twist;ring)

/-- Already at finite twist the optical normalization 1/π is within
one positive rational relative error of the exact charge factor. -/
theorem finite_normalization (m:ℕ):
    1/π≤shellWeight m ∧ shellWeight m≤(2*(m:ℝ)+2)/((2*m+1)*π) :=by
  rw [normalized];constructor
  · apply (div_le_div_iff₀ Real.pi_pos (mul_pos two_pos (Real.Wallis.W_pos m))).2
    linarith only [Real.Wallis.W_le m]
  · apply (div_le_div_iff₀ (mul_pos two_pos (Real.Wallis.W_pos m)) (by positivity)).2
    have e:=Real.Wallis.le_W m
    have ht:0<2*(m:ℝ)+2:=by positivity
    field_simp (disch:=positivity) at e
    linarith only [e]

theorem finite_absolute (m:ℕ):
    gamma (u m)/π≤((m:ℝ)+1)^5*(even m:ℝ) ∧
     ((m:ℝ)+1)^5*(even m:ℝ)≤((2*(m:ℝ)+2)/((2*m+1)*π))*gamma (u m) :=by
  rw [compact]
  have g:0≤gamma (u m):=(gamma_pos (u_pos m).le).le
  have E:=finite_normalization m
  constructor
  · calc _ = (1/π)*gamma (u m) :=by ring
         _ ≤ _ :=mul_le_mul_of_nonneg_right E.1 g
  · exact mul_le_mul_of_nonneg_right E.2 g

#print axioms physical_absolute
#print axioms physical_relative
#print axioms finite_absolute
end
end AdS4CFT3.MellinEvenDigammaFlatRate
