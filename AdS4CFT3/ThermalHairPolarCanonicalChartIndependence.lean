import AdS4CFT3.ThermalHairPolarRegularApertureIndependence

/-!
# The Einstein horizon chart is determined by the physical profiles

HorizonMetric carries charts on a closed slab. Its apparent freedom
in the values at the tip or the interval endpoint is illusory: the
nine actual coefficient functions agree off the two endpoints and
are continuous. This identifies arbitrary auxiliary metric fillings,
then transports the regular horizon class itself across choices of
both outer aperture and filling.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

theorem closed_path_ext_interior {R b : ℝ} (rb : R<b) {u v : SlabPath R b}
    (j : ∀x : Domain R b,R<x.val → x.val<b → u x=v x) : u=v :=by
  have e:EqOn (extendPath rb.le u) (extendPath rb.le v) (Ioo R b):=by
    intro x h;rw [extend_at _ (Ioo_subset_Icc_self h),extend_at _ (Ioo_subset_Icc_self h)];exact j _ h.1 h.2
  have k:=e.closure (extend_continuous u) (extend_continuous v)
  rw [closure_Ioo rb.ne] at k
  ext x;simpa only [extend_at _ x.property] using k x.property

theorem all_chart_fields {R b : ℝ} {H J : SlabChart R b}
    (e : H.invRadius=J.invRadius ∧ H.lapse=J.lapse ∧ H.speed=J.speed ∧ H.redshift=J.redshift ∧
      H.profile=J.profile ∧ H.potentialSlope=J.potentialSlope ∧ H.radius=J.radius ∧ H.mass=J.mass ∧ H.metricMix=J.metricMix) : H=J :=by
  rcases H with ⟨⟨i,d,s,z,p,f⟩,r,m,v⟩
  rcases J with ⟨⟨i',d',s',z',p',f'⟩,r',m',v'⟩
  dsimp only at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=e
  rfl

theorem canonical_chart_agrees {R a b c k d₀ p₀ p₁ l B₀ U₀ : ℝ} {d s p pot M : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot M)
    (G : HorizonMetric R b k d s) (J : HorizonMetric R c k d s) (ra : R<a) (ab : a≤b) (ac : a≤c) :
    restrictChart ab (canonicalSlab H G)=restrictChart ac (canonicalSlab H J) :=by
  let X:=restrictChart ab (canonicalSlab H G);let Y:=restrictChart ac (canonicalSlab H J)
  have e (x : Domain R a) (h : R<x.val) :
      X.radius x=Y.radius x ∧ X.invRadius x=Y.invRadius x ∧ X.lapse x=Y.lapse x ∧ X.speed x=Y.speed x ∧
      X.redshift x=Y.redshift x ∧ X.profile x=Y.profile x ∧ X.potentialSlope x=Y.potentialSlope x ∧
      X.mass x=Y.mass x ∧ X.metricMix x=Y.metricMix x:=by
    obtain ⟨i,d',s',z,p',f,v,m,q⟩:=true_exterior_coefficients H G (restrictPoint ab x) h
    obtain ⟨i',f',h',t',a',r',v',m',q'⟩:=true_exterior_coefficients H J (restrictPoint ac x) h
    exact ⟨i.trans i'.symm,d'.trans f'.symm,s'.trans h'.symm,z.trans t'.symm,p'.trans a'.symm,
      f.trans r'.symm,v.trans v'.symm,m.trans m'.symm,q.trans q'.symm⟩
  change X=Y;apply all_chart_fields
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply closed_path_ext_interior ra <;> intro x hx _ <;>
    obtain ⟨a,b,c,d,f,g,h,i,j⟩:=e x hx <;> assumption

theorem regular_chart_transfer {R b c k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r)))
    (G : HorizonMetric R b k d s) (J : HorizonMetric R c k d s) {C V z : ℂ} {w : ℝ→Cell}
    (W : ExteriorRegular k (canonicalSlab H G) g γ lam d s Z φ p τ C V z w) :
    ExteriorRegular k (canonicalSlab H J) g γ lam d s Z φ p τ C V z w :=by
  obtain ⟨t,rt,tb,field,P,j,n⟩:=W
  let a:=min t c;have ra:R<a:=lt_min rt J.interval;have at':a≤t:=min_le_left ..;have ac:a≤c:=min_le_right ..
  have same:=canonical_chart_agrees H G J ra (at'.trans tb) ac
  have old:SeedODE ra (restrictChart (at'.trans tb) (canonicalSlab H G)) d s k γ lam z C V (cutSeed at' P):=j.restrict ra at'
  refine ⟨a,ra,ac,field,cutSeed at' P,same ▸ old,?_⟩
  intro r er
  exact (n ⟨er.1,er.2.trans_le at'⟩).trans (restricted_stationary ra at' P s τ z (Ioo_subset_Icc_self er)).symm

#print axioms canonical_chart_agrees
#print axioms regular_chart_transfer
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
