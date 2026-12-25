import AdS4CFT3.HydroDensityRNDCNoise

/-!
# Resolved height of the Rayleigh line including the missing DC detuning

The nonzero-detuning fluctuation-dissipation limit alone cannot evaluate
the central point. Instead, take ω→0 at each fixed *nonzero* q by radial
optics, reduce the resulting DC spectral slope to exact radial moments,
and only then take q→0. The iterated limit agrees with the extrapolated
Lorentzian height, without interchanging the two limits.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Optical
open Sound Mixed Charge

/-- At zero frequency the determinant of the polar Robin transfer map
cancels precisely against the same transfer coefficient in the static
normalization. Only the radial moment and the physical wave number
squared remain. -/
theorem static_moment_weight {a k m : ℝ} (ap : 0<a) (ha : a<3) {p : E}
    (R : RealData a p k m 0) (U : IsUnit (S ha p)) (kn : k≠0) (mn : m≠0)
    (Mn : mom ha 0 p≠0) :
    k*modalWeight ha p k m 0=1/Complex.normSq (mom ha 0 p) := by
  have sf : p.2=0 := by rw [R.freq]; simp [lap]
  have ef := (Density.static_mode ap ha U (R.mixing ▸ Complex.ofReal_ne_zero.mpr mn)
    (R.momentum ▸ Complex.ofReal_ne_zero.mpr kn) sf Mn).1
  rw [R.momentum,R.mixing] at ef
  have eq : ev ha p=(((k^3/(2*m):ℝ):ℂ))*mom ha 0 p := by rw [ef]; push_cast; ring
  rw [modalWeight,eq,map_mul,Complex.normSq_ofReal]; unfold B
  simp only [zero_pow (by decide : 2≠0),zero_add]
  field_simp [kn,mn,(Complex.normSq_pos.mpr Mn).ne']

def momentCombo (m n ν : ℝ) (u v : Source) (P M : ℂ) : ℝ :=
  fraction m n/ν^2*vertex m ν u*vertex m ν v/Complex.normSq P+
    fraction n m/ν^2*vertex n ν u*vertex n ν v/Complex.normSq M

theorem static_gram {a k m n ν : ℝ} (ap : 0<a) (ha : a<3) {t : ℂ}
    (R : RealData a (axisAt t 0) k m 0) (C : RealData a (Double.other a (axisAt t 0)) k n 0)
    (U : IsUnit (S ha (axisAt t 0))) (O : IsUnit (S ha (Double.other a (axisAt t 0))))
    (kn : k≠0) (mn : m≠0) (nn : n≠0) (P : mom ha 0 (axisAt t 0)≠0)
    (M : mom ha 0 (Double.other a (axisAt t 0))≠0) (u v : Source) :
    k*dcForm ha t k m n ν u v=momentCombo m n ν u v (mom ha 0 (axisAt t 0))
      (mom ha 0 (Double.other a (axisAt t 0))) := by
  have x := static_moment_weight ap ha R U kn mn P
  have y := static_moment_weight ap ha C O kn nn M
  unfold dcForm weight momentCombo
  linear_combination (norm:=ring) fraction m n/ν^2*vertex m ν u*vertex m ν v*x+
    fraction n m/ν^2*vertex n ν u*vertex n ν v*y

/-- The moment expression is a regular function of all four sheet data
at the zero-momentum limit *even though both polar Robin sources
vanish there*. No limit of a ratio of their zeros is taken. -/
theorem moment_limit {ι : Type*} {l : Filter ι} {m n : ι → ℝ} {P M : ι → ℂ}
    {c h d ν : ℝ} (cn : c≠0) (hn : h≠0) (dn : d≠0) (vn : ν≠0)
    (mt : Tendsto m l (𝓝 c)) (nt : Tendsto n l (𝓝 0))
    (Pt : Tendsto P l (𝓝 (1/2))) (Mt : Tendsto M l (𝓝 ((d/h:ℝ):ℂ))) (u v : Source) :
    Tendsto (fun x => momentCombo (m x) (n x) ν u v (P x) (M x)) l
      (𝓝 (u.2*v.2*h^2/d^2)) := by
  have fractionT {f g : ι → ℝ} {s t : ℝ} (fT : Tendsto f l (𝓝 s))
      (gT : Tendsto g l (𝓝 t)) (sn : s-t≠0) :
      Tendsto (fun x => fraction (f x) (g x)) l (𝓝 (fraction s t)) :=
    gT.neg.div (fT.sub gT) sn
  have vertT {f : ι → ℝ} {s : ℝ} (fT : Tendsto f l (𝓝 s)) (z : Source) :
      Tendsto (fun x => vertex (f x) ν z) l (𝓝 (vertex s ν z)) :=
    (((fT.mul_const z.1).div_const 8).sub_const (ν*z.2))
  have p0 : (1/2:ℂ)≠0 := by norm_num
  have m0 := Complex.ofReal_ne_zero.mpr (div_ne_zero dn hn)
  have A := (((((fractionT mt nt (by simpa using cn)).div_const (ν^2)).mul
    (vertT mt u)).mul (vertT mt v)).div (Complex.continuous_normSq.continuousAt.tendsto.comp Pt)
    (Complex.normSq_pos.mpr p0).ne')
  have B := (((((fractionT nt mt (by simpa using cn)).div_const (ν^2)).mul
    (vertT nt u)).mul (vertT nt v)).div (Complex.continuous_normSq.continuousAt.tendsto.comp Mt)
    (Complex.normSq_pos.mpr m0).ne')
  have total := A.add B
  change Tendsto (fun x => momentCombo (m x) (n x) ν u v (P x) (M x)) l
      (𝓝 (momentCombo c 0 ν u v (1/2) ((d/h:ℝ):ℂ))) at total
  convert total using 2
  unfold momentCombo vertex fraction
  simp [cn,Complex.normSq_ofReal]
  field_simp [vn,hn,dn]

/-- The coefficient extracted from the actual charge and stress responses
at a fixed physical q; x=q² is not an independent small parameter. -/
def dcMatrix {a : ℝ} (ap : 0<a) (ha : a<3) (ν : ℝ) (u v : Source) (q : ℝ) :=
  let p:=axis ap ha (q,0)
  let m:=(mix a p.1).re
  dcForm ha p.1 (q^2) m (3*(1+a)-m) ν u v

theorem static_data {a : ℝ} (ap : 0<a) (ha : a<3) :
    ∀ᶠ q : ℝ in realPunct,
      let p:=axis ap ha (q,0)
      let k:=q^2; let m:=(mix a p.1).re; let n:=3*(1+a)-m
      RealData a p k m 0 ∧ RealData a (Double.other a p) k n 0 ∧
      IsUnit (S ha p) ∧ IsUnit (S ha (Double.other a p)) ∧ m*n<0 ∧
      ev ha p≠0 ∧ ev ha (Double.other a p)≠0 ∧
      mom ha 0 p≠0 ∧ mom ha 0 (Double.other a p)≠0 := by
  have path : Tendsto (fun q : ℝ => ((q,0):Source)) realPunct (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  obtain ⟨_,P,_,M,_,_⟩ := Density.data ap ha
  have w := (Density.statT.comp (real_qsq.mono_right nhdsWithin_le_nhds))
  have Pn := (P.comp w).eventually_ne (by norm_num : (1/2:ℂ)≠0)
  have Mn := (M.comp w).eventually_ne (div_ne_zero (Complex.ofReal_ne_zero.mpr (dcp ap).ne')
    (Complex.ofReal_ne_zero.mpr (DC.hp ap.le ha).ne'))
  filter_upwards [path.eventually (physical_chart ap ha),real_qsq.eventually (Density.identity ap ha),
    Pn,Mn,self_mem_nhdsWithin (s:=({0}ᶜ : Set ℝ))] with q O evd Pn Mn qn
  obtain ⟨C,prod⟩ := companion ap O.2.2
  have neg := (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) ap)
    (sq_pos_of_ne_zero (show q≠0 from qn)))
  have iden : axis ap ha (q,0) = Iso.pp ap ha (Density.stat ((q:ℂ)^2)) := by
    unfold axis Density.stat; simp [lap]
  exact ⟨O.2.2,C,O.1,O.2.1,prod ▸ neg_lt_zero.mpr neg,
    iden ▸ evd.1,iden ▸ evd.2.1,iden ▸ Pn,iden ▸ Mn⟩

end AdS4CFT3.Planar.Hydro.Spectral.Optical
