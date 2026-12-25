import AdS4CFT3.MellinWardAnsatz
/-! # Uniqueness of the two-derivative N=8 Mellin solution from the actual Ward map
Six independent evaluations of the meromorphically continued constant-χ
coefficient force the ratios and every contact coefficient. No coefficient
here is an input Ward right-hand side. These two kinematic points are used
to prove necessity; global sufficiency is a separate question. -/
namespace AdS4CFT3.MellinWardBootstrap
open MellinWard MellinWardAnsatz MellinGrid
noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem row0 (q:Par ℂ) : ward₀ (shape q fn) 8 8 0=
    2*((0)*q.sc+(33/16)*q.vc+(219/2)*q.gc+(5/4)*q.a+(-7/8)*q.b+(19/2)*q.c+(33/4)*q.d) :=by
  norm_num [ward₀,r10,r11,r20,a00,a10,a11,a20,shape,vbar,gbar,ep4,ep6,ep8,ep10,en8,en10,en12,en14] <;>ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem row1 (q:Par ℂ) : ward₀ (shape q fn) 8 8 1=
    2*((-693/2048)*q.sc+(40117/20480)*q.vc+(75993/10240)*q.gc+(7/2)*q.a+(11/8)*q.b+(-167/5)*q.c+(11)*q.d) :=by
  norm_num [ward₀,r10,r11,r20,a00,a10,a11,a20,shape,vbar,gbar,ep4,ep6,ep8,ep10,en8,en10,en12,en14] <;>ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem row2 (q:Par ℂ) : ward₀ (shape q fn) 8 8 2=
    2*((-693/512)*q.sc+(32757/5120)*q.vc+(-36903/2560)*q.gc+(53/4)*q.a+(55/8)*q.b+(-269/2)*q.c+(181/4)*q.d) :=by
  norm_num [ward₀,r10,r11,r20,a00,a10,a11,a20,shape,vbar,gbar,ep4,ep6,ep8,ep10,en8,en10,en12,en14] <;>ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem row3 (q:Par ℂ) : ward₀ (shape q fn) 8 10 0=
    2*((0)*q.sc+(1023/490)*q.vc+(29178/245)*q.gc+(66/49)*q.a+(-81/98)*q.b+(624/49)*q.c+(450/49)*q.d) :=by
  norm_num [ward₀,r10,r11,r20,a00,a10,a11,a20,shape,vbar,gbar,ep4,ep6,ep8,ep10,en8,en10,en12,en14] <;>ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem row4 (q:Par ℂ) : ward₀ (shape q fn) 8 10 1=
    2*((-6435/28672)*q.sc+(408369/200704)*q.vc+(1607211/200704)*q.gc+(165/49)*q.a+(117/98)*q.b+(-1962/49)*q.c+(585/49)*q.d) :=by
  norm_num [ward₀,r10,r11,r20,a00,a10,a11,a20,shape,vbar,gbar,ep4,ep6,ep8,ep10,en8,en10,en12,en14] <;>ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem row5 (q:Par ℂ) : ward₀ (shape q fn) 8 10 2=
    2*((-1287/1024)*q.sc+(3242997/501760)*q.vc+(-6322473/250880)*q.gc+(654/49)*q.a+(669/98)*q.b+(-7608/49)*q.c+(2370/49)*q.d) :=by
  norm_num [ward₀,r10,r11,r20,a00,a10,a11,a20,shape,vbar,gbar,ep4,ep6,ep8,ep10,en8,en10,en12,en14] <;>ring

theorem ext {p q:Par ℂ} (s:p.sc=q.sc) (v:p.vc=q.vc) (g:p.gc=q.gc) (a:p.a=q.a)
    (b:p.b=q.b) (c:p.c=q.c) (d:p.d=q.d) : p=q:=by cases p;cases q;simp_all

/-- The meromorphic Ward equation forces scalar : vector : graviton =
1 : −4 : 1/3 as well as the full crossing contact, up to an overall λ. -/
theorem unique (q:Par ℂ) (h₈:∀b:ℂ,ward₀ (shape q fn) 8 8 b=0)
    (h₁₀:∀b:ℂ,ward₀ (shape q fn) 8 10 b=0) : q=phys q.sc :=by
  have h0:=h₈ 0;rw [row0] at h0
  have h1:=h₈ 1;rw [row1] at h1
  have h2:=h₈ 2;rw [row2] at h2
  have h3:=h₁₀ 0;rw [row3] at h3
  have h4:=h₁₀ 1;rw [row4] at h4
  have h5:=h₁₀ 2;rw [row5] at h5
  apply ext (p:=q) (q:=phys q.sc) rfl <;>dsimp only [phys]
  · linear_combination ((-2855195222016/56482057457:ℂ)*h0+(-105505274920960/1863907896081:ℂ)*h1+(46880873488384/1863907896081:ℂ)*h2+(33715484035072/798817669749:ℂ)*h3+(6475764965376/88757518861:ℂ)*h4+(-22413433333760/798817669749:ℂ)*h5)/2
  · linear_combination ((283366371328/56482057457:ℂ)*h0+(7843023380480/1863907896081:ℂ)*h1+(-10300504150016/5591723688243:ℂ)*h2+(-375997138944/88757518861:ℂ)*h3+(-4693897736192/798817669749:ℂ)*h4+(5189352519680/2396453009247:ℂ)*h5)/2
  · linear_combination ((-76071409008/8068865351:ℂ)*h0+(111482745890/24206596053:ℂ)*h1+(-34918358188/24206596053:ℂ)*h2+(1193413926005/145239576318:ℂ)*h3+(4316944296/8068865351:ℂ)*h4+(5277151579/24206596053:ℂ)*h5)/2
  · linear_combination ((14170707670429/112964114914:ℂ)*h0+(175351915818215/1863907896081:ℂ)*h1+(-152300789507761/3727815792162:ℂ)*h2+(-169948817081323/1597635339498:ℂ)*h3+(-12231551002468/88757518861:ℂ)*h4+(79311798074075/1597635339498:ℂ)*h5)/2
  · linear_combination ((-6912411415617/903712919312:ℂ)*h0+(-94444897403155/14911263168648:ℂ)*h1+(83441481453893/29822526337296:ℂ)*h2+(82777311209579/12781082715984:ℂ)*h3+(4708410033607/532545113166:ℂ)*h4+(-41980003333975/12781082715984:ℂ)*h5)/2
  · linear_combination ((-13686052601111/451856459656:ℂ)*h0+(-187321407477725/7455631584324:ℂ)*h1+(161418198165811/14911263168648:ℂ)*h2+(164170315502473/6390541357992:ℂ)*h3+(3095257723411/88757518861:ℂ)*h4+(-81238113535145/6390541357992:ℂ)*h5)/2

#print axioms row0
#print axioms unique
end
end AdS4CFT3.MellinWardBootstrap
