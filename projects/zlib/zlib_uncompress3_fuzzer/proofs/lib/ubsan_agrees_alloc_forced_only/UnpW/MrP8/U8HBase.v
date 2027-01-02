(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require RunHit.  (* a worker (A1) miss kit *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require PropExec CatSim ShapeAlg StoreOk Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg RMalloc_iface.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr.MrBridge OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr.MrRegsEqvW OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Mr.MrEqv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Mr.MrRulesU8.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8HBase () := KReplay.lz_vm "##NnI89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6RunCtx!s,&00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!tm>Z02C!uV@;bv_unsigned!t2>t!u6G1C4ELinuxProcessSemantics?!s<2>Riscv!sE+<find_segmentC:!x`t4UnpW7PlainU84PImg5psegs!w529Datatypes6option00I!uGJ<MemImageType7S!u@%!yN/!x>-2eq01I!s@;0!tc<4bool00!w&K3Run<run!vv'sC!|Y}rc_inp!t/}5rc_s!t-~5rc_mbC!w@<negbC!xyW<seg_writab!}]/!xH82K!zMC1C!yL78eq_ind_r!u6<3app!yMO=vdso!yN,!s`J5State9in_kernel!wuzHitD!#36-_app_hit!v\D2!v\89False_ind!sE86!v{%!y1=andb!#66;3le!sC>addC6!vB,!v;@6images=UbsanOriginalI!s40!v/+000!s~z1!s~z2!s~z3!#9C~!#9C'@p_!zO0!#8',!#<~50!~e=list01I4!yG&9micromega:ZM!s1';!y\%!uB$!#8{>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#8k<!v>%!uvG3!#DV?1!wg<8B!sh&C!zX@CZ!sT$Checker_sound!#;9A1!sxA=!sx0C!zl<4fin!#F;<9leb_spec!|<=7reflect!|_4!#8S$5False!sC:4True!#Cq9!sB%!#=M83not!w{F7!y2E3!y|I5C9!#5cs3Lib3Mem7ro_addr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.
Module OF := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame.
Module OS := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk.

Abbreviation realizes := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ShapeAlg.realizes.
Abbreviation fc0 := (Z_to_bv 32 0).

(* [comment removed for export] *)

Lemma rz_evt {RCa1 : RunCtx}  : forall ms mo T,
  m_halted mo = None -> m_vm_lazy mo = [] ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (fun ms' => realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg ms' mo) T) ms ->
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg ms mo) T.
Proof.
  intros ms mo T Hh Hl (ms' & Hms & HQ).
  eapply ShapeAlg.rz_msteps; [exact Hh | exact Hl | apply B.msteps_ut_ours; exact Hms | exact HQ].
Qed.

Lemma rz_mkR {RCa1 : RunCtx}  : forall R pc M mo T,
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR_of R) bvmap_empty pc fc0 None M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) T ->
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (OP.mkst (fx := OP.fx0) R pc M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) T.
Proof.
  intros R pc M mo T H. eapply realizes_eqv; [exact H|].
  split; [|reflexivity]. cbn. split; [apply mkR_of_eqvW|]. repeat split; apply regs_eqv_refl.
Qed.

(* [comment removed for export] *)
Lemma rz_ours {RCa1 : RunCtx}  : forall ms ms' mo T,
  m_halted mo = None -> m_vm_lazy mo = [] ->
  CatSim.msteps (run_segments psegs rc_inp rc_sp rc_mb) ms ms' -> realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg ms' mo) T -> realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg ms mo) T.
Proof. intros. eapply ShapeAlg.rz_msteps; eassumption. Qed.

(* [comment removed for export] *)

Definition same_on {RCa1 : RunCtx}  (P : Z -> Prop) (m m' : word -> option byte) : Prop :=
  forall a, 0 <= a < 2^64 -> P a ->
    m' (wa a) = m (wa a) /\ (wview (run_segments psegs rc_inp rc_sp rc_mb) m (wa a) <> None -> wview (run_segments psegs rc_inp rc_sp rc_mb) m' (wa a) <> None).

Lemma same_on_refl {RCa1 : RunCtx}  : forall P m, same_on P m m.
Proof. intros P m a _ _. auto. Qed.

Lemma same_on_trans {RCa1 : RunCtx}  : forall P m1 m2 m3, same_on P m1 m2 -> same_on P m2 m3 -> same_on P m1 m3.
Proof.
  intros P m1 m2 m3 H1 H2 a Ha Hp. destruct (H1 a Ha Hp) as [E1 W1]. destruct (H2 a Ha Hp) as [E2 W2].
  split; [congruence | auto].
Qed.

Lemma same_on_weaken {RCa1 : RunCtx}  : forall (P P' : Z -> Prop) m m', same_on P m m' -> (forall a, P' a -> P a) -> same_on P' m m'.
Proof. intros P P' m m' H HP a Ha Hp. apply H; auto. Qed.

Lemma same_on_munch {RCa1 : RunCtx}  : forall W m m', munch W m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' -> same_on (outside W) m m'.
Proof.
  intros W m m' MU WM a Ha Ho. split; [apply MU; rewrite wa_unsigned by lia; exact Ho | apply WM].
Qed.

(* [comment removed for export] *)
Lemma same_on_rheap_pres {RCa1 : RunCtx}  : forall LB SP m m', rheap_pres LB SP m m' -> same_on (rclient_addr LB SP) m m'.
Proof. intros LB SP m m' H. exact H. Qed.

(* [comment removed for export] *)
Definition pristine_in (ivs : list (Z * Z)) (M : word -> option byte) : Prop :=
  forall lo hi a, In (lo, hi) ivs -> lo <= a < hi -> M (Z_to_bv 64 a) = None.

Lemma pristine_in_same_on {RCa1 : RunCtx}  : forall (P : Z -> Prop) ivs M M',
  pristine_in ivs M -> same_on P M M' ->
  (forall lo hi a, In (lo, hi) ivs -> lo <= a < hi -> 0 <= a < 2^64 /\ P a) ->
  pristine_in ivs M'.
Proof.
  intros P ivs M M' PR SO HP lo hi a IN Ha. destruct (HP lo hi a IN Ha) as [R Pa].
  destruct (SO a R Pa) as [E _]. unfold wa in E. rewrite E. eapply PR; eauto.
Qed.

Lemma rdn_same_on {RCa1 : RunCtx}  : forall (P : Z -> Prop) M M' a n,
  same_on P M M' -> (forall x, a <= x < a + Z.of_nat n -> P x) -> 0 <= a < 2^64 -> a + Z.of_nat n <= 2^64 ->
  OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M' (Z_to_bv 64 a) n = OP.rdn (run_segments psegs rc_inp rc_sp rc_mb) M (Z_to_bv 64 a) n.
Proof.
  intros P M M' a n SO HP Ha Hn. apply OP.rdn_ext.
  - rewrite wa_unsigned by lia. lia.
  - intros x Hx. rewrite wa_unsigned in Hx by lia.
    destruct (SO (bv_unsigned x) ltac:(lia) ltac:(apply HP; lia)) as [E _].
    unfold wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
Qed.

(* [comment removed for export] *)
Definition fm_ivs (rs : list (word * Z)) : list (Z * Z) :=
  map (fun r => (bv_unsigned (fst r), bv_unsigned (fst r) + snd r)) rs.

Lemma outside_fm_ivs : forall rs (x : word), outside (fm_ivs rs) (bv_unsigned x) -> OF.outside x rs.
Proof.
  induction rs as [|[b n] rs IH]; intros x H; cbn in *; [exact I|].
  destruct H as [H1 H2]. split; [unfold OF.in_rng; exact H1 | apply IH; exact H2].
Qed.

Lemma wmono_of_mem_grows {RCa1 : RunCtx}  : forall m m', OS.mem_grows m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m'.
Proof.
  intros m m' G x H. unfold wview in *. destruct (m x) as [b|] eqn:E.
  - pose proof (G x ltac:(congruence)) as G'. destruct (m' x); [discriminate | contradiction].
  - destruct (m' x); [discriminate | exact H].
Qed.

Lemma munch_of_frame_mod {RCa1 : RunCtx}  : forall m m' rs, OF.frame_mod m m' rs -> munch (fm_ivs rs) m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m'.
Proof.
  intros m m' rs [H G]. split; [| apply wmono_of_mem_grows; exact G].
  intros x Hx. apply H. apply outside_fm_ivs. exact Hx.
Qed.

(* [comment removed for export] *)
(* a worker (A1) route (A): [iv]'s bytes OFF the image were writable before the write.  Over the run the vDSO
   pair is a read-only range off the image, so a byte that was writable is off the pair. *)
Definition wv_out {RCa1 : RunCtx} (m : word -> option byte) (iv : Z * Z) : Prop :=
  forall a, fst iv <= a < snd iv -> (a < 0x10000 \/ 0x95000 <= a) ->
    wview (run_segments psegs rc_inp rc_sp rc_mb) m (wa a) <> None.

Lemma outside_or_in : forall W x, outside W x \/ exists iv, In iv W /\ fst iv <= x < snd iv.
Proof.
  induction W as [|[l h] W IH]; intros x; cbn; [left; exact I|].
  destruct (IH x) as [O|(iv & IN & R)]; [|right; exists iv; split; [right; exact IN | exact R]].
  destruct (Z_le_gt_dec l x); destruct (Z_lt_ge_dec x h).
  - right. exists (l, h). split; [left; reflexivity | cbn; lia].
  - left. split; [lia | exact O].
  - left. split; [lia | exact O].
  - left. split; [lia | exact O].
Qed.

(* a worker (A1) route (A): on the image the run's first match is the image's. *)
Lemma run_ro_addr_img {RCa1 : RunCtx} : forall a : word, 0x10000 <= bv_unsigned a < 0x95000 ->
  ro_addr (run_segments psegs rc_inp rc_sp rc_mb) a = ro_addr psegs a.
Proof.
  ltac2:(KReplay.run1z (kr_t_U8HBase ()) [] "#2&gp%1p%2p%3p%4p%5p%6p'2g0000g001Sg0026g002TS10Q!s%1g0039S11O1O1S12O1S13O!s4&4O1S15O1g003^S16g0049S17g004US18Q!st4!s%14!so%!s$3S19g0053S1:Q15f0O2S1;O2g005]S1<Q1;Q!t&E0!u2%69S1=!s4$!s++2!tD9!s$1S1>O2!tB$6^S1?g007bS1@Q!ta%1O2!tQ$1O1O3g009MS1Ag009oS1B!v-$:nS1CQ1AQ1BO1f0!sp$;HS1D!s:'Q1?Q!sv+2!sv/f0O3!sL%Q!sU:4O2S1E!sX,S1F!s[%Dg00;bS1G!sf'GQ!u2$<BS1HQ1@g00=;S1If6!ts$>\S1J!s2&@<S1Kf6O1O4!t4&5O2S1L!u^0A\S1Mg00B:S1Nf0!vG%Og00C<S1Pi201xi213segn10112000021012100!ta+f1Q1OQ1P!sI5O3i221EpB1122f1!ux9!t`1C\S1QQ1Bf0O2!s7$D>!sW,!s?$!wr$!s8'DQ!v:-f0!tW;Q1MQ1Nf!y@%3i231opB0123Q1C!sh$!sE$!y?&RO2!w+%D\!s~$@g00E9g00F3Q1If7O1O1Q1Jf7O1Q1K!s6$3S1SO3!w-&6O2S1T!uL0Fk!ua$SQ!s>,f1f0O6O6!u:2!v4$H!sT$!t9$!t724!sh-O3!ue=RO3e!uX$2i241s!s1$4f0!vQ&!zA63!{h2HZS1U!sM$!s5$I<S1V!ty?5!ty%!s,$Kf5!ty%E!tyGP!t/%[S1W!th,F!xQ0!}+'Q!ta+!x+%f0!t^+!{Z$J7S1Xg00JUS1YQ19Q1EO2Q1Yg00K2S1Z!t`/2S1[!#3}I!s%'!#3x$1O!s$DS1\O!~a$QQ1Bg00KOO2S1]!t{-Q1XQ1YQ1\!tq'Q!t\Q=Q13O1S1^!tUA_!tU0LgO2S1`!tU6_!tUW=Q!tMCa!tM0N?O2S1b!tM6a!tM0>!s\0OWO2S1c!xi'n010!s#$!y\$!s401!s4?S1dg00PoQ1Ep-0g00ReS1eg00SCS1fg00ScS1g!y\$TOS1hQ!s3'oQ1ef!yE$ig00UMS1jQ1e!sB$UkS1kg00VOS1l!s;'W:S1mg00WYS1nQ1ng00X9S1og00XYS1pQ!sQ&Q1mQ!sG$Q!sB$Y=S1q!sB;aS1rQ!t|$ZLS1sQ1eQ19O2g00ZoS1tg00[V!s;$!tv$uO4g00\9S1vO7S1wg00\YS1x!t+7f3O6S1yO7S1z!w%$nO1Q!tW9Q!tR$Q!tM$g00]=S1{O2Q1tQ1uO4Q1vO7O8g00][!sd,oO2S1|g00^=f0f2!#6l$g00^oS1}O2!#3W$g00_Of0!#;{$}O3dg00`;!t:${f1O3O4S1~i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__p!s4%9p-0!t'$6Q17Q19f0O2S20!#9N$7!tB%2pB1000pB1128!s+$9f0Q1<Q1L!z^$Q1Lf4O3i2:7__arith!tE$:O2!#7w%!{F'dQ!#6D-`ZS21Q19Q1L!x+$a=S2!tC%!s9%Q!#4d%L!{h%!s3%TO2Q1GQ!sO,:Q15f7!sI%!t9-!|d/f1!sd$Z!sS&9O2S23!#5Q,24Q1\O2S25O2Q!#4G923!tR%24Q!#3N&!#3A8!sO/!~P&!~C9!sO/!~C&!~6VS26!s71!w%0a`S27!#?W+!vP-8O2O2S28!vS<Q1}Q!v/'!t2=Q21!vw,:O2!vt/9!vt&:!wt&!s7&!uj$!s1%O2S2;!wb0;!si/!sf&<!x_-!sN'<!sN6=!uB?f!ta$>!xM;!s|%>O2S2?!tq%1ZQ2?!uE/@!xgC!s_&2@!xgC!sO-!xg_A!w[=!xb1!vS'=!vS6B!xo@1}O2S2C!xr$A!xr@!va'?O2S2DO2S2E!wz'\Q2D!vr&!s1%O2S2F!w?0@!s;%G!xX-!sA'A!sA%H!tv:!tk%!~M?CO2S2I!x8/J!x8$S2K!x;>I!wj&J!x;C!sO-!x;OS2L!s73M!x>K!v9'B!v9%N!v9M!~3$!um&!tO5O!~DHD!y\/S2P!vk&Q!~D'!s7%!v2$!s1%O2S2R!wY0E!zG1!sf$S!~D6F!sN6T!udK2>!xK;!t'%HO2S2UO!~K+U!uL/V!xeC!s_&2V!xeSW!s73X!}}SG!v46Y!v4LC!xj$!tT4Z!xj@!vR'IO2S2[O2S2\!wr'_Q2[!vc&!s1%O2S2]!w00J!s;%^!xP-!sA'K!sA%_!u5Q!~M?MO2S2`!x:/a!x:$S2b!x=>`!x=&a!x=CS2c!vY3d!s73e!x@K!u|'L!u|%f!u|^!~8$!uX&!tq5g!s73h!~IHN!z$/S2i!vg&j!~I'!s7%!vW$!s1%O2S2k!wU0O!zk1!sf$l!~I6P!sN6m!v-\2>!xX;!t<%RO2S2nO!~Z+n!tJ/!xoCo!vk3p!s73q!~1SQ!ut6r!ut]C!xt$!tv4s!s73t!xt@!vK'SO2S2uO2S2v!w|'aQ2u!v\&!s1%O2S2w!w%0T!s;%x!xZ-!sA'U!sA%y!uWb!~d?W!vo1>O2S2z!xD@{!v;3|!s73}!xDK!u^'V!u^%~!u^o!~F$!u@@3!#9i23!#Dh232!~\HX!~\033!ve%34!x=&!s7&Q1Y!s1'O2S35!wM0Y!wM536Q!~\5Z!sN67!vUm2>!vM>8!s739!s73:!s71!~,E[!uE6;!uEnC!uE><!s73=!s73>!uE<!#bR-]!s1,AQ1Bp-0f0g00b=Q27!#c?$30002!sp&i2;1!#e9$;S3?g00bYS3@!t%'f0O6Q27Q1VQ27f0O2S3Ai2<1HpB212<S3B!#et&=2l6!s2$=f0O1g00c5S3CQ3;O1S3D!|Ws1PO2S3E!vl>F!s73G!s73H!vl<!uL,>1n!s1$>f0O1i2?1bi2@1ri2A1ln11212?12@01021112A1112>f2O1!v=$?!s+$@!sr'B2l5!s2$Bf0O1Q3CQ2~O1S3I!v;qP!#3lBJ!#3[2K!s73L!#3l;34Q35Q!~h+!~Io!u2$f1O2S3M!u4>N!s73O!s73P!~SG!~4o!w<%1}O2S3Q!u1>R!s73S!s73T!zQD!yW/D!u9t!|d$U!u9>V!s73W!s73X!|dFC2n0!s2$Cf0O1!|VQ!}E,n10!}6PD2l4!s2$D!}6+rO1S3Y!ve\3E!#C573!#NQ1S3[!|_<2vQ2wQ!#BK'!#B9]!t[&!#AD23\!s73]!t[=!|-,!#A2]!tW%!#@[4^!s73_!tW<!#3ml!t[&!#>i3`!s73a!zv<!#3<h!tW&!#={3b!s73c!|OD!~bi!t_&!#;n3d!s73e!t_I!~&[!}D&I!u?c!#:u3f!s73g!z-~!z-2!#:D3h!s73i!z-~!z--!#9j3j!s73k!xMID!z-j!#983l!s73m!t_Di2E2n!#u\$E!z4ZC!#98T!#9p\F2l!$'p$F!#9p'fO1S3n!vk\!#Co%!#[}:3!#:13p!{b<2jQ2kQ!#Zy'!#ZZ]3M!#;U8!#YK1S3r!t[=!#9x,!#Y=\3Q!tW9!#Y=23!#Y==!#=-lQ!#=-8u!s73v!v4H~!tWb!#=-4w!s73x!tW<!#5~mQ!#=-8y!s73z!s71!#5~tQ!#=-8{!s73|!tW<!#=-qQ!#=-8}!s73~!t_I!#=-~!#=-@Q!#=-74!z?341!z-~!z-2!#=-242!s733!z-~!z--!#=-244!s735!xMID!z-j!#=-246!s737!t_I!#=$~!#=$6!#<B%!#O+]U!#8|748!s739!zf<!#8|mU!#8|74:!s73;!t[=!#8|hU!#8|74<!s73=!tW<!}tnU!#8|74!#d?1S4?!zb<!}tjU!#8|74@!s73A!|;I!}teU!#8|74B!s73C!t_I!}t[F!#8|cU!#8|8D!s73E!z-~!z-2!#8|3!w,4G!z-~!z--!#8|3!#i21S4I!xMIF!z-j!#8|3J!s73K!t_Di2G2n!te%G!z4ZE!#9&Y!#Od~!#Od3H2l!sd%H!#Od'YO1S4L!wKK3EQ!$1p64!$9,=\Q2]Q!$1-'!$0tL!t9&!$/?24N!t9=!#9d,f!t5R!$-[24!$9~=!#Q\Z!t9&!$'p24P!uHHr!t5R!#Pp24Q!t5=!#>rZ!t9&!$$t24R!uHH~!t5Q!$#i34S!t5<!#6~[!t9&!#}U24!#ou<!#6\W!t5&!#|E24U!t5<!#O@_!t=&!#yn24V!t=I!#Nv~!#Nv-!tu&!#xS24W!xV|!#wX24X!xVx!#v\24Y!w?ID!xVY!#u`24Z!t=I!#MF~!#MFf!uU&!#u&24!#u&u!t9&!#t`24\!t9=!#50]!#t>24]!{X|!#st24^!{Xx!#sR24_!{X~Q!#s034`!{X~!#K&U!tu&!#rf24a!xV|!#rD24b!xVx!#qz24!#y&IF!xVY!#qX24d!t=I!#IL~!#ILn!#Hf%n!v5R!#[w3!$Od=!#F<`!#pP34f!t9=!#F<\!#p-34!#{x<!#82b!#od24h!uHH!#82R!#oB24i!~Z|!#nx24j!~Zx!#nV24!#}Vy!t=&!#n424l!t=I!#82~!#824!#mj4m!xV{!#mH4n!xVw!#l~4o!w?I!#82X!#l\4p!t=I!#82~!#826H!#F<W!#l:4!$ZG=!#50`!#kp4!$$|H!#50Q!#kN4s!{X|!#k+3t!{Xx!#jb3u!{X~Q!#j@4v!{X~!zx,!#50R!#iv3w!xV|!#iT3x!xVx!#i23y!w?IH!xVY!#hh3z!t=Di2I2n!$6p$I!x\ZG!#56Y!#iH~!#iHkJ2l!$<+$Jf!#iH&NO1S4{!waK!$9u%!$z-:4|!{J<2QQ2RQ!$y&'!$xcL3MQ!#jc7!$fZG!$vdL3Q!t59~!t5=!#kr[!t9%!#kr250!uHHf!t5R!#kr25!$1+<!#L\\!t9%!#kr252!uHHr!t5R!#L\253!t5=!#>R[!t9%!#kr254!uHH~!t5Q!#kr355!t5<!#8z\!t9%!#kr25!#Do1!#8zc!t5%!#kr25!$3KI!#krS!t=%!#kr258!t=I!#kr~!#kr/!tu%!#kr259!xV|!#kr25:!xVx!#kr25;!w?ID!xVY!#kr25<!t=I!#kr~!#krg!uU%!#kr25!$6b<!#50a!#kr35>!t9=!#50]!#kr25?!{X|!#kr25@!{Xx!#kr25A!{X~!#kr45B!{X~!#ZfV!tu%!#kr25C!xV|!#kr25D!xVx!#kr25E!w?IF!xVY!#kr25F!t=I!#kr~!#kr~!#krC!v5%!#kr25G!yn<!#F<a!#kr35H!t9=!#F<\!#kr35I!t5=!#82a!#kr25J!uHH!#82R!#kr25K!~Z|!#kr25L!~Zx!#kr25M!}CI!#82Y!#kr25N!t=I!#82~!#824!#kr35O!xV{!#kr35P!xVw!#kr35Q!w?I!#82X!#kr35R!t=I!#kr~!#krg!uU%!#kr25!$>p<!#50a!#kr35T!t9=!#50\!#kr35U!{X|!#kr25V!{Xx!#kr25W!{X~!#kr45X!{X~!#krV!tu%!#kr25Y!xV|!#kr25Z!xVx!#kr25[!w?IH!xVY!#kr25\!t=I!#kl~!#kl~!#klJ!#k-$!$UHMUQ!#hT65!%6y=!#hT[!t9%!#hT3^!t9=!#hTW!t5%!#hT3!%7j<!#I>\!t9%!#hT3`!uHHr!t5R!#I>3!$?D<!#;4\!t9%!#hT3b!uHH~!t5Q!#hT4c!t5<!#5\\!t9%!#hT3!$?@<!#5\X!t5%!#hT3!%:1I!#I>S!t=%!#hT3f!t=I!#I>~!#I>/!tu%!#hT3g!xV|!#hT3h!xVx!#hT3i!w?IF!xVY!#hT3j!t=I!#I>~!#I>g!uU%!#hT3k!y6<!#50a!#hT4l!t9=!#50]!#hT3m!{X|!#hT3n!{Xx!#hT3o!{X~!#hT5!$>d~!#I>V!tu%!#hT3q!xV|!#hT3r!xVx!#hT3s!w?IH!xVY!#hT3t!t=I!#I>~!#I>n!$4f%n!v5R!#hT3u!yn<!#F<a!#hT4!%CdH!#F<Q!#hT4!$?D<!#82b!#hT3x!uHH!#82R!#hT3y!~Z|!#hT3z!~Zx!#hT3{!}CI!#82Y!#hT3!%F7I!#82~!#824!#hT4}!xV{!#hT4~!xVw!#hT360!w?I!#82X!#hT361!t=I!#82~!#826J!#F<W!#hT36!$?'=!#50`!#hT36!$?/=!#50\!#hT364!{X|!#hT265!{Xx!#hT266!{X~!#hT467!{X~!zx,!#50R!#hT268!xV|!#hT269!xVx!#hT26:!w?IJ!xVY!#hT26!$?3Di2K2n!%x+$K!x\ZI!#56Y!$V$~!$V$~!$V$GL2l!%}@$L!x9%CQ2BO1S6<!xA:3EQ!&V0AEQ2FQ!&UF'!&U4;!so&!&RxG!&Rf;!sk&!%?<=!$W4I!so&!&NoG!$Vj;!sk&!&N-=!#lrI!so&!&K3G!#lP;!sk&!$w]=!#LpI!so&!&FxG!#LN;!sk&!%kVd!so&!$[\H~!sk@!&Ac=!#7^J!so&!$N2`!sk&!&=SH`Q3?Q!&<n43A!~6$<S6=!~q-!$SlA!tG&!&;-<!ss0!$SJy!tS&L!wRkP!wRgT!v1ID!v~HX!ssI!$Qr~!$QrU!u3&[!}hj!&3\a!sk&_!y<ka!y<gc!y<oe!y<~!#t2D!tS&g!v~ki!v~gk!v1IF!v~Hm!ssI!$M~~!$M~~!$M~1!uk&!&+Dd!so&!&'X`!sk&!#><j!&&$a!sk&x!{Rkz!{Rg|!#3Rn~!#3R~!#3RI!%~4e!so&3!v~f!%|\=!#3RT!%{p=!#3R~!#3RCH!#=hF!%{+e!so&;!}<f!%yTe!so&?!y<gA!y<oC!y<~!#k^D!tS&E!v~kG!v~gI!v1IH!v~HK!ssI!$ER~!$ER~!$ERi!vK&!%sRd!so&!%s0`!sk&!%rfd!so&!%rD`!sk&Q!#5hjR!#5hfS!}hkT!}hg!%pJ<!#W<-b!#W<B>!zo-!#@RG!%pT=!ss0!#@R~Q!%p2e!so&X!wRgY!v1I!#:<HZ!ssI!#@R~!#@R\!#W<j!%n8a!sk&]!y<k^!y<g_!}hHc!}hC?!yhT!%m4;p-0!'PZ&fQ1gO1Q!'V6%Q1iQ!'U}%Q1k!'U+9cNS6@!'So8!'T-=g00d2!tA$u!'T9$!&}M+O3S6AQ1t!s>'>O2S6B!'TI&6!u-$n!t`<Q!'WA8Q1y!'UfAug00dUQ!t8,7!t8,!'Vr84O6S6CO8O8Q1|Q1~!wa$5!s+$6!s+$7!wd$8!s+$9i2M4__p!wx%M!w:-7Q1Zf0!'$E1!yh%!wm$6f2Q1<f1!''p%f4!'U''!'U11!s+$Mf0Q27!s|$!'P@&^O2S6DO2Q6Df2f]O!tq%:!#3Le!#FbHa!}6kb!}6gc!{m>!{jXQ!{eV!{B'aO2S6E!'\k0!{HD!t>W!|`%6E!t36y!{$K!zo-af0!zb0!{&$1!'3{,6F!'?H$!sI'f3!zt;!zn%6Df7f<O4!zY%S6G!y|5!#55A!$]Q<!ss0!$GI~!$GI~!$GI1!uk&!%uId!so&!%u#`!sk&g!#>5jh!#>5fi!#3}jj!#3}f!#jK=!#=aTl!#4r~!#4rR_O2S6H!#4r~!#4r0H!#4ri_!#4r36F!'XP$!#4cMAfF!#4c+I!#364!#<Aym!{Bkn!{Bg!$^3<!v10!#7nHp!ssI!$G,~!$G,U!u3&q!#5Xjr!#5Xfs!y<kt!y<gu!#5XH!y<Iv!y<~!$DiD!tS&w!v~kx!v~gy!v1IJ!v~Hz!ssI!$C3~!$C3~!$C3~B!$BM'!%qG;!w'&!%pud!so&!%pS`!sk&!%p1d!so%!%oga!sk&!%oEd!so&!%n{`!sk&3!#7~i!%n7a!sk&5!#3~i!%mKa!sk&!#|\=!#g}S!%l_=!#g}~!#g}0!%l=e!so&!$Dgf!%kQ=!#g}T!%k/=!#g}~!#g}h!%jee!so&>!}<g?!y<k@!y<g!$%Q=!#PnS!%hk<!#Pn~!#Pn:\O2S6J!#Pn~!#Pn0J!#Pni\!#Pn7\!#PnPKfP!#Pn+K!}Xf!#PnG!%lee!so&D!{Bg!%ky<!v10!#JXG!%kW=!ss0!#a^~!#a^~!#a^7!%k5e!so&!%jk`!sk&I!#7njJ!#7nfK!{RkL!{RgM!#7nnN!{RI!#3R~Q!%h,e!so&!$[Af!%gA=!#3RUR!#3R~!#3R\!#]BG!%fUe!so&T!}<gU!y<kV!y<gW!}<I!y<IX!y<~!#]BJ!%d9e!so&Z!v~g[!v1I!#]BG!%c'=!ss0!#]B~!#]B~!#]BJ!#\b%!$DW@!%bae!so&!%b?`!sk&!%aud!so&!%aS`!sk&a!#5hjb!#5hfc!}hkd!}hg!$i6=!#W+Tf!ssI!#?~~Q5!$j'j!%^Ka!sk&i!v1I!#9hHj!ssI!#?~~!#?~\k!}<kl!}<g!#|Xj5!#|Xf!%[e=!#?~U!#|X=!#?~~!#?~0q!v~kr!v~gs!v1I!#?~Ht!ssI!#?~~!#?~n!%8Q%!#VhA!%YId!so&!%Y#`!sk&w!#3Rjx!#3Rfy!{Rk!$tAf!%W,=!#3RU|!#3R~!#3RJ}!v~k~!v~f!%UU=!#3RT!%U3=!#3R~!#3RCL!#=hF!%Tie!so&3!}<f!%S}e!so&5!y<g6!}<I!y<I7!y<~!x\,!}<A!%RMe!so&9!v~g:!v1IL!v~H;!ssDi2N2n!+TU$N!w+ZK!}BZ!%Qw~!%Qw~!%Qw}!s+$A!xI%CQ28O1!xN:!'$_%!,-tE:Q2;Q!,,p'!,,Q;3MQ!%RgA!#4_,!,&i:3QQ!%STi!so%!%STa!sk%!%STe!so%!%STa!sk%!%STe!so%!%STa!sk%!%STe!so%!%STa!sk%!%<>e!so%!%STa!sk$!%STf!so%!$5ka!sk%!%ST<!%S$O!ss%!%S$~!%S$E!tS%L!v~kP!v~g!%S$i!ss%!%S$~!%S$}!u3%[!}<j!%S$b!sk%_!y<ka!y<gc!y<o!%S$~!%S$E!tS%g!v~ki!v~g!%S$i!ss%!%S$~!%S$~!%S$Y!uk%!%S$e!so%!%S$a!sk%!#=hj!%S$b!sk%x!{Rkz!{Rg|!#3Rn~!#3R~!#3RI!%S$f!so%3!v~f!%S$j!ss%!%S$~!%S$}!u3%9!}<j!%S$b!sk%=!y<k?!y<gA!y<o!%S$~!%S$E!tS%E!v~kG!v~g!%S$i!ss%!%S$~!%S$~!%S$~!%S$5!vK%!%S$e!so%!%S$a!sk%!%S$e!so%!%S$a!sk%Q!#5hjR!#5hfS!}hkT!}hg!%S$<!$iUO!ss%!%RT~!%RTE!tS%W!v~kX!v~g!%RTi!ss%!%RT~!%RT}!u3%!#Vhj!%RTb!sk%]!y<k^!y<g!%RT<!$XeO!ss%!%R$v!$h@;w!%Q%E!-#Z+!%OvL!s+$!%On,20!vn%!uG$!,}j&1O2f!%OZL<Q6D!%PL$6DfU!%OP+S6L!|Kf!#C5Ha!z5kb!z5g!#]w=L!uQ5!z5Bd!ssI!$hH~!$hH~!$hH2!uk%!%K$e!so%!%K$a!sk%g!#6ajh!#6afi!{Rkj!{Rgk!#6anl!{RI!#3R~!%Fdg!so%n!v~go!#3Rnp!#3R~!#3R\J!#@wGq!}<kr!}<gs!y<kt!y<g!%Fdi!ss%v!y<~!$BtE!tS%w!v~kx!v~gy!v1IJ!v~Hz!ssI!%Fd~!%Fd~!%Fd~!%FdF!w'%!%Fde!so%!%Fda!sk%!%Fde!so$!%Fdb!sk%!%Fde!so%!%Fda!sk%3!#7~i!%Fdb!sk%5!#3~i!%Fdb!sk%!%Fdi!ss%!%Fd~!%FdE!tS%9!v~k!$7wf!%Fdj!ss%!%Fd~!%Fd}!u3%=!}<k>!}<g?!y<k@!y<g!%Fdi!ss%!+0Q<!#LR~!#LR0!%BHf!so%D!v~gE!v1I!#F<G!%BH>!#X~~!#X~~!#X~C!%BHf!so%!%BHa!sk%I!#3RjJ!#3RfK!{RkL!{RgM!#3RnN!#3R~!#3RJO!v~k!$Jaf!%BH>!#3RTR!#3R~!#3R\!#X~G!%BHf!so%T!}<gU!y<kV!y<g!%BHi!ss%X!y<~!#X~J!%BHf!so%Z!v~g[!v1I!#X~G!%BH>!#X~~!#X~~!#X~V!%BHB!vK%!%BHe!so%!%BHa!sk%!%BHe!so%!%BHa!sk%a!#5hjb!#5hfc!}hkd!}hg!%BHi!ss%!%BH~!%BHE!tS%!$YKj!%BHb!sk%!%BHi!ss%!%BH~!%BH}!u3%k!}<kl!}<g!#x<j5!#x<f!%BHj!ss%!#x<~!#?~Kq!v~kr!v~gs!v1I!#?~Ht!ssI!%BH~!%BH~!%BH2!uk%!%BHe!so%!%BHa!sk%w!#3Rjx!#3Rfy!{Rk!$caf!%BHj!ss%|!#3R~!#3RJ}!v~k~!v~f!%BH>!#3RS!%BH>!#3R~!#3RBL!#=hF!%BHf!so%3!}<f!%BHf!so%5!y<g!%BHi!ss%7!y<~!%BHE!tS%8!v~k9!v~g:!v1IL!v~H;!ssI!%BB~!%BB~!%BB~!%BB^!%Ab$!'lM<UQ!%?wi!so%!%?wa!sk%!%?we!so%!%?wa!sk%!%?we!so%!%?wa!sk%!%?we!so%!%?wa!sk%!%%5e!so%!%?wa!sk$!%?wf!so%!$-~a!sk%!%?wI!$2~B!ss%!%?wI!$2~z!tS%L!v~kP!v~g!%?wIF!v~H!%?wI!$2~~!$2~V!u3%[!}<j!%?wb!sk%_!y<ka!y<gc!y<oe!y<~!#eRE!tS%g!v~ki!v~g!%?wIH!v~H!%?wI!$2~~!$2~~!$2~2!uk%!%?we!so%!%?wa!sk%!#=hj!%?wb!sk%x!{Rkz!{Rg|!#3Rn~!#3R~!#3RI!%?wf!so%3!v~f!%?wJ!#3RG!%?wJ!#q~~!#q~V!u3%9!}<j!%?wb!sk%=!y<k?!y<gA!y<oC!y<~!#eRE!tS%E!v~kG!v~g!%?wIJ!v~H!%?wI!$2~~!$2~~!$2~j!vK%!%?we!so%!%?wa!sk%!%?we!so%!%?wa!sk%Q!#5hjR!#5hfS!}hkT!}hg!%?wI!#?~G!%?wJ!#?~~!%?wg!so%X!v~g!%?wI!#9hH!%?wI!#?~~!#?~\!#Vhj!%?wb!sk%]!y<k^!y<g!%?wI!y<I!-Y/<!#~R~!#~R'!tS%a!v~kb!v~g!%<hI!#?~H!%<hI!$2~~!$2~~!$2~2!uk%!%<he!so%!%<ha!sk%g!#3Rjh!#3Rfi!{Rkj!{Rgk!#3Rnl!#3R~!#3RJm!v~kn!v~go!#3Rnp!#3R~!#3R\L!#=hGq!}<kr!}<gs!y<kt!y<g!%<hI!y<Iv!y<~!$2~E!tS%w!v~kx!v~g!%<hIL!v~H!%<hI!$2~~!$2~~!$2~~B!$2F'!%<h<!w'%!%<he!so%!%<ha!sk%!%<he!so$!%<hb!sk%!%<he!so%!%<ha!sk%3!#7~i!%<hb!sk%5!#3~i!%<hb!sk%!%<hI!#X~G!%<hJ!#X~~!%<hg!so%!$4hf!%<hJ!#F<G!%<hJ!#X~~!#X~[!%<hf!so%>!}<g?!y<k@!y<g!%<hI!y<I!%<hI!#LR~!%<hg!so%D!v~g!%<hI!#F<G!%<hJ!#X~~!#X~~!#X~7!%<hf!so%!%<ha!sk%I!#3RjJ!#3RfK!{RkL!{RgM!#3RnN!#3R~!#3RJO!v~k!$GRf!%<hJ!#3RHR!#3R~!#3R\!#X~G!%<hf!so%T!}<gU!y<kV!y<g!%<hI!y<IX!y<~!#X~J!%<hf!so%Z!v~g!%<hI!#X~G!%<hJ!#X~~!#X~~!#X~J!#XF%!$0h@!%<hf!so%!%<ha!sk%!%<he!so%!%<ha!sk%a!#5hjb!#5hfc!}hkd!}hg!%<hI!#?~H!%<hI!#?~~!%<hg!so%h!v~g!%<hI!#9hH!%<hI!#?~~!#?~\k!}<kl!}<g!#x<j5!#x<f!%<hJ!y<I!#x<~!#?~Kq!v~kr!v~g!%<hI!#?~H!%<hI!#?~~!#?~n!'>j%!#VhA!%<he!so%!%<ha!sk%w!#3Rjx!#3Rfy!{Rk!$`Rf!%<hJ!#3RH|!#3R~!#3RJ}!v~k~!v~f!%<hJ!#3RG!%<hJ!#3R~!#3R6A!#=hF!%<hf!so%3!}<f!%<hf!so%5!y<g!%<hI!y<I7!y<~!x\,!}<A!%<hf!so%9!v~g!%<hIA!v~H!%<hDi2O2n!10{$O!w+ZN!}BZ!%=N~!%=N~!%=N~B!'XjT2122O!s`%2!179&!sY&401f0!sV&2!s+$3!yF$Gg00e<S6M!1tZ+2O1Q1J!s,%Kf2O1O4f1O2Q6MQ1@f1O2O3ei2P2Ha!t8$Pi2Q1!s1%Qi2R4RCa!/\4$Ro").
Qed.

Lemma mem_inv_munch {RCa1 : RunCtx}  : forall W m m', mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m -> munch W m m' ->
  (forall a, 0x10000 <= a < 0x22000 -> outside W a) ->
  Forall (wv_out m) W ->  (* a worker (A1) route (A): the bytes written off the image were writable *)
  mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m'.
Proof.
  intros W m m' MI MU HW HV a b Hab. pose proof (bv_unsigned_in_range 64 a) as Ra.
  destruct (Z_lt_le_dec (bv_unsigned a) 0x95000) as [L2|L2];
    [destruct (Z_lt_le_dec (bv_unsigned a) 0x10000) as [L1|L1]|].
  2: { rewrite run_ro_addr_img by lia. rewrite p_ro_addr.
       destruct ((65536 <=? bv_unsigned a) && (bv_unsigned a <? 139264))%bool eqn:E; [|reflexivity].
       apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
       rewrite (MU a (HW (bv_unsigned a) ltac:(lia))) in Hab. pose proof (MI a b Hab) as X.
       rewrite run_ro_addr_img, p_ro_addr in X by lia.
       rewrite <- X. symmetry. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
  all: destruct (outside_or_in W (bv_unsigned a)) as [O|(iv & IN & R)];
         [rewrite (MU a O) in Hab; exact (MI a b Hab)|].
  all: pose proof (proj1 (Forall_forall _ _) HV iv IN (bv_unsigned a) R ltac:(lia)) as WV;
       unfold wa in WV; rewrite Z_to_bv_bv_unsigned in WV;
       destruct (m a) as [b0|] eqn:E; [exact (MI a b0 E) | exact (wview_not_ro _ _ _ WV E)].
Qed.

(* [comment removed for export] *)
Lemma rz_kept {RCa1 : RunCtx}  : forall (R R' : bvmap 5 word) pc M mo T,
  (forall k, In k kept_regs -> reg_get R' (Z_to_bv 5 k) = reg_get R (Z_to_bv 5 k)) ->
  (let g := fun k : Z => reg_get R (Z_to_bv 5 k) in let g' := fun k : Z => reg_get R' (Z_to_bv 5 k) in
   realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (MS (mkR (g 1) (g 2) (g 3) (g 4) (g' 5) (g' 6) (g' 7) (g 8) (g 9) (g' 10) (g' 11) (g' 12) (g' 13) (g' 14) (g' 15)
                                   (g' 16) (g' 17) (g 18) (g 19) (g 20) (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) (g 27)
                                   (g' 28) (g' 29) (g' 30) (g' 31))
                              bvmap_empty pc fc0 None M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) T) ->
  realizes (run_segments psegs rc_inp rc_sp rc_mb) (mkCfg (OP.mkst (fx := OP.fx0) R' pc M (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))) mo) T.
Proof.
  intros R R' pc M mo T KEPT H. apply rz_mkR. unfold mkR_of. cbv zeta in H.
  rewrite (KEPT 1 ltac:(cbn; tauto)), (KEPT 2 ltac:(cbn; tauto)), (KEPT 3 ltac:(cbn; tauto)), (KEPT 4 ltac:(cbn; tauto)),
          (KEPT 8 ltac:(cbn; tauto)), (KEPT 9 ltac:(cbn; tauto)), (KEPT 18 ltac:(cbn; tauto)), (KEPT 19 ltac:(cbn; tauto)),
          (KEPT 20 ltac:(cbn; tauto)), (KEPT 21 ltac:(cbn; tauto)), (KEPT 22 ltac:(cbn; tauto)), (KEPT 23 ltac:(cbn; tauto)),
          (KEPT 24 ltac:(cbn; tauto)), (KEPT 25 ltac:(cbn; tauto)), (KEPT 26 ltac:(cbn; tauto)), (KEPT 27 ltac:(cbn; tauto)).
  exact H.
Qed.
