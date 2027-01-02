(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RF_am_H.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free MallocTree MallocModel_B F_ntf_B MallocKit_B MallocKit_B3 F_am_A F_am_K F_am_C F_am_F F_am_G F_am_H.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require KStepLite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B3 RF_mm_syscalls RF_ntf_A RF_am_A RF_am_K RF_am_C RF_am_F RF_am_G.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RF_am_H () := KReplay.lz_vm "#$v~C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t5x;!t5-I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!v}h4Spec!w&&6mstate00I!vT?!sD?Z00!xdi7!t`%P:R!s/%Rep5rmrep!v625Logic2eq!tGk!v-/Gc_avail_meta_area_count!t8u3ctx!zi>Z01!x\u8brk!x^&!uGu5c_brkK!u'~3C56Stdlib6ZArith6BinInt1Z2l!whv4concK!}K;4prod01!ta<3add!xN@2!sa=pow!{[83and!|}~;rregions_wf!t3|9!~2$_ctx!t1|=!t1%globals!vM~!t5$area!t3}<!uB&roup!t4~!t4%shadow!t4i3Lib4Exec3evt!sym5Image5psegsI!#<p9?!s<2>Riscv!sE+=machine_!#5ao3Lib6MState2MS!ugnFrame3mkRC!#A2?7Z_to_bv!#3z?3!yX|:RSSP_GUARD!t2|6RMLOCKK!#A^B2!tPi6Common8PropExec7seg_rom!|-nStep8rw_cel!#4W}4RCTX!t+|?rctx_head!u=o3Lib3Arr6u64arr!x@j!u'%9!u2+7actives!t,z6usage!v0r5u8!v/}:unmap_seq!v2{8bounces!t-{>ctx_tail!zL&!#A~66eq_ind!#Cb<list02I!#7klCells4cell00K!s}x1!vnz2wz!#4G|rsec!t+i!#I/-;c_init_done!t+u8c_secret!x6y2!u$u>c_mmap!#R$$e!#3Az2pw!u1u@c_free!#T=$head!t1u<!#UI-!t,uB!#VP/!#VKyBc!#WW%!sK$shift!wRx!#Xd+!wRy!t10tail!wV~!wV$areas!#8VA1!~Gy4!}>{b8!vTu5c_seq!v#y5!wF<3nat!#ed-!sE7!#;>z5zeros!#ZB<subC!v,l8StepFast;sf_evt_stepK!#ibC1!#Oy@D!#Oy%_obligation_1K!#i,?5Instr5instr06!sRHmsize04!|S=bool0!tFB!#jM&4tree02!sSO1!#OvC!sH3!#gh+1C!#VAX:fetch_wordI!unA0!v6B2!tPZ8is_ecallI!#c#@0I!x^M0!#o9ADecodeC:d!s-$_any!{hv?sf_install_load!{IA6bv_add!#qBH4sextI!#8;@0!t>A:bv_extract!#Y_=N!yoM6BvBase@le_bytes_to!ym$K!y,Y>!#]r&result01!xmA3Sem4core00K!sOJ1!w2I9bv!#PW$t!y:zload8_direc!#@zu5oconc!u1v=sf_addr_ztobv!#9U;6of_nat!#Qt78eq_trans!ziA;bv_unsigne!#C0i!#^O29b_addsex!xRn4StepD!u-'_!#:`&add!wSv7sf_refl!#;ZM5!sRG;branch_cond02C!#3x;negb!|]I6bv_eq!#?Xv8sf_cong!~6B3Sem2w0!tOv<sf_!vN&pc!{W<ind_r!{,y6!yu$i!|\A9bv_!|Z&!vFD5alu64!ykHaluop!#FBk!uO28alu!uQ$!{FN8!yy~T!|JT!#|M=eqb!yC83not!s\<7eqb_neq!sG<>pow_pos_nonneg!$#W=e!#}874True00!s^<:pow!t&&I4!sJ&9micromega:ZM!s1';!s_%!wG$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3P!#I{$!u>L!sR76VarMap1t02I!sD?!vN75Tauto8GFormula08I!uLC7!sQ'0C!su;5eKin!#Iy=uni!t\?4kind!u`8!t|34K!t|L1!wL>5PExpr03!sIE2!sIE1!tbD3Op205!spE7K!v`A!v@G7!t\I!v<F4!x]<8B!t<&!sH6!{--CZ!sT$Checker_sound!sXA=!sX0!sR6!{B&4f!z,5!#4#$5Fals!$$[v<!#Bj'lit!wNF5!wNI3!~=@!#;Wy5!#Dwq4StepF!#F'6!#@:z7!#=i%!#=hM:!#;m77f_equal!#uv;sym!#:d;9add_asso!#M8m4Exec8ev!#qmn3Lib7RelSpec;!#Gh$_refl!$D@8or!|Mo5ITree4impl!#y>mNodes4nod!~Ip!s}%7at_nodeI:!uzq3Exc3exc!$KFj3Lib6!#\z$7brk_ans!x#u5enodeK!x$x!#H2m!u~'dec_brk!u|upos!#U4i!#YP%6F_am_H!x$$r!$0Hq!t&/me!$6gm7Ceiling=!sD%c!s4%!w4s:impl_!z7$!u1nSysStep9evt!#gX$!#5:sresp!s{tnret!#k~73and!#>_j3!#@v+5MSsvc!#goItget!#l#Y>ms_svc_pending!#VLD7reg_!t>]7ms_regsK!#Qe<1!#9@r4areg!#5;s<!#5;%_Some!#j>J5!xK$=SyscallEffect!yTp!tj%8zeros_of!t$t=brk_new_page!$KyK!um%7MemCopy!$_g-!#Mw13nat!#?1t4eff!$:Fm!#>+2!#plK3Run<apply_writes!s_O;!s_%!#~F$!t?Uunmap!$CBnMem2wa!#8ht?!t~%mem!ub&!t0t>!t0,n!#ISo!#7b%;lit_add_lit!u4u:mkR_set_a0!t'vnret_MSsvc!|>}2C;!t%g!$B`&7R!#BF$<With!#AP%08BRKNODES9r!#Ca$g!$^x~mmap_entry!#RhM3!x,m!#iR':sf!#w3$MR!t+v7sf_btgt".
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma ram_disp_untried : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkUntried ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 4095) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25154) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25118) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until st. intros MR CNT BRK.
  pose proof MR as (WF & (C1 & _ & _ & _ & _ & C6) & _). unfold rctx_head_cells in C1. rewrite CNT in C1.
  unfold ctx_tail_cells, brk_word in C6. rewrite BRK in C6.
  unfold pw in C1. cbn [oconc] in C1. unfold wz in C1, C6.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (388560 + 912) with 389472 in C6.

  st1. st1. rewrite bv_eqb_refl. cbn [negb]. cbv iota.

  st1. st1. st1.
  change (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 (-1))) with false. cbv iota.
  st1. rewrite bv_eqb_refl. cbv iota.
  st1. st1. st1.
  apply evt_done. reflexivity.
Qed.

Lemma ram_disp_live : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) F fc
    (m : word -> option byte) (st : mstate) (rid : N) (off : Z),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> c_brk (ctx st) = BrkLive rid off ->
  0 < conc st (rid, off) -> conc st (rid, off) + 4096 < 2^64 ->
  evt psegs (fun ms' => ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (conc st (rid, off) + 4096))
                                   (Z_to_bv 64 (conc st (rid, off) + 4096)) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (Z_to_bv 64 0x2513c) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25118) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1z (kr_t_RF_am_H ()) [] "#%qop%1p%2p%3p%4p%5p%6p%7p'2g0000p,4CE__O1g001W!s4/38S10g003[S11g0049S12Q!s%1g004^S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%sg005CQ!tk$5oS1;!tb$!tZ&<O1S1=Q1:O2Q10Q11Q!t^%>O1S1?!sc%6TS1@!sD'5!s^%AO1pB1000S1Bg0076g008QS1Cg008oS1Dg009MS1E!vI&p,4RN__f2f3O4g00:lS1FQ!sM$;FS1Gg00=0S1Hf!tf$g00>FS1IO3Q1Fg00>dS1Jg00@AS1KQ1Hf4!sL&AYS1Lf3f2O2O3g00C6S1MQ1Ig00CRS1Nf5g00DiS1OQ1CQ1Df4f3O4O2O2Q1Mg00EIS1PQ1Nf6Q!sI+5f4O4O2g00EfS1QQ!x<4Q18O1!s$/S1R!sV$FDQ!sV&!v|&S!s6$!xJ$TO2S1UO2f4Q!v347f8!v3$FaS1Vg00G<S!yz+f8O2Q!s<$HaS1X!sY'8f9O3!s>%JDS1Y!s>'9!sT'KkS1Z!sT6MPS1[!s7$2g00O6S1\!s4%!s$'g00P\S1]g00QoS1^g00SES1_Q1FQ1_f0g00TLS1`g00U`S1af>fYfXfWfVfUfTg00W4S1bQ19Q1RO2S1cQ!s4&!w-$:!w-,9f8O4O2!sM$O2S1dQ1d!sR%g00WZS1e!vf%2S1ffPfOfNfMfL!st'!w-%;Q!{5&!s++!w@&gO1S1h!s2%i!s,%jO1S1kO2S1l!t5+X8O2S1m!s6+Y\O2S1nfJfIfHfGfFfEfDfCfBfAf@f?OOf=!tO1!tR+!tX+2!s/-!tg/!~T$oO1S1p!yL'q!s,%rO1S1sO1S1tO1S1uO1S1vO1S1w!yy+2S1xf<g00[<S1yQ1:O1S1zf;g00[^S1{Q1^O1O7O3i203ms'pB0120Q1`Q1af=!we,fSQ1cfRfQ!vo,fKfJQ1mQ1n!uj9f>OOf<!ul4!wC/t!uG'|!u#/}f;Q1zf:Q!tm-f0Q!{@,:!zj$Q!{;,;f<!ze$Q!{6,<!sJ&Z!sJ5[!s2$2Q1\!s/%!s$'!sz1<f=!sz3=!sz3!sJ,[!s2$!sz$!s/$!sx']Q1^Q!{j,!vw&Bf]f\f[fZfYfXQ!{P2>!{P,=f<!{P0~Q1~Q1ffTfS!wR%Q1l!wI&!wY+!wS1OOfAQ1xf@Q1zf?!vp/!xX0A!t],fWQ1c!xc'!x`,!t5&!t38fBOOf@Q1}f?Q1zf>!x#3!vr+>f?!#3U&]<S20Q1^f@g00^TS21g00`2S22!sS'?O2O4!sS%a[S23!sS$Q1PQ21Q!#6\2<O1S24!yd&25!y^$26g00c0S27f?O1!sq$Q!slA;!z\-!~m%28O1S29!z\+1S2:!t'%;g00dOS2<!t'+g00emS2=!t0?i!sp,O2S2>g00gAS2?!tp-=!tpB;Q!#4M$!sp1@g00hcS2A!sp&!vz&!u_?29O1S2B!sp3Cg00jCS2D!sp%!|'0!{p+A!{p3@fA!{p+@!sE%\!s/%!{pAFfaf`f_f^f]f\!{p3B!{p,Af@!{p/2EQ2EQ1f!#4O+!{p,!#4S3!zk%OOfEQ1xfDQ1zfC!{p<E!t],f[Q1c!{{'!{x,!t5&!t38fFOOfDQ1}fCQ1zfB!t511000f0!wb&BQ21Q!{T,A!{T&!za&CQ26Q27fB!zx1CQ2;Q2<!s=-=!s=&>Q2?!s=6@Q2A!s=&!tE%CQ2CQ2D!s:%!xK/!t/%D!tF&C!tF1D!tF&C!t/1D!tF&!s=5!tF$C!tF-D!tF&C!tF,!yi1E!yi3DfE!yi+D!sE%\!s/%!yiAJfefdfcfbfaf`!yi3F!yi,EfD!yi0FQ2FQ1f!#7?-!yi'!#5d3!xd%OOfIQ1xfHQ1zfG!yi<I!t],f_Q1c!yt'!yq,!t5&!t38fJOOfHQ1}fGQ1zfF!yi9!wl$F!x'&E!x'1G!x'&F!wl1G!x'&!s=5!x'$F!x'-G!x'&F!x'1!t,%H!t,&G!sn1H!t,&!s=5!t,$G!t,-H!t,&G!t,'!y01I!y03HfI!y0+H!sE%\!s/%!y0ANfifhfgfffefd!y03J!y0,IfH!y00GQ2GQ1f!#4W-!y0'!~|4!x'%OOfMQ1xfLQ1zfK!y0<M!t],fcQ1!y;+!y8,!t5&!t38fNOOfLQ1}fKQ1zfJ!y0>J!wj&I!wS1K!wj&J!s=4!wj$J!wj-K!wj&J!wj/!sU%L!sl&K!sl1L!sl&K!sl-L!sl&!s:$!xV3M!xV3LfM!xV+L!sE%\!s/%!xVARfmflfkfjfifh!xV3N!xV,MfL!xV0HQ2HQ1f!#3D-!xV'!}i4!wQ%OOfQQ1xfPQ1zfO!xV<Q!t],fgQ1c!xa'!x^,!t5&!t38fROOfPQ1}fOQ1zfN!xV9!w:$N!wQ&M!wQ1O!wQ&N!wQ-O!wQ&N!wQ,!sS%P!sS&O!sS-P!sS&O!s~'!w|,Q!w|3PfQ!w|+P!sE%\!s/%!w|AVfqfpfofnfmfl!w|3R!w|,QfP!w|0IQ2IQ1f!~8/!w|'!|]4!vw%OOfUQ1xfTQ1zfS!w|<U!t],fkQ1c!x/'!x+,!t5&!t38fVOOfTQ1}fSQ1zfR!w|>R!w8&Q!w8-S!w8&R!w85T!w83SfT!w8+S!sE%\!s/%!s$%g00kiS2JQ1DQ1GQ1HfTO1O1Q1D!t;&VQ21g00lES2Kg00leS2Lg00n<S2Mg00oSS2Ng010mS2O!tC&g012KS2PQ1HfUO1O1S2Qg013iS2R!s:+O3!t6$2KQ2Lg015DS2SQ2NQ2Q!s>,Q!s9$g016[S2T!sa,!sG-Mg018<S2UfUg019VS2V!sN,2!sN-Q!sI&;9S2W!sI;Ng01<XS2X!t:9Q2Nf0!s83g01>=S2Y!sY;!tE%?bS2Z!thAAES2[!sIABhS2\!sI0g01DMS2]Q2L!vr$!s$74i211z!z~$1fBQ1IfPO6!xM&UQ2!uD0Q!x4+Q!x/%!x}$S2^Q!x&%!s5$!x&/!wj%Q2^!s95T!sW,!v13TQ!wn%T!ua8TQ!wi%!sD7NQ!wd%!s~7NQ1I!s94!w`%!tU<Z!tU@[!sD@\!sD2!wLAQ2JQ1JQ!#bK$!x/$Q1J!wM&W!~1$K!{r%DmS2_g01FDS2`g01G^S2aQ1HfV!u;'S2b!sT+I6g01JMS2cQ!s%4g01JlS2d!s^'!sd'eg01KKQ2e!#O>$f!vb1JQ1Df0Q1Ig01LhQ1UQ1Q!#^u&2gQ1NfX!#6q+1f0O4O2i221xi233ridi243offn0112200030000201231!#T7$!vH24i251b!z^$5f2Q1LfTfSO2!zd-V!v=+Q2_Q2`Q!v-%!|}4!u?2NfU!tw,TfSO4O2!tN7g01MES2h!#9r7[fvfuftfsfrfq!#9r2W!t-,VfUO4O2S2i!#9u'jQ2jQ1f!#?Y+Q!#a]&!#^36!#`y1;!s/1;!#Wp%k!x0%l!x=/m!xN1!s$$2S2n!t::!tC-!sa%S2oO1S2p!sg/S2qO2S2r!#:r-!#:l-OOfZQ1xfYQ1zfX!#;o6afZ!vW,fpQ1c!#;y+!#A#'2nQ2r!t09f[OOfYQ1}fXQ1zfW!t2'g01NdS2sQ1>!uQ$!vY/!#Wp3!vk9!v%22Q1gO1S2t!uo%u!u|/vO!vx2S2w!s95xg01OGS2yQ1>Q2xO2O3S2zg01P:S2{g01PfS2|g01QRS2}Q2sQ1=Q1QQ24O1S2~Q2y!s7'wO1!sd$30!sL,1;Q1o!t7$31!sQ-v!sQ%!sN$1Q2tO1S32!s@$uO1S33Q2yQ32Q33!sw%4O5S35!sv$4O1S36Q1`g01R2S37Q1:Q!s+@g01R_!#gJ$38g01SLS39Q1:f[O2S3:Q38O4Q!s8%iO2S3;!s8/pO2S3<!su'8!s<&cO2!sK$S3=!sP+tO2S3>!tM1!sV&Q2r!sW+?!sU&mO2S3@!t#3_O2S3A!sQ&BO4O4S3C!sB&ZO2S3D!u\7!sd'g!t4+E!s8&oO2S3F!sN3a!sN+G!u5+rO2S3H!s~9e!sV+I!s8&kO2S3J!sN3]O2S3K!sQ&LO4S3MO4O4Q1z!wh=!sb'h!t2+N!vS&1cO2S3O!sO3b!sO+P!u3+sO2S3Q!t#9f!sV+R!s8&lO2S3S!sN3^O2S3T!sQ&UO4S3V!t-+uO2S3W!u5>Q2n!t5+X!u6'!#4p$IO2S3YO2S3Z!tA3`O2S3[!s]&\!t<+qO2S3]!uD9d!t5+^!s8&jO2S3_!sN3\O2S3`!sQ&aO4!ya%bO4S3cfY!#qk6!#nk'S3dO2S3e!#4j1O7S3fg01SnS3gQ1@Q1?O1S3h!t?$?Q2zO2S3iO2Q1FQ3hg01THS3jQ1^Q1}O2Q3iO3dQ3gg01UJS3kg01UjS3!wR$m!sZ$kg01VJS3nQ2zO1Q3l!sW%Q1@g01WJS3og01WjS3pQ1DO2S3qO1S3rQ39Q3qQ1OQ!s?$Q35Q36O4O2S3s!t\&rg01XVS3t!t$&sO3dg01YGS3u!to$!uX%fWg01ZjS3vQ19Q2rg01[OS3wQ32Q19Q34O3O3S3xQ2cQ2eO1S3yg01\:S3zQ1AO1g01\ZQ19g01]C!s-&af0O1O4i262bspB0126S3{Q3Y!#4G$^aS3|Q!uP$_iS3}Q1BO2S3~!uE$}Q1Bg01`RS40g01a;S41Q1=!xV$0f0!|b=!s+%aQ3_!#4y%]Q3^O4S42Q!{+,!#47&nO2S43Q3\!y9$44Q3!sn2NQ3<Q!|{%QQ3V!sM%5!~3C!#6D$S46Q3OQ!#5}$!#5s'EQ3@Q3BO4S47O4S4!zs'vO2S49!sq1XQ3FQ!#4V$HQ!#3V$O4O5fZQ!wm%1}!{3&36O2S4:O3fYQ1zO5fXO4O2!w9$2Q3|Q1_Q3fO2S4;g01akS4<!#F<$!#m\4!#?414=!#By+!t9%!#K/2V!sN%>!#K/%!#Fj$3!#HE-S!s`&4>!s<7!#K5$!s]%!#Hz/!sE$g01cNS4?fV!#K@%!sO'!sQ5Q!sL%W!sLB!#KM$!t>63YO1S4@!sV4Y!tn?!tC&Z!tiH[!sLH\!sL4!#Kf>Q!#J^6!s%o3y!y#/!s$WS4AQ3YQ3xf1!#5%$!uE$Q39Q2LQ4@!#Wu$1dfS4BQ3x!#H182o!sz3CQ1PQ4=g01fGS4DQ4AO1!so$fgS4E!|M$x!#Ij'g01gES4F!#52$O2S4G!#B>$2!sI+Q2q!s9&g01goS4HQ2rQ32Q34O3g01iOS4I!sK+6!u@$DQ4CO2O5O:g01k3S4JQ4;O1O;Q!#K[6!#324!#4B6Q1!}_$K!#4C'L!#4C3!#3n'!sV%l!#;]&4M!#=#&jO2S4N!#4g1!#4d+48Q!#3q44N!#3q3!#JI@S4OQ3cfYQ!#;u3Q!#I\;!#Ik7;!s24!s8'25O1S4P!xf/QO1!s$AS4RQ!#IG$4RO2O3S4Sg01lNS4Tg01m:!#Hn%!#I4-!s{$!#Ha&=Q1I!sA-PO1S4U!#I#,1hO1S4VQ4UQ2yQ!s/$!t5%WO4S4XQ36!x[$!v7$k!#;0$mlS4Yg01nJS4ZQ19!{u$YO3S4[O1S4\!#?y6!#Pk-;Q1r!u_7]O2S4^!sd4!s%+uO1S4_O1S4`!s[,aO2S4bn010!s#$20000S4c!#A$3Q3gQ!#@p'4SO2S4d!#@p&Q!#@k$3eO2Q4dO3dQ!#@V&Q3nQ4S!#@Q-!#@44!vC$O4O2S4e!#@4&Q3t!s^%4e!#@/$o7S4f!zY$|!|V$!|N'!#<l-!{-83Z!{-2S4gO4S4hfZf0!{352i271y!{8$7!ww%Q4YQ!wm'g020SS4iO3O1!#<c%3eQ3wQ4VQ19Q4WO3O3!s?,4:O3!vx-101Q4cg0218S4jQ4\Q3dQ4]Q4aQ36!yQ$W!#3N&!x9$k!s4'aO2O9O4g022XS4lQ3kQ2}!tl$]!#3^F!s+0LQ3J!#AA%HQ3IO4S4m!vU-?Q4K!vO$O4S4nQ3!sv1!#3Y'!#5}'!#\50WfV!x7%o!#Y4%O2S4p!#A&'47!#LrF!#C0$S4qQ3OQ3^O4!#5l,NQ!#B~%S4rO4S4s!#Ae%wO2S4t!xj34p!#5J1O4f[Q1xfZQ1zfY!#4r6uQ1`Q4hfZ!xk+f0O1Q4^Q!|33!#5_:5!#8<%!#5e&4b!#5eK!#5V1!#XCB2:O1S4!#X%,S4!#W{44x!s95y!#5h&y!#4Y$zQ2{Q2|Q!#Wz-1oO1S4{!#5Q,x!#Wz%4|!sL&!#Wm-4w!#62+!#We$4vO1S4}!#We%4}!sb%~O5S50!#5l&!wu/CQ!#U$2E!z'1NfV!z$,UfT!#zD$S51O2!~A2!yx$bO4!#OD7!#5S+O2S52!#OA453!#5B0zO2S54!#5B14bO2Q54!#5B3z!#5B@!uq$!|1$55!#5B/zO1Q55!s^$!#NF0!#3T%2rQ!#N<'4~O3O3S56Q3yQ3{Q51!vM$|Q!#MC,Q40Q!#M9'4|f0Q4h!#JI,4bQ!#J>@53O2S57Q!#J9:!zW2!s;-!#c[-!z1+5!$LF,S59!#Fi&b!#fq55!sI$:!#Ff0Q3yQ51Q56f0!#Dc45:O2O2Q4BQ56!#D^2!tG1;Q1PQ59Q4D!#FG$2Q!#DJ$56!#5$+4G!zk%!#D:0!s9&!#D5'4~O3Q!#D0$!sA$!#D0&5;!#D0$Q4JQ57O1O;Q4lQ1:g0236S5<Q4ig024SS5=Q32!|<,1;!s%<28!vo7>O1S5?!|l&5?!|l$5@O2S5AO2!|D$FQ1:f0Q1f!#4G&S5B!t[%!#7e,IQ5A!uP$5B!u8$!#EG$!v+-F!#;@$O2S5C!sR'4I!s_+6g025;S5Dg025cS5EQ4i!zh,5@!zh%Fg026OS5G!sD$2!s>%6!tq%Q5FQ1fQ1:eO3!#69&u!#9l0!#T77!~y-2iO2S5HO2!#8=/S5I!~i%4gO4fZQ52!#7Y1!#7/9;!{G@!s%45>!w]/J!wp5K!s95L!#7#%5L!w~%Mg027nS5NQ5E!#g},kO1S5O!#6c+!sq$!#Eo8!tG$2O3Q5@O4S5P!#6`5!#JY$!v3/S5QfZ!#D^6;Q4_O1S5R!u%,SO2S5T!#;;3!#6%/5MO2S5U!#6%15!yu$U!#6%25M!#6%AP!#6%'V!#6%-!s^$5VO3dg028ZS5W!xw$!#DH3!uq0!#@q0!#>r$0O2S5X!#@{%!#@x36!yx04oO2S5YO2!#@Z/S5Z!#M^/sQ!#?j43Z!#[w25[O4f[Q5T!#?m42i281t!}d$8!{~%f0O!#?7'uQ!wv$!wL4!#MvH!#7R6!sA3!s/+5O1S5\!xj']!zz/^!{53!s$3S5_!{E'_!{E%`Q4Tg02:6S5a!zz&!#?@-!sy$!{=,!{X0]!sA,4V!uY$qO1S5b!#N'%5b!t0%cO4S5d!{[&!vD$!#CE%ZQ19Q5HQ1fO3S5eQ!#M65;Q!{N/fO2S5g!#L~15h!{_B`O2S5i!{_3TO2Q5i!{_4`!{_Bd!{_+j!{_0`O1Q5jO3dQ!#Ly7!zC&nQ3`Q!zW'5[O4S5kf[f0!z+6!#LU/5e!#>Z%5T!#L@+5c!#L@,5T!#L@65hQ4jQ5eQ5SQ4]Q5f!#L;%5cQ!#L0'5f!#L0$Q4lQ1DQ2iQ1D!v/%g02:hS5lf0!#9a%1fO2O2!v>$!$-j$!sQ$DQ1V!v`&5lf1f0!sI&g02;ES5!v|$1Df2f1O3O1S5n!$6?$Q!s@+1f0O3O1!sj,2f1!t5+1!xR$oQ5n!sF,3f2!sF0g02;^!tH%f0n20!u{'1!y8$000!vk%!#A{$S5p!u,&5opB1!s>$1!s>$qf0Q4oQ2gg02<?Q1SQ1TO2S5rQ1MQ1IQ1SO2g02<gS5s!s6$TO2!sA'UO2S5t!t]%!u''uQ!sN&SO2S5vg02=CS5wg02=_!t+%f1!vh$000i292Ha!tp$9S5xQ5vQ5w!sf'UO2!t$+!sF$y!wp$Kg02>CS5zg02>og02?[Q1Dg02@DS5{!sI$cQ2d!#_S$2@m!sC%AV!uu$!$e=&Q!sP&dO2O3!w{$B7O2Q2]Q5zO1O3Q3z!s0$g02Bc!wt$O2S5|g02CAS5}Q1D!sB$C_S5~g02DCS60!s;'DnS61g02EMS62Q62g02EmS63g02FMS64Q!sQ&Q61Q!sG$Q!sB$G1S65!t{%G\!s-%H?!u'$3O2S66g02HbS67!s9$RO2!u+$IES68g02I!{+$!sC&SO2Q19O3S6!#TQ$JOS6:O7S6;Q1yQ62!tt$JoS6<!tY7Q!tp9Q!tk$Q!tV$KSS6=g02L:!s9$9!tG'!$1D&O3O4Q6:O7O6O8g02L]!sx,!uC$>g02M?f0f2Q3g!#V;$!#3^%kg02N1f0!{R$2}!#<B$N]!t,$I!|Z$4S6?i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!z#$=!sr$MQ1Pf0!vg$!{,%6@!}N'Q2g!vz$O<S6A!{B/!zF$=f0Q1Nf[!#O_+ZfYO4O2S6BfTO2i2>7__arith!tK$>i2?7__sat12!s7$?i2@!s7&3!s7$@O3i2A1H!s3$A!#3{%5H!z}$OYS6CQ2iQ5rQ5uQ5xQ!{l&!zg%!ze'Q5|Q!zT&Q5~!x,9!xk+!sH<!xf@!xP%IO2S6DQ68Q66!xR&S6E!ym-Q7S6F!t,VDg02Q[S6G!t#,!zGC!tT$9!z$'7O8O8Q6>Q6?!y+%!xx%!xo%!xg%S6H!s`$@!#4m$f1O2Q1V!#3u$!z-$1Mf!x|%!#4$,!xf+S6I!xi%Z!xi,Y!#Q^$S6J!$FO$!x`%!xU%!xJ&2!#Jt$3kQ5eQ3lO3S6KeQ6KQ!#^t$3l!#^tYBQ3@!#^t%>Q3EO!$$-&xO2S6L!#E0+4KQ3=O4O4S6MQ3T!#=00!#^{36J!$8s&6NO2S6OQ3IO4!#F%+46!#x@&S6P!#^yFS!#^y$6QQ3OQ3RO4!#Eg+4q!#zZ&S6RO4S6S!u9&yO2S6!tx13XQ6!#_a+4r!#^y%]Q1xf\Q1zf[!#^y4!vcFU!to'Q3Q!tl2!vY&!u[$S6UQ3K!vY1q!#[Q2Y!y,,XfW!y,%VO2S6WO2!u02!vSC!#d=$S6X!vS$!wG&6!vG$YQ!xK,!v8'3Z!#cV1O4S6Zf\!#A}$f0Q4^Q!#Do2f[Q1zfZ!#ab;!zJ=!v&6!y]5V!y]+[O2S6\!uw<!uG86\!uG4f\Q1x!u';0Q5kf[Q5g!#E$1!#KMK!s5/pO1O1S6]!#Jm=6^!#Jm%6^O2O3S6_Q4TQ!#Jh44{!sE%`!#R}3I!#Ja02BO1S6a!#Ja%6a!s]%bO4S6c!#Ja&kf[!#Ja0!#qY%6d!#S68!s/,s!u75eO2S6f!#qO9vO1S6g!sS,hO2S6i!#KG16j!#I53!#KG/6_O2S6k!#KG2gO2Q6k!#KG26_!#KG@!u|$!|a%l!#KG-!s^$6l!#KG56Zf\f!{L6!#K$0!vh+4i!#Jr+g!#K3+6b!#K3-g!#K366jQ4jQ6dQ5fQ6eQ6h!#K3%6b!#K0%6eO2!s1'h!#K;/4oQ!#K;&Q5lf0Q5C!#K-0!sM%1I!sM/Q6V!#K2'!sM&5pQ5qf0!}+$I!#>he!#=f'Q!#DPXQ6=Q6D!#D1,!#=,@!#Bn&I!uN$!#Bc&1IO3Q!#B^<\!#6l+[fZ!y1%mfVO2!#<q5!#=,$AQ5CQ6C!vA3!v>2g02RB!v=&!vE&!#@^XQ6G!u{,!sSE!#@Y/!vN;!#@<'Q1IO2Q5tO2f0!#?Z9!#Du%YO2Q6CQ4o!uk06HQ6If0Q6BfTfU!#@FA6d!#@F%neQ6n!#@Fb\Q43!#<a%WQ3NO4Q!#>%+!#<a$^!#:_$oQ3A!#9]BB!%66$6pO2S6qO2S6r!#=]'6R!sn%s!#<\B!#A}&O!#A}$!#:,'6XQ3]Q3=O4S6tO4S6u!#@-%zO2S6v!#:S3r!#=A/O4O4f^Q1xf]Q1zf\!#r,,6w!#x+'6x!#<M3!#C+36!$EJ06JO2S6yO2!t=2!#<B,SQ!#Au43Z!#<r1S6zO4S6{f]!#>f'6fQ!#862!#B<:5!#m['R`Q6WQ1c!#lR06N!#lR'6|!#lR26V!#YQ&cO2S6}!#>h$~Q!sP+6[Q6|!#ll%6[O2Q6~g02T<Q1RQ6V!zZ%!#l~06WO2Q!sp%Q4IQ6V!s3%6Q5DQ5E!tp&3S70g02Ub!u$'!#l`'70Q6[!#l`/6xQ!v:$6i!uy2!#kj<;!#<h32!#=$96!#<K'71!#=3372!s953!#?W%7!$S:$74g02W@!#kb+!#cC-!sf$!#cC+!sA01!#ku0Q!#e-$75!sI&75!#Tk$S76!#ku5!zY86O!zF66z!#Hk$!#c^3!#?=+O2S77!yt4!#?%/74O2S78!#?%16iO2Q78!#?%274!#?%@!uH$O!sx$9!#?%-!s^$79O3dQ!#k~@!#4?46QQ5X!#3v1!}<-uQ!#3'43Z!vL2S7:O4f^Q77!#3-3!#@:%8!{%'y!{%$Q6Nf0O!}5&Q5<Q4iQ!#w`/k!#w$%1k!yA%;O2S7<!}T11!#>{&5S7=!#w$57<!|W$7=!#w$&lO!#w$,5C!sG'!#vu$!s3$!|x'!#vk-7;O3O3S7>Q!#vf'!s9$!}++>Q1l!}+0!#9AOGQ3F!#7b$49Q46O4!w7-!#9A$I!w%%?Q3[!sa0!#9A5m!$2>+7@!#8X'6t!sh%A!#9;A!#:r'O!#:r16QQ3H!#:r&7B!#98%{O2S7C!y337@!yc2O4f_Q1xf^Q1zf]!#Le4S7!$,v0!za8!#;Y3Q1zQ!z4;!#ywE2!#569!s%/j!#4j-E!#4}4F!s95G!#58&G!zu%HQ!#yr15\O!$1T,!si$!#yo8!t?$2O3Q7;O4S7I!#4x/!#>M$7:O4S7Jf!$?A7!%Jh-7K!}M4!#4Q0HO2S7L!#4Q177O2Q7L!#4Q3H!#4QAI!#4Q'M!#4Q/HO1Q7M!#4QD!{O5!z_+5X!z_%!{B4!{?,7BQ!zR53Z!zR77K!zR5!#4\&!~3$!#xs,7DQ!w0$!vi4!z&C2!#<@/!#T?-S7N!yW5O!yW'O!yW%P!yW0!$G4-!sd$2O3Q!#TG$32!yU&!s/$!sc%QO4S7RQ36Q6w!x_1PO2S7S!x_3KO2Q7S!x_4P!x_BR!x_+T!x_0PO1Q7T!x_?!#4@-!x#8!#:83!#3S;!#9]1q!#7f,Q!#7f$UQ6q!$3^%7U!#62,p!#g7$7VO2S7W!sK9!#B}%qO!v{&2Q7WQ5G!t6$2!t0$Q4I!sq'O6g02W!#RT$!#7C%O1Q7V!#Ic&PQ1R!sm&S7Xg02XI!vf$XQ7Vg02Xe!#J1$Q1IO3O4O6O6O5g02YH!zG&!x;%1_Q6wO2O4OBOBi2B3sfEpB212BOB!s-%!#Uo%6WQ3YO3f0O6i2C2CF!sD$COB!#V7+1f!sF%!s@'!sh'OB!#M3%4O!w{$!$An7O7O3e!sN5!$Hs'2}!$C/9!sm74[g02Z`Q!$53%O6O!tS,!$y3D!$xb9mQ1n!$vh\`!$vkI!t5%!$vkO!uj$i2D2C!wA%Di2E2C1!s2$Ei2F3_H!tU%F!s+$Di2G3_H!{Q%G!#{{$!#{y'1012!v}&!sF$Ai2H3_H!#s5$H!sS+1!sS;I3_H!s3%I!sSEJ2_H!s2$J!sRC!s+$E!sLC!uBEK2W!u{%K!sR?2!sR$L3C!%%$%Li2M2C!sk%Mi2N3BRK!s3$Ni2O3CNT!s3$Oi2P2MR!s2$P!s+$4!s+$3i2Q2s!$2V$Qi2R1m!s1$Ri2S2fc!s2$Si2T1!tg%Ti2U2!#wE%Ui2V2t6!s2$Vi2W2t5!s2$Wi2X2t!t+%Xi2Y2t!xN%Yi2Z3s1!sc%Zi2[3s1!u+%[i2\2s9!s2$\i2]2s8!s2$]i2^2s!$%N$^i2_2s!t<%_i2`2s!t<%`i2a2s!t<%ai2b2a!sV%bi2c2a!sV%ci2d2a!sV%di2e2a!sV%ei2f2a!tl%fi2g2a!z5%gi2h2a!tw%hi2i2a!tv%ii2j2s!s>%ji2k2t!sV%ki2l2t!s>%li2m2t!sV%mi2n2tp!s2$ni2o2g!s2%oi2p2s!s2%pi2q<CEIL_RANGE__!xO$qo").
Qed.

Section BRKNODES.
Variables (x1 sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
          (m : word -> option byte).

Definition rbrk_regs (a0 : word) : _ :=
  mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Lemma ram_brk0_node :
  impl psegs (at_node psegs) (enode (NBrk 0) dec_brk0)
       (epost (fun r ms' => ms' = MS (rbrk_regs (Z_to_bv 64 r)) F (Z_to_bv 64 0x25158) fc None m (seg_rom psegs) /\ 0 <= r < 2^64))
       (MS (rbrk_regs (Z_to_bv 64 0)) F (Z_to_bv 64 0x25154) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  unfold rbrk_regs. apply impl_enode. step_ecall. split. { at_node_solve. }
  intros rsp r Hdec. apply dec_brk0_Some in Hdec. destruct Hdec as [-> Hr]. unfold eff0.
  rewrite nret_MSsvc, mkR_set_a0, apply_mem_none, lit_add_lit. replace (0x25154 + 4)%Z with 0x25158%Z by reflexivity.
  apply evt_done. split; [reflexivity| exact Hr].
Qed.

Lemma ram_brk_node_at (pc : Z) :
  (pc = 0x2513c \/ pc = 0x25178) -> forall cur req, req <> 0 ->
  impl psegs (at_node psegs) (enode (NBrk req) (dec_brk cur req))
       (epost (fun a ms' => ms' = MS (rbrk_regs (Z_to_bv 64 (brk_res cur req a))) F (Z_to_bv 64 (pc + 4)) fc None (brk_mem m cur req a) (seg_rom psegs)
                           /\ match a with BrkGrown => (req <= alloc_ceiling)%Z | BrkSame => True end))
       (MS (rbrk_regs (Z_to_bv 64 req)) F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1z (kr_t_RF_am_H ()) [] "#%33p%1p%2p%3p%4p'2g008oS10g0000p,4CE__O1g001W!s4-2\>S11g00:lS12Q10f1g00EfS13g0049S14Q14g005oS15Q!s%,4!s%$!s/+!s2+!s8&g004^S16O1O1S17O1!s$1S18!s959O3Q!tR&Q13!t$1!s%+!s^6:O3O2Q10Q10g02;E!sk&0g00>FO3O1Q11!s:&5Q!t4-5Q1:O3g02\XS1;g02]mS1<g00QoS1=g02_DS1>Q1=!vG$`\S1?g02b6S1@!s8$cQS1AQ1<Q1@g02dgS1Bf2!s@$f>S1C!w+&f3f2O3O4g02gWS1DQ1@!sW$0SES1Eg00FaS1F!ta$E!u&$TLS1Gg00U`S1Hp,2x1p,2spp,2gpp,2t!s'$0p,2t1p,2t2p,2s0p,2s1g00W4S1Ig003[S1J!va-4Q17O1S1K!vQ%L!s,%Mg02hmS1Nf5f4f1O3O2p,2a1p,2a!s0$3p,2a4p,2a5p,2a6Q1IQ1M!wd'5!xc15Q!x^%!s$02S1Op,2s!tu$3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$!uQ$3p,2t4p,2t5p,2t6OOp,1F!tR%g00EIS1Pf8!t\$!uS$QO2!u7$fcg00[<S1Rg0038S1SQ1MO1S1TO1S1Ug02jIS1Vp,1m!uo&4g00[^S1W!x\$O7O3Q1@p-!{t$2<gS1Xf4g02keS1Y!|L+O2g02=CS1Zi201an01120000!s'$O2i213ms'pB0121!s+$0O2Q1GQ!xDR!uf%f2O2S1[!weC!w2xf6O2S1\!vx$Q1Up,1mQ!vI,7f!|_'6!|l$g022XS1]!}H$9!s+$;!|4$=Q!|\&Q1?Q1@O1Q!|M'Q1Bf4O1Q!|C,5f4O3O4Q!|>'Q1EQ!|4,!vd\Q1Nf7f6!{QI!vjxQ1Pf2Q!zi-Q1UQ!zJ&!th%4Q!zE6Q1Xf6Q!z;0S1^Q1Z!z43!z,k4!v>~!v>?f0O2S1_!z&;i222pc!uU$2S1`g02mES1a!yv3!yh$3!yh04f3O3S1b!ycq6f5!yc~!yc9S1c!yf0!|t$!yg$S1d!yj3!to%4S1e!ym;5!ym1!yj4S1f!ym1!yk]3O2S1g!vI~!vI5h!vI/9O2S1i!yr9g02n`S1j!y^$!y6%>!s2$Bf4O1f0O3S1kg030<S1l!y[$2g006TS1m!#4{%!z%+!}~&g01SLS1nQ1@!{<%oO3S1pg00P\S1q!t7-!zGf9f8f2!zG~!zG9r!v|%!z44!t\%4S1s!z462Q1Xf8!#4{2t!z76u!z7'g031QS1vf3!#;N$wO3pB1000pB1120i233rsp!s3$3O2i243ms!zl%4Q!xq'9!xf7g01NdS1xQ1JQ1LO1S1yQ13!#Fc3!#@i4S1zg01OGQ1yQ1zO2O3S1{g01SnS1|Q1mQ1SQ1yO1S1}O1S1~Q1nQ1}Q1{O2S20O2S2!#Ej$~g01THS22!x}$iO2Q20O3dQ1|g01UJS23g01QRS24O2Q12Q!s6$VJQ1{O1Q24O3dS25g032fS26!zq,3O1g033AS27g01R2S28Q1TQ!s+@g01R_Q1TO1S29!t~$T!xW%2Q29O4!s8+a5!s83t2O2!sp'!s`,s7!sN&!sP-gp!sP,!sV43!t841!s~63s11!t#+!sS-x1!t%3!s_0Q1OO2S2:!t01s!t072s9!u05t0!u0>!v04a3!s~7t4!u/-O4S2;Q1U!w[=!s_,a!wK4s0!u/88!u/6!w9?4!u/4!x98t3!u/-S2<!sg,pO2S2=!u4As2!sd&S2>!wS'gO!xH80!sP+?!u9/1O2S2@!t-<!za54!u<8!wm'O4S2A!uC'B!~}%i!#5q$!#8h48S2CO3S2DQ!#8F&Q!#8A4!#<U%Q1oO3S2EQ!#8,9!ta&!xe/<Q!v]3!vB+!#8&&8f7!#8&$O2Q!v6$2@Q!u6,F!#7&9!s\%4S2G!#7&:7!#7&12H!#7&42I!#7&&Q1vQ27!u9R\!u%8J!w9Cf2O2!#810!#8&$Q26!wF'TO1S2KQ2:Q2:O3S2L!s?$TQ1gQ1gO3Q1|Q!sE$O2Q1|!z1'O4Q1FQ!sR,m!s+$Tg034X!s1$!#8F'!#W`$2MO1Q2BO3f0g020Si251xi261vn10112500021012600!tE$O2eS2N!xd&2Kg035CS2OQ2CO1!tw&P!tK%g036IS2Qg0373S2R!sI%!#:$$2MO1S2S!#Sn%2MO1O1g0382S2TO3S2UO2!t<'!uF$!sy,8NS2VQ2CQ!sJ02De!z{&2Eg039c!#@8-2f1f0O6S2W!#DD+!zs%lf2g03;AS2XQ1\g01DMS2Yg01WJS2Z!#9$$\:S2[Q1SQ1JQ!#V\%2\O1O2O1S2]g03<?S2^g03=YS2!t?$O2O1Q2YQ!sh$Q1TO2S2`O1S2aQ2Yg03?8S2b!sI-g03@0!sv%cO6O3Q1^!#;Q$!tn&@OS2d!#E7%7O2S2eO1O3!{,-100S2f!#PV$p-0f0!uV,4Q2X!sa&8O2S2gQ2]Q2^Q2_f9f8!tx%a!tX$!t`$!tN$S2hQ1t!tQ+4Q!tL+9O2S2iO1S2j!tO5k!~rq;f:!~r>l!~r:!s\%4S2m!~r;:!~r3n!~r6o!~r_2i!u%8p!#7,Dqf5O2S2rO3i274Hdec!~t$7f2!x@,3Q2XQ2e!x6,8f7!x69Q2HO2S2s!|P$hQ1t!wgtg03AdS2t!wm<u!wm=Q2tO4S2v!wn02n!w?+2rO3f0!uk&6!{,,:O2S2w!uu,;f:!{,;xQ1Xf;!x^3yQ1]Q1l!sx,<O2S2z!sx,=!s8%{!s{5S2|Q1l!veq?f>Q!v`>}!v`:!s]&4S2~!{P1Xf>!uh230!#;$_!vB$=O2S31!tp732!#;2C0!#;2$0123!wB$EQ1Gg01a;S33Q2S!t=$UQ2z!|uRz!t]84O5S35p,1Fg01ZjS36!w/$i!w8'QO2S37O3S38!t}'g03C?S39g03D8S3:g03E0!u:$2aO2S3;Q1mQ2Z!#kH$O2S3<Q2[Q2`O1S3=Q2{!sB+Q3=f0g00lES3>Q2`g00DiS3?Q!#<s&EiS3@f1O1Q1_O4Q2aO3S3Ai282p0i292loi2:1nn200112800012112912:S3BQ2ai2;1p!#=1$;00021!sM%S3CO2Q2]O2S3D!x~,!w1$!zkkf>O2S3E!w;8!#C%4mQ3<!sa$mQ2\O1!#@x$S3GQ2_f?f>O2!vS-Gf0Q3:!w7$3AO2S3H!uw&;!uw1Ip,1m!#?~-!sI%S3J!{i0!{V,S3Kf0O3i2<1m!s8$<Q1]g005C!z5%O2S3L!#W9S2z!#W%~!#W%23MQ3L!x4&3KQ1Gf0!w3$!z},Q39Q3:Q!ze%3<Q3=Q2_f>f=O2Q!yK$!yF5!yC+N!vX/i2=1b!vF$=!}^$TQ1d!s+$!tK,!vKT31p!#e<~!#e<4f0!v6,!uT-S3O!#42%!}h$!vH$O1S3P!zi'2Q1lf:Q2XQ3E!#8Z$f0!#9M73Q!|bn@O2S3R!|b8S!|b93Gf2Q!{q=T!#8\2@!#8\2U!#8\+!#cmZ?O2S3V!{l~!{l5W!v+3!{[4f1!{TDX!v;/!#B9%0Q3<!#4:+!xu%<!xu$R!#>Q%1nQ3<f0!#?L93Y!x}nB!#>D83Z!ut3!#6;-2Q!#6/:[!x{3B!x{3\!x{eA!#ei~!#ei43]!xx<!#<u-1Q3A!#<56!xz+^!xz8!xt/?!#DQ+!#<L$!x{+Q3?!sP%f1f0O4!y0;_Q1]Q3G!#:z'>Q2`Q!#>L&Q3@f2O!vc'!wS$`O4S3a!#>T%bO2S3cQ3G!yunF!yu:d!vq4!u$;4O1Q1g!#@I%O2S3!#q+1XfF!yy3f!yyeEO2S3!#pe~!#pe33h!v12f0!#;p0>1o!uL$>g02YHS3i!wje3g!wc8j!wcL3O1Q1[!wc-k!wc3E!wc3l!wceDO2S3m!wc~!wc5n!v14c!#>$-o!#_+&EQ3o!wMUm!wM8p!tBAq!w#%D!w#3rQ1|!tW$qO2f8O4O4!#4^+3b!#4<'sg03G!xF&aO2S3tO6!w_$7!s+$:!s+$9f1f0O2i2?1z!#8?'1!#52$?12?!sK$;f0O!#q0$lf9Q2XQ31!#4i&RQ3<O1!#4Z8u!#4Z$!tP%!#3z;!#?{3!#OP/7O3Q!#?E0!#=M3!|U1!|P%Q!|KhV!w|8v!t~C1Xf?!wz3w!{{_3E!{q~!{q5x!uW@S3y!{r-y!wY$F!sXBzO3Q30!zu'zO2f2!zu12a!zu+{g03H\S3|p,1mO1!zr'!#Ba$>01!#Eo&1f2O1pB2!x\$8g03J=S3}!$'^&S3~O6Q!#Ub13MO5S40g03KZS41!#Na~!#Na_Q2zOPS42O6!#YT%34!w#%!#`w=4!#`S$zQ2]Q3C!#\T344O2g03M7S45!suD!sm1cO=O6!#]7p>f=!#]7=46!#Km3!#]7$!s]&4S47!}#3=!}#248!#]7-43Q2|O2O3ef8f1O6i2@6HceilB!sJ$@!yy%!#5a$n2101000!#5\$0!s#$!sF%!#5X%3Q2dQ2gO1O3S49!#a0&j!#`Ts!#d;$NTS4:!vH<;!vH:;f:Q4:O4S4<!vH1Z!#`F/q!#_-7!|E1i!u5Q2!#?X74=O5S4>!t|$!#Vd-{!tl,!#\Gp;!vO:?!#7cC!v@+S4@f0!v;&<Q1]Q!#ZvVi!#7`~!#7`24A!#Zv+4@!#Zv8{!#;s3!#Z76!sd$!udUw!ud~!ud5Bp!#Z:1!uR-S4C!uU/!#?l2!uV%!sh%!#?1~!#?1&2w!zL8D!zLM!t~$A!#<V@4E!#=0+4!~$$2p!sXBF!t3$!#=0%4FO2Q2T!#=1${Q!#<q+Q38Q!#<?4i!y7U!#N/~!#N/2O5S4GQ!#=}S!tq~!tq2Q2iOPS4H!#=}'4=!#=}DIQ2XQ2iQ2]Q2a!#=}4JO2Q45!spD!sh1!#=xu:f9Q!#:V=K!#:V9!s]&4S4L!#:V=4IQ2j!#=e$4f0!#DP'0112=01020101f0!#DL%!#L\$!s+%!#=_$3O4O=O9f7f0O6i2A1H!s=$A!#LT'0f6Q1:O!#;X$0Q1:Q1`Q!$L_>!$LO9!$JQ2:!$JQ&4M!uo,!#X<1!$In6!$Gv/:O2S4N!~-9Q!$Gq/k!$6;&p!xJ;!$Dz%!t]/!$Dk1!$D<'Q!$D-2!$D#&!sE$!$Cx+:!z,81{Q!$BZ&Q!$BU$4NO!$BU&25Q!$A}1Q27Q!$8r%4N!{s>OO3S4P!$0u'!{%<F!u]3!$7F1!$6o4J!tKC!$6+<!$48+Q2OQ4OO!$43%4Q!tb$TQ2QQ2R!s?&!$3\1!sJ,VQ4O!sE14P!$3W+Q2WQ!$0m$!$/J=l!ul4!#9S0!$,i4p!w9ERf5O2S4S!#cg'2Q!$+=Fu!tZ4!$'+;4SO3f0Q2xQ!$&6+!$%Z?}!t&4!$$N0!$$;3!$#F%!xL?!#G>85!s^$!#~=$4NQ37O3S4T!tF+!#{nI3!zM4!#yd<4U!#EZ3!#wd-4U!#Cl+!tW/!#w&/!sd$!#Cl&4M!#Cl,UQ!#tq0!#ti'!#t?<!#ZM%!u3/!#r~0!#ZL7!sU/!#p@D!#of<!#nt%!su/!#nO0!#n<0!#lG%!sU/!#kj>!#j|+!#jC>!#iQ%!s{/!#7j0!#hm0!#fu%!sU,!#E;N!#f$%!t:/!#eW0!#eD0!#cL%!sU/!#b0-4V!#DN,V!sW$p!sWAWO3Q!#bN'4W!#bN+sQ!#b,>!#b$A!#aPP!tk,!#GE3!z&B!w0Pv!t;D!#`R/!#^d%!sV;S4X!w2-X!~U8!sX3Y!#^d-4Y!#^d+!#HY-!w9%!#^L?4TQ3}!#?T&S4ZO6Q40Q!#\=4!#86?[Q44!#Dz$!sTC!#[tM!#Zx%!z,-!#Zh1!#ZU1[!#ZU0!s@$!#ZKJ!#Z9H!#Y8%!t`/!#Y$>4R!#8h8!#X%%!#7%-!#X%H!#W7%!z5>!#W7-\!#8[3!#UI/\!#8[8!#UI<!#8[/\Q!#S:A\Q!#S:+!|sY!#RO%!udHQ!#RO+!|A=]!|s-]Q!#RO+!sX=^!#RO/^!#RO:4TQ!|G%GQ!#N_4!|G@_Q!#NC1!|G>!#NCK!#MG%!ze/!#M7?_!#M7l!s8$Af0O1n20!|{'211000!s'$!$y`H1!$ZX/2f1!$y`@g03OoS4`!#P_+4f3!$rS$O1!v%$!#Ml&f7!$x#9!sW%!$x#;3!$q8A!vm'!v5%!$w|$4`Q3`!tN/f5!tF,!{127ei2B2NZ!sf$Bi2C3req!s3$Ci2D3cur!s3$Di2E3H!$v\%Ei2F<CEIL_RANGE__!wf$F!sB$2o").
Qed.
End BRKNODES.

Lemma ram_bu_mid : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur < 2^64 -> cur mod 4096 = 0 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists a2' m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 0) a2' a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 0x25178) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 cur) (Z_to_bv 64 4095) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25158) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until cur. intros CR CAL TC MI.
  pose proof (munch_refl [(RCTX + 920, RCTX + 928)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (land_neg_aligned cur CR CAL) as AL.
  assert (AL' : Z.land 4095 (bv_unsigned (Z_to_bv 64 (0 + - cur))) = 0) by (rewrite Z.land_comm; exact AL).
  change (cur mod 4096 = 0) with (pgal cur) in CAL.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (388560 + 912) with 389472 in TC. change (388560 + 920) with 389480 in MU. change (388560 + 928) with 389488 in MU.

  st1. st1. rewrite ?AL, ?AL'. st1. st1.
  replace (0 + cur) with cur by lia.

  st1. st1. st1. st1.
  replace (8192 + cur) with (cur + 8192) by lia.
  apply evt_done. do 2 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. exact TC.
Qed.

Lemma ram_bu_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word) (q0 : byte) (q1 : list byte) F fc
    (m : word -> option byte) (cur : Z),
  0 < cur -> cur + 8192 < 2^64 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] ->
  evt psegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 0x2519c) sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192))
                                   (Z_to_bv 64 cur) (Z_to_bv 64 4096) (Z_to_bv 64 0) (Z_to_bv 64 50) (Z_to_bv 64 (-1)) (Z_to_bv 64 0) a6 (Z_to_bv 64 214)
                                   (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                F (Z_to_bv 64 rmmap_entry) fc None m (seg_rom psegs))
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 (cur + 8192)) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x2517c) fc None m (seg_rom psegs)).
Proof. ltac2:(KReplay.run1z (kr_t_RF_am_H ()) [] "#$]/p%1p%2p%3p%4p%5p'2g0000p,4CE__O1g001W!s4/38S10g003[S11g0049S12Q!s%1g004^S13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%l0Q11Q!t5':g01\:Q1:O1S1;g005CQ!t|$5oS1<!ts$!tk&=O1S1>Q19O2!sj'!tr$?O1S1@Q19g006TS1A!ss$pB1000S1Bg008oS1Cg00C6S1Dg00>FS1Ef0O2Q!s5$EIS1Ff1g00EfS1GQ!vC4!s%$!v%$HO1!s$'S1I!s,%JO2g00FDQ!sa&!t}$!s3$7O1O2!sD$]<g00QoS1Kf3Q1Fg00^TQ!t93<!s/-<!um+LO1S1M!tF,!s$$2g00lES1Ng00leS1Og01DmS1Pf7O1Q1NQ!s8$I6S1Qg01JMS1RQ!s%4g01Jl!t#1S1Sf6O2!sh'0n<S1Tg00W4S1UQ18f2O2O1g01DMS1VQ1OO1O3!s$$4g01MES1WQ1Kg00SES1Xg00:lS1YQ1Xf0g00TLS1Zg00U`S1[Q!sw$!u{-<!s%'!s5/!v;2<Q!zb%\!u'1]!s,%^O1S1_O1S1`O1S1a!vM,S1bfRfQfPfOfNfM!tJ-IO1S1cO2S1d!s<'Ff4Q1JO2O2S1e!s;%f4O2S1fQ!sK,EO2S1g!u;1!u2/!x+&hO1S1i!s2%jO1S1kO2S1l!s^%g00WZ!sQ%2S1mQ1gfG!sx4!uo+!sq$nO1S1o!uO/p!vg4!vj8!ss2!s%%!|a$q!tl%r!vo/s!s3,!t:/t!t::!tC/!sa6S1uO2S1vfFfEfDfCfBfAf@f?f>f=f<f;OOf7!v0'3QeO2S1wf6g00[<Q19O1S1xf5g00[^S1yQ1KO1O7O3i203ms'pB0120S1zQ1[f9!xR,fL!wt-Ff3!xA+{Q1{fKfJfIfHfGfFQ1pQ1tQ1v!tk9f:OOf6!zl=!vt+]!uo7|O2S1}f5Q1xf4Q!u4&g01NdS1~Q1?!sx$!{Q5!x$;!s;2!wD/=O1S20!tD$2!tQ/22!tf5!s$1S23g01OGS24Q1?Q23O2O3S25g01lNg01m:Q1~Q1>Q1GQ20O1S26Q24!s7'2O1O2O3!sI,1\O1!sF-1!sF-1Q!{#$27!vg'!{0$S28Q24Q27Q28!tI%9O4S2:!sK$4O1S2;Q1Zg01R2S2<Q19Q!s+@g01R_!yN%2=g01SLS2>Q19f:O2S2?Q2=O4Q!s8%GO2S2@!s8/LO2S2A!su'=!s<&BO2!sK$S2B!sP+PO2S2C!tM1!sV&Q1v!sW+D!sU&KO2S2E!t#3>O2S2F!sQ&GO4!t++9O2!uV7!t/+p!t/+H!s9'{O2S2I!t03@!sO+J!t'+NO2S2K!t$8fD!sV+L!s8&IO2S2M!sN3<O2S2N!sQ&OO4S2PO4O4S2QQ1x!wg=!se'F!t5+R!u6'dO2S2S!sO3A!sO+T!u6+OO2S2U!t#9E!sV+V!s8&JO2S2W!sN3=O2S2X!sQ&YO4S2ZO4S2[!sE&QO2S2\!wI@t!t8+]Q!w>5?!sD+^!u-+MO2S2_!u-9C!sV+`!s8&HO2S2a!sN3;O2S2b!sQ&cO4S2dO4!w@%ef6g01UJS2f!{m%mlS2gg01nJQ18Q1{Q1{O3S2hO1S2i!#7q6!#3q'^!#3$2jO2S2k!sZ:2Q1_O1S2lO1S2m!s[,nO2S2on010!s#$20000S2p!#5d1O7g01SnS2qQ1AQ1@O1S2r!ud$@Q25O2S2sO2Q1YQ2rg01THS2tQ1KQ1}O2Q2sO3dQ2qQ2fg01UjS2uO2S2v!sU$fg01VJS2wQ25O1Q2u!sR&1Ag01WJS2xg01WjS2yQ1CO2S2zO1S2{Q2>Q2zg00DiS2|Q!sD$Q2:Q2;O4O2S2}!t\&{g01XVS2~!t,&}O3dg01o7S30!wF%^aS31Q1XQ1Z!{x=!s+%cQ2a!#46%_Q2`O4Q!z<,DQ2AQ2^!xS$32Q2?!sa1!~_+eO2S33Q2TO4S34Q2UQ2Z!s[%5!}JC!#5Z$S36Q2SQ!#5;$!#51'RQ2EQ!#4K$S37!zE&RO2S38!sn1]Q33Q!#3m$KQ!~m%O4S39f7f0f6Q1xf5!xb,O2i211ypB0121Q!zp$Q2ig01ZjS3:!y|$}g01[OS3;Q27Q18Q29O3O3Q!sD'!zK&2;O2S3<O3!y~-101Q2pg0218Q2iQ1|Q2jQ2nQ2!sq$29!xt$CQ2jO2!s1'nO2O9O4g022XS3=!yT%QRS3>!s1$0P\S3?!z6$XQ!#FP%Q1ZQ1[Q1bfS!#E3+!#?[/5!#?[&3@!#Dv%5O2S3A!sK$gQ1lQ!#C|$H!#?j+G!#A[8OOf8Q1wf7Q1xf6!ve-3!#A6$Q1ZQ39f7!vh'gf0O1Q2kQ!}63!wO53i221b!sm$2Q1W!uZ$zQ2ef6Q2o!}b2Q!#@C;!#@':!#@O4<!sY7!#LO/S3B!s3/C!sB/!s9%D!s95EQ!#@M$3EO2O3S3Fg01P:g01PfQ3>!#@,%!#@H-!sk$!sQ$G!#@K,<Q1\O1S3H!#@S-!tQ$!#@S,iO1S3I!s@$BO1S3JQ24Q3IQ3J!sw%KO5S3LQ2;!~X-!#;^-[Q!#9R2]!}{'!y<$3O2S3MO2!~T$!~p$!#83%!#E_7!#6q+O2S3N!#6]3S3OQ2qQ!#6S'3FO2S3P!#6S&Q!#6N$2oO2Q3PO3dQ!#6>&Q2wQ3F!#69-!#5t&Q!#5o'!u]$O4O2S3Q!#5o&Q2~!s^%3Q!#5j$YG!yl$!t_%f4!}y'vQ3;Q3IQ18Q3KO3O3S3!#QQ$SO1S3SQ1;g01\ZQ18g01]C!s-&af0O1O4i232bs!zu$3Q3MQ19Q31Q2xg01_iS3TQ1BO2Q2|Q!s1$g01`Rg01a;!xA$9Q3Gf0Q39O5f7!t]&2oQ3<O3!|/$O5f5O4O2i241x!t2$4Q!#7q$3OO2S3Ug01akQ1Kf4!#;T6<Q!#Hl2!s2%r!zu3O1S3V!s3/W!#T%$Q1Pf8!#Tx&Q1QQ1Sf7!#TF&Q1TQ3MO1S3XQ!#T3/Q3SQ3MQ3Rf0!#;-$!sB$!xd$OQ3X!#W2$1dfQ3R!u+1<Q!tT1YQ1FQ3Wg01fGQ3S!#Vo$1fgS3Z!vZ$R!#59'g01gES3[!x>%O2!{i%2!sF+Q1u!s9&g01go!xb$I!x\$g01iOS3\!sH+6!#71%3YO2O5O:g01k3Q3UO1O;Q3=Q19g0236S3]g020SS3^g024SS3_!yZ$~!s+$k!}@&1k!}@%`O2S3aO2!|j$YQ19f0Q1l!#64%2S3b!t$%!t~-EQ3a!u9$3b!t_$9Q1l!uG/!ub&gO2S3c!sR+\!s_+6g025;S3dg025cS3eQ3^!{N-`!{N%fg026OS3g!sD$I!s>%6!tq%Q3fQ1lQ19eO3!#77&!#9k/!#=`;!s+%O!#3R&!tr$h!#?=%KQ2LO4Q!#=K+DQ2SQ2JO4S3i!#Ey&Q1bO2S3j!sw1!#?H&3@O2Q2BO4S3k!#>_0>!vF'S3l!#>j'mO4!#?^B!#A&$S3n!tZ$`O4S3o!#5r+36Q3h!#A0%!#?^%SO2S3p!#6:83AO2!#A4%qQ!#J>+!#I~%Q1mO2S3rQ2Y!tm%sO4O4!#<DA!tV&!#Av,37Q!#A-4!t/&fO2!#A61S3tO4f7Q3N!#<f1!#<79!#UN@!s%5j!}l/uO!#3b3v!s95w!#;n&w!|0%xg027nS3yQ3e!#;N,n!#;F/v!#U;0E!sA-u!sA&3!x+$z!#;;0!vQ%!#F2,!#En%!w`'3l!wU&!yA%!vL&!#\S72lO1S3{!uA+2S3|!#@[3!#;-0xO2S3}!#;-13NO2Q3}!#;-3x!#;-Az!#;-'~!#;-/xO1Q3~O!~N$8ZS40!xy$9Q!#IpJOQ2M!}Y0S41!}\1_!yk$O4S42Q2b!vg'!}86f0O2S43!}7$S4!vt+!wR0!|m1!#Jw+45Q!|f+!|M&!#J[$46!|4$3|!|452i251t!|9$5!#4c$f0O5!#6P%3]Q3^Q!#7C/!{S+!s%8LO1S47!zo448O1S49!#7~%49!zt$4:O2S4;!#7~1m!#7~'4<!#7~54;O2O2Q4<!#7~&m!#7~/c!sG'!#7s$!s3$6Q3dQ!#7i14:O3O3S4=Q!#7d'!s9$!#7d&4=Q1m!#7d\YQ!#7Y'UQ2VO4!w^,!#7Y%TO4S4>O4Q!#7N:!#KF'6!#KF%O2!#Pb136!}1$!xi&?!#7OD!za%S4@!tP$!zd$A!zd,3n!u'$J!#7O,TO2S4B!sn1!#Fc06!tf%BO4S4C!{303r!#9:&4DO4S4EO4f9Q1wf8Q1xf7!#7N4S4F!t80!|7%3mO4S4GQ1xQ!{';!#7,B2!z^-!#7,<48!zn/H!{%5I!s95J!#7,%4!#JQ$4KQ!#7$2M!#7$-!si$!#7$8!t?$2O3Q4:O4S4!#K=0!uu%!s2&!~A$3sO4S4MO4S4Nf8!#Jm5!#6b/4O!~U4!#6b/4KO2S4!#Jj23|O2Q4!#Jj34K!#6b@4!#Jj'4!#Jj/!s^$4QO3dQ!#6]SYQ2W!|]0S4R!|`1K!|`$O4Q2NQ!{q7!{O2!#75,SQ!{H+!{$%!#6r$!zl$4O!zl52!#6%%4=Q1mf0O5!~~&4FQ!wR$!w34!#>dE!#>g'!z5+S4T!z,5U!z,'U!z,%V!z,4q!z,0T!#lD35O1S4W!sI&4W!sD'3I!zK&!s/$!t'%XO4S4Y!#>H5!vJ&1Q38Q!#EK$!}\%!}Y$M!#Bl$!#b@7`O1S4Z!zV/[!zVBVO2S4\!zV24OO2Q4\!zV4V!zVBY!zV+]!zV0VO1Q4]!zVK!z7243!z7<!yp%!#5S$^!ye%[!ye=!#:A$1d!#:A,XO3S4_O3S4`!s?$Z!s|$`!#L43dO2!w|%!#Np-c!s9'3g!sc$I!sv$Q3\!sA+6!#=|74XO2S4!#N'2g!#='+!#N'64!#MW$4!#N''g!#='2!#Mx-!s3$!#=',!uZ%c!#<x,XO3O6S4d!#<{&cQ1g!#<{$S4e!#<~VG!#<~+CQ2RO4!~S,!#<~%BO4S4fO4S4g!#=%D7!#=%,!#NN/3nQ3l!#3a'h!#=%D!#5,$S4i!tS$VO4S4j!yw,4@!u-$T!#=%,UO2S4k!sn1!#=%07!#>i9r!#>i'lO4S4mO4f:Q1wf9Q1xf8!#MN;!s+/!{c%4>!{U,S4n!~V$!{G:!#5RB!$&3$4o!#5>0p!#5>&p!#49$q!#5>3iO1S4r!#4v&r!#<C7!#4v%sQ!#4y$t!#<A0!u,%!#?{%!#<,3!#4U0u!}m4!#4U0qO2S4v!#4U2[O2Q4v!#4U3q!#4UAt!#4U'w!#4U/qO1Q4w!#<,WGQ2E!{d44fO4Q2XQ4hO4S4x!#;w3!zE1!#5>+4kQ4lO4!yT$4u!yT5!#;f'cQ1gf0O5Q4dQ!}lY^!}l,\Q36!tK%!sB&D!#Vk'4yO4S4z!}lE8!}l-!#Ha/4@!}l$!uV$S4{!}lE!vl%S4|!tS$!#3U/4i!u'$B!}i-VO2S4}!sk1!}i18!#3Q9r!#3Q%O4S4~O4S50f;Q1wf:Q1xf9!w;,S51!}l2!x?%!~C&!wm4!}MB!#O#552!}J&52!|e$53!}J347O1S54!}4&54!#FL$!}4&55!#?/54g!z>'!tz-!#>y5!$7i'S56O2S57!z34!}E053O2S58!}E3uO2Q58!}E353!}EA!u/$!}E$59!}E/!s^$59!}EX^!|\$!{=24yO4Q2FQ!z='4~O4f;Q57!x[4!|p6!#<d%b!tp%19!#j'%57Q3<O3S5:Q1b!#R'\J!}=+38Q3nO4Q!{4,D!#PY&O4S5;!}:E9!}:-!|F4l!|F&S5<!}:EA!va&S!~x24|!t}$`!}7-WO!$0V1!}419!~q:r!~q&O4S5=O4S5>f<Q1wf;Q1xf:!#Qw55!#}k04z!x?G!}B4!#J--!#Qk4!#Qz9!#<10!}s3@!s95A!~-'A!~-%Bg03SJ!#<Q,3!#Ji-!sh$!#v:,<Q!$9\%5C!#I]3!u&%!#3I1S5DQ24Q5CQ5D!t?%EO2S5F!~u&!#5/$!~Y5!#M;1!us13!#TS3!t@1GO2S5H!#6'5I!#360BO2S5J!#36157O2Q5J!#363B!#36AF!#36'K!#36/BO1Q5KO3dg03T6!#3284z!zV&5:O2!yO3!~1,;Q5C!s2$EO3O3S5L!#3%5!t/,!vy$!sJ?5IO2!#4sA5;Q43Q!}L'5=O4f<Q5L!{p5!#4I&5:Q1b!#a~$0!s|05>f<f0!s_;1Q5LQ5Hg03UTQ56Q5G!yH$EQ!#s[$5GO2O5O4O5g02YH!wm$?Q!x=%!u?'1Y!s1%Q51O3eO4OBi263sfEpB2126OB!s-3!s85Q!$+R%z!u}$!$%y7O7O3e!sN6!$'>%Q3>!$'?9!sm72hg02Z`!{c${O2O!tQ-!$,}5!$L0/dQ1eQ!$KY%!$,a,GQ!$J0&g00X8O2S5M!s6+Y\O2S5N!$HV@w!$,95!#?G%!tX$!$H35!$Gy65MQ5N!$Gy@}!v27i272TC!t?$7i283C!$-Z%8i292C0!s2$9i2:3cur!s3$:i2;1m!s1$;i2<2fc!s2$<i2=1F!s1$=i2>2q1!s2$>i2?2q!sm%?i2@2x!s>%@i2A2t6!s2$Ai2B2t5!s2$Bi2C2t4!s2$Ci2D2t!v'%Di2E3s1!sc%Ei2F3s1!s|%Fi2G2s9!s2$Gi2H2s8!s2$Hi2I2s7!s2$Ii2J2s!t<%Ji2K2s!t<%Ki2L2s!t<%Li2M2a!sJ%Mi2N2a!sJ%Ni2O2a!sJ%Oi2P2a!t`%Pi2Q2a!|\%Qi2R2a!tk%Ri2S2t!s>%Si2T2t!s>%Ti2U2t!u&%Ui2V2tp!s2$Vi2W2g!s2%Wi2X2s!s2%Xi2Y<CEIL_RANGE__!|C$Yo").
Qed.

Lemma ram_b_store : forall (sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte) (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells psegs m RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) a0 a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 0x25228) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8 w8; C8 w9; C8 w10]
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x2519c) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until nw. intros NW HC TC MI.
  pose proof (munch_refl [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (388560 + 912) with 389472 in TC.
  change (388560 + 40) with 388600 in MU. change (388560 + 48) with 388608 in MU. change (388560 + 920) with 389480 in MU. change (388560 + 928) with 389488 in MU.

  st1. st1. rewrite ?(unsigned_lit nw) by lia. replace (nw + - (4096)) with (nw - 4096) by lia. st1. change (Z.shiftr 4096 12) with 1. st1. st1.
  apply evt_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact HC| exact TC].
Qed.

Lemma ram_bl_ok : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : word) (q0 : byte) (q1 : list byte) (q2 : word) F fc (m : word -> option byte) (nw : Z),
  0 <= nw < 2^64 ->
  rw_cells psegs m RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7; C8 w8; C8 w9; C8 w10] ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (nw - 4096)) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 0x25228) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 40, RCTX + 48); (RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rw_cells psegs m' RCTX [C8 w0; C4 w1; C4 w2; C8 w3; C8 w4; C8 w5; C8 (Z_to_bv 64 1); C8 w7; C8 w8; C8 w9; C8 w10]
        /\ rw_cells psegs m' (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 nw)])
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 nw) (Z_to_bv 64 nw) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25140) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until nw. intros NW HC TC MI.

  st1. rewrite bv_eqb_refl. cbv iota.
  eapply (ram_b_store sp gp tp t0 t1 t2 _ a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 q0 q1 q2 F fc m nw NW HC TC MI).
Qed.

Lemma ram_brk_dead : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (q0 : byte) (q1 : list byte) (q2 : word) F fc (m0 m : word -> option byte) (st : mstate),
  rmrep st m0 -> munch [(RCTX + 920, RCTX + 928)]%Z m0 m -> wmono psegs m0 m ->
  c_avail_meta_area_count (ctx st) = 0 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 q2] -> q0 = b8 (c_seq (ctx st)) -> q1 = zeros 7 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x251c8) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x251b0) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until st. intros MR MU0 WM0 CNT TC -> -> MI.
  pose proof MR as (WF & (C1 & _) & _). unfold rctx_head_cells in C1. rewrite CNT in C1. unfold pw in C1. cbn [oconc] in C1. unfold wz in C1.
  lazymatch type of C1 with rw_cells _ _ _ ?cs =>
    assert (C1' : rw_cells psegs m RCTX cs)
      by (eapply RMallocKit_B.rrw_cells_agree; [exact C1| | exact WM0]; cbn [cells_size csize Nat.add]; intros y Hy; apply MU0;
          rewrite wa_unsigned by (unfold RCTX in *; lia); unfold RCTX in *; cbn; lia) end.
  clear C1.
  pose proof (munch_refl [(RCTX + 920, RCTX + 928)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold RCTX, RMLOCK, RSSP_GUARD in *. change (388560 + 912) with 389472 in TC.
  change (388560 + 920) with 389480 in MU, MU0. change (388560 + 928) with 389488 in MU, MU0.

  st1. st1. st1. st1. rewrite bv_eqb_refl. cbv iota.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MR' : rmrep (upd_ctx (set_brk BrkDead) st) mX) end.
  { eapply (rmrep_ctx_frameW st _ m0 _ [(RCTX + 920, RCTX + 928)]%Z MR); try reflexivity.
    - unfold RCTX. first [exact MU0 | eapply munch_trans; [exact MU0| exact MU]].
    - first [exact WM0 | eapply wmono_trans; [exact WM0| exact WM]].
    - intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
    - left. unfold ctx_tail_cells, brk_word, RCTX. cbn [ctx upd_ctx s_ctx set_brk c_brk c_seq]. change (388560 + 912) with 389472.
      replace (wz (2 ^ 64 - 1)) with (Z_to_bv 64 (-1)) by (apply Z_to_bv_eqm; reflexivity).
      lazymatch goal with H : rw_cells psegs ?mX 389472 _ |- _ => exact H end. }
  apply evt_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. exact MR'.
Qed.

Lemma ram_bl_fail : forall (sp gp tp t0 t1 t2 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    F fc (m : word -> option byte) (st : mstate) (old : Z),
  rmrep st m -> c_avail_meta_area_count (ctx st) = 0 -> 0 < old -> old + 4096 < 2^64 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x251c8) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (old + 4096)) (Z_to_bv 64 old) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x25140) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until old. intros MR CNT O0 O1 MI.
  pose proof MR as (WF & (_ & _ & _ & _ & _ & C6) & _). unfold ctx_tail_cells in C6.

  st1.
  assert (CF : bv_eqb (Z_to_bv 64 old) (Z_to_bv 64 (old + 4096)) = false) by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
  rewrite CF; clear CF.
  st1.
  eapply (ram_brk_dead sp gp tp t0 t1 t2 _ _ _ _ a2 a3 a4 a5 a6 _ s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 _ _ _ F fc m m st MR (munch_refl _ m) (wmono_refl psegs m) CNT C6 eq_refl eq_refl MI).
Qed.

Lemma ram_bu_fail : forall (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 : word)
    (q0 : byte) (q1 : list byte) F fc (m0 m : word -> option byte) (st : mstate) (cur : Z),
  rmrep st m0 -> munch [(RCTX + 920, RCTX + 928)]%Z m0 m -> wmono psegs m0 m ->
  c_avail_meta_area_count (ctx st) = 0 -> 0 < cur -> cur < 2^64 ->
  rw_cells psegs m (RCTX + 912) [C1 q0; CB 7 q1; C8 (Z_to_bv 64 cur)] -> q0 = b8 (c_seq (ctx st)) -> q1 = zeros 7 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
        ms' = MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 0) (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 (Z_to_bv 64 214)
                      (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x251c8) fc None m' (seg_rom psegs)
        /\ munch [(RCTX + 920, RCTX + 928)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
        /\ rmrep (upd_ctx (set_brk BrkDead) st) m')
      (MS (mkR x1 sp gp tp t0 t1 t2 (Z_to_bv 64 4096) (Z_to_bv 64 (cur + 8192)) (Z_to_bv 64 cur) a1 a2 a3 a4 a5 a6 (Z_to_bv 64 214)
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x2517c) fc None m (seg_rom psegs)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros until cur. intros MR MU0 WM0 CNT C0 C1b TC -> -> MI.

  st1.
  assert (CF : negb (bv_eqb (Z_to_bv 64 cur) (Z_to_bv 64 (cur + 8192))) = true).
  { apply Bool.negb_true_iff. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
    apply Z.eqb_neq. rewrite (Z.mod_small cur) by lia. Z.div_mod_to_equations. lia. }
  rewrite CF; clear CF.
  eapply (ram_brk_dead sp gp tp t0 t1 t2 _ _ _ _ a2 a3 a4 a5 a6 _ s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 _ _ _ F fc m0 m st MR MU0 WM0 CNT TC eq_refl eq_refl MI).
Qed.
End WithCeiling0.
