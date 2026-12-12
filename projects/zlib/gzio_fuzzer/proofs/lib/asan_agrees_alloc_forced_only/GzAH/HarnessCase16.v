(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase16 — the switch's case 16, gzbuffer(file, size), on gzio_fuzzer's PATCHED ASan harness

    The operation is GzioHarness's [GBuffer sz] with [sz] the input's next byte or 1, or 128 with none left; its
    model calls gzbuffer and ends the call on a negative result.
    - [c16_walk_0] / [c16_walk_e]: from the case's target (0x865b8) to gzbuffer's entry (0x87e38): with no byte left
      [a1 = 128]; with one, its inline shadow check (shadow 0, or a partial count above the byte's offset, which the
      slow path at 0x87100 accepts), then [a1 = byte | 1]; the handle loaded from the frame's cell at sp1 + 80.
    - [c16_walk_ret]: from gzbuffer's return (0x86974), [bltz a0]: the exit with -1 in s9 (0x87200), or the join. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessKitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessCase16 () := KReplay.lz_vm "#$P>I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cells!s~m6ImageA5aseg!s}j4GzAH=HarnessCase169c16_frame!u0m3Mem7mem_invC56Stdlib6ZArith6BinInt1Z2le!yu>Z01!s`<3add!sa@2!sa=pow!y225Logic3and00!t{>t!v=i2Gz6GzDe!sc$enK!}ZA2!wZq8bytes_atC!~Y@7Z_to_bv!tkB1!tki1A6Shadow4shad!szr5sh_ok!}JnMState<unsigned_lit!yK<>pow_pos_nonneg!z684True!z7>:pow!sf&K!sf72eq!#5D=:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!v]$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#;M<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr03!sIE2!sIE1!tbD3Op2!t;G7K!v`A1K!#<[B2!vbF5!t~I5!x\<8B!sq&!sH6!{,-CZ!sT$Checker_sou!y9?bool!#A=-!sF81I!}P;0!tZA=!tZ0!sR6!|C&4find!#7Z@;bv_!#4C&!so6;ZifyClasses;rew_iff_re!#=4<6of_nat!up<3nat02C!xh<length!tXB5mkrelC!v\78!to%fl!siEappI!tu@!#5P34Znat5Nat2Z8inj_succ!sJ>9i!#7i&!zbI!}17!#6G:2!syD5Psatz06!sOK2!wzA1!snK4!~x>3Pol!~V/!#Bb53!u{N!tb7!#8~+3!sD@1!yU9eq_ind_r!#D8<di!{d>shift!sc=?!sF%_div_pow2!#=173a!#95$!sA6!#>4$1!#?~l5Cells8cells_wfI!t#r4cell00K!s}x4!u}s;!u}%bytes!#OMso!#OM%!#74?=!#Gh%_smal!#4q69SatDivModCZ!y\$!#3f$!s,&!z6<4of_N!tIA:bv_modulus!#:58or!#D9=6!sa$o!u$Cmod!u$1!#=wE3!uL=land!uj>nes!sD<9land_!sI@=mod_pos_bound!y#nExec3evtI!#Wd9?!s<2>Riscv!sE+=machine_state!#W8n!#Kl%2MS!|inFrame3mkR!#6Q<sub!sC=lor!#Wkm<!#Wk%DefsP4JT_P!t'i6Common8PropExec7seg_rom!vgm8StepFast;sf_evt_stepK!#_rC1!~UAD!#3x&obligation_1K!#_=?5Instr5instr05!sRG;branch_co!#:x$!#`CF4tree02!sSO!#JoD1!#agH6bv_eqbC!}VY:fetch_word!#IwA2!t0Z8is_ecall!#KG<prod00I!x7M!#Ks=!sr$!vYCDecodeC:d!s-$_any!{av8sf_cong!yZ<!vWB>!#69&result!uKC3Sem2w0!|PA6bv_add!ypI4sext!v7v<sf_!|s&pc!#6J<!{;$!#=s56!#Fu$!tgm7ZBridgeBinr64_!#^5/!t3t6zr!#_6?6eqb_eq!up89False_!#[64!sE%5!sE$00!sb83no!tC=7eqb_neq!#9Ux6v_srli!z}E5alu64!#7wGaluop07!{/Jz!{/l!uR38alu!uT$!#9}M9!#3s}T!u]y5!#3=$!#K-pF!|x+!#=n&add_r!t4rD!t47!yzN1!#BRyalu!tXL!yN%:!}U|addi!#9/@9bv_!#__&!#:lW=ov_read!#Qh%!#OECextract!#Yu=N!#;X<!tZ36BvBase@le!tM%_to_wor!{7n3Mem3sx!#J9<9add_assoc!tCm!#U`$6c!#U[q3MemAsext!wK'!vS$!}Mr@!#Vc&!y+%at!v5s7cell!s~v5csize!#@$;sym!wPq2wa!wAr=wa_of!#5e&!#b9;trans!#3yx9b_add!#E5}load_goal!#6]M6!sRHmsiz!#c\o!u-+?sf_install!u6$I!#AfC4core00K!sOJ!#P_I9bvmap_se!wcw7s!#oX$!#T8S!#q=<4neg!#JH85proj2!#`v'4Bool!s'$>negb_f!#Gt$ff!#8Uqzxb!#73qz!#73x!#FK7add!#FKN8!w^<3fst!sC=s!#O$j!#F%5ori!wGm!#Nw&5zr!$2M>!$,\-2!sLH!#gR,N!#>j'Nat1N2le!#EwM9!vfy7alu_or!xzO3!#37u:sf!#:$$MR!#4=ybtg!#Rx=add_0!#K[o!|x$evt_done!#4K5=negb_true_iff!#n3E7!xoy6v_an!~jJ!zH%:!#4E~!tYJ!#9'/4!#dqLlt!#pk<3lt!#IO<6ltb_!$A0j1A<R_isPoisoned<!#\x+64!$43D6!u8=opp!tpx9sxb!#xO%!t,h!$HK56C16_RA!t-|=ZA_GZBUFFER_P".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzbuffer's entry and the return address of the harness's call. *)
Definition ZA_GZBUFFER_P : Z := 0x88088.
Definition C16_RA : Z := 0x86a60.

(** The frame's cells at sp1 (hcellsP's first run; since harness patch 05 the handle is in s10, not here). *)
Definition c16_frame (sp1 f : Z) (j0 j1 j2 : list byte) : list cell :=
  [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f); C8 (wz f); C8 (wz 2147450880);
   CB 8 j2; CB 32 j1; C8 (wz f)].

Lemma c16_walk_0 : forall (sp1 usp f dp k file : Z) (b : Z) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2) -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs
    (eq (MS (mkR (wz C16_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz 128) a2 a3 a4 a5 a6 a7
                 (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) (wz JT_P) (wz (dp + 1)) (wz dp)
                 s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
            F (wz ZA_GZBUFFER_P) fc None m (seg_rom asegs)))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) (wz JT_P) (wz (dp + 1)) (wz dp)
             s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
        F (wz 0x86698) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR MI S0 SH. unfold c16_frame in FR. unfold ZA_GZBUFFER_P, C16_RA.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  change (zlen (@nil Z)) with 0. change (zlen [b]) with 1.
  zstep. if_true. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

Lemma c16_walk_e : forall (sp1 usp f dp k file b e : Z) (d2 : list Z) (bsh : byte) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2) -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= e < 256 -> 0 < dp -> dp + zlen (b :: e :: d2) <= 2 ^ 47 -> zlen (b :: e :: d2) < 2 ^ 31 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt asegs
    (eq (MS (mkR (wz C16_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz (Z.lor e 1)) a2 a3 a4
                 a5 a6 a7 (wz (zlen d2)) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: e :: d2))) (wz JT_P)
                 (wz (dp + zlen [b; e])) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
            F (wz ZA_GZBUFFER_P) fc None m (seg_rom asegs)))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (zlen (e :: d2))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: e :: d2))) (wz JT_P)
             (wz (dp + 1)) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
        F (wz 0x86698) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase16 ()) [] "#/9:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000S10Q!s%7g000NS11Q10O1g000nS12g001QS13g001oS14Q!s%$g002TS15O1O1S16O1S17O1S18O1S19Q11Q19O1S1:Q!s%&2Q13Q!sd'Q!sS%;O1S1<O1S1=O1S1>O1S1?Q!s%Xg0039Q!tt$3eS1@!t3$!tl&AO1S1BQ1?O2!tV'!tC$CO1S1D!sc%4JS1E!u&$pB1!vA$Fg004lg006DS1Gf0fRg007[fRfPfHfGfFO5O4g009>Q1Gf1O2g00:TS1Hg00;0S1IfTO2Q!s5%NS1JfUg00;kS1K!u}-@!v$$!s$%S1LO1S1M!sp$<IS1NQ!sR&!u>&O!s6$@!s%'!uM$PO1S1QO1S1RO1S1SO2S1T!sh%fS1UQ1HQ1IfO!s8$=AS1VfOQ!tP,!w=$W!t+%XO2O2Q1VQ!u0+Q!u'&=]S1Y!y5%?2S1ZQ10fRQ!s-%QfPO3O3!sb%T!sg&Y!ye$!sF$S!s-&RfQ!sN%Q1NQ!u@3@!uY+[O1S1\O1S1]O1S1^O2S1_!u3$?RS1`Q1Gf8Q1JfW!sg$5O1O2!t/$9g00@iS1aQ18fS!sW$AOS1b!zD&cO3O4Q!sf%9g00AoQ1JfX!sk,O1!sm%fRQ!sS%g00CCfSQ1JfY!sM-2g00DXS1df]g00F6S1e!uD$!w>$f!v\%Q1OO2S1g!wB%!sB$!s?'TO2!yu'h!s/'i!sN'!s\$jg00F^S1kg00G:S1l!t,%f1O3pB0000i202HapB0120S1mQ1jQ1k!si'!t-+pB1!sF$nQ!to&K!x[&oO2S1pQ!tl,o!tl,!w_%!sH$q!tw,r!s/'s!t:'!tb%o!tb,!t\'t!t\1q!t\3u!t\'!xF$v!tT-^!tT,_!tI,w!s/'x!tI1^!tI5y!tI1_!tI3zf1g00G^S1{g00H8S1|g00H^!w@'O2Q1geS1}O1S1~Q1wf4Q!s3$20Q1rf7!s3&1Q1h!{C$bg00I?S2!yP$1Q22O1g00IkS23Q10f1O2S24g00JIS25!#6N&JgS26g00KKS27!s;'L6S28g00LUS29Q29g00M5S2:g00MUS2;Q!sQ&Q28Q!sG$Q!sB$N9S2<!}K%NdS2=!s1%OGS2>!to$5O2S2?g00OjS2@!s9$MO2O3g00PMS2Ag00Q4S2BQ10Q!sF&OO2S2CQ13Q1RO1O3S2D!{o$QWS2EO7g00R7S2FQ29O1Q26!tg7Q!t~9Q!ty$!t6'IO2S2GQ2AQ2?O4Q2EO7S2HQ!t$&g00RYS2I!sn9H!t0B?g00S=S2JQ!uQ&CQ1>O3S2K!t8&O7S2LO8O8g00Sd!sq,:O2S2Mg00TFf0f2Q!y>$U8S2Ng00UXS2!v<$Pg00V8S2QQ!s>$VRf0f2O2Q2OO3dg00W!wC%If1O3O4S2Ri214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!{=$4!sr$HQ1Jf!x+%!#6`%H!t/%2S2SQ!#81'2O2S2TQ1Vf2!}0$!{g-!{m'4f0fgfAfBO3i257__arith!tG$5i267__sat13!s7$6i27!s7&1!s7$7i286!s7$9!s6$8i29!s6%8!s6$!s<+:!s]&0!s7$:!sc';!s=&2!s7$;!t3%O2Q2Q!zx%W]S2UQ1>Q1aQ1>f]O2S2VO2f]!zq$XGS2W!sR+Y2S2Xg00YRS2YQ2Yg00Z1S2ZQ10fVO2S2[O1S2\O1S2]O1S2^Q1JQ2XQ!s>%_!{P&`O3!sx%Q1J!sG$_!#87+S2a!s3/bQ2`!tV$ZQS2c!#Af%!sb$O1Q10f0i2<1x!w{$<!s>-!t|%[6!s9%f1f0O3S2dO1i2=1y!sU$=!s[%S2eQ2^Q2bg00[TS2fg00\9S2gQ!#B}'2XQ2X!t;$!t6&!s1-2gQ1{!sK%f0O1O2!s|'hQ2]Q2bQ2fQ2gQ!su+2Y!su+!yt&!ub,i!sb'jg00\XS2kQ2\Q2a!sj<2jQ2kQ2[!v_$!tT%_O2O<O<O<Q2`Q2`!s='`O2O<g00]<S2l!wT$!#7V%2_O2Q1fQ1iQ1mQ1nQ1vQ1xQ1yQ1zQ1~Q1wQ20!#6y'Q!#6t-Q24Q!#6`%!~yB=!s+-?!#4:&!un,mO3S2nQ2m!xW$]aS2o!sT-CO3S2p!#3J%Q2MQ2R!~1%!}}%!}t%!}l,!yn+2i!#@8-!w1$!z;$qO3!}J'!vb$!zz$^O2O1O!sy%5!|G%!|d%!|p/!|e1>4cstr!s4$>O4!tF&!sw'!#BZ%X!s-&WfVO3O3S2rO!vW$`O3e!tx'Y!s^$r!ts$!s4%fVO2!#;a$3S2seQ2sQ!}9'!t/$Y!u'&WO2S2tO1S2uO1S2v!|z'!s9$w!w$/x!}#+2xQ!s4%!|Z7!|U22eQ2v!sX$fQ!{vLhQ2u!sZ,!zr<tQ2w!z['w!zr%!tj%!s;'xO2O<Q2l!uE$!zk'w!zk~!zk'nQ2oQ2n!z/R2iQ2i!yp7_!ypS!yhBfWO3S2y!y^%x!y^4y!y^/WO2!#Gh,3S2zeQ2z!vs$!ss%O2S2{!v},XQ2{!|=%!w&e6!#?+;!#@U&HO8!v|E!#<Q$0O2S2|Q2S!#<B0!w+,`O2O1f7O2!w-S!#F5&Y!v-&O2S2}eQ2}!uzL!s%%ZQ22g00^HS2~g00_4S3!#9{%_]S31!{i'!#;z%`FS3!y,$S33!}X$34Q!sV'`eS35!s1%aN!s-&oS36!~''37Q!sv%33O2S38O3S39!sd%Q!t7+!t+$2!sO'2O2S3:O3O3O3g00bMS3;O2!x,'O3!#Gn,c9S3!{n$!s+%!#Gz$!sf$=f3!s5&!tF$>O4f!sW$WS3?!xW$O!xlE!}/@!#En$!#CM$4!#QQ,3@O2S3A!#F-&3BQ!#G0_!t/%6O2S3CQ!#9`'3AQ2CO3!~T+!t0_!#:Y&3CO3!uJ$D!s}4!sf@p!s[0S3DO8O8!|;Ci2?4__x!#?f$?i2@4__x!sB%!#<^$!#7,$T!#AH%2Q1Jf3!#;Y$3EO3!#Fl%2f3!#Fk,3E!#R70!#FS1!s+$?!s+$@f!#40%f`O2!#W,/b!s-&af`!#W,$fef7f9f?O6!}bM!tl&^!t~$Q!#Y]%d5S3F!|/%dSS3GQ1Jf!#Dw-3H!#X@0!yd&IO2S3JO2Q!#7b&f0Q!sc%`!#>o-K!#^h$3KO2S3LO3i2A1z!vm$A!#:A%3GQ3HQ!sG%!#\%$e0S3N!s;$!t3$Og00eP!s6%!#3UH!#6N1!|g&!#:WI!|N%!x[$3IO2!#:_A!#5O%3IO2f0!wPMS3PO3O!#G~%Q3OQ3MO3g00f9S3QQ1UQ1kQ1kO2S3R!#[<%AQ1JQ3L!vp$4!s%O@!s%C]O1S3S!#`Q%3T!s,%U!#`c&!s$ES3VO2S3W!#\o%Z!#\o%Q3Q!u<%g00fTS3XQ3XO4S3Yf7O4Q1Ug00g0S3ZQ1Zg00hIS3[g00i`S3\fZO1Q1bQ3[O1O3S3]O1!u|+3Wg00k7S3^Q3]O1O4O2eg00lSS3_!sH'Q3]O4S3`eQ3`Q3QQ!vc+BQ1Jf!#M/-3a!u+%Q!#__$]O2S3b!u7+Yf9!ty$Q!tt$Q3[Q3\Q3b!tk1c!tk+BQ3aQ3^Q3c!tf&Q!ta%!s>%cO4S3deQ3dg00mkQ18f^g00nWS3eQ1Jfb!te/f!{w$!ys'f!s1,!|5$!#\d&!|~%d!s_/h!sI$!#3s0!#]K%!sx%gQ3g!#^n/!sy%i!#]K'3j!s\'!#]H,3K!#]H2!#]E/!se,!#]E$!}]H21Q3jQ!#A6X!#YSZQ2J!#MO&X!~:+!#9H-!t#`!#ZO'8!#;I'O7!#B}GUQ2|Q1Vf!tf&2!s8$SQ1Vf1!v{$!v}04f0fifI!#C+/6!#3|F!s+$!#W`%i2B!#Ww%4!s7$B!#Z$+^O2S3kQ1Vf^!y:%g00oHQ18O1O2O2O2e!{z$!sH%g00of!sB+e!#M8+UQ18!|e&^O2O2f^O3g010OS3l!sJ/!}'%mQ1IO3!tR$U!z]&3mO2Q1VQ3m!zb&n!s6$g010iS3oQ1Jfc!#9a,!{E$3m!#ls&!t&%!uA$p!sf&qf9!#6o&p!t=%!}0%e!|O/r!sS&s!{A'rO2Q!}$2g!sW/t!}$6S3u!#Is}!zHCoQ2G!#A+'v!#AdI!|%-!uw%w!si+x!{%G!#>B&!x5%!zv$!sm$y!#K22!w^$gO2f8!#K,S;i2C1H!tB$Cf0O1!yE1pO2Q3q!yJ&oQ!#5a%S3z!sA$O2Q3sQ!w^=g011IS3{Q1Jfj!xN/|!sm&}!xq'|!y#0!zF$l!zF2!x|3~f2!#kF$40Q1wf5!s3&1Q1hp-0p-0!#5]p!s=8g012:S42!sB7f3O6S43Q3xO7Q!sI:4O6!#6#,!y'Ei2D4__p!#g0$Di2E4__p!#G~$E!uk-UQ1Uf1!#5R$!w/$44O2f!wu$y!#GL3D!s+$Ef0!xR&1Jfn!wr-45!~d%!yz%hO2S46O!#qN&!s1$46f9O4!z5-;!y{-!#60A!z6,n20110!s#$2!s/$!s'$Q3nQ3F!|O$!z<%!#GD2oQ!#3d&47O3!#G'0zO2g012^S48Q3hg013<Q3IO1!s=$3Z!sv$IQ3e!{='!z='h!#4L4f!v0/9!zN6Q3P!uN%!#EY,!tE$!s_$[O1S4:O2Q3zO3g014=!u,%!|MAQ3}Q3~Q!{F$Q!{?$!#HUdJQ!#43'!#HM<V!#AM&!#HM/!xEN!#9l%!v_$47!yE%47!vU&!x?&!#[Q'aO2S4;!w#/<Q10g014dS4=Q1GQ2Qg0167S4>g017>S4?g018RS4@!#m/$!#I76!#HV$!s2+!s+/@Q1;O1O1S4AO1S4B!#HG/4C!#HZ12S4D!t5%g019fS4E!#4z%!t<-3@O1S4FO1S4G!sl%HO1S4IO2O2S4Jf\f[fZfYfX!#o/%iO2S4K!s3&jO2S4L!s3&eO2S4M!t>+:CS4N!#=%-O2fUfTfSfRfQfP!uu'!vf$bO2S4OO2!s;'JQ3NfhQ3IO2Q3V!tY%!sX&ffO2S4Q!se/!#Rj%d!s-&cfb!$'I&S4R!t^,`O2S4S!t1+fg!sd9Q1b!zD$!sj'!td'fgO2S4TfOQ!u['!ti$S4UfNfMfLfKOOfJ!xD7@!s2:4Q1L!wx2!s$-S4!t+$WfIQ2FQ1?O1S4XfHg01<=S4YQ1GO1O7O2Q4?Q4@f]Q!ws04KQ4LfWfV!w:5f0O2S4ZQ4PQ4QQ4RQ!v3+3tO2S4[Q!u\'!uQH!zi5!s/$!zZ3\!s/']!s:,^O2S4_fIQ4XfHQ!uJ,!#5c%g01=[S4`!|V%Q4>!ua%Q!{;'Q4EfiQ!zi'a!ur'fW!u^&hO2S4bQ!zl+dO2S4c!sb'N!#My-O2!vD,fO!sI';!zP2g!zP1d!xx,!y`/c!#ZB&faO3S4e!zI'fQ!z</f!sZ9!z<64QfNQ4cQ4U!wR%fJOOfIQ4WfHQ4XfGQ!x{0@f\Q!v&0!ux$!xv1!uX,<O2S4gQ!uA%!tp/49O2S4h!tK<_!tK2g01?:S4iQ1C!vt$@!{]4@!s21!{o2@!s/4!sA2[O1S4jO1S4k!ym/l!s3/m!s3,!s$9S4ng01?]S4oQ1CQ4nO2O3S4pg01@PS4qg01A<Q4iQ1B!{N'@Q16!sc'rQ4o!sA&!t:$2O3!sS'I!sA-l!sA-3Q1@!#6b%sO1S4t!|N-!v#'!uH%S4u!s,%v!s,%wQ4oQ4tQ4w!ts%xO4S4y!se$6O1S4zQ4?g01AnS4{Q1?Q!s+@g01B[!#3K%|g01CHS4}Q1?fJO2Q4|O4Q!s5%QO2S4~!s8/WO2S50!sr'|!s<%Q4h!s^&!sN+[O2S51!tH1!sT+d!t41UO2S52!sL4U!sL&S53!t#-\O2S54!uO7!s_&fO!s^+5!sq'KO2S56!sO3N!sO+7!t,+YO2S58!u-:f!u-1SO2S59!s|3L!s|+:O4!u/%X!wT=!s\'P!s\+;!t<'bO2S5<!tS4Q!sP+=!tX+ZO2S5>!u+:M!sW+?!sU&TO2S5@!tQ3!sN,A!w6,Q4aO2!u/>Q4g!v31VO2S5B!sL4c!y73XO2S5C!sz:S!tY+D!sU&RO2S5E!u%3K!sN+F!w2%O4fIQ2N!{I%CjS5GQ1>Q4g!#6g&IO2S5HO3S5I!#:^3!#B:,!#Aq$S5J!#32,5!y[$L!s]6!#:b,5MO2S5Nn0!#Iw&0000S5O!#7B3Q1{Q1EQ1DO1S5P!uE$DQ4pO2S5Q!$2U$5Pg01DWS5RQ1GQ4_O2Q5QO3dQ1{Q2Ng01EYS5!zA$TQ!$6o%1F9S5UQ4pO1Q5S!sR&1Eg01G9S5Vg01GYS5WQ10O2S5XO1S5YQ4}Q5Xg01HES5ZQ!sD$Q4yQ4zO4O2S5[!t\&Yg01HeS5\!t,&[O3dg01IVS5]!w5%K2S5^!#=,&!{V;!s+$5FQ5E!yK%!xq,!xk+[!yA,!~G3!sJ+!|='Q5BQ!~}0]O2S5_!t<1!|`+LO2S5`Q55O4Q!|=<R!t%+@Q!{p%!}yE!#5y$S5aQ!#3l3Q4T!uF-!#5h&5=Q52Q57!|w/J!|wA!#?`'4O!#@7-S5b!u#+0Q5?O4Q!#4n'5DQ59Q!#46&O4fJf0!#B=4!#S|$=!|E%Q!|@'g01L:S5cO3g01L_S5d!s>$_g01MDS5eQ4t!s7$xO3O3Q!sD'!#>m&zO2S5fO3!{o-101Q5Og01MoS5gQ5IQ4^Q5KQ5MQ4zQ4tQ4!$,m&5KO2!s1'MO2O9O4Q5!~5%{Q2Nf0!zQ%2N!t{&5bQ5HO3f0O3Q2N!sA0!vS+!#Jw$dO!$'2-2!s],!#N\&!#E+8m!#E+&5hf_f^f]f\f[!#Dt%lO2S5i!s3&mO2S5jQ4b!#E++f!#E+/X!#HR+!#DY-feO2S5k!#E61k!#E6/5l!#F9'!#DZ/g!s-&ffe!#LV'5m!#E3/j!sW9!#E36LfRQ4bQ4U!#DG$fNOOfMQ4WfLQ4XfKQ!#K02!{{;!z>%7Q5!zZ'1!{693|!tF%!#8i-_O2S5n!{l95l!{T+8!~X1`O2S5o!|P959!}W&p!sm'jO2S5q!sH-!#4>$S5rO4Q!#3G1!tK,m!|y/;!~zH5@!t#&s!sk'iO2S5t!sH-`!uu1^O2S5u!sn46!#6/'5a!#3=,5h!#3=I5k!#3=0v!uB+>!t4-<!#6y35DQ5BQ55!#3K'M!#30$f1Q5LQ!#;22!y>53i2F1KpB112Ff1!}T?c!}T6S5wQ2OO3!~n&1I!$G:&Q1IQ!$G8$5HO2S5xO3S5ydS5zQ5y!#Z7%5xQ!#_H$2Ng01OOS5{Q!$Gl,!tH,f!tH/S5!zR$S5}f0O2S5~!tO$!#Q:$f1!$5@$6!u>'!sw'!vm$1IO2S60!sV$g01OlS61!tV$}!tV+Q5{!#i}$2S62!t#/0Q5|g01PHS63!s1%QmS64Q5|!#nF%!x,-S65!#`u-65!#`u4m!sT,!#`r6!#`6/pQ1sQ1tQ1u!#`B0{Q1Jfr!tE/6!tE06!#ia4t!sT/7!tH7!#a:+rf8!#i`$68!$7M4Q2~!$6,&5!s+$7Q34O3!s:'8Q!$6%$Q!$5z8Q!$5u-3=f3!#b=&O4f!sC+>!s=/S69O!$;_O!$5+\AO2S6:Q2oQ!$GX,!s}^6:!#yU03Q1]O1!$5}i!#e?$C!sr4I!srYA!$C;-!$ChBJQ!$W=-6;!$6`$!#mpB!s+$?!s+$!$6R-|!#k0%3Q1Jf1!$I0%Q1Vf4Q1_!#lu&f4O2!#fn+1Jf4!{6/<!sM%6<!$V@8!$6wE!#<h%t!s-&sfr!#<j$S6=fw!#4:%rO2S6>fIfKfPfRO!#h\$5i2G!#}#%!#i9$G!#hm$!#i#,!#nX=212B!s\%i2H!sm&!s=%HO2O2S6?!#5#-5|!#4N%@!#6x%!#qA&!#4o'1f0O2S6A!sF%!$:J%f1O3S6B!#u'%6CQ2d!sX,2f!v`$D!sX$S6E!~k&6E!w\'f2O3S6F!s>%g01SF!t4%f1n20!#9X&12!s-%0i2I1m!xQ$Ii2J1n!s1$J!tx&6C!w;$I!s+$Jf!#kf,h!#85/6G!$\x%S6H!#9J%!s9$O3S6Ig01SfS6J!#DHAq!#DH&6Kfcfbfaf`f!#G'%fpO2S6!#j+&qO2S6MQ!#DX&Q4N!#y>-O2!#f&+!#c6&!u&&iO2S6N!#DH1o!#DH/6OQ5j!#DH5k!s-&jfi!#DH'6P!#DH/n!sW9!#ik;nO2S6QfVQ5iQ4U!#a{&OOfQQ4WfPQ4XfO!#DRQrQ58!#?o%n!#@K845O2S6R!#DU2cO2S6S!#A+86!#[K&Q5_!#DU0dO2S6T!#Ah850!#C2$6U!sm'MO2S6V!sH-B!sH&W!sw+aO2S6X!tU:!#Q^+1Q5s!#D_HC!t1&Y!sk'LO2S6Z!t&4!#[O'6[!t[+bO2S6\!sy4q!sO&]!#SX,|!#Hj&S6^!#D~,6K!#D~I6N!z~/!u^+u!t--t!#D{'!#Hf&5DQ5>Q5p!#D{'QQ5L!yN53Q3eQ!#}F%S6_!#v~&!#@v5p!~//`!sW&a!$&@16b!#z7<{Q1Jfs!sl/c!#@s/c!#@s4u!sT/d!#@s@h!$'E9!#@//!#?k$f1Q24!#@/$!$Njh!$MJ'mO3!$1n/!#>QB!$N|,43!#<`ID!u_&!$6z%i!$1a$2Sf3!#;a9Df0g01TES6eQ6>f9fI!$&Y/!#:yM!$2H%F!s+$C!s2-!s8+012F!#:'&wQ5SO3Q!#JF9Q5~!sF$!#Ie860!sc%!#IM462!s]/0Q5|Q!#<D,6@!s^%!#<916A!s=$g01TbS6fQ6BO1S6g!zt'hQ6fQ2dO!#MK&6D!sU$S6i!sH'jQ6iQ6fQ6F!%&w&g01U;!#=7&k!#<+8!#[6$!s+$<!ta&6h!wZ$=!s+$<Q6H!s|$IO1!v@$?g01U\Q6RQ2UQ13!#o#$6lQ4iQ6lQ3IQ4o!s/%O2O3S6!$;l%?!xz$?f0!#UA&NQ1Jfo!|K/n!$NC$6oO2S6pO3i2K1b!tg$K!wa&45!yk'!#V0'Nf!$MR%2Q6p!$/P/!sI,Q45!sJ&S6q!$1j%>Q6RO2S6rQ63Q45Q64!s+$_Q!~}3!#L~<!~L&!~z'd!~z5!$fP-6s!#LoAQ!#Lh+!$7DS3D!#IOe!$yW+6t!su+!#H7$!~QAS6u!u,$HQ2q!%-W+If1!#Gf1!#BN/v!#Gf%v!$w$;S6wf0fzfKfUO!$vg$!#Fl_!s+$HO2O2!$48%!y7-6r!y[+qO3eg01W9S6xg01WaS6yQ6Rg01XMS6zQ6l!yS$mO3S6{O3S6|g01Y8Q6RQ!{R$!t&'6|Q6qQ1?eO3Q!$$5@r!#De'}fd!#Dg&Q6!#~}%!#Iy$~!#C[+4N!#UT-O2!#b_$!$0V-!#D[%jO2S70!#D[1p!#D[/71Q6!$/U6l!#D2&fj!#D['72!#D[/o!sW9!#D[;oO2S73fWQ5jQ4U!#c~&OOfRQ4WfQQ4XfP!#D[0!#AL:!#>z$pQ5>!#?L%o!#?}86nO2S74!#DX+!#Cp2!sU'71!#@?,!#DN/eO2S75!s\0!#Bh+~O2S76Q6UO4Q!#BE4!t%&!#AB+4Q!#B9$O4S77!#C}B!#G'$S78Q!#EG-!sz&3O2S7!#cK%7:O4Q!#Fw'6[Q5_Q6W!t4%!#oQ&6}O2S7<!t99!#CO170!#CO5S7=Q5nQ6]O4Q!#F\'5D!#FF&S7>!#CG%RQ5N!x:2Q!$'~8!$4f4!s+'!$$r$!#vC'7?O!$'/27@Q!$'&$7@O2O3S7Ag01ZWQ6y!$&}0AO1S7BO1S7C!$&`+!sv$!$&{,KQ1QO1S7D!$'',u!sI&6mO4S7EQ4z!#L%+!x&/7;Q!vu27=!w:'pO2!vO+!v>-!w/&!$=/64\O1S7FO1S7GO1S7H!ui+2S7I!|14Q1{Q!#x{'7AO2S7J!#x{&Q!#xv$5NO2Q7JO3dQ!#xf&Q5UQ7A!#xa-!#xD&Q!#x?'!uh$O4O2S7K!#x?&Q5\!s^%7K!#x:$[CS7L!yQ$?Q!#x8JsQ51!{t%!#M:+!}j2`O!#lp,!}12!zl53Nfq!#5#0!$$F&Q5n!~%1fO2S7N!ws18!sv/fsO2S7OO2S7PQ6Y!|e/!tM9!#5U,m!#5]&fk!#6-+Q!#Q+,!}I%O4S7R!~YC!#5+$S7SQ7!#y5,6Z!s=&T!#4w-7:Q5uQ6U!t%%U!tn04Efs!#9P&7VO2S7W!t@9!vr2!#93$kO2S7X!~j8!#5W%f0O2S7ZQ6[!#5V-5D!#5@&S7[!{\&SQ7IfRQ4XfQ!#80-i2L1tpB012LQ6xQ6yQ74Q6{O3Q6pf0O5!$LP&GQ6n!#O2$7\Q10!#Y{87Vfe!#<+&Q6~Q7O!#:x+4N!$S<-O2!#w[&fZfY!sI&7XO2Q7MQ73Q7Q!#;-/p!xW9!#;-56LfXQ6QQ4U!#w~&OOfSQ4W!ur6S7]!#3Y,!y&-7UQ!wn2!w6'Q4ZO2S7^!w7+!v~B!#G2&!#I&&\!#|~&7\O2S7_!$5j$!#Hg31JQ6a!$ET$7`O2S7a!sp&KS7b!ss%!#8|,\!#Gs%4UO2S7c!z'%dQ!sP8!}Y'eQ7b!#Hp%7e!#qx%?Q7eQ7eO3eQ7dg01^;Q3V!tx$O6!sk,!t:%7_O2Q!t:%g01_aS7fQ7\!s8%6Q6xg01aES7gQ!uZ%3S7hg01b1!s6&!#C%+7hQ7e!#C%/7]!wYQ!#4c%aO2S7iO2!waH!#;W<@!#;W6!$@<4!#;o'sO1S7j!#;_-k!#;r4l!s95m!#<,&m!#<,$ng01cOQ7g!#;Z%!#;u/!$?W-!sA2k!#<827jO1S7o!sI&7oO2O3O4S7p!#<00!vzI7a!vo9!#<02@Q!#;p0q!{q4!#;p0nO2S7r!#;p17IO2Q7r!#;p3n!#;pAp!#;p's!#;p/nO1Q7sO3dQ!#;kR6^Q54!#6h%t!#E-,!#7N2fq!#Md,7u!#;}/!#;,0!#;}7r!#;}0!#~>&S7wQ5o!#<$0gO2S7x!wk1S!#<$/tO2S7yO2S7zQ78!#H8=!#<$4n!#6W&fl!#<$+{!#H^,!#:{&!tk$}!#<'B!#?E$S7~Q7P!s=,6V!s=%80!#?;-7TQ5nQ6Y!t-$81!#<'2t!#<'&8!s'$3!t@9!#<'7lO2S84!#<'685Q7ZQ!#I'05D!#>`&S86!{M&TQ7qfSQ4XfR!$6[3LQ6xQ7gQ7iQ4UO3Q7a!#;t'?g01d;S87Q7ag01eXS88Q13Q4FO1S89Q4iQ89!$Jo%!s/$!~_$8:O2S8;!#8\+E!$ID$8<!s1$:Q8<g01f@S8=Q1GfRf!%3w+!$,O'eQ18!$XZ$gES8>!s1&nS8?Q18g01hLS8@f!#|L$8AO3S8BO2S8CQ4Xi2M2bsn10112<!$cn$12M00!t%%g01iLS8Dfk!{P$8E!#:,'8F!#9[3`Q8;!w3$8Fg01j^S8G!#:l$!#b_%Q!}k$`!sR&!uu%!#`N%1JQ3GQ7u!#?P$8H!#;I$8I!#\`%!v&-Q!u}%SQ4Z!u~-!uA$!u;;Q8Dfl!u6%J!#=//EQ1:O1S8K!sN$:g01kAS8LQ3\!uf$1O2Q8K!tN2f0!t;<8JO3i2N1o!t1$N!v>&!v[%!xK&8<Q7ZQ!tU+KQ1{!uJ$E!#4n$!s1$Q8EO3e!xC+Q!x>$Q!x9$Q8@!}h$9fk!%$J$1O4O3g01lX!u$$6!v<&!#LX&8IO2S8M!vG,g01n8S8N!sK%8IQ!%$|&!tr%!%${'8OQ32!s='!sd&Q8Mf@!$Fk%3[O!}i$!sb+O2S8P!#?5%!sE%g01oXS8QQ!sr$O2Q8PO3eQ1{Q2g!%;y+S8RQ2Q!s9-g0210S8S!wK,3eg022FS8T!zO$22bS8UQ1JQ8IQ2X!sn+V!tp$g0243S8WQ8IQ8Vg025PS8XQ10!s7$IQ8V!$4,%8IO2Q8T!s1$V!s@$T!zG&8H!zM$V!t',O2!sJ$GQ!zW$!s>+3O4O4O6!s-$<O6!ta&1IO2f0!%6l%C!#Au3aO2!|5'7f!|B+6!$BU%7aQ5e!~{$>Q8:O3S8YO3S8Zg025nS8[Q7aQ89!sA$!#B#$8<g027NS8\Q1GfQQ8!{|+!zm$B!y}$MS8]O5S8^!{v,j!vS%_!%FO%8<Q8^Q8_Q8<!#^q;82ff!#I]&Q7OQ7yQ73!#7X&N!$4U-O2S8`!$B=+fZ!zM'4O2S8aQ7vQ6LQ7{!#Ia/q!#:88!#Ia4S8bQ6MfYQ73Q4U!$Bf&OOfTQ4W!#7]5!#9g&!#:],81Q!#9I18!$V_&8MO2!#8q'!#8`>Q!$^Q;4!#Dx>7B!#DA38c!s95d!#DT%8d!#8s$eg028nS8fg029ZS8gQ2O!#DD5!sq$!sW$h!sD37CO2O3Q8:O5S8i!#DB0!v9C8E!v17!#D:2!#D=$GO1S8!#G>'S8kO2S8l!w^4S8m!#DH/8eO2S8n!#DH2qO2Q8n!#DH28e!#DH@!uV$O!z+$o!#DH-!s^$8oO3dg02:FS8pQ1!$Tx'fR!};&8MQ8YO3!#5N+]!#7k,5^Q5Vg02;iS8qQ1FO2S8rQ5ZQ!s4$g02<RS8sg02=;S8t!w]$?Q8hf0!#@P6!s+-6WQ5_!#@5%u!#XK,!#Z@16!#EA/!#DF0!#EA7s!#EA-!#A?'vQ6X!#E>0hO2S8w!sv07~!#E>/u!}3%xQ7S!#[dD!~%-o!~1'fm!$Ke-!#[m%!#D0&yO4S8z!#E8B!#Hj%8{Q7z!s=,7!$Gw$S8|!#HN-80Q5oQ78!t-%}!#E82u!#E8%O2S8~!t=9!#E57mO2S9!#e~791!wF4GQ!$BG&!wG+!#\205D!#H5&S92!|h%O5fU!#8]&qQ5fO3fTQ4XO5fSO4!#E\%<!#L?%8!t\$3f0g02=kS94Q93O1O;!#Bz/!%%\$kO2S95O2S96!uU$!#Zf1!w;:!zJ>!$E$$!xW7!#7Z4!zr68v!wX1N!%'h-!sX$!z^/Q4DO2S97Q8y!$1,-8}Q!x'G90!z2,6Z!wI+!w8'fUQ4W!w'$fS!#[n/98!v:,!z[/!tE591Q7!t#88l!t#5!#D'&!#<U2!wJ:!#Q@78b!#Q%57w!sD'`!v^,97Q7|!vS0!#813!t&3a!vK'79!#8G6!#<Ue96!#<U5S99fTQ!#8{3Q!$t'A@!s21@!#<pA4!#WW%S9:!#<`,9;!#<s2!s$3S9<!#='%9<O2O3S9=Q4qg02?F!#<x5!sv$!$sM8!tF$!sA&!$s=7!t|,P!tI'>O1S9!#qC,S9@!$sL%9!#q=$9AO4S9B!#=n%!vg$!$j[%2@8S9C!$TV%96Q5HO3O1S9D!#=W3!vy;!s8'4A!tI%E!v73F!s3/GO2S9H!t'6!#>T,9IO2S9J!$j{19K!yn4!#>b/9=O2S9L!#>b18lO2Q9L!#>b29=!#>b@!vJ$O4O2S9M!#>b-!s^$9M!su$]Q!#\%4!~fD!#4#-!#6y$lO2S9NO2S9O!#8O,!#3'&S9PfUf0!#4-5!$2<$!x6%Q!x10cO3O1!#@=&lQ!$fB'9A!$fB,8lQ!$f759KQ5gQ9DQ8kQ9GQ9I!$f2%9!%9Y&9GO!$f2&!wm%QO9O4Q!%H['95!%HQ495!$,#$95!%5f&!%<f$!#U$%!sF$O2!#9k%!#6T$9PfU!uQ4O!z\&Q9HQ!y53!#6F5fG!tb'N!%Hv%!%7+$IQ!#nh5!#5F4!s+-6YQ5n!#=]%R!#@k,!#;93t!#;9/q!s-&p!#;9>!sh$fiO2S9!#u&@JQ3Nfu!#C769T!#;s2p!#;s897!uY7|!#E2'9!#tU/fwO2S9VO2S9WQ8{!#E%D!uq7fo!#C]26XQ7S!{A%X!$GKDu!th&!#lE/fvO2S9ZO2S9[!sR,7z!sR&\O4Q!#F+14|Q7P!sE&]Q6\Q7~!tQ%^!vY1Efw!#D$+9_!tc9!uk4foO2S9!#{f+Q76Q!#EE05D!#EE&S9a!#;q%WQ4WfVQ4XfU!#?>0b!zP?!z?>6!sd$!$|p,!yh+9TQ6S!#II0jO2S9dQ9XO4S9e!wM,9^Q!unHJQ9`!#Ff7fQ7^!ut+!uc-!~+24Z!~+?!v54!#`$&8TQ2N!sl,5H!#:P'gQ5S!$Ct%!#am%!#aW&!sW&{f0f0O2!#8G%!sv%g02@VS9h!sM/!s_$IO2S9i!sR&S9j!sG'i!$X$$9k!$=|%9kQ9!%^%%g02A1S9lQ!s^$2PO4Q5x!#[3,!t1/5xQ5x!tZ+e!sB'g!s5%O4!#:H&SQ9g!#d6$!s4%2N!#4hP78Q5o!w_&m!#n<,!#4h3u!}u0r!}},!#4h<9d!y7B3Nfv!#4^7n!#4^2q!#4^G!~c2xO2S9!}0$pQ9U!~R8!#4M:!uV+fp!$`#%9qO2S9r!#4S'!#3$+s!#4SD!#8j&tQ9!#v0'|Q8x!s=&u!}A0\Q6SQ8{!t'%!#LU1Efx!#4,,w!t=9!#4,4pO2S9x!#4,,PQ9]!#7V-5D!#6u&S9y!}H&XQ4WfWQ4XfV!#4,0z!#4,?!y\=6dO2S9{!y769nQ6T!#4,0kO2S9|Q9sO4S9!#J4,9vQ!unHJQ9x!#4,7!#W=&5HO2S:0!v#+!un'S:1fX!#4;$f0!#4&6S:2!v55!#NS&!#k|%7Q9cQ!#qM,!#nA4V!#q@56z!#k{&AO3S:3O2S:4!#nY>!ub%!%d2-qO2S:5!y5$:6O2S:!ti+S:8!#q&267!#gs&:8Q8G!$qk+!#q%-67!sQ&!#q%/6dQ!#pk:W!#pk0!u8SrO2S:9!u8%:O2S:;!#q+-!#p|&Q8LQ3\Q:5O1S:<!#p{;!tK:S:=Q!s~+!#py%g02ASS:>!sz&?Q!#q&-!sS+!#q&&:7!#q&'!u?%:?O2Q:7O3e!x5-!#q25Q:5!#q3/2BeS:@!tC$!#q7'VQ9{!#tM-N!s;%6d!#q#%:<!#p{,:AQ32Q:<!#bO'9{fC!#pw4:<O2S:B!#ps/Q8QQ!se$O2Q:BO3eQ!#p^2Q8SQ!v}$3eQ8T!{A$U!x}$d!#pK,:C!tD$Q8WQ6dQ:CQ!#pA$6d!s5&!#J+$6d!#pA':CQ6d!#pA'fuQ1J!z8+!s}-DO2!st$G!$_O+!#pL>6d!#pLA9c!#pL/!{d'!#pL&9cQ8YO3S:EQ8[!s4$!#p90Q!#p4$UQ:E!#p4-:!y/%MS:FO5S:G!{?<p!#;f&S:H!#pG+:GQ:H!#pG/9zQ:1fXQ9J!#3m1!#mJWR!#St1:I!s71O1S:J!#W@%:JO2O3S:KQ8fQ8gQ5S!#WA5!sg$!sM$L!sD'!$Gf&7D!#m;+:M!#m;/!#7i@!#7;'!%{i%!#RY&0O2!#Q~%KS:N!}P&OO2!#7[3!$R]+!$H+1@Q7FO1S:PO1S:Q!uk+2S:R!#7k3S:S!#V//:KO2S:T!#V/19JO2Q:TO3dS:U!#V2/:K!#V2&S:V!#V58!v4$O4O2S:W!#V5-!sa$:W!sa$XQ!#mo0V!z^'{!#mo0:FQ:OQ!#Va$!#m[,Q8sQ!#mQ':L!#mQC7SQ6X!#;b$:Y!#O$,!#D03v!#<=+S:ZO!#Co-|!#<yA3Nfw!#Co6:[Q75!#>60lO2S:!$SX09t!sv/fy!|R%]Q9Y!#An-!tJ9!#CZ,s!#Cb&fq!#CZ%:^O2S:_!#CZ'!#BU':`O4S:a!#C]B!#G_%:bQ9p!s=,9[!s=&c!#@q/uQ6TQ9!$5$$:d!tt04Efy!#C]+:e!t=9!vr2!#C`$qO2S:f!#@w6:gQ:0Q!#RJ05D!#F7&S:hO!#mF&Y!yw'JQ5fO3S:ifX!#mI$W!#mI3:SO2S:jf0Q94Q:j!#mD,87Q9rQ88Q!$3r+!}B$3UO1S:kO1S:l!$4&%:l!#3G$mO2S:n!#A['5V!uW$?O2S:oQ5Z!s4%f0Q::O4!s6+!ux,:^Q36!~D$5!#4v$p!v^%q!sW$S:r!#A1+s!#A129qQ:n!#A1$sQ1{Q!t?-!sK1!%wz$:6O4S:t!}i%:oQ:tQ:tO3e!#9Y3rO2!t#'7f!t4+6!$7]%9r!$'#+:mO3S:uO3S:vg02DES:w!v`$9!sA$!#9l$!te/:v!tU$!tJ$o!$&F6!zh:!~4D!|27!#O>?!~M':[!{,1N!%83-O!#Nf0:`!#M=-:dQ!{MG:f!tF+Q7z!{3+!zz'fYQ4W!zj$fW!#mc5!}w/!t?5:g!#C@&NQ:9O1O2!t-7:R!t-2Q!$]jJ!s;8!s+':!%bK-:x!#=%4y!s95z!#=<&z!|L%{g02EdS:|!$I4+!%b$-!si$!$^'0@Q7BO1S:}O1!sN-x!sN&:mO4S:~!#=M/!vaA!wz2:q!wr':;!vj7!#=82@Q!#=$/;0!x94!#<}0{O2S;1!#<}1:RO2Q;1O3dS;2!#<}0{!#<}';3!#<}9~!#<}&;4!#<}/{O1Q;4!sa$5Q7L!~Q$o!$I=J7~Q6\!#7'$;6!#Vs,!#Rl1s!|b/:!$gk9!#<1-x!#<16;7Q7N!|v$S;8!#<4'mO2S;9!{V1b!#<4/zO2O2S;:Q9t!#ZIC6=!}=,!#:c+;;O4S;<!#;kA!#?B&;=Q:]!s=,9W!s=&>!#3W/cQ75Q9!$'[$;?!#;k2z!#;k+;@!t=9!sX$g02FPQ!#94%O3O2S;A!t=&B!sH,m!sH1CQ!#Y~05D!#>O&S;D!{&&ZQ;0fYQ4XfX!#px3L!#7P+!#8;$:_Q:uO3!#:\$:r!$Hw+Q87Q9Z!#;q0O!$He&!&a?$;EO2S;F!#;a'!#;V0!v/%!#Jz-sO2S;GO2S;HO2S;I!#;v6fw!&w$%S;JQ;IO4S;K!#;h';L!#;h1fvQ;F!xe$;L!#;g:fv!&wz&::O4S;M!#;f';MQ;M!#;f6ZO2!s~'7f!t2'!#;e'Z!#;e+;EO3S;NO3S;OQ:w!vO$9!s<$!#;`4;O!w'%;M!#;`P!}T>!vM%!#;`,!%BI'!#;`>!}|+;7!#;`2s!#;`;;;!#;`-;?Q!{B@!}I'>!}I,8x!zy+!zh-4W!zh6!t3'<!t?T1JQ6=!#AE%!tG'!sF%;IO2!tO2S;P!|<9!#<+B!$&q1!#<+&9>!#;U3;Q!s95R!#;h%;R!|S%SQ!#;c-!$rE-!sd$!#;c/4G!#;[-!t?$2O3Q;EO4S;T!#;[/!y_J;J!y/0;8O4Q;9!x]+!vA&!#;[2!#;^$PO1S;!&R;+2S;V!x<4!#;c/;SO2S;W!#;c1;0O2Q;WO3dS;X!#;c/;S!#;c+Y!#;c8!ul$!#;c$Z!#;c-!sa$;Z!sa$[!#;cS8{Q6S!#73%\!yH$B!v6%!z:A3Nfy!#;E7]Q7x!#;E%^!#;E'nO2S;!#tS0;=!#;E/{!#5_$`Q:b!#QwD!~e-u!~m'fs!#PS%;a!{w,!#:[,b!#m+C!#>b'cQ;:!s=,9p!s=&d!#3W/>Q7NQ9t!t'%e!#;`2{!#;`,f!t=9!vo2;a!~'1S;gQ;CQ!#Qk05D!#>-&S;!#CN&[Q;VfZQ4XfY!#;JD9VQ;NO3Q;IO4Q;K!$]C-2GJS;iQ;I!#PB35!}@%!s4,!~+%jO2S;k!#;YKt!v+%lO2S;m!#;V44NQ;!$rx/S;nQ;mO4S;o!#l</0Q;H!#ib%!#;J44N!&}k-O2S;p!sk$Q!sk+A!#<'84N!s}$!s`,!#=$%!%9Z+;IO2S;rQ63Q;Hg02HfS;sQ18Q;!$-5$|g02J>S;tg02JdS;uO3S;vf0Q;vQ61Q1|Q;tQ1|Q1|p-0f0Q6eQ1kQ6ei2O1cn0112O0003!#o?$i2P2e!%=f$PQ3XQ;uf0O6Q6eQ6JQ6ef0!%AQ%Ci2Q3Heq!s3$Q!#Up$g02KJ!#ih$O2dS;wO3!$pw&!un9r!un4Q;qO3eQ6xg02KfS;xQ;I!#>I,jO3S;yO3S;zg02LRS;{!yN$9!sA$!#>N5z!s|'!#>NQ\!#\=,!#>N3x!~g9!#>N>!#5,';]!#>N2t!#>N<!#3A/;eQ!~0HYQ10!#D5$!%oo+Q9[!~/+!}v-4W!}v6S;}!v6]O!um0S;~Q;9Q;^O4Q;_!uFD;!#T7&;mO2!t~2S<0!#3y8!#?/H!s87:}O1S<1O1S<2!#?#1<3!#?:3<4!#?:%<4O2O3S<5Q:|Q;x!#S\,PO1S<6!#>z+!sl$!$v58<1!#?=&jO4S<7!#?=;!v`%!yR2;n!y>,!vv-!vA&!#?/2@Q!#?#+S<8O2S<9!xf4!#?&/<5O2S<:!#?&2VO2Q<:O3dS<;!#?&/<5!#?&'<<!#?&8!uY$O4O2S<=!#?&-!sa$<=!sa$>!#?&S9UQ6T!#:T$<?!#Qr,!zY4y!zY4<@Q;!%w;91!#?R,z!#?R6<AQ;A!#h|0oO2S<B!x%1c!#?O/|O2S<CO2S<DQ;=!#U@D!#3i,v!#3q&ft!#?R%<E!~:,!#>M+<F!#?RD!#BQ%<GQ;`!s=,:]!s=&H!#4[/dQ7xQ:b!t'%I!#?R2|!#?R+<J!t=9!vo2<E!#?R1<KQ;CQ!#UR05D!#Au&S<L!#4Z%\Q<9f[Q4XfZ!#?RA;xQ;mQ;yO3!#<n&f0O5!#<j%;o!#QO+!s4$!#v|$!s5'!#8sP!z0D!x07!#8s?!zN'<A!#8s2u!#8s;!xb1<IQ!wQHYQ10ftO2S<M!y_,9W!wP+!w?-4W!w?6S<N!v07@!u:>!#Br/!$`S$<!&3>0<P!uP,<B!uPD<K!t00<OO2S<QO2!u;4S<R!yW7!#903!#8y-!#f0-!s%G!se-4j!#9/0S!#9B2!sC/T!s95U!#9_&U!#9_$Vg02N0S<WQ!$Tr4!sf$!#9Y&3!#:q%X!s@$SO1S<YQ4oQ<XQ<Y!sr%ZO2S<[!#9d%!v5$!#8|2!uB$5JO1S<\!tb,]O2S<^!xw4S<_!#9/0VO2S<`!#9/1<9O2Q<`O3dS<a!#9/0V!#9/+b!#9/9[!#9/'c!#9//VO1Q<c!sa$dg02N\S<e!#9-+!uR$!#t|$<9Q5eQ<X!s2$ZO3O3S<f!{:8gQ<g!si&<_O2!#:,TYQ75!#5/%h!#PZ,!~{4z!#:,4iQ!#951!#:,7{!#:,7j!#:,3pO2S<k!|=1!$,g/f}O2S<lO2S<mQ;c!#T$D!#4{,w!#5'&fu!#:,&n!#3L+!#9$,o!#:,D!#=T&pQ<D!s=,;:!s=&q!#5m/HQ8wQ;=!t'%r!#:,2}!#:,,s!t=9!#:,2n!#:,2tQ;CQ!#Sw05D!#<P&S<u!#5l%]Q<ff\Q4Xf[!#:,><PQ<QO4S<vQ<vf0O5!$Zi8!wl0!xv-<j!#6A>v!u`%w!#6A0x!#6A,kQ<oO4S<y!#6D,rQ!v:2<!$&2/Q<w!sn%z!u|+!uk'S<{f]f0!um;=Q<fQ<^g02P:S<|Q<8Q<]Q<XQ<Z!$7^%<]O2O5S<}O4!#iw/V!$@n-!#T{0<x!#T^-9o!s7$S<~!#h|'=0!#h|2w!$7?&!sA&!zm$!#Tc34Z!t&%!sq+!#TL39VQ<PO4S=1!#>q'=1Q=1O!&5R$wQ1IO2g02QUS=2fwO1!%E:49V!$8u-!th'!#iZ'V!$8t$=3Q:w!s4$!$8t-!tY/=3!tY$Q=1!#@/Q!#42B!~27!#@/>!zX=!$22-O!#@/1!~d0!z?5!tn9YQ10fuO2S=4!#3a+9p!zT4f]Q4W!zR6S=5Q<{f]Q<^!sD2!#}NK!#>A34sO1S=6!#=H3=7!s958!#=[%=8O2O3S=9!#hP0!#Oq,!sd$!#hP/=6O1S=:!sI&=:O!$;R%4S=;!#P7/!~8D!vO9!#>12@Q!#>%,=<O2S==!vq4!#=~/=9O2S=>!#=~2^O2Q=>O3dS=?!#=~/=9!#=~'=@!#=~8!uQ$O4O2S=A!#=~-!sa$=A!sa$B!#=$TtQ7N!#8&$=C!#N0,!{t4{!#=$3=DQ!#<01!#=$7|!#=$6=EQ;C!#=$0qO2S=F!wg1p!#=$/~O2S=GO2S=HQ<G!#;?-!|1=!}l&x!}|'fv!#=$%=IO2S=!&dk'!#;~+=K!#='C!#@R&=LQ<m!s=,;!&J4$S=M!~i0qQ9SQ;c!t'%N!#='2~!#='+=O!t=9!vr2=IQ:pO2S=PO2S=!&,i'=RQ;AQ!#QV05D!#?T&S=S!{E&^Q==f]Q4Xf\!#hdEo!$A@$!#8Z%!#P8,!#8x+D!#9k$=T!#8V+TQ=T!#PI+!sQ+!#EE$==!$;C$=U!s}%=T!#7\P!zfD!xf7!#7\?!{+'=E!#7\2w!#7\;!y=1=NQ!x+HYQ10fvO2S=V!#7\+:]!w}+!wl-4W!wl6S=!%b=6!}@/!u:4!#AJ/wO2S=XO2S=!'~B/S=Z!uS+S=[Q=F!uVD=R!u-5S=\!yw9!#PXB!#9@1!#Pj@!sb-!'%#$!s$ES=]!s95^!#9x&^!#9x$_Q!#PP+!#pj+!#9h%]!#9z+!#PM$!t[2!$~2-O1S=`!#Pf%=`!t'%aO2S=b!#cL5=[!yd/=\O4S=c!xm9S=d!#9[0_O2S=e!#9[1==O2Q=eO3dS=f!#9[0_!#9[+g!#9[9b!#9['h!#9[/_O1Q=h!sa$iQ!#PV-!uB2!z:%=UO2S=j!uM0f^!~^-!#P}&=aO3O3S=k!{R6!t2,!v/$!sJ?=d!#QCU:bQ7!$g>%=l!#OD,!#3Y3|!$2+&=m!#;D,nQ!#:L1!#;D7}!#;D7o!#;D,;A!vb1L!sl/p+01@!tJ%pQ<p!#9N-!tC9!#5R,y!#5Z&fw!#;:&qO2S=!$jx'!#:5,!$jxD!#>d'tQ=H!s=,<D!s=&u!#6G/MQ9dQ<G!t'%!$jx2!uK$!#;=,!$h3H=!$JA$S=xO2S=y!vj+zQ;:Q!#Rf05D!#=f&S=!$Pu$=|O4f_Q=kf^Q4Xf]!#;@>=UQ=Z!#Mm-4D!s7$!#QVH!y-/=o!#72>!u>$}O2S=~!#9\<!w_&!u6%f0!u5;=Q=kQ4WQ<|Q=<Q4VQ<XQ=a!#Pf%4VO2O5S>0!#Pf'!#OZ%!$tnI!|+D!z37!#<_>!v?=fx!v%6S>1!v+1!sc&vQ=!$qNKwO2S>!tS,!yJ/!y9&>3!y9$4W!w&6S>4!x\N;pO2S>5!x5<!t28!$k@'e!#@T%!u}'S>!&`Q/>!&`Q0GQ1Jf}!sT/7!&asC!&Gr2p+01A!si/8!%`,$>9!tB'8!&;|3p+0!#=g%!sZ$!tB6S>:!'D+0!&ac:9Q3:!&aMC=f1Q!&`~G!&`\E4!u_+;!&`al!&=4$6:O!'nQO?!'p8+>;!'St%:pO2!'[u+!&^{OS><!w-,2QQ10f1Q2qO!'G=%f3!#=j$!'nf+!t:%!&Ie9!&^H%S>=f0p+01E!~H/p+01B!s1,A!#:H$!~K$!sM%!#:Y%fXf_O!&>Q$!&JDS!tz%Q=VQ=P!$uf'>2Q!%8CR;=Q8w!#8}$>>!#PD,!#4z3}!#4z/z!#5&+!%8CBrO2S>!#45@JQ3Nf~!#>M6>@!#5\2y!#5\7AO!%&f3=t!#>l2AO2O2S>BQ=L!#=$-!#5q<!uc3fx!#>l%>C!#6,+!#=d+>D!#>iD!#B4%>EQ=!$f+,<m!s=&F!#8Q/uQ9|Q<p!t'%G!#>i5A!#>i+>H!t@9!#8>4x!w#-Q;`Q!#TB05D!#A3&S>I!#N0%`Q4Wf_Q4Xf^!#8I0J!yw?!yfD!#Dh$>K!#Dh+>LQ>?Q!x<'!vn1>GQ!uZ;7^!v]&M!uF/!u5B!%5r+R6S>N!|BB!#:l$!#<\2!#;_<S>OO2Q>OQ1{Q4>Q>OO2O4Q=!%6$-=YfHO6OBi2R3sfE!s<$ROB!s-QQ9g!%6{-UQ18fmO2S>Pf0O6i2S2H!$<@$S!'a;39N!%F/%N!%F/0!%ZM&9N!s;%!sY->P!sL%>P!sY2!&\T%!sF$!%F`%!%=v,!%<h@9f!y20!u:%n!y2%QO2!%<TE>Q!%<TPf0!uI,!t=%oO2S>R!uS&R!uS1:Z!uS%!sP%!$kQ$!%=71!u0/q!u0%S!%=I&>TQ2O!%=I@!#lb%!sl/sO2S>UO2S>VO2!%=g%!&|N+!$DB%!sQ%rO2S>W!sy06!sU2!%>91>W!%>9$>X!sM&!#Rg&{Q>U!sA&Y!%>~%100!t#'>X!s:$!sq,>Y!t5+!%>Y%SNQ!s{$!#<X%UQ6hQ6jQ6g!t0+f3f2O2!t'/6kf0!&ZwJj!&Zw-f0!t}%!#DG%!#8h,S>!wz%S>[!#C-&Z!#DJ1!#Di%!#Bw2\!&e2A!#KV,S>]!#ET/]!#D81!#DZ%O!&d{R!'iB[6tQ43!#B>+g02So!&Yd8vO6!&d5O!|<'f0O2S>^f1!#Ac'!%6d%6e!#A_9D!'hN$!zh%|O2S>_!#31%_f<O!&Xd-!&dQN!s^%CO4!|H0>WO2S>`O2Q1dQ>W!y,&!#MM,S>a!y,&b!w{'a!#JQ4z!sW/c!y<8d!',IL!#U$$!sx-e!tQ&f!tQ'e!#J`7B!sZ/g!tT8h!&_dj!yf=3xO7S>i!#I%+L!'}9I>^Q44O2S>jQ!'}5,!&^h1!'u<-~O2f>O!'u<-!&^eb6!%K_<!yL%>SO2!%Kg&2O!%Kg+>T!s5%!%Kg'2OQ>T!%Kg'2OQ!%Kg'<N!#|3?!$=<<>ZO2S>k!#A1,l!$:^/8w!$:+M!t081JQ<M!#GS14!$d_+>V!$:L3S>mO4S>nf\Q:2!$4S4!$W6-?g02T!&$H&>aO2S>o!$Y9/4:!$Y4%4:O2O3S>!#;~$!&H|348Q>Z!sK$S>qO2S>r!$XF1>aQ!&jQ148f0!s}%2Q!sU+!&jQ048Q>a!sJ&S>s!$Wu'>oO2S>tQ63Q>aQ64Q>aQ>bQ!~-J>fQ!}&86uQ6w!#On%fUf_O!&fk~48Q>t!uu+s!$WX'V0S>uQ>o!$WX+>pO3S>vO3S>wg02V\Q>!wX$>p!'tz'?Q>wQ>s!&Ja/<NQ!xq$9H!$@BB!#nP1!#nw-!#n}-!#o--!#~j+>!%#V4>!%#V4>!%#V&>!%#V$>{Q:|Q>u!#nK%!$RP->!%#Q0!$k/->!%#D&>pO4S>|!$RP;!};2!|8&r!$DI7>mO4!$@R:9FO1S>}!u=,~O2S?0!|b4!#nr/>{O2S?!%#A29HO2Q?1!%lI2>{!%lI@!u[$O4O2S?2!#nl-!s^$?2!&IOP!$2'=>cO2S?3!#4v+?!$1a07Z!$8a1Q!$1ESJQ=4!#4v<!#G[-tO2S?5O2S?6O2!$-<1S?7O4f]Q?!$9<;LQ6xQ>uQ>kQ>vO3Q>r!&Zc-oQ!#E&&?8Q!#Y\'=5!vV9!u|3^!u|6!t_>!#5&&!}H+!t05!zi8!v'%?8O2S?9!zt<S?:f\Q!zM4!~>:4!~M=!#zC1!sA1!$]o&S?!%yM,S?<!~B3!s$3S?=!~R&?=!~R$?>!%yZ$X;!~T6!sv$!$]~8?!%yu,!%yZ24!$^D$!tA+?Q!%y@$??!tA%@O4S?A!#3-%!vM$!#Q%&g02XmS?B!w/$9Q>VO3O1S?C!~g4!#}^1!~|/E!ur=DO2S?E!ss6!#3T,?FO2S?G!%Zo1?H!#3e@?>O2S?I!#3e1?0O2Q?I!#3e2?>!#3e@!v:$!#3e$J!#3e-!s^$?J!%y0;!|2>!{$/3oQ!#HH%S?!s'$L!$E13!|P'S?M!$DI@!x#%?C!#|Q%?0!%xy+?@O!%xy+?0!%xy6?HQ5gQ?CQ>~Q?DQ?F!%xy%?!&I=$0Q?DO!%xy&?F!'`,%!#Ut$?CQ5S!#3E%!#3:$!#EY&g02YZS?Nf0Q88!tJ$6O2!%kz1!#A5&U!s_/Q?NQ?K!%lN3!#U6/?NQ?8Q>UO2S?O!sM&!sD&!sd$Q!#5x$P!#Tg,!sE'O!#Uc-9CQ?P!t5+!sM$9lQ!sy$1!'1o0?N!'0q$!'GG%V!'F^%?Q!s]&1V!sF'!sU'!sG$!tO-S?RQ?Q!sF,3!+{n'!sF%g02Z7!'G%%!#V&<I!s+$!'Fw&?R!'Fw1!uq$Q3e!yq'!#N>&c!#Oi4|!#N;,?S!#Tu6!#U|:!#DR2!#r;'!';88=!':~l?Q2JQ>;!'/%&?T!#Ns'?T!#p7H!ty'Vf0!'-y$Vf1f!#Nn1!#od$!#Nt'}O2!#Qi+D!vT/U!vT$!#U:g!|2%>VO2S?Vg02ZWS?WQ>UQ>[Q>\!,3{+3SO1S?XO2S?Y!,2M+?XO!+?}&!+T3$!sH%Z!uN'S?[!s/'\!+T6/?X!,2X3?]!+T9/!sk,!v5$0S?^!y/=9Q!#xD168Q?[Q!#T_W!#T@-!'VzTg02\9!yJ$!'Xt,3SO1O3S?_O2!,0;/!z4G?_!'W?+?`!#UxF!#Um$1Hg02\\Q?ZO1!z0+!vt$O2S?a!#U~6!#v9&?!#V%q!#7-%9O2S?bQ?WQ?8!yu&?YQ?\Q?]Q!xK~!xK0!+Xf<3x!#|+,!w/I!+X<$44O2Q!vo4!}o+F!}o,!}l%O!v|r!#:;/bQ?V!%~S3?C!s5%!%~S-?C!%~S7=WQ!$FAX>6O2S?!&+h,!$C`:3o!#gE+!#?_+!$C@%S?dQ!$EsSJQ=V!#L25S?e!#L55u!sH&!$F82S?ff^Q!%w{&?EQ!#D22!$=\4!#YB&!#Jg$=5Q?Mf]Q?G!$W>B!#F;:!#FY-!s%5!sM:4F!#Fn:!s$5S?g!s95h!#J/&h!#Hl$iQ!$nO7!sa$!$Dx6!u/5!s5+4Q3TO!tZ:O1S?j!$EC%?j!tI%kO2S?l!#J7&Mf]Q9J!$WV@?iO2S?m!#HF2GO2Q?m!#HF3i!#HFAl!#HF'n!#HF/iO1Q?n!#HF5?ff^f0!$QL:=!#F{&G!$Dg+?kO3O3Q9JQ<|Q?FQ9I!uw$kQ9QO5O4!$dl+?3!%~\@\!%~\/!%|1F=YO2S?oO2S?!'L:&KS?q!%c~2>c!$ca&?qQ8G!#kx+!%~1->c!sQ&!%~1/>6Q1!%~19]!%~1T=~O2S?rO2S?s!#I/-!%}w1=XO1S?tO!%}w/:=Q!s[+!&oO&:>!sR&uQ!%}O-!sN+!%}O&?p!xk%!%}O'?uO2Q?p!%}OD=X!%}O,Q:@!t>$!%}J'\Q?c!%}J3\!vS$ZQ3[Q?t!%}J,?vQ32Q?t!%r&'?cfIQ!%}J3?tO2S?w!#s8%!%}J+!se$O2Q?w!%}J:!vP$!%}J1>6!%|K,?x!tD$Q8WQ>6Q?x!%}J%>6!s5&!#NU$>6!%}J'?xQ>6!%}J+{Q:DO2!s_$G!$>V+!%}5>>6!%}5A?3!%}5/!zh'!%}5&?3!$k?$?yQ8[!s4$!%}57[Q?y!%uy,O5S?zQ<z!%|_+!s5$!%|_/=W!~I$Q9J!$Uw2:KQ!%zf1!#:`@!#:2':N!zL&{!#:'5f^Q:R!$SN4?|Q:UQ:VQ!%xP3!${Y&?c!%xP3?{Q!%xP]!$Gj=?S!#<Y'!$GB=3oQ!#OK'!#>,+>?Q=sO4S?}!$G>TJQ>2!#>,7~!#>,5v!#>,&!$G[/O4O5f_Q:if^!%tu$]!%tu3?|O2S@0!%tu$@0!%tu0=JQ!%tD,!$u10?r!$NB-=y!s7$S@1!#6q'@2!#6q2=I!%rp&@2Q!$c,1=QQ?oO4S@!$A:%:oQ@3Q@3!%^y5=J!%sa/!s|'!$tF&=JQ:uO3S@4Q:wQ=JQ!%sN;@4!tB$Q@3!$ch/>!'l?&!w|A!wN+:NQ=}O1!wD6f_Q:R!$7=1Q:{Q!%mr1!t6A=zQ?s!t%7;!$P}4Q;2Q;3Q!%kqO!$;i=>7!{a/!$Aw'!$AG13oQ!$LD'!$AC&@5!$BZ'sO2S@6Q>DO4S@7!$<:>;BQ;C!$<%6;0!$>85!y}$!$j03=r!%h:$!z]$@1!%h:0<CQ!%gqMyO2S@8O2S@9O2S@!%|i/>KQ@:O4S@!&:m'S@<!$}a2|!%f_&@<!{U4m!|>&=!{U,=Q@=!{U6<C!%gP/|!%gP0<CQ;NO3S@>Q:wQ<C!%gB<@>!v3&=!{T1!#~E&!wbA!y681JQ>C!%d97@:O2!x82S@?!x;9Q;SQ!%b7=!$Bn$!yg$!y]&Q4XQ!ss'V!y04Q;XQ;YQ!%_xU;cQ9!%DM%@@Q<B!%_x$@6!uyB3N!$0n$!$JY5@A!|84]!|83B!|8+tO2S@!+T/0>!#Pc/p+01BO2O2S@DQ=t!#:,-!tk9!$J_,{!$Jg&fy!$J_%@!%Gj,!$IZ+@!%GjD!$Nk&@GQ>!+VV,=H!s=&H!#33/FQ:\Q=!$+K$@!%Gj2!$3l$!$J_'@!$,jH@!%Gm2@KQ;CQ!$ck05D!$M,&S@!%CT&aQ;Vf`Q4Xf_!#3QD<l!%`A$!~X$@;!#3Q,;iQ@:Q!%_iM!%yZ$@MO2S@N!%_i7@!$05/S@OQ@NO4S@PO!$-I0@!#_[$!%[,1p!sT$Q!sT+!%_R<@!%b&-2!#4s%Q!$-['@:O2S@RQ63Q@9Q!%_M$@8Q!%]aC@R!s}4Q@Q!$,/$Q;x!vM$yO3S@SQ;{Q@:!%]I<@S!sd'!$ymP!}h%!yH:f~!{r9!$V8>!~V+@!%KT3z!#Bv1!$b$+!|L1@IQ@!%KTKy!tM-Q<D!{4+!z{-4W!z{6!v0]!%+_1@TQ@6Q@BO4Q@C!u@D@!%KD&@NO2!t{2S@U!|{9Q<5Q!%[3=!tP%!w<2@O!w$,!tf-!t1&<9!v14Q<;Q<<Q!%YEU<GQ9d!#3X%V!$Z;,!v[3!$B-%!v^3WQ@!+dm9!#8z1A!#8z7X!%FD3uO2S@Y!vA1G!#8_2C!#37$ZQ>E!#6v-!tP9!{k-|!{s'fz!#8_&[!z?,!#7Z,\!#8_C!#;|']Q@!%FD,=!%qw%@^!|]0HQ;9Q=!%ZP$@_!#8_5C!#8_,`!t@9!#8_2[!#8_2aQ;CQ!$]a05D!#;,&S@b!|b&bQ<9faQ4Xf`!#8_A;xQ@N!%YN$!#6j%!%0<,@P!#CM+PQ@P!%0'+!s5$!#4xQ!z9F!x67!#4{?!zW'@X!#4{2{!#4{<!xh0@_Q!wTHYQ10!#;7$!#4{'m!wP+!w?-4W!w?6!v,7W!u4>!#<T/!%zi$@!,-P/S@d!#3E,Y!uJD@a!t00@cO2S@eO2!u84S@f!yT7Q<VQ!%V_'!sI%^!u^4S@gQ<aQ<bQ<d!%'4/!sW%f!v76S@hQ@h!sP&@g!%&-U<pQ9|!|+&i!#Dg,!yx7A!#534jQ!#481!#53:B!#537k!#533vO2S@l!wC1]!#532D!x2%mQ@G!#HYD!{{-}!|''f{!#53&!%TQ,!#4-,!%TQD!#8`'pQ@!+Cy,>!+EN%@q!|m0^Q;_Q>E!t'%r!#535D!#53,!$?`H@!%TT2@tQ;CQ!#H505D!#7Y&S@!%Fh&cQ<ffbQ4Xfa!#53>@dQ@eO4S@vQ@!%TTI!x|/@k!}J?!+`G$@!%TT0@!%TT,@lQ@oO4S@!%IB,@rQ!v:2@!%TT0@w!v+$!uy'!uh'S@zfcf0!uj;!%TQ%Q!%T02<l!%T0<@!%T0/=G!s7$S@{!#UM+|!#UM2}!#f:&!sA&!zL$!%T06!t&$!sq+!#I&3<lQ@dO4S@}!#9S+}Q@}!%T0%}Q1IO2Q=2f}!%T'6<l!%T'/}!%T'0<l!#gj$@~Q:w!s4$!%T':@~!tT$Q@}!#:dQ!#3jE!}g7!#:d?!z2<!$6+-O!#:d1!~A0!yq5!tq9YQ10!#9G$!#3;&=H!z-4fcQ4W!z+6Q@zfcQ<^!sA2Q=9Q!%Qx1!{\D!tD9==!tD4Q=?Q=@Q!%P2U=LQ:!&6@%A0!#Do,!w{7B!#8g3A1Q!#7l1!#8g:C!#8g6A2!%P83wO2SA!'EF0@p!#8g2EO2O2SA4Q@]!#6~-!x;=!yv&~!z-'f|!#8g%A5!xR,!#7b+A6!#8gD!#<<%A7Q@!%P5,@!%;y%A8!zp0qQ<BQ@!$};$A9!#8g5E!#8g+A:!t@9!vu2A5!%;y$A;!vn-<Q;AQ!#H@05D!#;8&SA=!yZ&dQ==fcQ4Xfb!#XXD=G!#p}$!#4_%!%P59@xO4SA>!#4['A>QA>!%P55=U!so%A>!#3XP!z[G!xX7!#3X?!zy'A2!#3X2}!#3X;!y21A9Q!wvHYQ10f|O2SA?!#3[,p!wr+!wa-4W!wa6!v071!u7>!#<u/}!yn%@!#<u/AA!uM+SABQA3!uPDA<!u$5SAC!yf9Q=_Q!%M&7AB!vd/ACO4SAD!um9SAEQ=fQ=gQ!%K^=ABQ=j!sv0fdQ=k!vb7!sf+!t?$!sJ?AE!#H2U=tQ;!+DB%AF!#F,,!zl7C!#6I4GQ!#5N1!#6I:D!#6I7H!%K=<A7!#6?2F!xq%IQ@p!#4V-!tF9!|e,!#Q6%!|p%f}!#6B&J!{9,!#5=,!%_QD!#9o'LQA!+d6,@!+<W%AM!}Z08Q<kQ@]!t'%N!#6B5F!#6B,!$;YHAJ!#6B%P!u8,>BQ!#IL05D!#8h&SAQ!tL%RO4feQ=kfdQ4Xfc!#6B>=UQAA!%K71AA!%K7J!y'/AH!~B?~!u8$!#4c;!wS&!u0%f0!u/;!%K1&!%Jm/}Q!%=&L!{_G!yf:!#7P>!u{=f!%Mv6SAS!un1!sc&NQA!%`WK}O2SAT!y-8!xu'U!xu$4W!vl6!x=H!%Je/!wi1!s|8!$8-'eQ!$}#%!$V@&g!$V@1!$R[%O!%JGQG!vj,SAV!t0/AV!$~b7I!sW,!t?7!$KV-><Q!%EB&K!xr3H!s1,G!#4M$!%EB1FO2f^fe!%EBaA?QA;!$<w'ATQ!%EBR>EQ;!'T2%A!#fn-!{O7D!u[3A!{Z0!%EKBxO2SAX!ze@!#8^&E!#8^5!|42p!%+20!|7-Y!%EN4A!%]<3G!sW$A7!#76-!|I=!ui9f~!uc,!#8z%!#7u+Z!#8zC!#<H%QAI!s:,@m!~~5MQ=FQ@!#zl$A[!#8t5G!#8t,\!t:9!~k5~!u-/@DQ!#IU05D!#;>&SA!uG$O4ffQ4WfeQ4Xfd!~vE!u2&!yiF!#>s0QAXQ!x0'!vb1A[Q!uT2>M!u//!tvB!#3p&!%E+C!#5$$!#6m2!#5p<SA^O2QA^Q!%E+$A^O2O4QAP!$@^,A@fNO6!%DuR!s-,!$uo/!$P|8O7O3eQ9CQ!$pT%LQ?6O3O1!tT,OBQ>qfD!tV,!s|&;}!x0?!&U87>o!wv,!&T~M!xv:Q;|!$=n5!t9'`!&UQ3O4f[Q9H!&WQ4!uw%!%EU%`!%Cr%!uw,i2T2H!#>S$Ti2U2H!,}q$U!$iz$!$ix'10121!$ix,!,{x01!,{x-OB!+&`%g02]9fkQ3e!'h%'!#9M$7u!#:e16c!#:eQ!%Fh&!sh%:Z!%@_2a!#:DB!$^nW3x!%[XLJ!-_q,WO1SA_!-9P+!$_4E44!$c%$A!-rQ04f0Q?5fF!$^t/!$ibN2!}$5Q6of?!s=,!s+$!+}jAn0112K01!$ti$f0!-Yy%Fi2V2b!,}H$VO!#TW&4eO2f9O6i2W3RB!to%Wi2X2EL!s2$Xi2Y2B!tL%Yi2Z2E!s2%Zi2[2D!t^%[i2\2S!s2%\i2]2E!$k{$]i2^3DP!sW%^i2_3ZL!tN%_i2`3ZL!tg%`i2a2Z!t=%ai2b2EU!s2$b!+]x5!}7$g02^XO!+r-&4Ef]!#9D%SA`fO!,vM&!sE%f\O2SAaQ2V!s6&XO2SA!,VI,!$_v/!/&C$fEfDfC!#9q/U!~C$!#>1,f[!#>--SA!,uI%fYO2SAd!#<w4f!-H:$0fVfUO3SA!,t`&A!,t`0Z!sZ9!#@84!t=&ZO2SAgfBQAbQ4UfAf@f?f>OOf=!vI+`8O2f<Q4Xf;!#;J3@fPQ!vR0!vH$fJfI!v$;QAe!tM$AcQAdQ!u45!$3H,!tf:4_!t\53ei2c4SHOK!{%$ci2d4SHB!#4|$di2e2BY!s2$ei2f4DLEN!s4$fi2g3DLO!s3$gi2h2DP!s2$hi2i2RE!s2$ii2j2S!-9y$ji2k2S!s}%ki2l2M!$x{$li2m2FR!s2$!,A9'n2fc!s2$ni2o1F!s1$oi2p2t!-3^$pi2q2t5!s2$qi2r2t!$v?$ri2s2t!#35$si2t3s9v!s3$ti2u2a7!s2$ui2v2a!so%vi2w2a!so%wi2x2a!so%xi2y2a!so%yi2z2a!#8Y$zi2{2a!#8Y${i2|2a!uH%|i2}2t!sJ%}i2~2t!sJ%~i302t!sJ$30i312tp!s2$1i322g!s2%2i332ra!s2$3i342j!sn$34i352j!sn$35i362j!sn%6i373bsh!s3$7i382d!sW%8i391e!s1$9!tL$Ki3:4fil!s:%:i3;1k!s1$;i3<2d!tM%<i3=1f!s1$=i3>3us!s>%>i3?3s!-:0$3?o").
Qed.

(** gzbuffer's return: a negative result goes to the exit with -1 in s9, any other to the join. *)
Lemma c16_walk_ret : forall (rr : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) F fc (m : mem),
  - 2 ^ 63 <= rr < 2 ^ 63 ->
  evt asegs
    (eq (if rr <? 0
         then MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz (-1)) s10 s11
                      t3 t4 t5 t6) F (wz loopP_exit) fc None m (seg_rom asegs)
         else MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (wz loopP_join) fc None m (seg_rom asegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz C16_RA) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros RR. unfold C16_RA, loopP_exit, loopP_join.
  zstep.
  destruct (Z.ltb_spec0 rr 0) as [N|N].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [clear K | exfalso; lia].
    zstep. apply evt_done. reflexivity.
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [exfalso; lia | clear K].
    zstep. apply evt_done. reflexivity.
Qed.

Lemma lor1_small : forall e, 0 <= e < 256 -> 0 <= Z.lor e 1 <= 32256.
Proof.
  intros e He.
  assert (Hall : forallb (fun x => (0 <=? Z.lor x 1) && (Z.lor x 1 <=? 32256)) (map Z.of_nat (seq 0 256)) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In e (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat e). split; [lia|]. apply in_seq. lia. }
  specialize (Hall e Hk). apply andb_prop in Hall. destruct Hall as [H1 H2]. apply Z.leb_le in H1, H2. lia.
Qed.

Section Case16.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis LAWS : env_laws asegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** A call whose post keeps the handle's potential fields ([GzAW/GzPotA.pot_keep]) leaves no more potential (the
    instance: [GzPotA.pot_keep_le]). *)
Hypothesis HPOT_KEEP : forall f0 f1 : option G, pot_keep f0 f1 -> (f1 = None -> f0 = None) ->
  (forall g', f1 = Some g' -> exists g, f0 = Some g) -> hpot f1 <= hpot f0.
(** gzbuffer's entry at the instance's table, and its A contract. *)
Hypothesis PC16 : pc_of FGzbuffer = ZA_GZBUFFER_P.
Hypothesis GZB : gzbuffer_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  cl_live cl_frames RT nstep fk_of cr_of lv_of.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).

Lemma case16A : case_stmtA 16.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 16)) with (wz 0x86698) in HA.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (b :: d') FGzbuffer ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & _ & _ & _ & _ & _ & MI & STK & _).
  destruct HC as ((j0 & j1 & j2 & FR1) & _).
  change (rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2)) in FR1.
  pose proof STK as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  (* the model's operation and the walk to gzbuffer's entry, for each input shape *)
  assert (MAIN : forall (pre rest : list Z) (size : Z),
    b :: d' = pre ++ rest -> 0 <= size <= 32256 ->
    evt asegs (fun ms => exists a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word,
       ms = MS (mkR (wz C16_RA) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz file) (wz size) a2' a3' a4'
                    a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d')))
                    (wz JT_P) (wz (dp + zlen pre)) (wz dp) s9v (wz file) (wz 2147450880) t3' t4' t5' t6')
                F (wz ZA_GZBUFFER_P) fc None m (seg_rom asegs))
      (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
               (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) (wz JT_P)
               (wz (dp + 1)) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
          F (wz 0x86698) fc None m (seg_rom asegs)) ->
    implMA asegs node nstep obsF
      (gbind gops (gzbuffer gops r size) (fun x => let (f0, r0) := x in gret gops (f0, r0 <? 0))) s
      (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
         cr_of hpot k (fs ++ [FGzbuffer]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf).
  { intros pre rest size EPR HSZ WALK.
    rewrite GBIND. rewrite EPR in HW.
    eapply (call_branchA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
              cl_push RT AF nstep Hnobs fk_of cr_of lv_of hpot pc_of stack_of LAWS CLAWS PUSH L_csub CRED LV24 STKB
              HPOT0 FGzbuffer
              (gzbuffer gops r size) _ fst (fun x => snd x <? 0) _ _ _ 0 k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f
              vsh s m Σ r file dp pre rest C16_RA (wz (zlen (b :: d'))) (wz dp) s9v F fc PMc _ cf HK HW FRM ROOM FDO
              MST HA (GZB r file size HSZ API)).
    - exact (fun GZ _ x s' m' a0' H =>
               res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZ
                 (proj1 H)).
    - intros x s' m' a0' (RA & PK).
      exact (res_api_potA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks hpot s m s' m' file r 0 x a0'
               HPOT_KEEP GZF RA PK).
    - intros x s' m' a0' (RA & PK) SZ.
      exact (res_api_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZF RA PK SZ).
    - lia.
    - intros [f0 r0]. apply GRET.
    - rewrite PC16. eapply evt_mono; [exact WALK |].
      intros ms (a2' & a3' & a4' & a5' & a6' & a7' & t0' & t1' & t2' & t3' & t4' & t5' & t6' & ->).
      exists t0', t1', t2', (wz size), a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'.
      split; [reflexivity |]. split; [| constructor].
      split; [split; [exact GZF | reflexivity] | reflexivity].
    - apply bv_eq; vm_compute; reflexivity.
    - intros [r' rr] s' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m'
        (((A0E & _) & RNG & _) & _).
      cbn [fst snd] in A0E, RNG |- *. subst a0'. rewrite gzw_wz.
      apply (c16_walk_ret rr). exact RNG. }
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    apply (MAIN [b] [] 128); [reflexivity | lia |].
    eapply evt_mono; [apply (c16_walk_0 sp1 usp f dp (Z.of_nat k) file b j0 j1 j2); try assumption; lia |].
    intros ms' <-. do 13 eexists. reflexivity.
  - cbn [dec_op_body byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen (b :: e :: d2) - zlen d2) with (dp + zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (Z1 : 0 < zlen (b :: e :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 asegs m dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    apply (MAIN [b; e] d2 (Z.lor e 1)); [reflexivity | exact (lor1_small e ER) |].
    eapply evt_mono; [apply (c16_walk_e sp1 usp f dp (Z.of_nat k) file b e d2 bsh j0 j1 j2); try assumption;
                      unfold zlen in *; cbn [length] in *; lia |].
    intros ms' <-. do 13 eexists. reflexivity.
Qed.

End Case16.
