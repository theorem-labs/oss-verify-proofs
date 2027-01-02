(*                        (api r2          PLAIN, pin            , lps         ): the proof of segment P_S09_E =
   D17b/DP/Tr2/Seg/P_S09_E.{frag_E0a_stmtP, frag_E0_stmtP}, entry target_run+0x3cd4, exit target_run+0x3d14 (16 instructions).
   PORT of the 11-15 texts (plain-tactic sources in w2: D17b/DP/Sp/P_fr_end.v frag_E0a_proof / e0_loop / frag_E0_proof and
   their helpers; D17b/DP/Sp/P_tr_E.v statics_recast and the four walk lemmas tr_E0a / tr_E0_head / tr_E0_body / tr_E0_tail).
   r2 changes, all in the walk (read off the r2 plain pin, symbol plus offset):
   - frame Tr2/PSpFrame: 1328, band A at SPF+80 (11-15: SPF+96), V at SPF+520 (11-15: SPF+536), loop register file
     s4 = SPF+712, s5 = 1, s6 = cfg, s7 = SPF+1096, s8 = statics, s9 = FNV basis, s10 = cfg_len (fixed: no x26 binder), s11 = 255;
   - target_run+0x3cd4: the four [sd zero] of dsl_end store through s8 (11-15: s6); the ihdr pointer is band word SPF+224;
     then [jal memset] returns to target_run+0x3cf4 = P_E0;
   - target_run+0x3cf4: the release head reloads s1 := 0x4010 (band SPF+128) and s2 := 0x2010 (band SPF+120)
     (11-15: s2 := cfg); body target_run+0x3d04 ([ld s0,0(a0)], [jal free]), tail target_run+0x3d0c; exit P_S0 = target_run+0x3d14;
   - spriv has six parts (the op spill word and the line buffer are separate cells on r2); PCONSTS has the prime cell too.
   Section hypotheses = the 11-15 P_fr_end.v hypotheses carried to r2 (RULING R1,    ): FREE (rfree_stmt, unchanged name),
   and from AMP only the two fields this proof uses, as derived laws over the free librep: LR_EMPTY (lr_empty),
   LR_FA_READY (lr_fa_ready). memset: the built r2 lemma D17b/DP/F_memset.memset_spec (w2,    ), wrapped locally. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import F_allocinj RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S09_E.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_S09_E_proof () := KReplay.lz_vm "##]8I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib5Cells4cell00C!skZ4Step8rw_cellsC:!slU4D17b2DP5DPImg5pseg!snf<PDSL_STATICS!v`25Logic2eq!vz>3nat!v4]!vy%:!v2$_sizeK!t6@2!sEA1C!u678eq_ind_rC!yX<length!u;a;!u;%bytes!spaB!sp-_!ti%!w_83and!wAc8!t:%at!sm[3Mem5wr_atC56Stdlib6ZArith6BinInt1Z6of_n!t0]!tw0wf!tw_8!vr%atK!{O9x01I!#4}<Z!{m4!s^,0!ut<2le!#5y=Z01!s`>t!s`@2C;!~\]3Tr28PSpFrame=statics!#4K%!#8C?;bv_unsigned!|`,5Lists7ListDef3nth!slA7Z_to_bv!sh;6firstn!sE;5skipn!uvl5zjunk!u$AD!un-_in_range!sYA:bv_modulusK!}w<1C4!xn&9micromega;ZifyClasses7rew_iff!#;kF!srC5mkrel!#5|77iff_sym!zL34Znat5Nat2Z7inj!tX1!#8t11!sc>9is_nonneg!#7j;!#==$1I!u:5:ZM!uE,!t$$!x\$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#@'<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#=p<!v>%!t8J5!t8E7!t8<!#Dw&2!x9<8B!v;&C!zb@CZ!sT$Checker_sou!xn?bool!#Gm-!sF81!t@A=!t@0C!{^<4find!#9g;3pow!~{23Nat3min!s=7sub!#3vA;!#4j%_rev!tD=min!sC>ax!sC=!tPE6mkapp2!si+5!sh$8PeanoNa!uU,!#5LA!sI/!si7sub!si>;inj_sub_!uC?8max_spec!#?J8or!#?J=8min!sb$!#6ZA2K!y\@!#6Z/2!}$D5Psatz06!sOK!sxL4!}|>3Pol01!#AN?3!u\N!#3^6!#8r+3!sD@!#7:F6!#4fH!sqG!#6DE4!{t+!#Ae$4List<!#Ja$_!#Ai$!sG6=!sG&!#BQ%!#H-Y7InitMem?!#RB&_recastK!#S|e4!skg5!skg1!}T84True!#7j3!sB/1!#Q3;3app!#LB^3le8!#G/k8junk8_C8!#DR76!#SP$!yZ79app_nil_r!v?85False00!s}89!sC$!t$%!#Gu>C!#JR%_!#HX,".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** The r2 walk of target_run+0x3cd4 .. target_run+0x3d14              *)
(* ===================================================================== *)

(** memset through the built r2 contract (F_memset.memset_spec), with Z arguments (11-15 P_libwrap.memset_specZ's text) *)
Definition memset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (dst c len : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(dst, dst + len)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' dst [CB (Z.to_nat len) (repeat (Z_to_bv 8 (c mod 256)) (Z.to_nat len))].

Lemma memset_specZ : forall (dst c len : Z) ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (junk : list byte),
  0 <= dst < 2^64 -> 0 <= len < 2^64 -> dst + len <= 2^64 -> 0 <= c < 2^64 ->
  rw_cells psegs m dst [CB (Z.to_nat len) junk] -> mem_inv psegs m ->
  evt psegs (memset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc dst c len m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_memset) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros D0 L0 DL C0 DST MI.
  pose proof (F_memset.memset_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 c) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m junk) as MS0.
  rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in MS0 by lia.
  eapply evt_mono; [apply MS0; [exact DST| exact MI]|].
  cbv beta. intros ms' PO. unfold F_memset.memset_post in PO. rewrite ?(unsigned_lit dst), ?(unsigned_lit len), ?(unsigned_lit c) in PO by lia. exact PO.
Qed.

(** the statics block is 88 bytes whatever its contents (     lets a range goal skip normalising the cells) *)
Lemma statics_cells_size : forall armed far pad1 pad2 a b c e ih, cells_size (statics_cells armed far pad1 pad2 a b c e ih) = 88%nat.
Proof. reflexivity. Qed.
(** the     extension is one 4096-byte cell (     the size as a Z literal without cbn walking a unary 4096) *)
Lemma allocinj_ext_size : forall l, Z.of_nat (cells_size [CB 4096 l]) = 4096.
Proof. reflexivity. Qed.

(** any 88-byte chunk at dsl.c's statics re-read in the [statics_cells] shape (11-15 P_tr_E.statics_recast, unchanged) *)
Lemma statics_recast : forall m cs, rw_cells psegs m PDSL_STATICS cs -> cells_size cs = 88%nat ->
  exists armed far pad1 pad2 a b c e ih,
    0 <= armed < 256 /\ 0 <= far < 256 /\ length pad1 = 3%nat /\ length pad2 = 3%nat /\ length ih = 48%nat /\
    rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 a b c e ih).
Proof.
  ltac2:(KReplay.run1z (kr_t_P_S09_E_proof ()) [] "#-Dtp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q!sJ%:O1S1;O1pB1000g002]S1<g003=S1=!sX$4BS1>g005HS1?f1g006PS1@f0O4g007_S1Ag0089S1Bg008XS1Cf1!s`$9aS1DQ!s%~!s%~!s%qg00:@S1E!wi%FO1S1GO1S1HO1S1IO1!s>%J!s/%!s$,S1K!s95L!s95M!s95N!s95O!s93!s$cS1PO3g00:_S1QQ1BQ1Cf2O1!s0$AQ1Bf0Q1PO3i201npB0120f0g00;=S1RQ1;g00;]S1Sf2O1O2S1Tg00<gf2g00>8S1Ug00>SS1VQ1?f3Q1@f2!z0$?ZS1W!s:'g00@\S1X!tI&O1!sI$A<S1Yf3O1f1Q!sf%5Q1@f4O4Q1UQ1Yf5!z^$BCS1ZQ1?f6Q1@Q1Sf5O1O4Q!t+%7!s:$!t#$6!t#%Q1Yf7!|9'f0!s5&Q!si%9!si&8!si-:!si,9!vN%[O4f2i213_H0!v0$1i222_H!s2$2i231W!s1$3f1f0O2n20010!s#$12!s-%0i241!sV%4!sK6!s/&O2O6!wJ%Q1T!wK$Q1Sf3O1Q1<Q1;O1S1\g00CHS1]g00CbS1^Q1^g00D@S1_Q!s4$Q1_Q1\!s%$!s//!sA+!s/>!sS%UQ!x3$DZS1`g00E6S1af8O2g00ETS1bf8g00F0S1c!#4z&8!yo'dO2O2!sh%Q1`Q1af7O2Q1bf7Q!sB%S1e!sB$!uZ%RQ1;f6O2S1fQ1GO3S1g!sD35O2S1h!sD&i!sD30O2S1jQ1OO3S1kQ1>Q1?f>!yw%FNS1lf8f7f6f5f4f3f2!w@$9O4O2!s$'i252ih!w^$5O2i261e!s3$6O2i271c!s3$7O2i281b!s3$8O2i291a!s3$9O2i2:4pad2!s6$:O2i2;4pad1!s6$;O2i2<3far!s5$<O2i2=5armed!s7$=g00GeS1mQ1:g00HOS1nQ1;Q1E!}%$HkS1oQ1:Q1aO2S1pO4S1qO2S1rQ1]!x\n!wr%Q!tU$Q!tP+8Q1pO4O2S1s!x3$Q1sQ!xP-!x7%!ww%!w_%!wG'=!|O$lQ1s!wCA!w='!w8'!w3'!w-'!w%'!vy'!vq'!vj%!t}1Hf0!t}&!v9$!v0y7!v0+t!v0&tQ!{Z5!tg3!s\,u!s\&u!s\/!v`7<!v`'tQ1u!vaug00IQS1v!to$Gg00J0S1w!s4$DQ1EO1f0O3O3!vh1!v_g6!v%+x!v%&x!v_F!s\,y!s\&y!s\/!~n,Q!uI'Q!uD16O3O3S1zO2Q1GO3!w76;!w7'x!t'$z!w8k!t`4I!vy-!vpg5!v:+{!v:&{!vpF!s\,|!s\&|!vpQ5!vp%}!vp/!s\>I!sW'~!sW/!wC':!wC'{!tV$}Q1~!wDag00JNS20!tV'J!tV'J!wD%O1!wFC!w=C4!v_'21!v_%21!w=F!s\,2!s\&2!w=Q4!vd$23!w=L!sW&4!w=7!#A2$lQ21Q22Q23Q24Q!vR8!sk&5O1!w[W!sz7K!wNB!wEC3!vg$S26O2S2!#?I$Q27!wHF3!wH+8!s\&8!wHQ!v$$9O3S2:!wKL!sZ$;O3S2<!sZ&S2=!wQ08!wQ'7Q28Q2:Q2<!wQ93!wQ%>O1S2?!vx9!sI$O1S2@!wrM!sp7L!wj9!waC2!wa&AO2S2B!w'&B!#D,&2C!wd?!sb'DO2S2E!sb&E!sb+F!wjJ2O3S2!w+$HO2S2I!w9&J!wpE!s`$KO3S2LO2S2M!s`&N!ws07!ws'BQ2EQ2HQ2L!ws9!st$OO3S2PO1S2Q!wv92!wv'R!wL9!sF+S!x<C!sf7M!x40!x'C1!wG&TO2S2U!wG&U!|fF!s_'VO2S2WO2S2X!sb$W!|lQ1!{E%Y!|iL!sW&Z!#5666!wn'UQ2WQ2YQ2Z!wn9!sk&[O1!wh9!sF&\!sF9L!sF']!sF9M!sF'^O!x-:!sP'Nf0O3g00K]S2_!v}$q!vX&!w9%r!wW%1rg00LPQ1:O1S2`!v}$!sV%2V!sV%!wC+!sD%g00M9S2aQ!}4%!|V%!{u%!{A&!w&/!tZ'!z|$bO2S2c!#Mw$2d!{g?QQ2RQ2S!ux9!{&+eQ2bO9O4S2fO2S2gO2S2hO2S2i!tu%TS2j!#OH/!~W$k!#Rj%AQ1^Q1XQ2kO1S2lQ!#Q8+2g00N;S2mQ2m!s7$!#_=$2n!#XE,2oO3S2pg00N`S2q!t2$^!t;%O1Q1X!t-%!#XW%Bg00OE!tA+f1!sI$f0O1!tW&B!}D$3g00Ob!#U$$O3i2>1y!xB$>i2?1x!s1$?S2rQ2kQ2lg00PES2sQ1^Q2lO2S2tQ1PQ2oQ!s:&oO2S2uO<f3O4S2vQ2pQ!v,,C!#W]$!v#0!s;%O1S2wQ!uU%xQ!uP?2r!sn'2w!tC'wO2!tT'uO<f5O4S2yQ2xg00P_S2zQ1Cf8!t3%{!zH'X!s;+O2S2|Q2zQ1hO1S2}!sH-h!sD%~!#WH$QDS30g00QdS3!vk$<Q3!#bN$RPS32Q1^f1!xr$RnS33!t}$g00SLS34g00T0S35!s;'T[S36g00U:S37Q37g00UZS38g00V:S39Q!sQ&Q36Q!sG$Q!sB%^S3:!sB:WBS3;!tw%WmS3<!v^$aO2S3=g00XPS3>g00Y7S3?!sA$3O2S3@O4g00YZS3AO7S3BQ!t,9Q!t$$Q3@g00Z:S3Cg00Za!s9$!t6%c!zp-3DO2Q1:O3O4Q3AO7O7g00[DS3EQ37O1Q!uT9Q!tKEQ3C!t>'dO2!t++O8g00[f!sa,8O2S3Fg00\Hf0f2Q2sg00]:S3Gg00]ZS3HO2Q1AQ!s6$^:f0f2O2Q3HO3dg00^f!vX%f1O3O4S3Ii2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#Y4$CS3J!su$!#5X%f0O2Q1bf0g00_EQ3D!vY$5O1S3K!#6N$!sQ,!#He$f!#Hd&!#a4$pB1!s|$Lf0Q1tf6O2i2D7__arith!tO$Di2E5cstr0!s5$Ei2F4cstr!s4$Fi2G2S!s@%Gi2H2L!s2%HQ2aQ2FQ2iQ!}k&yQ2xQ2{Q2|Q2}Q2~Q3JQ!tD%uf5O2!t9%!t0%!t$%!sz%!st-JQ2hQ1Q!#47$_bS3MQ1G!#7I%2GO2S3NO2S3O!~J$A!#f4%GO3S3P!vZ$0S3Q!sf+`9S3RQ2k!#<V&O2S3S!s`+Q!t&$!v{%!sh$T!sh'Ug00`PS3V!sO/Q3SO2S3W!sS&!#3c%g00a;S3YQ1cQ2m!{4+Zg00aXS3[Q1ag00b5S3\Q!#7`%3O1O2O2S3]O2S3^Q3ZO3!#4lB3WQ3^g00bRS3_!#7O$!sV'^!tT%c8S3`!s\$!s%$3Yg00cXS3a!u1$Z!#5L%3ZO2S3bQ3SQ3]Q!sq:d;S3c!sq,!s@%!uA$Q3\!#8B%2i2I1m!vO$I!vU'dg00d[S3e!#8E$Q2t!w?'!un'!tT&!u|,BOB!tn&3bO<!y];g00eBS3f!tP%!tb$fO1S3g!sp,S3hO2g00edS3!#X1$b!sT$h!}l%!u7,hO2S3jQ3hO3!|F+3hQ1a!sO,jQ1aO3!|f$!ul'!tB$RQ1;f7O2S3kO1S3!x<0!vX%f>S3mQ3Zf0O2S3nQ!tY+!s9%!t/'Y!sI+o!xl$!tW'f0!wg$!sM'of0!tU%S3p!s[&!u`$qQ1^p-0!wy/f`S3rQ31g00g@S3sg00glS3t!sD%hUS3u!sR$!|P$vg00i>S3w!sD%ig!s-%jH!vj+xQ!sV&!|F,yO3S3zO3g00jfS3{O2S3|Q!tC$Q!s/,sQ!tB$!se'HO2!s7'w!s+$!t#+FO2S3}O3S3~Q3zO3O3Q!sz$40!sq&!s/+!sz,!si+vO3!sn'EO2S41!sd&Q30Q31O1O3!s$'S42!#<`,kRS43Q1^Q!s+%!#<l$2O2S44f3!s5&3O2O4f1g00l0S4!#8l$O4S46Q!#=4%Q34!#<;9lNS47!#:'8!#:\9!#:Y?<Q!}g'48Q3CQ!#<q%2!#3n,49O2S4:!#:t%!#<vEm2S4;Q48!sX&S4<O7!tlX4:Q3>!so,!#<tC4;Q!tv+S4=O7O7S4>Q!#=u'!vr8Q!vmPg00mYS4?!sB7f5O6S4@!uJD4;g00n=S4!}8%!w8%4O2S4B!#@D,!~R%3S4C!#?6'!vcYCQ3>Q3=!vcH!tl$!sS,S4D!tF%!v`A!syAB!sy$!uN$2o!#AT'S4E!s}+4<O8S4FO8O8Q3FQ3I!#@_$!#@S$!#@J$!#@B$i2J4__x!#OA$Ji2K4__x3!s4$Ki2L4__p!#@l$L!#4i-!#5x/2!#5Q&!#5^$!#5m+2!#5m,f0f!wA$GO!}o$H!sh%f4!sD&3Q3\f2!#8f,4I!#87,4I!#87,f3Q1aO3S4JO!tH,3!#Jn$4K!sv,ZO3!#A}$S4L!#B-'!#B4'!s+$J!s+$K!s+$Lf0!#9s&!#9,,;O2S4MO1S4N!#9,-f3Q4Nf1f2f4f8O7!#Bj&M2z6!s2$Mi2N2H!s2%Ni2O2z5!s2$Oi2P2H!s2%P!#B/:O4S4OQ3Ng00n`S4PQ1!#[r04QO6Q2Ig00oAS4!#Rd$GQ2GO3S4SO6Q2aQ2NQ2g!#B-$Q!#Bi/KO2S4TO2S4UQ!#BP&Q!#BK%IO2S4VQ3UQ!#Ax14VO2S4!#Ax%4X!#;U-!#<X+!#A\$2nO1S4Y!xS%ZO2S4[!#A_G4WQ4[!#@g7Q!#AU0Q!#AP'3bQ4VQ4Z!s\:!#A@,3dQ!#@k/IQ4Y!#@a%!ty$!#@\HQ!#@W'3g!s^$S4\O2Q!#@E-!s7$!#@E-4\O2S4]Q4\!{4/\!#@E-4]!#@E53l!th%2!sq$nQ3pQ!#>}3Q!#;j+Q!#;,CQ!#7[qQ!#7;GQ!#76$!#7''!uJ$3S4^!#6~a^!#6~0!#6Q1!#5MF!#5E$!#5=$!#555!#4N:!xe%_!x;/_!x;%!#4<%!#3qT4N!xY&!#3Z7!#3T$!#3N$!#3H$!#3BD`Q4TQ!#3=%!#gJ$4aO6Q2MQ!#33+KO3S4b!#33%dQ2f!~i1NO2S4cQ!#Nk-OO3S4!$+5$0!#3#+4!#_S%4e!{^0!#ML+!$>?&!#]q+S4f!~}%g!sG04!$4'$4h!s,%i!#3:EcQ4g!~\UNQ4f!~\'fO2OBQ1OQ4i!s9'iO2!~bKfO2S4j!~b3j!~b3jO2S4kQ4j!yM/j!~b0k!~b:f!~b&!z[,!#I0;~!s/'zQ41!#Hg'!sM4}!s/'y!sM1!#HP-!#3]+!#HD,44f2Q!#H#'f1!s2,!#4%C!#3_P!#D784O6!#F'G!#3w1f!#3w$l!#3wal!#CwM!tW%!sS+!#CtF!#C?,!t%G!uQ%i!#^U+!#5EN!#5?,!#59$!#CC,\f1!{<&m!zj/m!#B\-0!zi,!s7%2Q2o!#fc&f2Q4i!#BV&!#5Z9!#BG89O2S4nO1S4o!{]'4of1f2f6O5!#5b,!#5VEpQ2c!#5V&!#m-$4qO6g00oc!#l}&f6Q3rQ1=g0113S4rQ!$9n$2BO2S4sO1!sD+28S4tQ1GQ2H!|[%1=Q!sU,EO2S4u!sU'Q!sP&L!sP'g013=S4v!sU$9Q2QO2O1S4w!sU'!s?+RO2!sk,!s<+S!s<8e!s</tQ1OQ2b!}w%1=!#SI-!#SQ+xf5!#8+&!#_f$Ug014BS4yQ1UQ3PQ1UQ!s2%!#}}$!s2%!s+51!#q,6!t0$zO2Q1OO3Q4yO!#s3'S4{O!#s>-0!tS&4U!tS%!s|0!#E{/9!yt%!#uw%!tu+!sv:!#aQ%!sO+T!t&@;!t&,!tn;V!tn<3R!zl&3O2S4|!#Y^+!sy&S4}!tW0!t0;c!t00!s[/!t<24|Q1I!v+6!s+6d!wC0!tF22a!tc'X!sY-X!sw@e!sw$S4~O2S50O2S51O2S52O2S53O2S54O2S55O2g014^S56Q2aQ3XQ55Q4O!t@&54Q!s>%4XQ53Q4`!s>'2!s>'yQ51!s2-0!s2,4~!s2'e!s5$pQ56O4!s$3!~J$qO6Q4TQ4aO6Q3NQ!#M7$MQ!#@o$IQ4SO6Q1YQ4xO1e!wJ$;Q2A!{#$AQ1\!|[$;f0g015:S57!sE$:!s<%!~H'8O2Q!s@&<!s/%g015WS58!}N'?!~;$59!sM&!s?,@!}g$!s<3!#}/6!}h%1!sVJM!sV64z!~g$;O1S5:!~d05;!s/%Q1Sf7O1O!#U9$8!v+'D!v+2Q26Q!v$1f0Q!sj:g016WS5<Q2P!#Q%,J!}$'OO2S5=O2Q!#D|-J!sc&0S5>!#EQ0JO2S5?!sS+!sr%!#e\$!s[-@!#QZ0JQ5?O2S5A!sK$!#B]&YQ3K!#Eg/!#q-$S5BO2S5CQ3K!#E;D5AQ5C!#QOKJQ3K!#ky&KO2S5DQ5?Q5B!#E|T!sp$5D!#QR$!s3'!#EnH!tH%E!#En1!s7$1!#En,5EO2S5FQ5E!#>&,5E!#En-5F!#En8!vf%!sq$mQ3Kf!~|$G!#[[,K!#jU1!sI&H!w9$O!#jU,K!t:,H!#jU'5I!s[&1O2S5J!#RV`!#fXs!v|$KQ3CQ!#f@KQ4;Q5K!#`5&5L!#f;_!so+Q!#ef%5M!#U1~!#U1C5KO3S5N!#H0`5N!#U%?!#G^D5LO8S5O!#UPc!{&/!#c_/K!#c_0KO2Q!#cS%5P!#V'8!y@%Q!|l/Q!#V'0!#c4,K!#c4'5R!#VAU!}H%!#VAiQ5=!#Gf&Jf2O3O6!#7r&PO2!#VC&JQ2OO3O6!vB&\Q1S!#El&w!#Ed,1Q2PO3g017iS5SQ1\!#:x&9Q5:O3!s_$AQ1\f0Q25O3i2Q1l!w]$Qf0Q59g018ES5T!sY%!$ag'\Q59Q2>O3Q5<!$:`54O3S5UO3S5V!#:055UO2S5WO2Q!#9r-!#C_$4O2S5XQ1!x%$YQ!#9^5YO2S5Z!#9^=1XQ5XO1S5[Q1cQ16O1S5\!y?%]O2S5^!#9nHZQ5^!#9nP5DQ5YQ5]!#9cJ5XQ5[!#:L%5[O2S5_Q1KQ5\!s:'\!#dJ&!#9v,!$7F&5X!$7B-5[!#kF$5`!uND!tC$5_!$7&1Q5`!$8J/9!$8J1!t-'a!$8>E!sb$!uO'1[O!$8>/7O4Q5aQ!$86$:O1O1!$83/!s8$O2Q2zQ3k!sB+3lO2Q!$$V/!yC$8O2S5bO1S5c!vK$S5d!#<c2d!#<c2dO2S5eQ5d!~u/d!#<c/e!#<c54o!wU%2!sH$GQ5IQ!#;_a!#9+~!#9+E!#<;$!uJ$3S5f!#94af!#94?!#8ee!#82:!xe%g!x;/g!#82/!#7tT!yu+=!#Jp$h!xh&f3Q5h!#8'fW!#8'&Kf4!#8',5V!#8'-5U!#8'9!#W/'0Q5V!#KC%!#8=-5VO3Q!#88/!#L2=K!$^g%5i!sp%S5j!#8e3!sZ56!#KM$!#8u+jQ!#8p%j!#8p-jQ5i!#8p8Lf6O3S5kO3S5l!#8p6kO2S5m!#8p2fQ1LO2S5n!#8f6nO2S5o!#8f=!$4e$4hO1S5p!#8^$qO2S5r!#8^HoQ5r!#8^TnQ5q!#8^J1fQ3g!#L+&gO2S5sQ1LQ5p!#8^&p!#8^=1f!#7V-3g!#7V%t!#7VC!tC$5s!#7J3t!#8^/;O!$J&5;O1O1S5u!t:&v!#8jE;O1Q5u!uG'u!#8j09O4Q5v!#8j%<!#8j3<!#8j+4n!sB+4o!#8j7:!#TD$pO2S5w!#8d2w!#8d2wO2S5xQ5w!#3O-w!#8d/x!#8d6N!w[%!#8d~!#8d~!#8d:p!#8d$y!#8day!#8d~!#8d?!xe$z!x;/z!#8dj!#\V%{!xh&f3Q5{!#8dfm!#8d&Lf6!#8d-l!#8d/k!#8dEl!#8d6l!#8dMLf7!#8d$|!#8d&}!#8dCLf8!#8d2}!#8d&}!#8d-}Q5|!#8d8Mf8O3S5~O3S60!#8d6~O2S61!#8d15bQ1MO2S62!#8d562O2S63!#8d=5cQ1cQ17O1S64O!sU$5O2S66!#8dG63Q66!#8dS62Q65!#JDKbQ5c!#6/&cO2S67Q1MQ64!s:&!u+$!#JD;b!#JD/c!#7P$68!#;4C!tC$67!#7D268!#8d/=!#8d6=O1O1S69!t:&:!#8dE=O1Q69!uG'9!#8d0;O4Q6:!#8d%>!#8d3>!#8d,M!#8d+N!#8d7<!|#$64O2S6;!#8d1!s7$1!#8d,6;O2S6<Q6;!#3O,6;!#8d-6<!#8d55h!w[%!#8d~!#8d~!#8d9!uJ$3S6=!#8d`6=!#8d~!#8d>!xe%>!x;/>!#8djAO2O1S6?!xh&f3Q6?!#8de61!#8d&Mf8!#8d,60!#8d/~!#8dD60!#8d560!#8dMMf9O3O3S6@!#8d%6A!#8dCMf:!sZ%B!#8g,6A!#8g%6A!#8g,6AQ6@O3Q1Q!sw$!$pD3!so&C!t=+!#s#&!$sS&;!$rr$6D!uB&!si&!$rR2;!sn%E!se1H!se+F!se:I!s`'G!sG%f0!#MvG!s[&H!#s]KL!sY'I!#t8M!sY&J!sY0!sD&Nf;O3!wp$S6KO3S6LO3S6MO!#tL,Q1Sf?!#sW'Q!wJ:K!wJ'N!wJ3!w:+!vu+!ve+!vM'!x@6!u'&O!vn+!tcWL!tc'P!tcW!tK'Q6H!tT,L!tT/!tV;6B!t>hQ6I!tG,K!tG1!uy<!xF'!xA$Q!tVqQ6!%3{&!tV?<!tP$!#>E$j!#>A+!#z['T!ss&2Y!s8'V!s8'Z!s/'[!s/'!#4'&2]!s/'^!uZ,!$/x5f1O3i2R1LpB112Rf:!tX'!#DT$:O2S6R!tc%5SQ1BQ6R!#BE$p-0f0Q4yg018cS6Sn01!%L_$!%LJ&S6!$hZ$6Q56Q1Pf0O6Q6Sg019@S6U!#3}7Q5:Q1pO4!u1&!#3{8!}4$O3!#3y1!saBI!s\'!sE0!|N,!sEAK!sEAL!sEAM!sE'!wN'Q!$$]0!s$%!s;$f0!$mw%4!vY$!#:2$\!wY0!um$!$z^$S6VO2!yG&!y[/!sN-3!sN%W!sN+!w<7!sQ%4f1O3S6X!wHF6X!wH7!saAI!s\'!wH;!sE@K!sEAL!sEAM!sE'!wH+!s6%!wH26XO3!{m&1!vj62!#8F%Y!vk'!{w%!w50!sI&ZO2!|4/6SQ6T!|/1120S6[!|/6Q!|&;!wl&!t0&\!wmG\!wm8\!wmB\!wmA\!wmA\!wmA\!wmA\!wm2\!wm7\!|7N6Q6VO3S6]!|8C8Q6WO3S6^!|9F9!yA$S6_!wKG_!wK8_!wKB_!wKA_!wKA_!wKA_!wKA_!wK2_!wK7_!|:@7Q6YO3S6`!|:=8Q6ZO3S6a!|:5[!|:6b!|:U9!yA$S6c!wmGc!wm8c!wmBc!wmAc!wmAc!wmAc!wmAc!wm2c!wm7c!|:N;Q6]O3S6d!|:C=Q6^O3S6e!|:F>!yA$S6f!wKGf!wK8f!wKBf!wKAf!wKAf!wKAf!wKAf!wK2f!wK7f!|:@<Q6`O3S6g!|:==Q6aO3S6h!|:5b!|:6i!|:U>!yA$S6j!wmGj!wm8j!wmBj!wmAj!wmAj!wmAj!wmAj!wm2j!wm7j!|:N@Q6dO3S6k!|:CBQ6eO3S6l!|:FC!yA$S6m!wKGm!wK8m!wKBm!wKAm!wKAm!wKAm!wKAm!wK2m!wK7m!|:@AQ6gO3S6n!|:=BQ6hO3S6o!|:5i!|:6p!|:UC!yA$S6q!wmGq!wm8q!wmBq!wmAq!wmAq!wmAq!wmAq!wm2q!wm7q!|:NEQ6kO3S6r!|:CGQ6lO3S6s!|:FH!yA$S6t!wKGt!wK8t!wKBt!wKAt!wKAt!wKAt!wKAt!wK2t!wK7t!|:@FQ6nO3S6u!|:=GQ6oO3S6v!|:5p!|:6w!|:UH!yA$S6x!wmGx!wm8x!wmBx!wmAx!wmAx!wmAx!wmAx!wm2x!wm7x!|:NJQ6rO3S6y!|:CLQ6sO3S6z!|:F!yf%S6{!wKG{!wK8{!wKB{!wKA{!wKA{!wKA{!wKA{!wK2{!wK7{!|:@KQ6uO3S6|!|:=LQ6vO3S6}!|:5w!|:6~!|:U!yf%S70!wmF70!wm7!saAI!s\'!wm;!sE@K!sEAL!sEAM!sE'!wm+70!wm670!|:NOQ6yO3S71!|:CQQ6zO3S72!|:FR!yA$S73!wKG3!wK83!wKB3!wKA3!wKA3!wKA3!wKA3!wK23!wK73!|:@PQ6|O3S74!|:=QQ6}O3S75!|:5~!|:576!|:UR!yA$S77!wmG7!wm87!wmB7!wmA7!wmA7!wmA7!wmA7!wm27!wm77!|:NTQ71O3S78!|:CVQ72O3S79!|:FW!yA$S7!#k|F7!#k|7!saAI!s\'!wK<!#k|@!sE@L!sEAM!sE'!wK,!#k|67:!|:@UQ74O3S7;!|:=VQ75O3S7<!|:476!|:6=!|:UW!yA$S7>!wmG>!wm8>!wmB>!wmA>!wmA>!wmA>!wmA>!wm2>!wm7>!|:NYQ78O3S7?!|:C[Q79O3S7@!|:F\!yA$S7A!wKGA!wK8A!wKBA!wKAA!wKAA!wKAA!wKAA!wK2A!wK7A!|:@ZQ7;O3S7B!|:=[Q7<O3S7C!|:5=!|:6D!|:U\!yA$S7E!wmGE!wm8E!wmBE!wmAE!wmAE!wmAE!wmAE!wm2E!wm7E!|:N^Q7?O3S7F!|:C`Q7@O3S7G!|:Fa!yA$S7H!wKGH!wK8H!wKBH!wKAH!wKAH!wKAH!wKAH!wK2H!wK7H!|:@_Q7BO3S7I!|:=`Q7CO3S7J!|:5D!|:6K!|:Ua!yA$S7L!wmGL!wm8L!wmBL!wmAL!wmAL!wmAL!wmAL!wm2L!wm7L!|:NcQ7FO3S7M!|:CeQ7GO3S7N!|:Ff!yA$S7O!wKGO!wK8O!wKBO!wKAO!wKAO!wKAO!wKAO!wK2O!wK7O!|:@dQ7IO3S7P!|:=eQ7JO3S7Q!|:5K!|:6R!|:Uf!yA$S7S!wmGS!wm8S!wmBS!wmAS!wmAS!wmAS!wmAS!wm2S!wm7S!|:NhQ7MO3S7T!|:CjQ7NO3S7U!|:Fk!yA$S7V!wKGV!wK8V!wKBV!wKAV!wKAV!wKAV!wKAV!wK2V!wK7V!|:@iQ7PO3S7W!|:=jQ7QO3S7X!|:5R!|:6Y!|:Uk!yA$S7Z!wmGZ!wm8Z!wmBZ!wmAZ!wmAZ!wmAZ!wmAZ!wm2Z!wm7Z!|:NmQ7TO3S7[!|:CoQ7UO3S7\!|:Fp!yA$S7]!wKG]!wK8]!wKB]!wKA]!wKA]!wKA]!wKA]!wK2]!wK7]!|:@nQ7WO3S7^!|:=oQ7XO3S7_!|:5Y!|:01!|:$`!|:Up!yA$S7a!wmGa!wm8a!wmBa!wmAa!wmAa!wmAa!wmAa!wm2a!wm7a!|:NrQ7[O3S7b!|:CtQ7\O3S7c!|:Fu!yA$S7d!wKGd!wK8d!wKBd!wKAd!wKAd!wKAd!wKAd!wK2d!wK7d!|:@sQ7^O3S7e!|:=tQ7_O3S7f!|:5`!|:6g!|:Uu!yA$S7h!wmGh!wm8h!wmBh!wmAh!wmAh!wmAh!wmAh!wm2h!wm7h!|:NwQ7bO3S7i!|:CyQ7cO3S7j!|:Fz!yA$S7k!wKGk!wK8k!wKBk!wKAk!wKAk!wKAk!wKAk!wK2k!wK7k!|:@xQ7eO3S7l!|:=yQ7fO3S7m!|:5g!|:6n!|:Uz!yA$S7o!wmGo!wm8o!wmBo!wmAo!wmAo!wmAo!wmAo!wm2o!wm7o!|:N|Q7iO3S7p!|:C~Q7jO3S7q!|:Ep+01@!yD$S7r!wNGr!wN8r!wNBr!wNAr!wNAr!wNAr!wNAr!wN2r!wN7r!|=@}Q7lO3S7s!|==~Q7mO3S7t!|=5n!|=6u!|=T!wp&oO3S7v!wpGv!wp8v!wpBv!wpAv!wpAv!wpAv!wpAv!wp2v!wp7v!|@Mp+01BQ7pO3S7w!|CBp+01DQ7qO3S7x!|FIE!yM$S7y!wTGy!wT8y!wTBy!wTAy!wTAy!wTAy!wTAy!wT2y!wT7y!|F?p+01CQ7sO3S7z!|I<!w@&tO3S7{!|L5u!|L6|!|LXE!yS$S7}!wvG}!wv8}!wvB}!wvA}!wvA}!wvA}!wvA}!wv2}!wv7}!|LQGQ7wO3S7~!|LFIQ7xO3S80!|LI!z}%S81!wTF81!wT7!saAI!s\'!wT;!sE@K!sEAL!sEAM!sE'!wT+8!$u-5!s;$!|LAHQ7zO3S82!|L@IQ7{O3S83!|L5|!|L584!|LX!z}%S85!wvG5!wv85!wvB5!wvA5!wvA5!wvA5!wvA5!wv25!wv75!|LQLQ7~O3S86!|LFNQ80O3S87!|LIO!yS$S88!wTG8!wT88!wTB8!wTA8!wTA8!wTA8!wTA8!wT28!wT78!|LCMQ82O3S89!|L@NQ83O3S8:!|L484!|L6;!|LXO!yS$S8<!wvG<!wv8<!wvB<!wvA<!wvA<!wvA<!wvA<!wv2<!wv7<!|LQQQ86O3S8=!|LFSQ87O3S8>!|LIT!yS$S8?!wTG?!wT8?!wTB?!wTA?!wTA?!wTA?!wTA?!wT2?!wT7?!|LCRQ89O3S8@!|L@SQ8:O3S8A!|L5;!|L6B!|LXT!yS$S8C!wvGC!wv8C!wvBC!wvAC!wvAC!wvAC!wvAC!wv2C!wv7C!|LQVQ8=O3S8D!|LFXQ8>O3S8E!|LIY!yS$S8F!wTGF!wT8F!wTBF!wTAF!wTAF!wTAF!wTAF!wT2F!wT7F!|LCWQ8@O3S8G!|L@XQ8AO3S8H!|L5B!|L6I!|LXY!yS$S8J!wvGJ!wv8J!wvBJ!wvAJ!wvAJ!wvAJ!wvAJ!wv2J!wv7J!|LQ[Q8DO3S8K!|LF]Q8EO3S8L!|LI^!yS$S8M!wTGM!wT8M!wTBM!wTAM!wTAM!wTAM!wTAM!wT2M!wT7M!|LC\Q8GO3S8N!|L@]Q8HO3S8O!|L5I!|L6P!|LX^!yS$S8Q!wvGQ!wv8Q!wvBQ!wvAQ!wvAQ!wvAQ!wvAQ!wv2Q!wv7Q!|LQ`Q8KO3S8R!|LFbQ8LO3S8S!|LIc!yS$S8T!wTGT!wT8T!wTBT!wTAT!wTAT!wTAT!wTAT!wT2T!wT7T!|LCaQ8NO3S8U!|L@bQ8OO3S8V!|L5P!|L6W!|LXc!yS$S8!%HAF8!%HA7!saAI!s\'!wv<!%HA@!sE@L!sEAM!sE'!wv,!%HA68X!|LQeQ8RO3S8Y!|LFgQ8SO3S8Z!|LIh!yS$S8[!wTG[!wT8[!wTB[!wTA[!wTA[!wTA[!wTA[!wT2[!wT7[!|LCfQ8UO3S8\!|L@gQ8VO3S8]!|L5W!|L6^!|LXh!yS$S8!%HSF8!%HS7!saAI!s\'!wv<!%HS@!sE@L!sEAM!sE'!wv,!%HS68_!|LQjQ8YO3S8`!|LFlQ8ZO3S8a!|LIm!yS$S8b!wTGb!wT8b!wTBb!wTAb!wTAb!wTAb!wTAb!wT2b!wT7b!|LCkQ8\O3S8c!|L@lQ8]O3S8d!|L5^!|L6e!|LXm!yS$S8!%HeF8!%He7!saAI!s\'!wv<!%He@!sE@L!sEAM!sE'!wv,!%He68f!|LQoQ8`O3S8g!|LE21Q8aO3S8h!|LH22!yS$S8i!wTGi!wT8i!wTBi!wTAi!wTAi!wTAi!wTAi!wT2i!wT7i!|LB20Q8cO3S8j!|L?21Q8dO3S8k!|L5e!|L6l!|LW22!yS$S8!%HwF8!%Hw7!saAI!s\'!wv<!%Hw@!sE@L!sEAM!sE'!wv,!%Hw68m!|LP24Q8gO3S8n!|LF6Q8hO3S8o!|LI7!yS$S8p!wTGp!wT8p!wTBp!wTAp!wTAp!wTAp!wTAp!wT2p!wT7p!|LC5Q8jO3S8q!|L@6Q8kO3S8r!|L5l!|L6s!|LX7!yS$S8!%I1F8!%I17!saAI!s\'!wv<!%I1@!sE@L!sEAM!sE'!wv,!%I168t!|LQ9Q8nO3S8u!|LF;Q8oO3S8v!|LI<!yS$S8w!wTGw!wT8w!wTBw!wTAw!wTAw!wTAw!wTAw!wT2w!wT7w!|LC:Q8qO3S8x!|L@;Q8rO3S8y!|L5s!|L6z!|LX<!yS$S8!%ICF8!%IC7!saAI!s\'!wv<!%IC@!sE@L!sEAM!sE'!wv,!%IC68{!|LQ>Q8uO3S8|!|LF@Q8vO3S8}!|LIA!yS$S8~!wTG~!wT8~!wTB~!wTA~!wTA~!wTA~!wTA~!wT2~!wT7~!|LC?Q8xO3S90!|L@@Q8yO3S91!|L5z!|L592!|LXA!yS$S9!%IUF93!wv7!saAI!s\'!wv;!sE@K!sEAL!sEAM!sE'!wv+93!wv693!|LQCQ8|O3S94!|LFEQ8}O3S95!|LIF!yS$S96!wTG6!wT86!wTB6!wTA6!wTA6!wTA6!wTA6!wT26!wT76!|LCDQ90O3S97!|L@EQ91O3S98!|L492!|L69!|LXF!yS$S9!%IgF9!%Ig7!saAI!s\'!wv<!%Ig@!sE@L!sEAM!sE'!wv,!%Ig69:!|LQHQ94O3S9;!|LFJQ95O3S9<!|LI!z^%S9=!wTG=!wT8=!wTB=!wTA=!wTA=!wTA=!wTA=!wT2=!wT7=!|LCIQ97O3S9>!|L@JQ98O3S9?!|L59!|L6@!|LX!z^%S9!%IyF9!%Iy7!saAI!s\'!wv<!%Iy@!sE@L!sEAM!sE'!wv,!%Iy69A!|LQMQ9;O3S9B!|LFOQ9<O3S9C!|LIP!yS$S9D!wTGD!wT8D!wTBD!wTAD!wTAD!wTAD!wTAD!wT2D!wT7D!|LCNQ9>O3S9E!|L@OQ9?O3S9F!|L5@!|L6G!|LXP!yS$S9!%J3F9!%J37!saAI!s\'!wv<!%J3@!sE@L!sEAM!sE'!wv,!%J369H!|LQRQ9BO3S9I!|LFTQ9CO3S9J!|LIU!yS$S9K!wTGK!wT8K!wTBK!wTAK!wTAK!wTAK!wTAK!wT2K!wT7K!|LCSQ9EO3S9L!|L@TQ9FO3S9M!|L5G!|L6N!|LXU!yS$S9!%JEF9!%JE7!saAI!s\'!wv<!%JE@!sE@L!sEAM!sE'!wv,!%JE69O!|LQWQ9IO3S9P!|LFYQ9JO3S9Q!|LIZ!yS$S9R!wTGR!wT8R!wTBR!wTAR!wTAR!wTAR!wTAR!wT2R!wT7R!|LCXQ9LO3S9S!|L@YQ9MO3S9T!|L5N!|L6U!|LXZ!yS$S9!%JWF9!%JW7!saAI!s\'!wv<!%JW@!sE@L!sEAM!sE'!wv,!%JW69V!|LQ\Q9PO3S9W!|LF^Q9QO3S9X!|LI_!yS$S9Y!wTGY!wT8Y!wTBY!wTAY!wTAY!wTAY!wTAY!wT2Y!wT7Y!|LC]Q9SO3S9Z!|L@^Q9TO3S9[!|L5U!|L6\!|LX_!yS$S9!%JiF9!%Ji7!saAI!s\'!wv<!%Ji@!sE@L!sEAM!sE'!wv,!%Ji69]!|LQaQ9WO3S9^!|LFcQ9XO3S9_!|LId!yS$S9`!wTG`!wT8`!wTB`!wTA`!wTA`!wTA`!wTA`!wT2`!wT7`!|LCbQ9ZO3S9a!|L@cQ9[O3S9b!|L5\!|L6c!|LXd!yS$S9!%J{F9!%J{7!saAI!s\'!wv<!%J{@!sE@L!sEAM!sE'!wv,!%J{69d!|LQfQ9^O3S9e!|LFhQ9_O3S9f!|LIi!yS$S9g!wTGg!wT8g!wTBg!wTAg!wTAg!wTAg!wTAg!wT2g!wT7g!|LCgQ9aO3S9h!|L@hQ9bO3S9i!|L5c!|L6j!|LXi!yS$S9!%K5F9!%K57!saAI!s\'!wv<!%K5@!sE@L!sEAM!sE'!wv,!%K569k!|LQkQ9eO3S9l!|LFmQ9fO3S9m!|LIn!yS$S9n!wTGn!wT8n!wTBn!wTAn!wTAn!wTAn!wTAn!wT2n!wT7n!|LClQ9hO3S9o!|L@mQ9iO3S9p!|L5j!|L6q!|LXn!yS$S9!%KDF9!%KD7!saAI!s\'!wv<!%KD@!sE@L!sEAM!sE'!wv,!%KD69r!|LP30Q9lO3S9s!|LE32Q9mO3S9t!|LH3!yS%S9u!wTGu!wT8u!wTBu!wTAu!wTAu!wTAu!wTAu!wT2u!wT7u!|LB31Q9oO3S9v!|L?32Q9pO3S9w!|L5q!|L6x!|LW3!yS%S9!%KJF9!%KJ7!saAI!s\'!wv<!%KJ@!sE@L!sEAM!sE'!wv,!%KJ69y!|LQ5Q9sO3S9z!|LF7Q9t!'Iv$!|IE8!yP$S9!$;;F9!$;;7!saAI!s\'!wQ<!$;;@!sE@L!sEAM!sE'!wQ,!$;;69{!|IC6Q9v!vo,!|F87Q9!'e,%!|C1x!|C4!|@X8!yG$S9|!wmG|!wm8|!wmB|!wmA|!wmA|!wmA|!wmA|!wm2|!wm7|!|@Q:Q9z!w{,2s!v}+p+03!xK0!s1+1!s1+2l!s1,g!s1,b!s1,]!s1,X!s1,S!s1,N!s1,I!s1,D!s1,?!s1,:!s1,5!s1,0!s1+1k!s1,f!s1,a!s1,!uR,1W!s1,R!s1,M!s1,H!s1,C!s1%f}!s-&x!s-&s!s-&n!s-&i!s-&d!s-&_!s-&Z!s-&U!s-&P!s-&K!s-&F!s-&A!s-&<!s-&7!s-&2!'Fy6!s$cS9}O2!|_99!%Y=F9!%Y=7!saAI!s\'!|O<!%Y=@!sE@L!sEAM!sE'!|O,!%Y=69}O3!$iJ$Ri2S2b!$Vb$Si2T3b3!$:U$T!,om%10112Q0102012112812Qf0O!+vb$R!s^'U3b38!s3$U!s^PV3b37!s3$V!s^PW3b3!&cX$W!s^PX3b35!s3$X!s^PY3b3!#3o$Y!s^PZ3b3!'PS$Z!s^P[3b3!$HK$[!s^P\3b3!s9%\!s^P]3b3!#:,$]!s^P^3b2!yF%^!s^P_3b2!yF%_!s^P`3b2!yF%`!s^Pa3b2!yF%a!s^Pb3b2!yF%b!s^Pc3b!#:7%c!s^Pd3b2!yF%d!s^Pe3b2!yF%e!s^Pf3b2!s9%f!s^Pg3b!#@M%g!s^Ph3b1!yF%h!s^Pi3b1!yF%i!s^Pj3b1!yF%j!s^Pk3b1!yF%k!s^Pl3b1!yF%l!s^Pm3b1!yF%m!s^Pn3b1!yF%n!s^Po3b1!yF%o!s^Pp3b1!s9%p!s^Pq3b1!yF%q!s^Pr2b!yE%r!s]Ps2b!yD%s!s]Pt2b!yC%t!s]Pu2b!yB%u!s]Pv2b!yA%v!s]Pw2b!y@%w!s]Px2b!y?%x!s]Py2b!y>%y!s]Pz2b!s8%z!s]P{2b!y<%{!s]N!s+$8!sW?;O1!#D27f!$SjEf!$Si6!s_AIf!$Rb-6C!s/'N!s/'P!s/'BQ6!%F-3Q1Sf>O1O3e!sL'Q!'s}$!'sJ%QO2O6!'p,/6B!'om$f0!s?3P!s?&!sX4N!s?&4!s?3C!s?&6O6i2|2E4pB212|!s+%i2}2E3!s2$}!s+%i2~2E!#NF$~!s+%i302E1pB2130!s+%Q4ug019_S9~Q1:Q2D!u7$4sQ!s6&!'uk-1SQ4xO1Q1Sf6!uz%!+-v$1P!s+$!#OC$Pf0O!+e/%Q2s!s9%O2Q!-8a$!uI$!sO&C!ss&!-8z$3eO9Q2fe!+kR+i312R!uX$31i322R!u$%2!+k|4!uR$S!s+$Ri331!z3$!#C`%4i342cs!s8$!}P%Io").
Qed.

Local Ltac unf := unfold plregs, P_VH_OFF, P_VH_END, P_FNV_PRIME, P_FNV_BASIS, P_FREE, P_E0a, P_E0, P_E0_BODY, P_E0_TAIL, P_S0 in *.
Local Ltac unband H := unfold const_cells in H; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in H;
                       unfold P_IHDR, PDSL_STATICS, P_FNV_PRIME, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP in H.
Local Ltac reband := unfold const_cells; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed];
                     unfold P_IHDR, PDSL_STATICS, P_FNV_PRIME, ZCAP_4010, ZCAP_2010, ZCAP_80, ZCAP_8010, ZCAP_CMP.

(** ** tr_E0a: dsl_end — target_run+0x3cd4 -> memset's return address target_run+0x3cf4 *)
Lemma tr_E0a : forall (Q : machine_state -> Prop) (SPF cfg cfgl af rep : Z) (k : pconst) (armed far a b c e : Z) (pad1 pad2 ih : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> length ih = 48%nat ->
  rw_cells psegs m (SPF + 80) (const_cells k af rep) -> rw_cells psegs m PDSL_STATICS (statics_cells armed far pad1 pad2 a b c e ih) -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     rw_cells psegs m' (SPF + 80) (const_cells k af rep) ->
     rw_cells psegs m' PDSL_STATICS (statics_cells armed far pad1 pad2 0 0 0 0 (repeat (Z_to_bv 8 0) 48)) ->
     munch [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_E0) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 (PDSL_STATICS + 40)) y11 y12 y13 y14 y15 y16 y17 x18 x19 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 P_E0) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_E0a) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB LIH BD STC MI K. unf. unfold PDSL_STATICS in *.
  assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity.
  pose proof (munch_refl [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold PDSL_STATICS in MU.
  unfold statics_cells in STC. unband BD.
  (* sd x0 8/16/24/32(x24) ; li a2,48 ; ld a0,224(sp) ; li a1,0 ; jal memset *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply (proj1 (rw_cells_app psegs _ PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] [CB 48 ih])) in STC.
  destruct STC as [ST1 ST2]. cbn [cells_size csize Nat.add] in ST2.
  call (memset_specZ (PDSL_STATICS + 40) 0 48); [lia| lia| lia| lia| exact ST2| exact MI|].
  change (Z.to_nat 48) with 48%nat in POST. change (0 mod 256) with 0 in POST. rename MI0 into MI.
  try (replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3cf4)))) with (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3cf4))) by (symmetry; apply ret_pc_even; [lia| reflexivity])).
  name_mem m2.
  assert (STC' : rw_cells psegs m2 PDSL_STATICS ([C1 (Z_to_bv 8 armed); CB 3 pad1; C1 (Z_to_bv 8 far); CB 3 pad2; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
                                          ++ [CB 48 (repeat (Z_to_bv 8 0) 48)])).
  { apply (proj2 (rw_cells_app psegs m2 PDSL_STATICS _ _)). split; [exact ST1| cbn [cells_size csize Nat.add]; exact POST]. }
  eapply K; [reband; assumption| unfold statics_cells; exact STC'| | exact WM| exact MI].
  eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
Qed.

(** ** tr_E0_head: target_run+0x3cf4: b = V.arena; x9 := 0x4010, x18 := 0x2010 (band words); test *)
Lemma tr_E0_head : forall (Q : machine_state -> Prop) (SPF cfg cfgl af rep : Z) (k : pconst) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
  (mv_arena v = 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0x4010) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_S0) fc None m (seg_rom psegs))) ->
  (mv_arena v <> 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0x4010) (Z_to_bv 64 (mv_arena v)) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0x2010) x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_E0_BODY) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_E0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF BD K0 K1. unf.
  pose proof (wf_arena v WF) as R1. unfold zu64 in R1.
  vat_open V. unband BD.
  (* ld a0,696(sp) ; ld x9,128(sp) ; ld x18,120(sp) ; beqz *)
  zstep. zstep. zstep. zstep. destruct (Z.eq_dec (mv_arena v) 0) as [E0|N0].
  - br_t Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_f Br. clear Br. apply K1. exact N0.
Qed.

(** ** tr_E0_body: target_run+0x3d04: next = b->next (x8), up to free's entry *)
Lemma tr_E0_body : forall (Q : machine_state -> Prop) (SPF cfg cfgl A next t : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  0 < A -> A + 16 <= 2^64 -> 0 <= next < 2^64 ->
  rw_cells psegs m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] ->
  evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 P_E0_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 next) x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_FREE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_E0_BODY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros A0 AB NR BLK K. unf.
  (* ld x8,0(x10) ; jal free *)
  zstep. zstep. exact K.
Qed.

(** ** tr_E0_tail: target_run+0x3d0c: b = next; loop test *)
Lemma tr_E0_tail : forall (Q : machine_state -> Prop) (SPF cfg cfgl next : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  0 <= next < 2^64 ->
  (next <> 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 next) x9 (Z_to_bv 64 next) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_E0_BODY) fc None m (seg_rom psegs))) ->
  (next = 0 ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_S0) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 next) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_E0_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros NR K1 K0. unf.
  (* mv a0,s0 ; bnez s0 *)
  zstep. zstep. destruct (Z.eq_dec next 0) as [E0|N0].
  - br_f Br. clear Br. rewrite E0. apply K0. exact E0.
  - br_t Br. clear Br. apply K1. exact N0.
Qed.

(* ===================================================================== *)
(** ** The segment proof (11-15 P_fr_end.v, frag_E0a / frag_E0 part)     *)
(* ===================================================================== *)

(** the six parts of [pactx_ok] the proof reads (stated by projection, so an appended conjunct (RULING R6) does not matter) *)
Lemma pactx_parts {rc : runConstT} : forall F, pactx_ok F ->
  ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
  /\ In (ac_buf F) (ac_lb F).
Proof. intros F H. unfold pactx_ok in H. tauto. Qed.

Section FrEnd.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** 11-15 P_fr_end.v: [Hypothesis AMP : arm_machP ...] (graded package D17b/DP/Sp/P_fr_end.v:47); this proof uses two of its
      fields (RULING      derived laws, named after the field): LR_EMPTY = 11-15 D17b/DslSpec/ArmStmtP.v:372 lr_empty (r2
      Tr2/ArmStmtP.v:377), used as in w2 D17b/DP/Sp/P_fr_end.v:190; LR_FA_READY = 11-15 ArmStmtP.v:376 lr_fa_ready (r2
      Tr2/ArmStmtP.v:381), the 11-15 [Let LR_FA_READY] of P_fr_end.v:50 *)
  Hypothesis LR_EMPTY : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  (** 11-15 P_fr_end.v:48 [Hypothesis FREE : rfree_stmt] (11-15 D17b/DP/RMalloc_iface.v:333; r2 D17b/DP/RMalloc_iface.v:368,
      built in w2) *)
  Hypothesis FREE : rfree_stmt.

  (** one byte read two ways *)
  Lemma byte_cells_agree : forall m A x y, rw_cells psegs m A [C1 (Z_to_bv 8 x)] -> rw_cells psegs m A [CB 1 [Z_to_bv 8 y]] -> 0 <= x < 256 -> 0 <= y < 256 -> x = y.
  Proof.
    intros m A x y [[_ (_ & _ & B1)] _] [[_ (_ & _ & B2)] _] HX HY.
    specialize (B1 0%nat ltac:(cbn; lia)). specialize (B2 0%nat ltac:(cbn; lia)). cbn in B1, B2. rewrite B1 in B2.
    assert (E : bv_unsigned (Z_to_bv 8 x : bv 8) = bv_unsigned (Z_to_bv 8 y : bv 8)) by congruence.
    rewrite !USpTac.unsigned_lit8 in E by assumption. exact E.
  Qed.

  #[local] Abbreviation MINV := (MemInvP librep hp).
  Ltac crng := unfold rclient_range, rclient_write_ok, RLIBC, RCTX, RERRNO, RATP, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn; lia.
  (**      the same range goal, closed (literals only), with the context cleared first so lia does not scan it *)
  Ltac crng_closed := unfold rclient_range, rclient_write_ok, RLIBC, RCTX, RERRNO, RATP, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn;
    repeat match goal with H : _ |- _ => clear H end; lia.

  (* ------------------------------------------------------------------ *)
  (** ** frag_E0a: dsl_end *)
  (* ------------------------------------------------------------------ *)
  (** the arena chain rides across writes to image data (its cells are heap below AddrP.img_lo or above the image) *)
  Lemma arena_chain_frame_img : forall st L m m' W head ar LA,
    arena_chain psegs m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => AddrP.img_lo <= fst iv /\ snd iv <= AddrP.img_hi) W ->
    arena_chain psegs m' head ar LA.
  Proof.
    intros st L m m' W head ar LA CH HP SUB MU WM WB. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5). cbn in R4, R5.
      clear -WB R4 R5 TR E2. induction W as [|[l h] W IHW]; cbn; [exact I|]. inversion WB as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IHW; exact F2].
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma frag_E0a_proof : frag_E0a_stmtP librep hp.
  Proof.
    unfold frag_E0a_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP MI SPR SL DC H0 (cs & CSS & STC) FRM.
    destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof SP as (PA & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    destruct (pactx_parts F PA) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof SPR as ((scr & SCR) & BD & (hn & HN) & (line & LINE) & (loc & LOC) & SAV).
    unfold PCONSTS, P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in BD, HN, LINE, LOC, SAV.
    destruct BD as [BDA BDB].
    pose proof (LR_EMPTY m d (pws c) LA LBL LR H0) as [-> DB0]. rewrite app_nil_r in HP.
    destruct (statics_recast m cs STC CSS) as (armed & far & pad1 & pad2 & a & b & c0 & e & ih & AR & FAR0 & L1 & L2 & LIH & STC').
    assert (FAR : far = 1).
    { pose proof (LR_FA_READY _ _ _ _ _ LR) as FA1.
      pose proof (proj1 (Startup_kit.rw_cells_app psegs m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1] _) STC') as [_ X]. cbn [cells_size csize Nat.add] in X.
      pose proof (proj1 (Startup_kit.rw_cells_app psegs m _ [C1 (Z_to_bv 8 far)] _) X) as [X1 _].
      replace (PDSL_STATICS + Z.of_nat 4) with (PDSL_STATICS + 4) in X1 by lia.
      exact (byte_cells_agree m _ far 1 X1 FA1 FAR0 ltac:(lia)). }
    unfold lregsP in *.
    eapply (tr_E0a _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ps_af s) (ps_rep s) (ac_k F) armed far a b c0 e pad1 pad2 ih m FR fc);
      [lia| lia| exact LIH| exact BDA| exact STC'| exact MEMI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 BD' STC2 MU WM MI'. apply evt_done.
    exists y5, y6, y7, (Z_to_bv 64 (PDSL_STATICS + 40)), y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m'.
    split; [reflexivity|]. split; [exact FRM|].
    unfold PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, RERRNO in *.
    split; [| split].
    - (* EndedP *)
      exists c, LA. split; [unfold VAT in *; unfold P_V_OFF; eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; unfold VSIZE; cbn; lia]|].
      split; [exact REL|]. split; [destruct WF; constructor; dvcbn; assumption|].
      split. { eapply (arena_chain_frame_img st); [exact CH| exact HP| intros b0 Hb0; apply in_or_app; right; exact Hb0| exact MU| exact WM|].
               constructor; [cbn; lia| constructor]. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [| constructor].
               crng. }
      split; [exists armed, far, pad1, pad2; repeat (split; [assumption|]); exact STC2|].
      exists errv. unfold allocinj_cells in *. dvcbn. unfold PAEF_BLOCK, PAEF_EXT, RERRNO.
      destruct ALLOCINJ as (AEF1 & AEF2 & AEF3 & rest & LR' & AEF4).
      split. { split; [| split; [| split]].
        - eapply rw_cells_transport; [exact AEF1| exact MU| exact WM| cbn; lia].
        - eapply rw_cells_transport; [exact AEF2| exact MU| exact WM| cbn; lia].
        - eapply rw_cells_transport; [exact AEF3| exact MU| exact WM| cbn; lia].
        - exists rest. split; [exact LR'|]. eapply rw_cells_transport; [exact AEF4| exact MU| exact WM| try rewrite allocinj_ext_size; cbn; lia]. }            
      split. { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
               split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| cbn; lia]|]. split; [exact F2|].
               split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| cbn; lia]| auto]. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
      pose proof DC as (DP & DCF & _).
      split. { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite to_bytes_length. rewrite DP in *. unfold zlength in *. cbn. lia. }
      split. { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite to_bytes_length. rewrite DCF in *. unfold zlength in *. cbn. lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn; lia]|].
      split. { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2].
               split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| cbn; lia]| eapply rw_cells_transport; [exact U2| exact MU| exact WM| cbn; lia]]. }
      split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a0 Ha. rewrite <- (UR a0 Ha). apply MU. unfold wz. rewrite unsigned_lit by lia. cbn. lia. }
      split; [exact MI'|]. split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]|].
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [cbn; unfold RAUXV_CELL; lia| constructor].
    - unfold spriv, PCONSTS, P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF.
      split; [| split; [| split; [| split; [| split]]]].
      + exists scr. eapply rw_cells_transport; [exact SCR| exact MU| exact WM| cbn; lia].
      + split; [exact BD'| eapply rw_cells_transport; [exact BDB| exact MU| exact WM| cbn; lia]].
      + exists hn. eapply rw_cells_transport; [exact HN| exact MU| exact WM| cbn; lia].
      + exists line. eapply rw_cells_transport; [exact LINE| exact MU| exact WM| cbn; lia].
      + exists loc. eapply rw_cells_transport; [exact LOC| exact MU| exact WM| cbn; lia].
      + eapply rw_cells_transport; [exact SAV| exact MU| exact WM| cbn; lia].
    - eapply (presP_of_munch2 F st LA); [exact HP| exact CE| lia| exact MU| exact WM|].
      constructor; [right; unfold PLIB_W_LO, PLIB_W_HI; cbn; lia| constructor].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** frag_E0: the arena release loop *)
  (* ------------------------------------------------------------------ *)
  Lemma bptr_eqb_true : forall p q : bptr, bptr_eqb p q = true -> p = q.
  Proof.
    intros [c1 z1] [c2 z2] E. unfold bptr_eqb in E. cbn in E. apply andb_prop in E. destruct E as [E1 E2].
    apply KEv.aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
  Qed.

  Lemma lb_remove_notin' : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
  Proof.
    intros p LB. unfold lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
    rewrite filter_cons. cbn [map In] in H. destruct (decide _) as [Y|N].
    - rewrite IH; [reflexivity|]. intros H'. apply H. right. exact H'.
    - exfalso. destruct (bptr_eqb (blk_id b) p) eqn:E.
      + apply H. left. apply bptr_eqb_true in E. exact E.
      + apply N. cbn [negb]. exact I.
  Qed.

  Lemma lb_remove_mid : forall L1 b L2, List.NoDup (map blk_id (L1 ++ b :: L2)) -> lb_remove (blk_id b) (L1 ++ b :: L2) = L1 ++ L2.
  Proof.
    intros L1 b L2 ND. pose proof (List.NoDup_remove_2 _ _ _ ltac:(rewrite map_app in ND; cbn [map] in ND; exact ND)) as NI.
    rewrite in_app_iff in NI.
    induction L1 as [|x L1 IH]; cbn [app].
    - unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
      + exfalso. unfold bptr_eqb in Y. rewrite (proj2 (KEv.aptr_eqb_eq _ _) eq_refl), Z.eqb_refl in Y. exact Y.
      + apply lb_remove_notin'. intros H. apply NI. right. exact H.
    - unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
      + f_equal. apply IH. { cbn in ND. inversion ND; assumption. } intros [H|H]; apply NI; [left; right; exact H| right; exact H].
      + exfalso. apply N. destruct (bptr_eqb (blk_id x) (blk_id b)) eqn:E; [| exact I].
        apply bptr_eqb_true in E. exfalso. apply NI. left. left. exact E.
  Qed.
  Lemma rheap_pres_rpres : forall L SP (X : Z -> Prop) m m', rheap_pres L SP m m' -> rpres L SP X m m'.
  Proof. intros L SP X m m' H a Ha HC _. exact (H a Ha HC). Qed.

  Lemma arena_chain_rpres : forall L SP X m m' head ar LA,
    arena_chain psegs m head ar LA -> rpres L SP X m m' -> (forall b, In b LA -> In b L) -> (forall a, X a -> SP <= a) -> SP >= AddrP.img_hi ->
    (forall b, In b L -> blk_addr b + blk_size b <= SP) ->
    arena_chain psegs m' head ar LA.
  Proof.
    intros L SP X m m' head ar LA CH PR SUB XS SPL BND. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - pose proof (BND _ (SUB _ (or_introl eq_refl))) as BB. cbn in BB.
      eapply rpres_rw_cells; [exact PR| exact CELLS| |].
      + right; right. exists (b', A, sz). split; [apply SUB; left; reflexivity| cbn; lia].
      + cbn. intros a Ha Xa. pose proof (XS a Xa). lia.
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  (** the release loop from its body's entry target_run+0x3d04 (x10 = the current block, non-NULL; x9 = 0x4010 and
      x18 = 0x2010 already reloaded) *)
  Lemma e0_loop : forall ar LA F K (d : DS) st (m m0 : word -> option byte) (c : vmc) head (s : pslots) sv errv
      (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) FR fc,
    spctx_ok F K -> dconst K d ->
    arena_chain psegs m head ar LA -> head <> 0 -> RHEAP st (ac_lb F ++ LA) m ->
    VAT psegs m (ac_sp F + 520) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= mv_arena c < 2^64 ->
    statics0 m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m ->
    stk psegs m (ac_lo F) (ac_sp F) -> rauxv_ok m (ac_ab F) ->
    spriv F s sv m -> presP F (winF F) m0 m -> frm0 fc ->
    implM psegs (free_blocksD raw_free ar d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
           ms' = MS (lregsP F y1 y5 y6 y7 y8 (wz 0x4010) y10 y11 y12 y13 y14 y15 y16 y17 (wz 0x2010) x19 y28 y29 y30 y31) FR' (wz P_S0) fc' None m' (seg_rom psegs)
           /\ frm0 fc' /\ snd r = d /\ FreedP hp F d st' m' /\ spriv F s sv m' /\ presP F (winF F) m0 m')
      (MS (lregsP F x1 x5 x6 x7 x8 (wz 0x4010) (wz head) x11 x12 x13 x14 x15 x16 x17 (wz 0x2010) x19 x28 x29 x30 x31) FR (wz P_E0_BODY) fc None m (seg_rom psegs)).
  Proof.
    induction ar as [|[p t] ar IH]; intros LA F K d st m m0 c head s sv errv x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 FR fc
      SP DC CH HNZ HP V REL WF AR S0 ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX SPR PR0 FRM.
    { destruct (arena_chain_nil_inv _ _ _ _ CH) as [_ E0]. exfalso. exact (HNZ E0). }
    destruct LA as [|[[p' A] sz] LA]; [cbn in CH; contradiction|].
    cbn in CH. destruct CH as (-> & -> & -> & A0 & TR & next & CELLS & CH').
    pose proof SP as (PA & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    destruct (pactx_parts F PA) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (arena_head_range st _ m next ar LA CH' HP ltac:(intros b Hb; apply in_or_app; right; right; exact Hb)) as NR.
    assert (CFR : 0 <= ac_cfg F < 2^64).
    { pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5). pose proof ATOP_hi. unfold zlength in *. lia. }
    unfold lregsP, plregs, wz in *.
    cbn [free_blocksD].
    (* next, to free's entry *)
    apply implM_prefix.
    eapply (tr_E0_body _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) A next t m FR fc); [lia| lia| exact NR| exact CELLS|].
    apply evt_done.
    eapply implMD_bind with (Q1 := fun q st' ms' =>
        rfree_post (Z_to_bv 64 P_E0_TAIL) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (Z_to_bv 64 next) (Z_to_bv 64 0x4010)
                   (Z_to_bv 64 0x2010) x19 (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END))
                   (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 255)
                   FR fc st (ac_lb F ++ (p, A, t) :: LA) p (ac_lo F) (ac_ab F) errv m (fst q) st' ms' /\ snd q = d).
    { eapply implMD_liftP.
      - unfold rfree_stmt in FREE. unfold P_FREE.
        eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m st (ac_lb F ++ (p, A, t) :: LA) p A t (ac_lo F) (ac_ab F) errv);
          rewrite ?unsigned_lit by lia.
        + exact HP.
        + apply in_or_app. right. left. reflexivity.
        + exact AUX.
        + lia.
        + exact ST.
        + exact CE.
        + unfold RFREE_STACK. lia.
        + unfold RATP, RERRNO in *. exact ERR.
        + exact MEMI.
        + reflexivity.
        + reflexivity.
      - intros a st' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros [] d2 st2 ms2 [PO E2]. cbn [fst snd] in PO, E2. subst d2.
    unfold rfree_post in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR & FA & SOE & HEAP').
    rewrite (unsigned_lit (ac_sp F)) in ST' by lia. rewrite (unsigned_lit (ac_sp F)) in HPR by lia. rewrite (unsigned_lit RMallocRep.RATP) in ERR' by (unfold RMallocRep.RATP; lia).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    change p with (blk_id (p, A, t)) in HPR, HEAP'. rewrite (lb_remove_mid _ _ _ ND) in HPR, HEAP'.
    unfold P_E0_TAIL. rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x3d0c))) by lia.
    (* everything the loop carries rides across the free *)
    pose proof (rheap_pres_rpres _ _ (fun _ => False) _ _ HPR) as PR.
    assert (BND : forall b, In b (ac_lb F ++ LA) -> blk_addr b + blk_size b <= ac_sp F).
    { intros b Hb. assert (Hb' : In b (ac_lb F ++ (p, A, t) :: LA)) by (apply in_or_app; apply in_app_or in Hb; destruct Hb; [left; assumption| right; right; assumption]).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb') as (_ & _ & _ & R4 & _). lia. }
    assert (T : forall A1 cs, rw_cells psegs m A1 cs -> rclient_range (ac_lb F ++ LA) (ac_sp F) A1 (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A1 cs).
    { intros A1 cs H R. eapply rpres_rw_cells; [exact PR| exact H| exact R| intros; exact (fun x => x)]. }
    assert (CH2 : arena_chain psegs m' next ar LA).
    { eapply (arena_chain_rpres (ac_lb F ++ LA) (ac_sp F) (fun _ => False)); [exact CH'| exact PR| intros b Hb; apply in_or_app; right; exact Hb| intros a Fa; destruct Fa| lia| exact BND]. }
    assert (V2 : VAT psegs m' (ac_sp F + 520) c) by (unfold VAT in *; apply (T _ _ V); left; lia).
    unfold PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, RERRNO, RATP in *.
    assert (S02 : statics0 m').
    { destruct S0 as (armed & far & pad1 & pad2 & AR1 & FAR & L1 & L2 & STC). exists armed, far, pad1, pad2. repeat (split; [assumption|]).
      apply (T _ _ STC). rewrite statics_cells_size. crng_closed. }   (*      the goal is closed arithmetic: lia over an empty context *)
    assert (AEF2 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d).
    { destruct ALLOCINJ as (Q1 & Q2 & Q3 & rest & LR' & Q4). unfold allocinj_cells.
      split; [apply (T _ _ Q1); crng|].
      split; [apply (T _ _ Q2); crng|].
      split; [apply (T _ _ Q3); crng|].
      exists rest. split; [exact LR'|]. apply (T _ _ Q4). rewrite allocinj_ext_size. crng_closed. }   (*      no unary 4096 through cbn *)
    assert (SO2 : stdout_file m' (ps_so st2)).
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
      split; [apply (T _ _ F1); crng|]. split; [exact F2|].
      split; [apply (T _ _ F3); crng| auto]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof DC as (DP & DCF & _).
    assert (PAY2 : bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d))).
    { eapply rpres_bytes_at; [exact PR| exact PAY| | intros; exact (fun x => x)]. right; right. exists (ac_buf F).
      split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length. rewrite DP in *. unfold zlength in *. lia. }
    assert (CFG2 : bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))).
    { eapply rpres_bytes_at; [exact PR| exact CFG| | intros; exact (fun x => x)]. right; right. exists (ac_buf F).
      split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length. rewrite DCF in *. unfold zlength in *. lia. }
    assert (UP2 : stdout_ptr_cells m').
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2].
      split; [apply (T _ _ U1)| apply (T _ _ U2)]; crng. }
    assert (UR2 : prelro_cells0 m').
    { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. eapply rpres_none; [exact PR| lia| | intros X; exact X| apply UR; exact Ha].
      right; left. unfold ralloc_static, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, RERRNO, RATP. lia. }
    assert (SPR2 : spriv F s sv m').
    { destruct SPR as ((scr & Q1) & Q2 & (hn & Q3) & (line & Q3b) & (loc & Q4) & Q5).
      unfold spriv, PCONSTS, P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in *. destruct Q2 as [Q2a Q2b].
      split; [exists scr; apply (T _ _ Q1); left; lia|].
      split; [split; [apply (T _ _ Q2a); left; lia| apply (T _ _ Q2b); left; lia]|].
      split; [exists hn; apply (T _ _ Q3); left; lia|]. split; [exists line; apply (T _ _ Q3b); left; lia|].
      split; [exists loc; apply (T _ _ Q4); left; lia| apply (T _ _ Q5); left; lia]. }
    assert (PR2 : presP F (winF F) m0 m').
    { eapply presP_trans; [exact PR0|]. eapply (presP_of_rpres F st ((p, A, t) :: LA) (fun _ => False)); [exact HP| | lia| intros a Fa; destruct Fa].
      eapply rpres_weaken; [exact PR| lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Fa; exact Fa]. }
    clear T PR HPR V S0 ALLOCINJ SO PAY CFG UP UR SPR PR0 ERR MEMI ST AUX CELLS.
    (* b = next; test *)
    apply implM_prefix.
    eapply (tr_E0_tail _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) next m' FR fc); [exact NR| |].
    - (* another block *)
      intros NZ. apply evt_done.
      eapply (IH LA F K d st2 m' m0 c next s sv errv); try eassumption.
    - (* done: the arena list is exhausted too *)
      intros ->. apply evt_done.
      destruct ar as [|[b0 tb0] ar']; [| destruct LA as [|[[b' A'] sz'] LA']; cbn in CH2; [contradiction| destruct CH2 as (_ & _ & E0 & A0' & _); lia]].
      destruct (arena_chain_nil_inv _ _ _ _ CH2) as [-> _]. rewrite app_nil_r in HEAP'.
      cbn [free_blocksD]. apply implMD_ret. apply evt_done.
      exists (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3d0c))), t0, t1, t2, (Z_to_bv 64 0), (Z_to_bv 64 0), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m'.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR2| exact PR2]].
      exists c. split; [exact V2|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HEAP'|]. split; [exact S02|].
      exists errv. repeat (split; [assumption|]). exact AUX'.
  Qed.

  Lemma frag_E0_proof : frag_E0_stmtP hp.
  Proof.
    unfold frag_E0_stmtP. intros F K d st m s sv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP EN SPR SL DC DINV FRM.
    destruct EN as (c & LA & V & REL & WF & CH & HP & S0 & (errv & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX)).
    pose proof SP as (PA & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    destruct (pactx_parts F PA) as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & BD & (hn & HN) & (line & LINE) & (loc & LOC) & SAV).
    unfold PCONSTS, P_BAND_OFF in BD. destruct BD as [BDA BDB].
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; exact Hb)) as HR.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { pose proof DC as (DP & DCF & _).
      eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
    unfold lregsP in *.
    unfold arena_releaseD. apply implM_getD.
    apply implM_prefix.
    eapply (tr_E0_head _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ps_af s) (ps_rep s) (ac_k F) c m FR fc); [lia| lia| exact V| exact WFC| exact BDA| |].
    - (* empty arena *)
      intros E0. apply evt_done. rewrite E0 in CH. destruct (d_arena d) as [|[b t] ar] eqn:EA.
      2:{ destruct LA as [|[[b' A] sz] LA']; cbn in CH; [contradiction| destruct CH as (_ & _ & E00 & A0 & _); lia]. }
      destruct (arena_chain_nil_inv _ _ _ _ CH) as [-> _]. rewrite app_nil_r in HP.
      cbn [free_blocksD]. apply implMD_ret. apply evt_done.
      exists x1, x5, x6, x7, x8, (Z_to_bv 64 0), x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|]. split; [| split; [exact SPR| apply presP_refl]].
      exists c. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact HR|]. split; [exact HP|]. split; [exact S0|].
      exists errv. repeat (split; [assumption|]). exact AUX.
    - (* at least one block *)
      intros NZ. apply evt_done.
      eapply (e0_loop (d_arena d) LA F K d st m m c (mv_arena c) s sv errv); try eassumption. apply presP_refl.
  Qed.

  (** the segment: both fixed statements of P_S09_E *)
  Lemma P_S09_E_seg : frag_E0a_stmtP librep hp /\ frag_E0_stmtP hp.
  Proof. split; [exact frag_E0a_proof| exact frag_E0_proof]. Qed.
End FrEnd.
(* Check / Print Assumptions of P_S09_E_seg: in the audit file P_S09_E_check.v (     no sentence over 2 s here) *)
