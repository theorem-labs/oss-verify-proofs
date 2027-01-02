(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_ikit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 35 of its 56 lines of code are new or changed and 89 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(** * GzU.UGiKit — U5: GzI/GiKit on gzio's patched UBSan image ([usegs])

    What the read side's inflate segments at U take from the inflate kits: GzI/GiKit's pieces over U1's moved deflate
    kit ([U.Z_dkit]'s stepping tactic, [U.Z_drep]'s zcalloc / zcfree and RELRO), with the UBSan link's addresses
    (GzU/UGiPcs has the callee entries).  One addition: UBSan's alignment checks
    ([andi rX, p, 7; bnez rX, trap]) leave a branch on [Z.land p 7]; [br_false] reads it as [p mod 8]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Export Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Export Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Export UGiPcs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UGiKit () := KReplay.lz_vm "##EZI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!sF<3sub!sC=powK!t`?2!sD=8positive!sKI3!t6@1!tq<7div_modC!v973not!uS=add!sC=mul!sC=div!sC<=mod_pos_boun!t/=2lt!x<83and!x=>2le!tHAneg!tH25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!z6;1!u:29Datatypes:comparison!uE>7!sL%!uJ=>pow!vl$nonneg!vQ84True!t3>:pow!sf&K!t};4list02I4!sj&9micr!v1$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!|^@!t_L2!vP<3nat!sEC1!vBN2!taK5!sOK7!tLN1!y0B!{O=!sF%!x|76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|37!sJF4K!uHL1!|7>5PExpr!sI8!st13Op2!y9?!us$!sF=6option!xW8!tZ24!sIE!#<=G!umF3!sIE5!wRF5!v\I3!sMI5!tcE7!#50=N02!{$<8B!u%&!sH6!~u-CZ!sT$Checker_sou!{]?bool00K!sFA1!t@A=!t@0!sR6!~M&4f!}85!#;H$5Fals!#;I>4of_NC45stdpp9bitvector;definitions8bv_swrap".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Notation mem := (word -> option byte) (only parsing).

(** inflateEnd's return from its zfree of the state (GzU/UGiPcs has GI_INFLATERESET2 / GI_INFLATEEND). *)
Definition PC_GIE_RET2 : Z := 0x1c9e0.
Definition GI_ZS_SIZE : Z := 112.

Lemma bv_swrap32_eqm : forall a b, (a - b) mod 2^32 = 0 -> bv_swrap 32 a = bv_swrap 32 b.
Proof.
  ltac2:(KReplay.run1z (kr_t_UGiKit ()) [] "##e4p%1p%2p'2g0000S10Q10g000NS11!s1&hS12g001HS13f1f0O!s4$eS14g002BS15g002`S16g003ES17O1O1S18Q15Q16!s%1!sB&9O1S1:!s2%;O1S1<O2S1=!t%$3jS1>O3g004HS1?Q1=Q18!s@$4iS1@Q!tg$Q18Q1>O3S1AO1!s9'=g005BS1Bg005_S1CQ18g006<S1D!sm'S1EO2Q12!s6,FO2O3pB1000g006YS1G!tB-7@S1HQ1>!sS&Ig007\S1Jg0087S1K!sA$FO2Q1HQ1F!sL$O2!st+8SS1L!st'!sI$!u,$2Q1J!s4'!sb$K!sb$>!sb09:S1M!sb,A!u\'E!uo$!sM,`S1N!sM6FQ1=!sM'!s[$!s:%0Q1?Q1Bf9f1O2Q1=O2Q!vr,=!vr&OO1S1P!s<'Bf:f2O2S1QQ1BQ1C!sN$DQ1Q!se$!vl&!s3'!tA,G!s;'Q!v_&=O2S1R!uq$!vU%2Q1Bf;f3O2S1S!sF&T!sV&T!sv&!st'LQ!sI&!sD$!tw$2S1U!vg'=!st&<f4O2S1V!st&W!v{&W!v{0Q1MQ!sI&Q1O!u]'DQ1Bf=f5O2S1X!sC&!w/+Q1NQ!s<+!sY+!tA$>f6O2S1Y!sC&Y!sY,DQ!s<+!sS'?f7!w=+!wQ'?f8!s:+!w;-@f9O2S1Z!w;1Z!w;/Z!w;7!s;%Q!w05Af:O2S1[!v:&\!vj&\!w05!sI%Q!v}5Bf;O2S1]!si&^!v}&^!v}5]!v}8Cf!~G$_!v}8_!v}8Df!t9$`!sC&`!v}0`!v}2Ef>!v}23fGf!|q$!#4:4!s%e;O1!s$YS1aO!}//a!}/&b!#4{+3fHfGO2S1c!xo'a!ui$cQ1a!xo+!s3'!xo0!s;%!}+'aO2S1d!xz13fIfHO2S1e!sF&f!sV&f!sv&!xz-e!st,a!#4j/a!sq&JfIO2S1g!sq&h!y&&h!y&5!sI%Q1b!y&-3fKfJO2S1i!sC&!y&1i!sY3!tA$LfKO2S1j!sC&j!y&0!s<'!sS'MfLO2!s:'f5g00:FS1kg00:`S1lg00;FS1m!vK'O2Q1deO1!vP+f0!uu$f0!sE&f=Q1kQ1lQ!sZ&!}E&ReS1n!s]/!#8@$f8!sH&fEQ!sF1@!sF%@!sF'M!s}18!s}%IeS1o!s]/H!s]%H!sH&g00;gQ18Q1<!sU$!xT'!s4$R!v5%S1p!v>'K!#:i+qg00<OS1rg00<k!si%f1O3pB0000i202HapB0120Q1qQ1r!sc'=!xB'pB1120f1Q!to%p!w9$!s%9g00=OS1sg00=oS1tg00>[S1ug00?GS1v!sI%@0S1w!s1&Y!s-%A:!#>r$2S1xg00AXS1y!s@%BAS1zQ!s%7g00B`S1{!|w%|O1S1}O1S1~O1S20O1S21O1S22O1S23O2S24O3Q!tR$Q!tM$Q1xQ!t4$Q20O2S25!sE,!s<$1|O2S26!sY91zQ!tH$2S27O3!s;'{O2S28O3!s$%g00C?S29Q!uo'Ck!s-%DT!sT$aO2Q28O3S2:!tG1zQ23!t&%;!s?02!yA$!s7/!sK$<!s:&25!tz:}O2S2=O3Q26!tj'!tn&E=S2!}u$Q1sQ1tQ1u!sr'4!s{<26O3S2?!sF'7Q!uh,Q!uc'Q!uI,!s]+;!v~+!t'+!sC,<!wC3~!ua+2=Q2?!u-/Q!u%%g00EiQ1tO1!uC&FI!s4$g00FiS2@!sb$!s+,g00GGS2AQ10f7O2f4g00GeS2BQ10O1O4f2!sT'!sI$9O2f5Q!sD+O4f1!st/!sL&8O2f9!sL,f3!s>&6O2O4O4g00HC!sB$g00HaS2Cg00IES2D!s;'J0S2Eg00JOS2FQ2Fg00JoS2GQ2CQ!sL&Q2EQ!sB$Q2Gg00KOS2H!sB:L3S2I!sB;WS2J!u~%MBS2KQ!zA&S2Lg00MeS2MQ!s<&>O2S2N!u5$NLS2OO7O6g00NlS2PQ2FO1Q!t49Q!t/'ONS2Q!s1%P1S2R!s|$6g00PTS2S!#J=%O2S2TQ!sC&:O2S2UO3Q2Mg00Q9S2V!sf%Q\S2W!w7$L!sR'6Q2SQ1!#K+&O1O2O3!sB'9O2S2XO3O4Q!u-$8Q!u%+!vo;R?S2Y!uE9!u\>Q2Ng00RcS2Z!tJ&!uO'2S2[!tM&!shB[g00SJS2\g00T1!s9$!wG%!#KZ$TTQ1;O1S2]O3S2^!uI'7!uIB!s=<H!u[V^Q2MQ2N!tJ'6S2_Q!xsGQ!x-$Q2U!w{,!v;'`!xT$!sG'W!t5'!vb+9!x@'[!x5MQ!x0YQ!x'+17O2S2a!w~IaQ2\Q!wWf!viQTQ!vYC!|i-O3Q2a!v^O!tO@X!xt0!u+JQ!vJ'!u+'!s7%[!s7$!tg+!s$,g00U2!sw,G!{j$UTf0f2Q1kg00VFS2bg00VfS2cO2Q11Q!s6$WFf0f2O2Q2cO3dg00X!#DE$>f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<!u/$!s%;bg00XQS2d!#Cm&!#Ja&5!#P}$!#J^%f9O2f4!#JL-!#E'&3!#E'$3!#Eb%S2eQ1OQ!sv'S2f!#QM+9f4!sy,=f:O2f5O2S2g!s|+2eQ!sW16O2Q!sF-!s@$f!#Z^$!ty,6!ty%3f8f7!tq,!s+D124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<f0f9f@fUfGfVf8f?fNfFf>f6fEf5fLfTO?i2=7__arith!xj$=i2>7__sat21!s7$>i2?!s7&0!s7$?!s='@2H!sI%@i2A2H6!s2$Ai2B3H1!s?%Bi2C3H1!s@%Ci2D2r2!s2$Di2E2q!s2%Ei2F3H19!s3$Fi2G3H18!s3$Gi2H3H17!s3$H!sk'I3H15!s3$Ii2J2r!t9%Ji2K2q!s2%Ki2L3H14!s3$Li2M3H13!s3$Mi2N3H1!tG%N!tr'O3H1!uR%Oi2P2r!s2%Pi2Q2q!s2%Qi2R2H!tq%Ri2S2H!tp%Si2T2H!to%T!s+$Ai2U2H!tn%Ui2V1r!s1$Vi2W1q!s1$Wi2X2H!tk%Xi2Y2H!tj%Yi2Z2H!ti%Z!s+$@i2[2H!tP%[!yU+!#UV%2Q1DQ14!#a-$XnQ2]!#9Q$h!#Lb$2iO2Q2hO2Q!s0$!s]+1Q!s@1O3e!t$%g00YLS2jQ2]!#3O$!s0$1!sH$i2\1H!}S$\i2]1b!s1$]i2^1!#MM$^o").
Qed.

Lemma swrap32_sub : forall x k c, c = 18446744073709551616 - k -> - 2^31 <= x - k < 2^31 -> bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> H. rewrite (bv_swrap32_eqm _ (x - k)); [apply bv_swrap32_id; exact H|].
  replace (x + (18446744073709551616 - k) - (x - k)) with (4294967296 * 4294967296) by lia. apply Z.mod_mul. lia.
Qed.

Lemma land_ones64 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(** An alignment check's low bits, as a remainder lia reads. *)
Lemma ugk_land7 : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma gi_cells_recast : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma gi_le8_Z : forall v, le8 (wz v) = Z_to_le_bytes 8 v.
Proof. intros v. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma gi_le4_Z : forall v, le4 (wz v) = Z_to_le_bytes 4 v.
Proof. intros v. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
(** inflateReset2 stores mode HEAD and last 0 with one 8-byte store; inflateEnd reads mode alone. *)
Lemma gi_le8_mode_last : le8 (wz 16180) = le4 (wz 16180) ++ le4 (wz 0).
Proof. rewrite gi_le8_Z, !gi_le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.

Ltac br_norm K := zify_cond K; rewrite ?unsigned_lit in K by lia; rewrite ?land_ones64 in K by lia; rewrite ?ugk_land7 in K.
Ltac br_true := let K := fresh "K" in if_cases K; br_norm K; [clear K | exfalso; lia].
Ltac br_false := let K := fresh "K" in if_cases K; br_norm K; [exfalso; lia | clear K].

(** The z_stream's public 48 bytes ([P.Zlib_iface.zs_pub]). *)
Definition gi_pub (next_in avail_in total_in next_out avail_out total_out : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz next_in); C4 (wz avail_in); CB 4 pad1; C8 (wz total_in); C8 (wz next_out); C4 (wz avail_out); CB 4 pad2; C8 (wz total_out)].

(** The inflate state's first 152 bytes as inflateReset2 finds them: strm, mode HEAD,
    window NULL. *)
Definition gi_reset_pre (S : Z) (v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144 : word) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 v12; C4 v16; C4 v20; C8 v24; C8 v32; C8 v40; C8 v48; C4 v56; C4 v60; C8 v64; C8 (wz 0);
   C8 v80; C4 v88; C4 v92; C4 v96; C4 v100; C8 v104; C8 v112; C4 v120; C4 v124; C4 v128; C4 v132; C4 v136; C4 v140; C8 v144].

(** inflateEnd at its zfree call ([ie_at_free] (projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_iend.v)). *)
Definition gie_at_free (S lo ret ptr : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 (wz ptr) a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz Z_ZCFREE) fc None m' (seg_rom usegs)
    /\ rw_cells usegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
    /\ stk usegs m' lo (bv_unsigned sp + -16)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'.
