(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_dview Z_dkit Z_ukit Z_tr_kit Zg_adler32_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Z_tr_rod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1.cks Require CkTables CkXt CkModel CkMathCrc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UCrc_kit () := KReplay.lz_vm "##V`I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem7mem_inv!s}n5Image5usegs!t|r;ro_bytes_at!t%j4GzUW8UCrc_kit9CRCU_BTAB!u0oArr4u32s!u%x7btab_wsK!yQ;4list01I46Stdlib9micromega:ZM!s1';ZArith!tc$00I!srA0K!sr56VarMap1!t8$!|;<Z00I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr01!#3k=Z!t:F3Op203!sk@!#43G1K!v4A1!vs<8B!ue&C!z&@CZ!sT$Checker_sound!tB25Logic2eq!yd/!t\3bool!#7A-!sF8!sf3!t$,0!ttA=!tt0C!zt<4findC5!sE&6!|V%6BinInt1Z2le!u7<:comparison!u=>!sL/2!sLH3C!ui76eq_!{Y5!sB%5False!~V4!sC%4True!to4!sB/1!t?89!s{$_!v<?3ad!sC=6of_natC!ui;6length!t'=pow!#:us@!#9x'b!zw%!t0t:!t0,!uQ<7div_mod!w>83not!v3=mul!sC=div!wU=modulo!sF<=mod_pos_b!v5$!{w=t!y|83and00!t+Aneg!t+25!}@$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!v+4su!wH>!|~%e!sG<>pow!v,$nonneg!sN<:pow!sJ&!#=XA2K!#=XL3!#8|C5Psatz06!sOK4!#:_=3Pol!#:]A!t_L!#59<3nat!sEC1!vBN2!taK5!sOK7!tLN1!#Az?3!sD@2!#A\E8!sJF7!#?{D7!#?]H!#>r<!#L#&2!t:E3!sIE!slF5!uoF5!uLI5!t<E4!~7<4of_NC!#Pi?8bv_swrap!#7n78!#=G$_r!#79<shiftrK!#6N;1!#98@pos!vKF3!sk<Bdiv_lt_upper!#7@%!sv59SatDivModCZ_div!#5D%!#5o&!sWBmod!sW2!t\;9div_small!sIAadd_l!v7A!#;N>9mod!t5B?!w^%!uc$pow2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Module CT := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1.cks.CkTables.
Module CX := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1.cks.CkXt.
Module CM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1.cks.CkModel.
Module CC := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW.S1.cks.CkMathCrc.
Module UR := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U.Z_tr_rod.
Module UV := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U.Z_dview.

Local Notation wz := (Z_to_bv 64).

(** crc32_z's entry, its frame, its trap, crc32's entry, and the two tables *)
Definition Z_CRC32_Z : Z := 0x17fc0.
Definition CRCU_FRAME : Z := 112.
Definition CRCU_TRAP : Z := 0x18738.
Definition Z_CRC32 : Z := 0x1873c.
Definition CRCU_CTAB : Z := 0x10938.
Definition CRCU_BTAB : Z := 0x10d38.

(* ------------------------------------------------------------------------- *)
(* The model (the ASan CRC kit's lemmas)                                     *)
(* ------------------------------------------------------------------------- *)

Lemma xtn_same : forall n c, CX.xtn n c = ZChecksum.xtn n c.
Proof. induction n as [|n IH]; intros c; [reflexivity|]. cbn [CX.xtn ZChecksum.xtn]. rewrite IH. reflexivity. Qed.

(** (A proof by [f_equal] is a conversion through both [xtn 8]: 37 s, and 101 s at Qed) *)
Lemma crc_step_same : forall c b, CX.crc_step c b = ZChecksum.crc_step c b.
Proof. intros c b. unfold CX.crc_step, ZChecksum.crc_step. apply xtn_same. Qed.

Lemma crc_fold_same : forall bs c, CX.crc_fold c bs = ZChecksum.crc_fold c bs.
Proof.
  induction bs as [|b bs IH]; intros c; [reflexivity|].
  change (CX.crc_fold c (b :: bs)) with (CX.crc_fold (CX.crc_step c b) bs).
  change (ZChecksum.crc_fold c (b :: bs)) with (ZChecksum.crc_fold (ZChecksum.crc_step c b) bs).
  rewrite IH, crc_step_same. reflexivity.
Qed.

Lemma crc_pre_same : forall c, CM.crc_pre c = Z.lxor (wrap32 c) MASK32.
Proof.
  intros c. unfold CM.crc_pre, CM.M32, wrap32, MASK32. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lnot_spec, Z.lxor_spec, Z.land_spec by lia.
  destruct (Z.testbit 4294967295 n), (Z.testbit c n); reflexivity.
Qed.

Lemma crc32_spec_upd : forall c bs, CC.crc32_spec c bs = crc32_upd c bs.
Proof.
  intros c bs. unfold CC.crc32_spec, crc32_upd, crc32_model.
  rewrite crc_pre_same, crc_fold_same. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The tables, read from the image                                           *)
(* ------------------------------------------------------------------------- *)

Definition ctab_ws : list word := map wz CT.crc_table.
Definition btab_ws : list word := map wz (concat CT.crc_braid_table).

Ltac crc_rod_tac := intros m MI; apply ro_bytes_at; [exact MI| unfold CRCU_CTAB, CRCU_BTAB; lia
  | vm_compute; intros; discriminate | apply ro_bytes_b_sound; vm_compute; reflexivity].

Lemma rod_ctab : forall m, mem_inv usegs m -> bytes_at usegs m CRCU_CTAB (u32s ctab_ws).
Proof. crc_rod_tac. Qed.
Lemma rod_btab : forall m, mem_inv usegs m -> bytes_at usegs m CRCU_BTAB (u32s btab_ws).
Proof. ltac2:(KReplay.run1z (kr_t_UCrc_kit ()) [] "##0}p%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14O1S15!s2%6O1O1g002;Q10Q11Q14!s?%7O1pB1000g002]g0044S18f0O2g005KQ18f1g006fS19g008ES1:g009YS1;O1f0g00;6g00;VS1<!t1$<BQ!s0'bg00=@S1=!s5$=^Q!s0&><g00>`S1>!s8'?Kg00?jS1?Q1?g00@JS1@g00@jQ1=g00AUS1A!s1%B8S1B!tm$BVQ!s;'C=S1C!v$/C[S1DQ!s%&!s=%D!s+'DQ!v5%!s$9S1EO2O4g00D@O7g00D`Q!tw&Q1@!tG$EBf0f2g00F4g00FNS1Fg00FnS1GO2S1Hg00GNS1IQ!s>$Ghf0f2O2Q1GO3dg00HTQ1=Q1Bf1O3O4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00I3S1JQ1BQ1EO2f0i237__arith!sI$3Q!sD&9O2eQ1Ig00IOS1Kg00J5S1Lg00J[S1MO3g00KAQ1KQ1L!s+$Kp-0!xA$K]S1Ng00L:Q1Ni241cn0112400030!s#$i251epB0125g00LVQ1Mf0O6Q!s]$M2Q1Nf0O2i261H!tc$6i271x!sW$7Q1Jg00MQQ!yi$Mng00NNQ17Q1:Q1;O1O2O1!w-$NnQ!xD&!{;$!s3$6!sF$2dg00OKQ18!s['Q19Q1HQ!w;'Pm!sB$9!sz+3!wE%O4O8i282MI!tZ$8i291m!s1$9o").
Qed.

Lemma ctab_len : length CT.crc_table = 256%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma btab_concat_len : length (concat CT.crc_braid_table) = 1024%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma ctab_nth : forall i, 0 <= i < 256 -> nth_error ctab_ws (Z.to_nat i) = Some (wz (CT.ctab i)).
Proof.
  intros i Hi. unfold ctab_ws, CT.ctab. rewrite nth_error_map.
  rewrite (nth_error_nth' CT.crc_table 0) by (rewrite ctab_len; lia). reflexivity.
Qed.

(** crc_braid_table[k][i] is row-major in the image: entry 256 k + i *)
Definition btab_row_ok (k : Z) : bool :=
  forallb (fun i => Z.eqb (nth (Z.to_nat (256 * k + i)) (concat CT.crc_braid_table) 0) (CT.btab k i)) (UV.zseq 256).
Lemma btab_rows_ok : forallb btab_row_ok (UV.zseq 4) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma btab_nth : forall k i, 0 <= k < 4 -> 0 <= i < 256 ->
  nth_error btab_ws (Z.to_nat (256 * k + i)) = Some (wz (CT.btab k i)).
Proof.
  intros k i Hk Hi. unfold btab_ws. rewrite nth_error_map.
  rewrite (nth_error_nth' _ 0) by (rewrite btab_concat_len; lia).
  pose proof (UR.zforall_lt btab_row_ok 4 btab_rows_ok k Hk) as Hr. unfold btab_row_ok in Hr.
  pose proof (UR.zforall_lt _ 256 Hr i Hi) as He. cbv beta in He. apply Z.eqb_eq in He. rewrite He. reflexivity.
Qed.

Lemma ctab_range : forall i, 0 <= CT.ctab i < 2^32.
Proof. exact CC.ctab_range. Qed.
Lemma btab_range : forall k i, 0 <= CT.btab k i < 2^32.
Proof. exact CC.btab_range. Qed.

(** crc_table[i] and crc_braid_table[k][i], read at any spelling of their address *)
Lemma ctab_rd : forall m i a, mem_inv usegs m -> 0 <= i < 256 -> a = CRCU_CTAB + 4 * i ->
  ov_read_bytes usegs m (wa a) 4 = Some (le4 (wz (CT.ctab i))).
Proof.
  intros m i a MI Hi Ha.
  apply (UR.u32ro_read m CRCU_CTAB ctab_ws i _ (wa a) (rod_ctab m MI) (ctab_nth i Hi) ltac:(lia)).
  rewrite Ha. reflexivity.
Qed.

Lemma btab_rd : forall m k i a, mem_inv usegs m -> 0 <= k < 4 -> 0 <= i < 256 -> a = CRCU_BTAB + 1024 * k + 4 * i ->
  ov_read_bytes usegs m (wa a) 4 = Some (le4 (wz (CT.btab k i))).
Proof.
  intros m k i a MI Hk Hi Ha.
  apply (UR.u32ro_read m CRCU_BTAB btab_ws (256 * k + i) _ (wa a) (rod_btab m MI) (btab_nth k i Hk Hi) ltac:(lia)).
  rewrite Ha. f_equal. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Low-32-bit arithmetic (lanes, bytes and braid)                            *)
(* ------------------------------------------------------------------------- *)

Lemma testbit_small_high : forall x k n, 0 <= x < 2 ^ k -> 0 <= k <= n -> Z.testbit x n = false.
Proof.
  intros x k n Hx Hk. rewrite <- (Z.mod_small x (2 ^ k)) by lia. apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma lxor_mod32 : forall a b, Z.lxor a b mod 2^32 = Z.lxor (a mod 2^32) (b mod 2^32).
Proof.
  intros a b. apply Z.bits_inj'. intros n Hn. destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite Z.lxor_spec, !Z.mod_pow2_bits_low, Z.lxor_spec by lia. reflexivity.
  - rewrite Z.lxor_spec, !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma land_shiftr_mod32 : forall X s M, 0 <= s <= 32 -> 0 <= M < 2 ^ (32 - s) ->
  Z.land (Z.shiftr X s) M = Z.land (Z.shiftr (X mod 2^32) s) M.
Proof.
  intros X s M Hs HM. apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec, !Z.shiftr_spec by lia.
  destruct (Z.ltb_spec n (32 - s)) as [H|H].
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (testbit_small_high M (32 - s) n) by lia. rewrite !andb_false_r. reflexivity.
Qed.

Lemma land_mod32 : forall X M, 0 <= M < 2 ^ 32 -> Z.land X M = Z.land (X mod 2^32) M.
Proof.
  intros X M HM. apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (testbit_small_high M 32 n) by lia. rewrite !andb_false_r. reflexivity.
Qed.

Lemma idx_shift : forall x s, 0 <= s ->
  Z.land (Z.shiftr x s) 1020 = 4 * Z.land (Z.shiftr x (s + 2)) 255.
Proof.
  intros x s Hs.
  replace (4 * Z.land (Z.shiftr x (s + 2)) 255) with (Z.shiftl (Z.land (Z.shiftr x (s + 2)) 255) 2)
    by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec by lia.
  destruct (Z.ltb_spec n 2) as [H|H].
  - rewrite Z.shiftl_spec_low by lia.
    assert (E : Z.testbit 1020 n = false)
      by (destruct (Z.eq_dec n 0) as [->|]; [reflexivity| assert (n = 1) by lia; subst; reflexivity]).
    rewrite E. apply andb_false_r.
  - rewrite Z.shiftl_spec by lia. rewrite Z.land_spec, Z.shiftr_spec by lia.
    replace (n - 2 + (s + 2)) with (n + s) by lia. f_equal.
    change 1020 with (Z.shiftl 255 2). rewrite Z.shiftl_spec by lia. reflexivity.
Qed.

Lemma idx6 : forall x, Z.land (Z.shiftr x 6) 1020 = 4 * Z.land (Z.shiftr x 8) 255.
Proof. intros x. apply (idx_shift x 6). lia. Qed.
Lemma idx14 : forall x, Z.land (Z.shiftr x 14) 1020 = 4 * Z.land (Z.shiftr x 16) 255.
Proof. intros x. apply (idx_shift x 14). lia. Qed.


Lemma lxor_range : forall k x y, 0 <= k -> 0 <= x < 2^k -> 0 <= y < 2^k -> 0 <= Z.lxor x y < 2^k.
Proof.
  intros k x y Hk Hx Hy.
  assert (E : Z.lxor x y = (Z.lxor x y) mod 2^k).
  { apply Z.bits_inj'. intros n Hn. destruct (Z.ltb_spec n k) as [H|H].
    - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.lxor_spec.
      rewrite (testbit_small_high x k n), (testbit_small_high y k n) by lia. reflexivity. }
  rewrite E. apply Z.mod_pos_bound. lia.
Qed.

Lemma lxor32_range : forall x y, 0 <= x < 2^32 -> 0 <= y < 2^32 -> 0 <= Z.lxor x y < 2^32.
Proof. intros x y Hx Hy. apply lxor_range; lia. Qed.

Lemma shiftr8_range : forall c, 0 <= c < 2^32 -> 0 <= Z.shiftr c 8 < 2^32.
Proof.
  intros c Hc. rewrite Z.shiftr_div_pow2 by lia.
  split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma crc_byte_range : forall c b, 0 <= c < 2^32 -> 0 <= CM.crc_byte c b < 2^32.
Proof.
  intros c b Hc. unfold CM.crc_byte. apply lxor32_range; [apply shiftr8_range; exact Hc| apply ctab_range].
Qed.

Lemma land255_range : forall x, 0 <= Z.land x 255 < 256.
Proof. intros x. rewrite CC.land_255. apply Z.mod_pos_bound. lia. Qed.

Lemma crc_word1_range : forall y, 0 <= y < 2^32 -> 0 <= CM.crc_word1 y < 2^32.
Proof. intros y Hy. unfold CM.crc_word1. apply lxor32_range; [apply shiftr8_range; exact Hy| apply ctab_range]. Qed.

Lemma crc_bytes_range : forall bs c, 0 <= c < 2^32 -> 0 <= CM.crc_bytes c bs < 2^32.
Proof.
  induction bs as [|b bs IH]; intros c Hc; [exact Hc|].
  rewrite CM.crc_bytes_cons. apply IH. apply crc_byte_range. exact Hc.
Qed.

Lemma land3 : forall x, 0 <= x -> Z.land x 3 = x mod 4.
Proof. intros x Hx. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma shl2 : forall y, Z.shiftl y 2 = 4 * y.
Proof. intros y. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Lemma mod64_mod32 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof.
  intros x. apply Z.bits_inj'. intros n Hn. destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite (Z.mod_pow2_bits_high (x mod 2^64)), (Z.mod_pow2_bits_high x 32) by lia. reflexivity.
Qed.

Lemma sx32_mod32 : forall v, bv_unsigned (sx32 v) mod 2^32 = bv_unsigned v mod 2^32.
Proof.
  intros v. unfold sx32. rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?z) with (z mod 2^64).
  rewrite mod64_mod32.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  Z.div_mod_to_equations. lia.
Qed.

Lemma wz_mod32 : forall Y, bv_unsigned (wz Y) mod 2^32 = Y mod 2^32.
Proof. intros Y. rewrite Z_to_bv_unsigned. change (bv_wrap 64 Y) with (Y mod 2^64). apply mod64_mod32. Qed.

Lemma swrap32_mod32 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  ltac2:(KReplay.run1z (kr_t_UCrc_kit ()) [] "##`$p%1p%2p'2g00=@S10g00RIS11g00NnS12g00C=S13g0011S14g001VS15O1O1S16Q13Q14!s%1!sB&7O1S18!s2%9O1S1:O2S1;Q16O2g00RjS1<g00GNS1=Q10Q16g00B8S1>O3S1?O1Q!s>&;g00MQS1@g00SCS1A!sQ%S`S1BQ!sw&S1C!s|$T=S1D!s;,EO2O3pB1000g00T]S1FQ!tQ,UDS1GQ1>!sS&Hg00U`S1Ig00I3S1J!sA$EO2Q1GQ1E!sL$O2!st+V;S1K!st'!sI$6Q1>O2Q1I!s4'!sb$J!sb$>!sb1bS1L!sb,?!ua'CQ1>!u#-WHS1M!sM6EQ1;!sM'!s[$!s:%0Q!w~$WnS1NQ1DQ1@f7f1O2Q1;O2!s/+Q1<!vx+!t=$S1OO1S1P!s<'!sb'8f2!sb'2O2S1QQ1@Q1A!s]$BQ1Q!sA$O2!sT$!s3'!td,F!s;'Q!w&&;O2S1R!v<$!vx%D!t9,9f3!t9'3O2S1S!sU&T!se&T!t,&!t''KQ!sI&!sD$!u=$2S1U!wA';!t'0:f4!t''4O2S1V!t'&W!wd&W!wd0Q1LQ!sI&Q1O!v2'B!su,;f5!su'5O2S1X!sR&!x#+Q1MQ!s<+!sh+!t_-<f6!sh'!z7$Y!sR&Y!sh,BQ!s<+!sb1=f7!sb'!s/'!xg%f!w%%Q!x6'f?!wu/f?!v`&Q1D!s2+!ws-!s:&Q!wg1f@!vI&Z!w0&Z!s`&!wN+!sH&Q!wB1fA!s^&[!w%&[!w%3!sH&!w$/fB!vg6!s;+!vf,fC!uu%C!vL-!s:&!sG&D!v5-Q1@fEf?!vI+!{L+@fFf@O2S1\!{=1\!vG,!s3,!{=0\!vI7Q1@fGfAO2S1]!us&^!vS&^!vS3Q!sI&!vT2Q1@fHfBO2S1_!si&`!v^&`!za5_!v_4Q1@fIfCO2S1a!vi6Q!s<+!zR/@fJfDO2S1b!sC&b!zC0b!vv-Q1@fKfE!vi+0f5g00F4S1cg00IOS1dg00XKS1e!~O'!vE$eS1fO1!vK+f0!v6$f0!sH&f=Q!sF18!sF%8!sF'E!sF2@!sF%@!sF'MQ1cQ1dQ!tE&6!tE%HeS1g!s]/H!s]%H!sH&g00XlQ16Q1:!sU$!x8'!s4$R!uy%S1h!v&'J!#8v+ig00L:S1jg00YT!si%f1O3pB0000i202HapB0120Q1iQ1j!sc';!x-'pB1120f1Q!to%h!v}$!s%6g00Z8S1kg00;VS1lg00ZXS1mg00[DS1n!sI%[mS1o!s1%\V!s-%]7!#<t$2S1pg00]US1q!s@%^>S1rQ!s%4g00^]S1s!#=D$tO1S1uO1S1vO1S1wO1S1xO1S1yO2S1zO3Q!tJ$Q!s{$Q1vO2S1{!s:'o!s+$p!sC'rQ!s|$2S1|O3!s;'sO2S1}O3O3O3g00_<S1~Q!uF'_h!s-%`Q!sR$!#?F4!s%e9O1!s$Z2Q1}O3S20!uy1rQ1y!u\$21!s?'z!v/:wO2S22!vb3uO2!s1'tO2S2!v9$!v?+a:S24!{=%kQ1lQ1m!t4={!t%,|Q!w''Q!v~'Q!u0,!sX'21!t[3xO2!sT'!s/'1{!sW-!tk-O3Q!th%g00;6Q1lO1!u&&<B!s4$g00afS25!st$!s+,g00bDS26Q10f7O2f8g00<bS27Q10O1O4f2Q!sC%5O2O4f1!sb/!s@&8O2f4Q!sX,3!s>&6O2O4O4g00=^!sB$g00bbS28g00>`S29!s;'?KS2:g00?jS2;Q2;g00@JS2<Q28Q!sL&Q2:Q!sB$Q2<g00cF!s?:><S2=!sB:@jS2>!ui%cj!s-%AUS2?!vl$!#E_$0S!zR$S2@O3S2Ag00dMS2BQ!sK&>O2S2C!uI$D@S2DO7O6S2Eg00e4S2FQ2;O1Q!tN9Q!tI'eVS2G!s1%f9S2H!s1%C[S2IQ2I!#I'%O2S2JQ!sC$!s;+2S2KO3Q2BQ!sf+\S2L!sI$A!sR-7O1O2O3!s8-4!s|-MO3O4Q!u1$8Q!u%+!w-;g?S2N!uE9!u\>Q2Cg00BVS2O!tT&!tQ'2S2P!tM&!shBPg00gcS2QQ2A!u#'7!u#B!s=<EQ!wcGQ2J!v|+Q!vw218!vr%P!v]MQ!vXYQ!vS,5O2S2R!vNIRQ!vI~!vI4g00hJ!tF$MQ!zT0!vV44!{;/O3Q2R!v`8!uRCBQ!yO+O8!s$'g00D`!s_,<!}y$EBf0f2Q1cg00FNS2Sg00FnS2TO2Q1=Q!s6$Ghf0f2O2Q2TO3dg00HT!t{$>f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;!ty$!s%8Og00K]!#Ai%2U!#H0+6!#O=$!#H,%!#7X$!#Gs-!#By&2!#By$2!#Db&!sj'f8!sc,9O2S2V!sf9!t4$Gf3!sf3Q1Nf8!#M>$@Q2Vf5!sc/!t/$5f6!s8'!s+>124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;f0f9f@fTfGf8fNf?fFf>f6fEf5fLO=i2<7__arith!x5$<i2=7__sat20!s7$=i2>!s7%19!s7$>!s='?2H!sI%?i2@2H5!s2$@i2A3H1!s?%Ai2B3H1!s@%Bi2C2r2!s2$Ci2D2q!s2%Di2E3H18!s3$Ei2F3H17!s3$Fi2G3H16!s3$G!sk'H3H14!s3$Hi2I2r1!s2$Ii2J2q!s2%Ji2K3H13!s3$Ki2L3H1!t:%Li2M3H1!sM%M!tr'N2H!uQ%Ni2O2r!u2%Oi2P2q!s2%Pi2Q2H!tp%Qi2R2H!to%Ri2S2H!tn%S!s+$@i2T2H!tm%Ti2U1r!s1$Ui2V1q!s1$Vi2W2H!tj%Wi2X2H!ti%Xi2Y2H!th%Y!s+$?i2Z1H!s1$Z!#Td5!#M#$2!#\k$hmQ2@!#9P$W!#J5$2XO2Q2WO2Q!s0$!#M9$D!#LT%S2YO3e!s{+g00iKQ2@!#Ly$;O2Q!sF$i2[1z!|{$[o").
Qed.

Lemma srl8_small : forall y, 0 <= y < 2^32 -> bv_swrap 32 (Z.shiftr y 8) mod 18446744073709551616 = Z.shiftr y 8.
Proof.
  intros y Hy. pose proof (shiftr8_range y Hy) as R.
  assert (R' : 0 <= Z.shiftr y 8 < 2^24)
    by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite bv_swrap_small by (change (bv_half_modulus 32) with 2147483648; lia). apply Z.mod_small. lia.
Qed.

Lemma idx24 : forall x, 0 <= x < 2^32 ->
  Z.shiftl (bv_swrap 32 (Z.shiftr x 24) mod 18446744073709551616) 2 = 4 * Z.land (Z.shiftr x 24) 255.
Proof.
  intros x Hx.
  assert (R : 0 <= Z.shiftr x 24 < 256)
    by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite bv_swrap_small by (change (bv_half_modulus 32) with 2147483648; lia).
  rewrite Z.mod_small by lia. rewrite shl2. f_equal.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Z.mod_small by (change (2^8) with 256; lia). reflexivity.
Qed.

(** four buffer bytes as the word an lw reads *)
Lemma bytes_le_to_Z_nonneg : forall bs, 0 <= bytes_le_to_Z bs.
Proof.
  induction bs as [|b bs IH]; [cbn; lia|]. cbn [bytes_le_to_Z].
  apply Z.lor_nonneg. split; [apply bv_unsigned_in_range| apply Z.shiftl_nonneg; exact IH].
Qed.

Lemma lor_byte_low : forall (bb x : Z), 0 <= bb < 2^8 -> 0 <= x -> Z.lor bb (Z.shiftl x 8) mod 2^8 = bb.
Proof.
  intros bb x Hb Hx. rewrite <- Z.land_ones by lia. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec n 8) as [H|H].
  - rewrite Z.ones_spec_low, (Z.testbit_neg_r x (n - 8)) by lia. rewrite orb_false_r, andb_true_r. reflexivity.
  - rewrite Z.ones_spec_high by lia. rewrite andb_false_r. symmetry. apply (testbit_small_high bb 8 n); lia.
Qed.

Lemma lor_byte_high : forall (bb x : Z), 0 <= bb < 2^8 -> 0 <= x -> Z.shiftr (Z.lor bb (Z.shiftl x 8)) 8 = x.
Proof.
  intros bb x Hb Hx. apply Z.bits_inj'. intros n Hn.
  rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec by lia.
  replace (n + 8 - 8) with n by lia. rewrite (testbit_small_high bb 8 (n + 8)) by lia. reflexivity.
Qed.

Lemma le_bytes_roundtrip : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R.
  pose proof (bytes_le_to_Z_nonneg bs) as N.
  cbn [length Z_to_le_bytes bytes_le_to_Z]. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)))
      with (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8) mod 2^8).
    apply lor_byte_low; lia.
  - rewrite lor_byte_high by lia. exact IH.
Qed.

Definition w4 (b0 b1 b2 b3 : byte) : word := le_bytes_to_word [b0; b1; b2; b3].

Lemma le4_w4 : forall b0 b1 b2 b3, le4 (w4 b0 b1 b2 b3) = [b0; b1; b2; b3].
Proof.
  intros. unfold le4, w4, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 ?z) with (z mod 2^64).
  rewrite (Z_to_le_bytes_mod 4 _ 64) by lia.
  exact (le_bytes_roundtrip [b0; b1; b2; b3]).
Qed.

Lemma lor_byte_add : forall (bb x : Z), 0 <= bb < 2^8 -> 0 <= x -> Z.lor bb (Z.shiftl x 8) = bb + x * 2^8.
Proof.
  intros bb x Hb Hx.
  assert (D : Z.land bb (Z.shiftl x 8) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.shiftl_spec, Z.testbit_0_l by lia.
    destruct (Z.ltb_spec n 8) as [H|H].
    - rewrite (Z.testbit_neg_r x (n - 8)) by lia. apply andb_false_r.
    - rewrite (testbit_small_high bb 8 n) by lia. reflexivity. }
  rewrite <- Z.lxor_lor by exact D. rewrite <- Z.add_nocarry_lxor by exact D.
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma w4_mod32 : forall b0 b1 b2 b3,
  bv_unsigned (w4 b0 b1 b2 b3) mod 2^32 = CM.wle (bv_unsigned b0) (bv_unsigned b1) (bv_unsigned b2) (bv_unsigned b3).
Proof.
  intros. pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
  pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
  unfold bv_modulus in R0, R1, R2, R3. cbn in R0, R1, R2, R3.
  unfold w4, le_bytes_to_word. rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?z) with (z mod 2^64).
  cbn [bytes_le_to_Z]. rewrite Z.shiftl_0_l, Z.lor_0_r.
  rewrite (lor_byte_add (bv_unsigned b2)) by lia. rewrite (lor_byte_add (bv_unsigned b1)) by lia.
  rewrite (lor_byte_add (bv_unsigned b0)) by lia.
  unfold CM.wle. rewrite !Z.mod_small by lia. lia.
Qed.

(** the walk's multiply-high by 0xcccccccccccccccd and srli 4 is len / 20 *)
Lemma magic20 : forall x, 0 <= x < 2^64 ->
  Z.shiftr (Z.shiftr (x * 14757395258967641293) 64 mod 18446744073709551616) 4 = x / 20.
Proof.
  ltac2:(KReplay.run1z (kr_t_UCrc_kit ()) [] "#$7Qp%1p%2p%3p'2g00=@S10g00U`S11g00I3S12g00B8S13f0O2S14g00UDS15f0g00NnS16g00C=S17g0011S18g001VS19O1O1S1:Q17Q18!s%4!sE&;O1!s$%S1<O1S1=O2S1>O2S1?O2g00j2S1@Q!td$S`S1Ag00T=S1Bg00jPS1Cg00SCS1Df1Q!tP$C[S1E!t/$EQ!s/&!s2~!s2v!v6&F!v6'!s$~!s$:S1GO1S1HO2S1IQ!wX%J!x4:!s%~!s%d<!uaE!s$uS1KO1S1LO2S1MQ16Q!{g&;O1S1NO2S1OO2!{6%GNS1PQ10f0Q1Af2!w$-!x~%!xx&Q!t#'RO2S1SO3i201zpB0120Q!|&$Q1AQ1IQ!|E%T!s7$P!s='Bf0Q1LO2Q!tF%SO3!s`%g00k0Q12Q13Q1TO2S1UQ15Q1T!sm&Vg00kKS1W!t$%g00XlS1X!uE$!y$$Y!sU$3Q1:O2S1Z!sq'!sB$[!sB'!sq$\pB1000S1]!s/'^!sT'!sb$_g00L:S1`g00YTS1a!t3%f1!tz$000i212Ha!u-$1S1bQ1_Q1`!si'!t1$c!t$%pB1!sI$df1g00F4S1eg00IOg00XK!t?'O2Q1ZeS1fO1S1gQ1]p-0!wW%Z8S1hg00;VS1ig00ZXS1jg00]US1k!sI%^]S1lO2S1mg00_<S1ng00[DS1o!w7$mQ!sO+>S1pQ1pQ1l!x+%qO2O3g00a:S1rO2O2g00;6S1sQ1iO1O3S1tg00<BS1u!s8$g00bDS1vQ10f1O2S1wg00=^S1xQ10!sE%bS1yg00>`S1z!s;'?KS1{g00?jS1|Q1|g00@JS1}g00g?S1~Q!sQ&Q1{Q!sG$Q!sB$><S20!sB:@jS21!uL%AUS22!u`$3O2S23g00BVS24g00f9S25!sA$9O2S26O4g00D@S27O7S28g00klS29!t27f3O6S2:O7S2;g00e4S2<Q1|O1Q!tb9Q!t]$Q23Q!tH%\S2=!s7$6Q!tl&HO2S2>O3S2?O4Q27O7O8g00D`!su,}O2S2@g00EBf0f2Q!yA$FNS2Ag00FnS2BO2Q1PQ!s6$Ghf0f2O2Q2BO3dg00H!|u%3f1O3O4S2Ci224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{;$5i264__p!s4%6!zN%Q11Q14!xi$2D!{S'IO2!{P-5!s+$6f0Q15f5!{q$f5f4O3i277__arith!t=$7i286__sat1!s6$8i29!s6%0!s6$9!s<%Q1YQ1^Q1bQ1dQ!|%$Q!z]&Q!zS,<bS2E!vb&!zI%!wlCg00gcS2Fg00cjS2G!s<$!wn%:O2S2Hg000SS2I!#7Y$3S2J!w{&Q2@Q2C!vq%!ve%!v\%Q1\f!u0%7!u0%!u</S2K!z:$lP!#4i$Q1>Q2K!uR5!w,'t!uS'Q1w!uI+1y!uI8!|N9Q2:!uzB6Q2FQ!uM+O7Q!{GI?!s]$!{B%JQ2JO3!{4+!v9;!yg%!y_2f1Q1?O2Q15!v1$D!v4%O2!yd;2Q13f5O2S2L!yg%!w2;O5O4!zg$UQ1VO2!#:,,Df2!}=&M!#7J$2NQ!#:7,f0!#:/%Af3Q1RO2S2O!#:9&!sl,2M!t{'O!#7^$!sg&f0Q!sU,g00RIf2Q1Rg00m<S2PQ!tB+Q!|G&2MO2Q1c!|U'!tn$4!tn$!u~3000S2R!{pEQ!{k2g00cFS2S!x=9!xT@!uN%!uz$Tg00dMS2UQ2!xY+6!{l=!vk%RQ13O3g00K]S2V!u:%!|,=i2:!~Y%!sr%:O3!vr&2g00MQS2W!w:$RQ1SO2Q1B!vx$O2!#:\%T]!wv$Q2PQ1Df3!xQ&X!vd$!w2'X!w255!w2;g00mmS2Yf4!t4$!z9&4!ss+!v5%!#?D'Bf6!s9&[!sn1Q2Pf5!si%2LQ!sW,Af7!sW&\!sW2!xPT!#:'DFQ2T!#4hC5!uM'!#4p>]!wb%i2;!wr%!sd%;i2<!s6%4!s6$<O3!}3$!v:'!vM'^!~I%2^!x$&Q1A!v~+0Q1B!vH'10Q1W!vp$Q1e!u;$[O2!|p,[O3S2_eS2`Q2_!sH'\!sH+2Q2\O3S2aeS2bQ2a!y&&8!y&&c!}9&d!y,'c!y,5:!sR&e!}<8fQ2Yf9!uJ&g!y1&9O2!xM-Bf;!uZ&!sa1hQ2Pf:!sa&i!sa&:O2S2j!y30<!sd8k!#8{<!y92!#9$D2;!#8:+8!#7]O!#>4&!#>A$l!#7P85f?!#>6$?f>!#7M<!yd%!yZ%!yP%i2=5heq_q!s5$=i2>!s5$r!s5$>Q!xa%!xE&dQ2fQ2gQ2hQ2iQ2kQ!z]'!sw/!sn%!se%O4Q2leQ2l!#7p%!#3Y&f2O2!uD%m!#8Z-Q1Df!#C:$!#Ps3KO1O1S2n!#Lq%2oO2f3O3i2?1x!vK$?!zV&1B!~G+p!z`+1Q2pO3S2qeQ2q!sO'Af8!sO&r!sO+3Q2rO3S2seQ2s!{-&9!zZ&t!#52/t!{'5;!#52:Q2Y!zB&Q!z50B!z58Q2P!{3&!xe&;O2S2u!zm0=!s^7!#4w5!zj7g00afS2v!sA$v!}w$O2f!#5<'O4!#5>Gg00eVS2w!xE$!#HC02oO2S2xO3Q!sE0!#3m$NO2S2yQ26O3!s?'!#JK$!#RF%2S2zQ2>O3O3S2{O3Q2U!sN'!ss/T!sh&zO3S2|!sW%!#6o@!#H/&@4__x2!s4$@!v?'!z>$!z[$f!u5%!zh'Nf0O2Q1I!#6;$D!{#,0!{#%!x`$O3!}C-@f0f:f;O!tJ%!}9H!|@/!tZ02!tZ22!tZ1m!tL&g00KA!s\,3!s\23O2Q2MO2S2}O2S2~!uh,1A!ue&!#C`$!#BQ,2Wf!{<$2}!x<%30O!#BS-!sV413!vf/f4!v>$!sK-!}Q'!}$&31!#93,31O3S32eS33Q32!}T,!#8?%34!sR+4Q34O3S35eS36Q35Q2PQ!#9%%S37!}P'e!}P5<!#Ch;38Q2Y!|}&S39Q!|v0B!|v8S3:Q2P!}q&S3;!}\&<!#:-/Af>!sa8<!}\:!#9E<!#?S@!{z%6Q23!|9&6!{mH!wt0!#Ts$f0!{-'f0f<O1!z~Z30g00n^!yP%Q!xA%!ws%37Q38Q39Q3:Q3;Q!v%7!#<K&!s%/hQ1iQ1nQ1o!#3|$_hS3=!s1%`QS3>!sK$7Q2nO!yk$k!s6$!#Yg$qO1S3?O1S3@O2S3AO3!sl+[mS3B!s1%\VS3C!s1%]7S3D!#46%!sq&3?O2S3E!sa'!t/-lO1O2S3FQ!t]$Q!tX+1Q!se%mO3!s$%Q1rO2!u?'j!sn&!s[0HO2S3G!u31pQ3@O1S3HO1S3I!t:%J!tU+!u3$Q!u-$Q3DQ1;!u%/IO2!sO<G!sO/H!sO%!tx&!w++!tk0!~^%K!sL$!sE1KQ!t_/!s:%GQ!w,,!s:-EO3Q3F!v/0O2!{\'!s9%!#H:&v!tC$!s+%!#:0$f2!#:F%5O2O4f!sJ'!s:%4O2f3!#:Z+!#:\,!#Th:y!#NXU3Q24!#:G&!#ka%2S3L!|z&S3M!#Cb'!t,^!#JQ&S3NQ!#^6L!te'FO2S3O!#Um'O8!taC!s=:!uBE!tmXQO2S3P!tmN!#Y>CUQ!ue+!sraz!sr$P!srJ!#[@:!#cW87O6!tLE!#P=,!uBb3LQ2UQ2|!uBa3M!t4E!#]\8!v;;!y=F{!u&+!sS@{!tI$x!tI+O8!s$/!#MlE@i2A4__x!#@&$Ai2B4__x!sH%Bi2C4__x!sP%C!#ND/!s%02Q13!#g,$!#>0%f6!#>$&S3Q!#H^&!s?$3O2Q!s9,!#A&$f6!#Yc'4!s2%1f9!#f:%!#TW%!sC$7!#EG+5O2f6!#7U$!#U?%f8O2Q15f8!#@f%!#UX+!#D%'7O2Q2cO2S3R!sR$Q3RQ2o!#?|2!s+D!#FZ'!s+$A!s+$B!s+$C!#Q7'2uQ1AfA!#K~%B!s0&fAf;f<f4f5f7f8f=f>f@O=!#?AXO3O6Q1AQ2~!u:$g00oAf3Q2oQ2}!#?OR!#[%D!#`NVxQ!#`>O2oQ13O3Q!#`9D!v7B4O6!#Kc/3O2!#JJ$HO2f0O6i2D1H!sR$Df7f4O6i2E2H!#UH$Ei2F1!#UD$Fi2G1!s<%Gi2H2H!s=%Hi2I1E!s1$I!wF$NQ1O!wF%d!#e7$Q1OQ2QQ!#d\V!w/YJ!w/Q1>!w/Q!uC'!#{'$NO2Q!#zu+NO2S3S!#`L&OO2S3T!~W'U!~D'!#z5$!#z]$N!#z]+pB0121!#zT0O!}B-!sC$!v`3f4Q1fO1Q3U!#bvg!#q'$HQ2I!#Dc$!#S=BQ3T!vM0;!vS;!sD-<O5O6Q1B!yA$>O2g010E!s3%f0O3O6i2J2Hd!sR$JQ1Jg010hS3VQ1IQ1=!#egv4!#V}&=O2!ugC1[!y6=!#42$CQ1M!y-%3V!s1%!u&zy!wcDS!tzAi2K2H!#^_$K!#^e$o").
Qed.

(** the walk's ~crc (not, slli 32, srli 32) is the model's [crc_pre] *)
Lemma crc_pre_mach : forall c, 0 <= c < 2^64 -> Z.lxor c 18446744073709551615 mod 4294967296 = CM.crc_pre c.
Proof.
  intros c Hc. unfold CM.crc_pre, CM.M32. apply Z.bits_inj'. intros n Hn.
  change 4294967296 with (2^32). change 4294967295 with (Z.ones 32). change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_spec, Z.lnot_spec by lia. rewrite Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 32) as [H|H].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.lxor_spec, Z.testbit_ones_nonneg by lia.
    replace (n <? 64) with true by (symmetry; apply Z.ltb_lt; lia). rewrite xorb_true_r, andb_true_r. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite andb_false_r. reflexivity.
Qed.

Lemma bytes_map : forall d : list byte, CC.bytes (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros d. unfold CC.bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma bytes_at_skipn : forall m P (e : list byte) k, (k <= length e)%nat -> bytes_at usegs m P e ->
  bytes_at usegs m (P + Z.of_nat k) (skipn k e).
Proof.
  intros m P e k Hk BY. rewrite <- (firstn_skipn k e) in BY.
  apply (proj1 (bytes_at_app usegs m P (firstn k e) (skipn k e))) in BY. destruct BY as (_ & BY).
  rewrite length_firstn, Nat.min_l in BY by lia. exact BY.
Qed.

Lemma bytes_at_firstn : forall m P (e : list byte) k, bytes_at usegs m P e -> bytes_at usegs m P (firstn k e).
Proof.
  intros m P e k BY. rewrite <- (firstn_skipn k e) in BY.
  apply (proj1 (bytes_at_app usegs m P (firstn k e) (skipn k e))) in BY. destruct BY as (BY & _). exact BY.
Qed.

Definition lane (x : word) (c : Z) : Prop := bv_unsigned x mod 2^32 = c.

Definition hideP (P : Prop) : Prop := P.

(* ------------------------------------------------------------------------- *)
(* The statements                                                            *)
(* ------------------------------------------------------------------------- *)

(** crc32_z(crc, buf, len) at 0x17dac, in [adler32_stmt]'s shape *)
Definition crc32_z_stmtU : Prop :=
  forall (crc B lo : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at usegs m B d -> mem_inv usegs m ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
    evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32_Z) fc None m (seg_rom usegs)).

(** crc32(crc, buf, len) at 0x18528 (read_buf's crc32 arm) *)
Definition crc32_stmtU : Prop :=
  forall (crc B lo : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at usegs m B d -> mem_inv usegs m ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
    evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32) fc None m (seg_rom usegs)).

(** crc32(crc, Z_NULL, len) returns 0 (deflateResetKeep's [strm->adler = crc32(0L, Z_NULL, 0)] at wrap 2) *)
Definition crc32_null_stmtU : Prop :=
  forall (crc len lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= crc < 2^64 -> 0 <= len < 2^32 -> mem_inv usegs m ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CRCU_FRAME -> bv_unsigned sp < 2^63 ->
    evt usegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz 0) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_CRC32) fc None m (seg_rom usegs)).
