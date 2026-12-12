(* [comment removed for export] *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Image.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require F_malloc_entry.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM11.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM14.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM08.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require ASlot_W1.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM12.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM13.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require MM10.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MM03 () := KReplay.lz_vm "##NLI47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC;9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW6M!s>$4MM15=F_m!sL&ree3sxvI!ta72eq00I45stdpp9bitvector;definitions2bv00K!ud=N02!sD=8positive!sKI3C!tY@7Z_to_bv!sLA8bv_swrapC56Stdlib6ZArith6BinInt1Z3sub!sjA;bv_unsigned!wt~!wt'9!s2%Rep2wz!yR86!yR%!uI<6modulo!ui=pow!x3>Z02C3!v/%7tactics<f_equal_helpK!yS;1!t@=add!xbG!sh=7div_mod!v/83not!uG@!th>mul!sC=div!sC<=mod_pos_bou!wS>2lt!||83and00!s]>e!tHAneg!tH25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!xI29Datatypes4list02I4!sl&9micr!sp$:ZM!s1';!tv%!{}$00K!sRM4!sR67EnvRing3Pol02!sGC3!sGC1!y6@3!t{N!sR7=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!x7<3nat!sEC1!t5K4!vUN2!sRN1!zFB1I!sFA!z:76VarMap1t!x/8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v{C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xU8!t|34K!t|L1!}9>5PExpr!yoF3Op205K!uOA!y5=6option!x38!uQ35!t[I3!uME!t<G7!t<I!vcF!t_F5!sIE4!yr<8B!u&&!sH6!}g-CZ!sT$Checker_sou!zO?bool!#Dh-!sF81!t@A=!t@0!sR6!}?&4f!|&5!#<b$5False00!#HB~!#HB7;swrap32_eq'C9!tKs3Lib7ZBridge=!#G=%_mod64!#F,~!#F,3;wz!#GN~!#GN2!w$19sxv_range".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module ASlot_W12.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_malloc_entry. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A.
Import MM11. Import MM11.MallocKit_AB.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. Import MM14. Import MM14.MallocKit_A2.
Import MM08. Import MM08.MallocKit_A3. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import ASlot_W1. Import MM08.ASlot_W10.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Section STC.
Variables (szc cnt : Z).
Hypothesis SZC : 1 <= szc <= 8191.
Hypothesis CR : 1 <= cnt <= 32.
Hypothesis SMALL : szc * 16 * cnt + 16 <= 2048.
Let n' := szc * 16 * cnt + 12.
Let j := size_to_class n'.

Lemma stc_q_eq : j = stc_q (szc * cnt).
Proof.
  unfold j, n'. rewrite size_to_class_q by nia. f_equal. Z.div_mod_to_equations. nia.
Qed.
End STC.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition nest_frame (j gm cnt size sc : Z) (s4v s3v s2v s1v s0v rav : word) : list cell :=
  [C8 (wz j); C8 (Z_to_bv 64 gm); C8 (wz cnt); C8 (wz cnt); C8 (wz size); C8 (Z_to_bv 64 (sc + 58)); C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav].

End CANSEC1.
End ASlot_W12.

Module ASlot_W14.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Nodes. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Decode. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. Import MM15.F_malloc_fast. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import F_malloc_entry. Import MM11. Import MM11.F_malloc_enframe. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocKit_A.
Import MM11. Import MM11.MallocKit_AB.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM01. Import SM01. Import SM01.Monad.
Import MM15. Import MM15.ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import Malloc_fp. Import MM14. Import MM14.MallocKit_A2. Import MM08. Import MM08.F_malloc_bigw. Import MM07. Import MM07.F_malloc_big.
Import MM08. Import MM08.MallocKit_A3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Lemma land_high_low x k y : 0 <= x -> 0 <= k -> 0 <= y < 2^k -> Z.land (x * 2^k) y = 0.
Proof.
  intros Hx Hk Hy. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases n k) as [LT|GE].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - replace (Z.testbit y n) with false; [apply Bool.andb_false_r|].
    symmetry. destruct (Z.eq_dec y 0) as [->|NZ]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ k); [|lia]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma lor_shl_small x k y : 0 <= x -> 0 <= k -> 0 <= y < 2^k -> Z.lor (x * 2^k) y = x * 2^k + y.
Proof. intros. apply lor_disjoint_add. apply land_high_low; assumption. Qed.

Lemma lor_small_shl x k y : 0 <= x -> 0 <= k -> 0 <= y < 2^k -> Z.lor y (x * 2^k) = x * 2^k + y.
Proof. intros. rewrite Z.lor_comm. apply lor_shl_small; assumption. Qed.

Lemma lor_32 c : 0 <= c < 32 -> Z.lor c 32 = c + 32.
Proof. intros. change 32 with (1 * 2^5) at 1. rewrite lor_small_shl by lia. lia. Qed.

Lemma land_pg_mask q : 0 <= q < 2^52 -> Z.land (4096 * q) 18446744073709547520 = 4096 * q.
Proof.
  intros Hq. replace (4096 * q) with (Z.shiftl q 12) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  change 18446744073709547520 with (Z.shiftl (Z.ones 52) 12).
  rewrite <- Z.shiftl_land. rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma hdr_byte_facts x ai : 0 <= x < 256 -> 0 <= ai < 32 ->
  0 <= Z.lor (Z.land x 18446744073709551584) ai < 256 /\ Z.land (Z.lor (Z.land x 18446744073709551584) ai) 31 = ai.
Proof.
  intros Hx Hai.
  assert (E : Z.land x 18446744073709551584 = Z.land x 224).
  { replace x with (Z.land x 255) at 1 by (change 255 with (Z.ones 8); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
    rewrite <- !Z.land_assoc. reflexivity. }
  rewrite E. pose proof (land_upper x 224 ltac:(lia) ltac:(lia)).
  split.
  - change 256 with (2^8). apply lor_lt_pow2; lia.
  - rewrite Z.land_lor_distr_l. rewrite <- Z.land_assoc. change (Z.land 224 31) with 0. rewrite Z.land_0_r. rewrite Z.lor_0_l.
    change 31 with (Z.ones 5). rewrite Z.land_ones, Z.mod_small by lia. reflexivity.
Qed.

Lemma tail_low16 sc cnt q : 0 <= sc < 48 -> 1 <= cnt <= 32 -> 0 <= q < 16 ->
  Z.lor (Z.lor (Z.land sc 63 * 2^6) (Z.lor (Z.land (cnt - 1) 31) 32)) (Z.land (4096 * q) 18446744073709547520)
  = (cnt - 1) + 32 + 64 * sc + 4096 * q.
Proof.
  intros Hsc Hc Hq.
  replace (Z.land sc 63) with sc by (change 63 with (Z.ones 6); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
  replace (Z.land (cnt - 1) 31) with (cnt - 1) by (change 31 with (Z.ones 5); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
  rewrite land_pg_mask by lia.
  replace 32 with (1 * 2^5) at 1 by reflexivity. rewrite (lor_small_shl 1 5 (cnt - 1)) by lia.
  rewrite (lor_shl_small sc 6) by (cbn; lia).
  replace (4096 * q) with (q * 2^12) by (cbn; lia). rewrite (lor_small_shl q 12) by (cbn; lia). cbn. lia.
Qed.

Lemma firstn_le_bytes n k z : firstn n (Z_to_le_bytes (n + k) z) = Z_to_le_bytes n z.
Proof. revert z. induction n as [|n IH]; intros z; [reflexivity|]. cbn [Z_to_le_bytes Nat.add firstn]. f_equal. apply IH. Qed.

Lemma skipn_le_bytes n k z : skipn n (Z_to_le_bytes (n + k) z) = Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  revert z. induction n as [|n IH]; intros z.
  - cbn. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Z_to_le_bytes Nat.add skipn]. rewrite IH. f_equal. rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.

Lemma tail_word_bytes (s0r : word) (L W W' : Z) :
  0 <= W < 2^64 -> 0 <= W' < 2^64 -> 0 <= L < 65536 ->
  bv_unsigned s0r mod 65536 = L -> W' mod 65536 = L -> Z.shiftr W' 16 = Z.shiftr W 16 ->
  le2 s0r ++ skipn 2 (le8 (wz W)) = le8 (wz W').
Proof.
  intros HW HW' HL HS HM HH.
  unfold le2, le8, word_to_le_bytes, wz. rewrite !unsigned_lit by lia.
  change 8%nat with (2 + 6)%nat. rewrite skipn_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ Z.mul Pos.mul].
  rewrite <- (firstn_skipn 2 (Z_to_le_bytes (2 + 6) W')). rewrite firstn_le_bytes, skipn_le_bytes.
  cbn [Z.of_nat Pos.of_succ_nat Pos.succ Z.mul Pos.mul]. rewrite HH. f_equal.
  rewrite <- (Z_to_le_bytes_mod 2 (bv_unsigned s0r) 16) by (cbn; lia).
  rewrite <- (Z_to_le_bytes_mod 2 W' 16) by (cbn; lia).
  change (2^16) with 65536. rewrite HS, HM. reflexivity.
Qed.

Lemma word_low16_bytes W : 0 <= W < 2^64 -> firstn 2 (le8 (wz W)) = le2 (wz (W mod 65536)).
Proof.
  intros HW. unfold le2, le8, word_to_le_bytes, wz. rewrite !unsigned_lit by (try lia; Z.div_mod_to_equations; lia).
  change 8%nat with (2 + 6)%nat. rewrite firstn_le_bytes.
  change 65536 with (2^16). rewrite Z_to_le_bytes_mod by (cbn; lia). reflexivity.
Qed.

(* [comment removed for export] *)
Lemma sllw2_word i : 0 <= i < 32 -> Z_to_bv 64 (bv_swrap 32 (Z.shiftl 2 (i mod 32))) = wz (sxv (2 ^ (i + 1))).
Proof.
  intros Hi. rewrite Z.mod_small by lia. change 2 with (2^1) at 1. rewrite Z.shiftl_mul_pow2, <- Z.pow_add_r by lia.
  replace (1 + i) with (i + 1) by lia. unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma subw_sxv_word a b : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv a)) - bv_unsigned (wz (sxv b)))) = wz (sxv (a - b)).
Proof.
  ltac2:(KReplay.run1z (kr_t_MM03 ()) [] "#,@^p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10Q10g000NS11!s1&lS12f1O!s5&2aS13g003;g003^S14g004<S15Q!s%1g004aS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g005FS1>Q1<g005lS1?Q14Q!sN%@g006SS1Af0g0070S1B!sN%7ZS1CQ!tl%O1O2S1DO2O2O2Q!s=$Q1Af2f!s>$E!tT%FO3i201zpB0120Q!uY$Q12f0!uT$Q13Q1=Q!tT$Q1?Q1@Q1AQ12f2O1f0!t$'FO3!se%g009J!sW+g009fS1G!s_-!s2&!tP%Hg00:FS1Ig00:cS1J!vD$!v<&KQ1JQ1;!u:%LO2S1M!se,0O2S1NQ1LO2O2S1OO2S1P!s5$S1QO2!tP$3Q1=f0!u1'!tS+EO2!sO&RO2O3i211b!u3$1g00;A!uj$!u6&O1S1SQ1SQ1Q!sg-Af!up$S1TO2S1U!ss$g00;^S1V!sd%pB1000Q1SO2!vn'AQ1Gg00<8S1WQ1OQ1IQ!uX$g00<US1XQ!s%,!uv&YO1S1ZO1S1[!uz%\O2!s]+!xt$O2S1]O2Q!s@%!wq%0Q1Gf0!uW&^Q1R!w`'!tW/Q1Wf1!s]&!sg'S1_!sj/!sO+!s/$^Q1M!t7+!tA,LO2!t0>0!sV4!t,;!s5,f!t38S1`Q1^!tOSQ1T!tPL`!s2$_!yg&!t69^!{K-=:S1a!u;<1Q!{1&!s%k;!~&$!s$DS1b!s/'cO1S1dO1S1eO1S1fO1S1gO2!tg'!s6$hO1S1iO2Q!s@/!s%~Q!t@%jO1!s$YS1kO1S1lO1S1mO1S1nO1S1oO2S1p!wF00!uH&!uR,o!xE%!s<5g00=[S1q!y-'og00>4S1rO3S1sO1S1t!sA'!zp=!s}5S1uQ1p!tA4S1vQ1Wg00>RS1w!t<&oS1xQ1v!ts+G!s3,O3!#3Q$g00?LS1y!s@'g00@3S1zQ1r!t=&{g00@OS1|g00@jS1}!sA$!|v=3!u+9~Q1u!u+520!sE%21O2Q1zQ21!tn&!tl+AFS22Q!sN&Q1zQ1oQ1rO2S23Q1|!s7'!t]=4!t]824Q1~!t]65!sE&6O2Q1}Q26!t:$!t]/mS27Q!sN&Q1s!x1'x!tO<5!tO98Q24!tO69!t#&r!wg-BSS2:Q!sA+s!#5BD6!tB9;Q28!tB6<!t#%2<!tB'Q1xQ!s<'!t7A7!t77Q2;!t44!ss,!#53/f8f7!sR;!|,6f9f!u77=!sD$w!xx$xQ2=!yZ&Q1G!s3,!uR,y!s;'Q1{!yY$!{86f:f9!t76>!vg&?O!zl%?!t'&!t%&22Q!sI&Q!z\=f;f:!t%6@!t%&AO!z8%A!z80Q27Q!sI&!z3;f<f!w=5S2B!yg3Q2:Q!s<+!yb9f=f<!sq6C!uQ&C!y>0C!y>:f>f=O!xu@!sL$?f>!sL1!#6/'i!u'$S2DO1S2E!s<'!s[$@f?!td+F!xk'i!t]$F!sm$O!xk%!s3'!xk0!s;%Q!#5:%iO2S2G!xv1!t2$Af@!t2+H!sN&I!s^%2I!s~&!xf-H!s|,i!#4O%J!xq'i!s|,BfA!s|+K!s|&LO!xa%L!xa5!sI%Q2D!xa-!sn$CfB!sn+M!tI&!xQ1M!sa3!tQ'DfC!sa+N!sK&N!xA0!s<&!s[/EfD!wm1!x1,!xf/fF!x_7S2O!sK0E!sK7!t,0!x^1!sc0G!t09PQ2O!uM+Q!y&1Q!wu&!y&$!s3'!y&0!s;%Q!xw7!tK0H!tK9RQ2P!tK+S!xE&TO!yC%T!t?&!yC-!sI%Q!y87!t=0I!t=9UQ2R!t=+V!t=&WO!y\%W!y\5!sI%!y\5!t:0J!t:9XQ2U!t:+Y!sE&!z$1Y!t,3!uA7K!t,9ZQ2X!t,+[!so&[!zL0!s<&!t#;L!t#7Q2ZO!zm6!sZ'M!sZ8!#9h3fN!sN2S2\!yp'!#9a$\!zy+G!s3,!yp0!s;%!#9a:fO!t04]!v8&^O!yU%^!s|&!yU-!sI%!#9Z:fP!sz4_!sz&`O!y:%`!y:5!sI%!#9S7fQ!sw4a!sT&!xw1a!sj3!tc-R!sj4b!u<&b!x\0!s<&!sd2S!ww9!#43%fT!sE-!#3A,fU!t9&c!~n1c!sP$O!w|%!s3'!w|0!s;%!~n5fV!sx&d!sG$S2eO!wl%e!sl&!wl-!sI%!~C5fW!sj&f!sj&g!w\&g!w\5!sI%!}p2fX!sg&h!v/&!wL1h!sZ3!tC$Y!sZ&i!sD&i!w<0!s<&!sT+Z!vo,S2j!|M,2j!wE/!|>4[!xS4k!|>1k!|>/k!|>7k!|>A\!t04l!{B&m!wP&m!|>5l!|>A]!sz4n!sz&o!w`&o!w`5n!|>>^!sw4p!|>8p!|>>_!sj4q!u<&q!x$0q!|>8`!sd2!|>2a!sE-!|>/b!t9&r!|>1!#A]$O!w|%!s3'!w|0!s;%!|>6c!sx&s!yb&tO!wl%t!sl&!wl-!sI%!|>6d!sj&u!sj&v!w\&v!w\5!sI%!|>3e!sg&w!v/&!wL1w!sZ3!tC$f!sZ&x!sD&x!w<0!s<&!sT+g!w6/0!s%Yg00C9S2yg00CYS2zg00DES2{g00E1S2|!sL$!#`W$!#cR'2}O1S2~g00ERS3!sl&F3S3!#]F$KO2S32Q16Q3!#gw%FTS33Q!#aL/!s%k[O1!s$MS34!s,%5O1S36O1S37O1S38O1S39O1O2S3:O4O3S3;g00G2S3<g00G^S3=!u@%HGS3>!s1%I0S3?!ug$iO2S3@g00IYS3A!sD%JBS3BQ!s%[g00JaS3C!t|%DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO2S3WO3Q!uV'K@S3XQ10!x%%Q33Q1h!v6%YQ!uQ$Q3PO2S3ZO3S3[!s]%!s?'OO2S3\!s:'!sl%!s\+MO2S3]!t8'Q!vc$Q!v^&JQ!wH%^O2S3_!sX'FO2S3`O3Q!t_238!t_%a!sO'DO2S3bO3!s$,Q3<!sC'CO2S3c!s7$!tz/!w72VO1S3dO1S3eO1S3fO1S3gO1S3hO2S3i!sb1eO2S3j!u^1!vL+6!tk%k!sS'UO2S3l!un,!sU%!sE+RO2S3mO3S3n!t31QO2S3o!s\4\O3S3p!sQ1LO2S3q!s:1JO2S3r!s4'IO2S3s!v@/!vD+!v9/b!vB4hO1S3tO2S3u!u7:gO2S3vO3S3w!sH'l!sB'TO2S3x!t=22{Q!#3\+6O1Q30!sS$!#3B$!|Y$y!#3B'Q!y&%zO4S3{O3g00KiS3|!y[1_Q3cO3S3}!u54C!wS%~Q!us%g00LUS40O2!uk-!uF2!y+/tO1S41O1S42O1S43O1S44O2S45O3S46!sh941O2S47O3S48!sH'v!th1dO2S49!s:'x!sn4oO3S4:!to:NO2S4;O3S4!{92KO2S4=Q3r!xV3S4>Q!vR,c!v[1@Q3~O3S4?Q3`!wl$4!#u\$3!s+$!s$&!vM=fO2S4@O3S4A!sH4WO3S4B!ts1SO2S4C!s:'Z!s/']!sc4rO3S4D!tD:GO2S4EO3S4F!sH'b!u>$O!{G5!uc/!#3u&15!s%~15!{A$!s+s2}O1S4GO!#;,F4H!s/'IO1S4J!s2%KO1S4LO1S4MO1S4NO1S4O!sA%PO1!s$^2!}7%4Q!w4:X!v2{39O1S4R!tqF!s$:S4SO1S4TO2S4UQ3v!#7N2!#7}'XQ!vX%VO!~=$WQ49O3S4X!sU94S!sM%YQ3x!#;9:!sq'Z!~N$!sJ04Z!#87$4[!s=34;!sQ3UQ4=!s:53sO3S4\!s7-!|G%HO2S4]!|63O!#8[6!~}'4@!v33YQ4C!s:,m!s/'!t{13_!tS$!sZ'aQ4E!t=?45!t21!#6L'2O2S4^O3S4_!sQ'@!sQ'!#<r'oQ3p!t&74>!~a<!{`$!zw'`!sJ91XQ!zz~7O1S4aO1S4b!zgE!s$;S4c!y]%d!w#$S4e!xy1dQ4^!{;;!sa'fQ3j!yY3d!{G&g!s[&4fQ3l!yF@!#<6944O1S4hO1S4iO1S4jO2S4kO3S4l!x>'!#<7&47!sr'!#;v&!#;k+!t++xO3S4!z2'!#;k'4;Q3!{=4!{36!x]%n!x]9!#3T$oO2S4p!u=,4jO1S4qO2S4rO!#CM94hO2S4!}&$t!sH1:!wF0!#Dw&!{%6!w=%pQ!#H\$!s4+l!uK3O!#A~7!yk%!#N\$4uO1S4vQ3{!uy0!#?j'W!s|$S4w!x3M!x9&qO1S4xO1S4yO1S4zO1S4{O1S4|O2S4}O3S4~!v?:yO2S50O3S51!uz'k!s/'!~Y'!xn,w!sl3!zK$52!s='xQ4C!x\=!xN;15!#K-$53O1S54O2Q!#J}$!u#8zO2S55O3S5!z]+s!sQ'!sH%3O2S57!xN$S58!wd;2~!#F_/4TO2S59!#F_+!#?t%!#3p~!s+}!vh%:O1!s$~!s$C2O4O3!{t-Z!w6&!w'/33!u&$!s%}XQ1e!tzF!s$C!uB%!}EK|O1S5;O1S5<O1S5=O1S5>O1S5?O2S5@O3S5A!sp95<O2S5BO3S5C!{;1{O2S5D!s:1xO2S5E!s:1iO2S5F!t+357O3S5G!tC4uO3S5H!|V'@Q3j!}t=!}k5!s%~!x%%!s%s2~O1S5I!x_F!s$+S5!#Hs$5KO1S5LO1S5MO1S5NO1!s$d2S5O!#;@$5P!wa1!#F],1dO1S5Q!sU%R!z0,5?O1S5SO2S5T!#6'1!sM+5=O2S5UO!#Fh9!s|'VQ4}!sJ25VQ50!s:54rO3S5W!s=4kO3S5X!sh4FO3S5Y!td,45!yu3!#;15!|a-5SO1S5ZO1S5[O2S5!#]Z&5!#==&!|4,!{P+DO3S5!#Qm&5!#F<35EO3S5^!{Y'k!ts&_!ta6!#4i+9!#XZ0JQ1mO1S5`O2S5a!#9%0X!{OU!s%L4a!ykF!s$<S5b!s,%c!#4}3!#4t35[O1S5!z8$eO1S5fO1S5gO2S5h!vo4\O3S5!#_p05>O2S5!#Ay&4}!w\$!s$%S5k!#@kD5gO1S5lO2S5mO3S5!#>v&!tL5!t>&eO2S5oO3S5!#_i&!yB+!sH&ZO2S5q!t`-6!zC@u!v965lO1S5rO1S5sO2S5t!t[:dO2S5uO3S5!#GU'!#^@&55!|e$S5w!tH<s!#PF%!#O\7!}p%oO2S5x!w@$!sE05x!~#&!#3K1n!~E%yQ5!}6&!#\d54?!uh1EO2S5z!sC'!#9['s!t^1@!t{&!#I='!#961!#]K&!s$2!#DA,!#\O'jQ5T!v/75zQ4E!s=,!u/+!#b3'b!ta33`O3S5{!s=']!sF1_!#`U$5|!u:-CO3S5}!u,;3!u/7!#`=2_Q3m!wU+55Q5^O3S5~O!#J69!#e63J!#:G,!~Q+!s8a!#\']2!#5'3!thp!s5,5Q4M!t^F!s$A!#4}2!wa+!#Lc'!#VF&!#98+!#9/&!#Ab'45Q57!z|2!x#22}!wz'z!v>1!#mr$60O4S61O!#DW<5fO2S62O3S6!yA+!#68&!#:r+!#ep&!#Cu'!#:M'!#6s+FO3S64Q!#LM+!u$'!#kI1!#C4-!#:9~!t'%36O1S65!wyF!s$@S66!s/$!#[L$!uG=!s%~!uG&5bO1S67O1S68!u+C!s$F2S69Q3~!uJ3@!#[i$6:!s=1_!#ax45xQ3ZO3S6;!s='!yn%rO2S6<Q5q!x{0!#4t$!#6k55oQ5i!{H-!yL?!s%v!#QO^S6=!y0?5`O2S6>Q3b!#73+z!uS967!so$!#9S$!sG73!xf$?O2S6!#;-$S6A!sP06>!#gI%!s^/gO2S6BQ3jO3S6C!wV6!#9H&!#;%,!~b+!t-'!~b6!#<q&64!s8'!#O5'uQ3i!t7/O!~h66!#_J%6D!xY<4c!w%$2!#t#$6E!uS$!#t#2!#5365!ub$!#Q'3!zZ&;O2S6GO3S6!#Pw&!#Hd'4r!s/'!#?>&!#gs'!sl,iO3S6I!s='jQ49!ub5!vh+!#M^05RQ5!#jD25RQ5BO!#L\4D!s:6!y1,!#LK'5Y!sL34sO3S6J!t,-!#9=1O!#9A?!#JX~!#JX%!#4y$MO1S6KO1S6LO1S6!#<e]S6N!#>b1!{[$O!#<u1!#4`&50O3S6P!s=3!#eV$!vS%yQ3uO!zv8!z_/!tE$1O2S6Q!~^56Q!#6X5!#mk'a!s^%R!~w/!#6n'!#5n+!#J?&5T!s/'BQ4!{t$S!x>2!#6Z2!}zH0!s/'!~''4rQ64O3S6T!yC6!v$+!#df15x!u<$S6U!uc1@Q4!$1>+5!$,y&!#A%+!uS'!}`+5!sg'!}P+!}G+5F!{>$O3S6V!up1O!#4x4!#GJ:!#Le+!#f%35!#gy&4!#@j'v!~R-jO3S6WO3S6X!v55<!um4}!~B23YQ4k!s:,i!sW3!#yF-!s:%_!#py%!s4'!#3k0!tH3!#C%=!#7E4!#j\+!#Pc'jQ4B!vr4!t23!xl'!wu,!#65'5Q4_!s^2!#WS5yQ16Q!#Ek$YO3S6Z!#7a6qO3S6[!t936G!tB4!#7Q'!#RU&!#7Q+i!vo$!s$1S6\!t=-c!#NS$6]!u\36!#mQ&!zn,T!t[,!z:,!{y<!{k25x!#=g-!#A]+!yA+!#vs3kQ5hO3S6!x/'!#Tc'!~b,!|5+!xA+!{?+DQ51!uq3!u&+!#R[0Q3<Q!v3%!u}5!#5B4!s%}!$-%H!s$@2Q3q!#6i:!#9d%QO1S6_O1S6`!#6y$aQ5!$&,26a!#Wj46a!zR$!s:4!#cj2!#X+'!t-%Q5j!s[5!#xf-!so+F!~E+6a!#5:%!w}2!|_22~Q!#O;1!ws467O1O1S6bO2!$&;%!v8;!s%|4bO1S6c!x%D!s$A2Q!$CQ4_!x#0!wC%a!w653_Q!#h8$!sH'6G!vt6!#405tO3S6d!s=&!}=,!#6'&!}=5!#zj'51Q!#f70!wl0!#U\&5zQ3m!xG:!#6$-!yh+37!zp%e!#@^$!#<t9!xn0=!v\%S6f!#Nr74;O3S6g!so'C!so1@Q!$Dv-!#d2'sO1S6hO2S6!#?A'!#cc'uQ6[O!zv3!$A61!#XB&!#_I+!#H3';!#:~,!v431!#]4/6O!v9,6?!#Y`&!#C%966!#NY3!wq'!#MP1!#W>2k!z>'S6j!$5b46j!$6I-6C!tF4_!tF%v!v/8!#Lv1B!#Lv%!$$t&!#P,+!$33'q!tz:X!t}'!|u$S6l!u&'m!u&6m!#P&-6a!tl9!#Mk&!#8t-!#C|=!u{-!#;~'!|6+!#k5&5B!}13!t8-!#C43!s8<!sB-Q2yQ2z!yq-!$/C'!$2I&!$LS+!$L1'!#CR'!#7t,s!w14!sL+~O3!w_$!vC2!tB+!$?j+!sY$4Y!$:^/!v@$4Z!$Eq$6!vW14U!$:u/!se%WQ3Z!s:+!$<}+!sC+]!sW3YQ3!#9D+4\!tU-E!u'3O!|d03;!vW-!ws'!$3-'!$Gm+!v$'4CO3S6!$P/4!t},!#iH+!#Br'F!$I[%!vZ95!#N:1VQ47O3S6p!s=3!$A^35RQ49!s:5!$A335V!w&55R!$A745VQ3\O3!s\-;!vZ<!xi,!#EZ'^Q5H!sH8!$3y'!#qJ'!$78=xQ3nO3S6qO!wu6!#TM:5NO1S6rO2S6s!#f{/6KO!#hP%S6t!ta-!#X%<!#Ws+!#EA&6WQ4w!uy7!#FmB3@!|n/!$7%'!#Pn+!$<z'!vb-!s/&!#K]&!$6|+WQ4mO3!s$7!#FI'!{2-!#4D'!yK,6;!s=-\!uA'!#8|6!vh%u!#72%v!sH06u!#\p%!$8|'!#rA&!#r3'4]Q4=!tm5!#4t1!t{-!|U%!#3;/5!#sH'o!to1@!#e:%x!s=1_!#Se%!s4+!$Fv6!#?C@!#D3~Q1X!$7]$6y!#Ce;!s$I!#p]15!#Qv3!$Ui'!#4l'!#4^+!$UP34DQ!$]84S6z!#8%6!y7-!#nr/!s+p!v>b!#gX54ZQ47!s:+!$PJ'6n!#9G,x!yCI!#_;$k!$;A1!$,V1oO2S6{!ym,4!s7$|!#_e1WQ6q!#6%4!#\r'!#62+!#Z;'!$]m'!}/'!$]b44:!|'$!x<3}!t/-!#9c355O3S6!#I''!$2\'!#9X'sO3S70!s=4^O3S7!#5%&6p!sF33iO!#9{4@O!#9S,!$:+4!v-5!#Jk-!s8&!$F>4!#6233uQ3w!t#A!#3S+oO3S72!s=1!#E&,!#J['73Q!$6j4_!#hh473!vq$!v-03!#R8&!sb14!$TX/!#z~B4vQ6YO!#7X35x!#7M$74!uQ4!#bN,!$1d,!s8&^Q!#c]-!#H\$!#K,:s!#]B&!tM/!#8f+!#L:-!#8r&!#8O+!#I_8f!#gJ473!#gJ/b!sC4!uF,4!#K+'_!$S#2!#Gu%!#GY5!tR,!vJ+!$/~'!}/,!#G+'uQ!#ce/!s~%!zY-!zG5!}X4!$MQ-!s/&!#71&4<!$SA?!#6t14ZQ!$Re34Y!yW&!s:/W!#_&/!sb%U!}C54U!$V{-!#Ha2Z!#RQ/!sW+ZO3!s4-\!u33O!|u0!#3{-!wq&!#^~1!#;`'5!s8aYO1S7!$$dX!#zG54Z!#98/!vt+r!sN6!w04ZQ3u!vC,Z!#xG1!#533!}B+!z;+!$Z;4!$o33!#8D'4m!$T=?!#8846G!x`,!$V/05R!uW/!#8;+!s`'4!#5#+!#8A'!sC+!ui-5V!#{25O!#6{:_!#OL/!t`'!|f,s!$E$,!si3!#rj+!#@|'!#ft,!sg+5G!tTD!#fT~!#fT'!s%~!s%%!{z+!s+j4v!|MF!s$-S76!s1,7O1!s$~!s$G2S78!$\U/!xZ$78!#f~D5!s+u4V!u$F!s$<S7!%/H$7:!#?&47:!}Q&!#?&$!#dQ&!sX%Q4^!{c4!$^^:!{f~!{f%!v{|1XQ6L!vdE!s$~!$B-65!s+y!vj/!t-z!s/$5KO1S7!%l]I!s$~!$bE,!#{f/!#7`~!#7`~!#7`9!xB+!x9j7!$C&c!s$~!s$A!$DC~!$DCH!s+{!s%z7O1S7<O1S7=!v}F!s$4S7>!sKE!s$~!s$%2!$7_-!xd~!xd;X!s2-!xd~!xdi4vO1S7?!vuF!s$8S7@!sKE!s$~!x\$r!~B~!~BG!s%v!#yf%!s$ZS7A!sKE!s$D2!#rF/!vx1!t/$2S7BQ5hO!#R>0!#Dg'1X!s%~1!|zz!st+hO!vg$C!vED!s$|S7D!w'%EQ62!wO<!sJ&F!$L+/!#IF$B!$10/!#IL1!x/$!$LM47F!#bO%!sU$7EQ5!#{:7!#R_DX!w]p!wi8!xn2!s8h5!sD1!s/g!#<?$GO1S7H!xdE!s$%S7!$ypO!s$~!#A|AXQ1!vQv!s5,X!t11!s+e!s5/!yKkZ!vdF!s$~!s$V!#AZ?!v5k!s8>!wU/!sA/!s8\!t1-!|I~!|IM2!#[w4!|C6!va_!s88!s;/!s+~!s+$!s/^!#EG\!s$~!s$?!$L4?5!s%~!s%,!v`/!xm;!s8S5!s>1!s/a2~O1S7J!vlF!s$nS7K!sKE!s$D2!#tR4!#B@+K!#B@$LQ6<!#Ac2L!$P{%!#B:1!sX$Q5j!#AjR!xT/!s+q!s/2!yk2!s2_X!s5-!s2p4uO1S7!$hIQS7!%;s'S7OO1S7!%]l`!s$c!%V[%7!%^T@!v\t!s8+X!s;1!s2e5!s}7!t$d5!#Fl~!#FlP!s$M!#=yB!wH2!s+q!s//!s2d!$[Rc!s$[2!$nE-!|&<5!s2s!s8/!t-~!s/$!s2d!#<@RS7!%j&]!s$n2!$X74!#kC~!#kC9!wQp!s2%7NO1S7SO!w2$T!u~D!s$:S7U!sKE!s$D2!$Sz/!#@G1U!#@G$VQ6!$6p27V!$jl%!#@G1!sX$!%AS%!#@G5!%?=C5!s%~!s%,X!s+r!#`sZS7W!s,%XO1!s$d2!%OB~!%OB-XQ!#kze!$f[1!#@n:!|4$2S7Y!%&N=1!#:#,!tn%!s2i!ud+!#5ef!$qb~!$qb?!s%&!zl+!v3a!#w}RS7!#]qj2!$oS4!#G+~Q1XQ7O!tfF!s$=2!$bq/!#6#1!{>&[Q5t!#6Y2YQ5u!s:6qO3!s4-TO3S7!$F33!$qM2!tC%!%fy06hO1S7]O1S7^O2S7_O3S7!$Lb&!$ur'!%Wd'!$ur4!s|+5UO3S7a!sF'!$Z>&4~Q5w!#8O9!#l\~!#l\;!$:P`!s$$!#cu>4!%9W$!#uB<1!ym/5!s2s!s8'!|xiS7b!zX%c!&':5!z|+!sJ&d!yo07^O1S7eO1S7fO2S7g!{'3c!#XO5c!{?&!#s4$dQ5@!yNB!%a507fO1S7!{8$iO1S7jO2S7k!sR07iO2!zx3!#@^,!%^X'!%`G+\!%Kb2!$?T2!$kw&!$^V-!xV%5NO1S7l!#;#4!$v_+!$J8'E!yD1@!&0>$7!&#}&6x!%+`/!$Vv7!#g885!s+s5!$n7$!s$^S7n!s/$!#ri/!%L[:!u@,!s%wf!tzC!s$D!#=b&!u+$6R!$a1,!${D4!&@R2!%G{>5!s%~1!vr~!t''!yF-!s%u!t7'5LO!yf$o!wmD!s$~!s$iS7p!%cC;!s%z5!s%|X!s/4!s%n!sz'!xd~!xd~!xd1!%g$3!#5S4!s%|!&E|_7q!s1&!$@n~!$@nC5Q7!$:9_!s$+!#NP54p!#@0/!#A'06!&[8$7r!#Hm44p!%D64!v0+68O1S7sO2S7t!$q&47t!&$^47t!$j%%!s4+!&#qE!%<g'!#@s+<O3S7!#I5'!s/+!%Sj']Q5~O!#@t;1!#ZA57s!#4_-6b!%<RA77!#>12!sG%5V!$hd%rO!#K{5!sI%x!vq/6P!s=-!$8^%S7v!s[-!%pU'!#L8&!#LA'!#L8'7aQ!%Xh-!v_37!%A%&7!%P:'!#Dn$]O2S7!$oj&!w,+!vw,T!#F31!vg34v!#D]&|!vZ,54!#XQ3!$q|&!#D0'!ui+!$s1,!%Bw'!w1&@!%4R%!s`%k!uB3!x{+7wO3S7x!u34!#ED'!#Bs'uQ5!$os7O!#E[C7q!x]96B!#Z\-!#C|75c!#l966>Q!&f+<1eO1S7yO2S7z!#gP%!t<'!$yr3!%?;<!uC97p!zu8O!#39469!#W>/!#L5$r!$EkA5!s%{!%t}bS7{!x1$!#W#4t!%R4/!xf2!s[$S7|!#555|!$q^-!s:+!#5I6!%#a$!v_+0!z@>!s/$!%-04!%Iv$!$}o2!${d-5kO!#3w:!#:`~!#:`%!$#1`S7}!|m%!#d727YQ5m!s:6!~v-!&ov07[!$HE5Y!wo&!sH+D!w?2!#5+:!&8c%z!%2e1Z!%&L/!{e+4L!#A8C3!&$0$7~!ua6~!#{y=5M!s^$80!$T?480!#3$-80!$w~/!#Va3!%'1&!#6,'!#99'!%L8+!%Ru&6GQ5!%%/%S81!sw:!tv2LO1S82O2S83!#B$=7>!uE%4!#;r%!u1%4!&jy'!t44!#:L$hO2S8!%'J&!#:i'!%WZ4!uA,!%az'q!#b5$8!&8|@`!&2[%!#Xb9!xX%82!#LH17;!#Xb4!%R5'!#Xb'!#8j2@!#xQ-72!~t0!#>u:!#tZ35x!#4j%!s4+!#=E%!#8J283!#8B48!%1</4!&6^1!#3:,3!#6y$2S87!%JU-87!%Zo%!u'-!%Qy:!vl,7M!|L915Q!#Y?&!#JcF!#OZ'!s//!s+b5!s>7!s%h!t1/!s8'5!$=d~!$=d5!s$>2S88!#t4A!vCA!s+\!v75X!t-o7HO1S89!uyF!s$}2S8:!#5b48:!&-p=!v56!v2k!s%|6!&>>d!s$]!#v@?!vb/!z|qX!s;7!s%g!zq~!zqE2!#N6-!zl&8!$I;=1!v$+!vvn!v|/!s>8!s%b!w92X!s/4!s%[!$G|NS8!%'@~!%'@J!s$,2!%=y-!#8M/!v\8X!s+g!s;5!s%h!xT5!s5'!w:~!w:Y62!#Ek-O!#H4;6@!#9=-!#XV'!#x4+!#Fl'\!$$W,TO3S8<!t&4!$9eB7W!tj$!#C$'7y!#^OBXO!#Xp7!#Q3~!#Q3%15!%t%$!s$a2S8=!#XS48=!$]446u!$B]45V!%m1/!s:+xO3Q6J!xK0!#IS04!'6Y38!%HR+!%yi+!xS'8!s^'5@Q7a!yK?!#|s'4=!s/';Q7_!yx:b!$#e23BQ7jO1S8>O1S8?O1S8@!vD%AO3S8B!zb9!x\,j!#=,$!#^63B!#\W5B!%w^5@Q8A!s:,!$1d08>O2!sB26e!vV/!#P''!&`k+!s|'!#VN36@!#]i$!#P&0!vt;!#5r85!s+v!s/$4!$_hi`O!#=SC!|\+!u4m!s++4!$W&j!%,h?!#::s!uG4!%Lj+!s$`!#F,B!u9~Q4!#Q,cS8!'I,$8D!#5I4!#PB2!uC/!u:k!s22!uL%!$~<K!s$H2S8E!%{|48E!%|`/!#is0!v3%!#4O&@O!%,+28DQ!$8E38DQ7w!s:55!#Bc+8D!#nq;!#]=5!%g\0!$6V'!&ln/!wm/KO2!%bz,!#oh@!#cd$!&2s7!xi<!wp5!s%_!|#25Q!'[s%8F!x>D!s$G2!#qG=!t1$2S8G!$Yn>!tt+XQ1!'>p-2S8H!&'148H!$V]%!s4%GQ8A!xN2!$6/5!s$'3!#_>-!&$}-!wZ?!&ec'!#Ds,xQ!#fX:!#e?'!#eS%eO!#e+'!&wm3!&:o+@!$qP1!#?N5!#>Q$!#?e98?!%kB'!sE$!#?N+!zU17z!zH0b!ul:l!wE%I!#CJ-4!&%S&8I!%iR/!#cF&!s$4Q3<Q7v!#fZ,!&+]'!%ll'!&%F&!#z~+!#C\'o!%Z</!#dU-!#e}5!#8T17}!zZ,!ud,!&x1+!sZ7!s%}!$_v\!s$-2Q5z!u@+!yW,!&PD'!&pL'UQ5!&Sb1!{w/3!&;0?2!|1,Q3<Q!&$s/!%tq'!'HW'X!s5$f!%~z/!$#q04d!#XM%!s4+!&#,63!#m^-!sm%!|R'!&'B+iQ4A!s^<c!&{i/!%pi$!z4+!%ic&6E!&-q%!zo93!ut/g00MAQ2zO!~C$g00Ma!s4$g00NAS8JQ10Q!s+4g00N_S8KQ10f@O2f8g00O=S8LQ10O1O4f4Q!sC%<O2O4f2!sh1!s@$BO2f:Q!sX,6!s>&>O2O4O4f1!tD5!sH&AO2f9!s`-5!s>&=!t:$3!sR0;O2f7!s2&!&FR$4O4g00O[!sd$g00P9S8Mg00P]S8N!s;'QHS8Og00QgS8PQ8Pg00RGS8QQ8MQ!sL&Q8OQ!sB$Q8Qg00RgS8R!sB:SKS8S!vT%T6S8TQ10!+7O$8Ug00TYS8VQ!s<&iO2S8W!tq$U@S8XO7S8Yg00U`S8ZQ8P!tl$VBS8[!t:7Q!tQ9Q!tL$Q!t<$VfS8\g00WMS8]!tA$9O2S8^O4Q8XO7!shB^Q8VQ8W!sS&O7O8Q!te&!v8:!vO=X0S8_!u;VWg00XTS8`Q8U!tV'6S8a!tW,!se>g00Y;S8b!sp$!uu%8O2S8c!wF'gO2S8dO3Q8`Q!sM$g00Y^S8e!tJ%!s[&7GO2O3Q8^O3!tQ'!v#Z!wxCQ!y1,oO2S8f!t>&S8g!t?,!xzXQ8\!uD&2~O2S8h!xpIh!t`$f!xpdQ!xkXfQ!xf3i!xfKZAS8j!{''!xP/Q!xK&f!y$'XQ18O1!xP%h!xPfY!wpl4vO2S8k!wpIk!}bjQ!|jJQ!|e0YO2S8l!w09!|U'1Z!w'%k!w'f!{um4GO2S8m!w'Im!{ul!{/IQ!{&&k!{&A75!vx%m!z}~!z}U!#K$&2S8n!v}In!{&~!{&?j!xK'hO3!{&A7M!w0%n!w0~!w0U2}O2S8o!w'Io!w'~!w'ElQ8c!w'D<!w'%o!#3/~!#3/S15!{5+p!w0Ip!#34~!#34=o!#34@4u!v}%p!v}~!v}V6O2S8q!vxIq!vx~!vx?n!#?2A7!vx%q!vx8!uHC`Q!yo+O8!s$Ag00Zd!su,QO2g00[Ff0f2Q1Vg00\8S8rg00\XS8sO2Q13Q!s6$]8f0f2O2Q8sO3dg00]d!u/$rf1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!+sw$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>5__x10!s5$>i2?!s5$!t\%?i2@!s5$!t]%@i2A!s5$!t^%Ai2B!s5$!t_%Bi2C!s5$!t`%Ci2D!s5$!ta%Di2E!s5$!tb%Ei2F!s5$!tc%F!v^$!s%U!+FA,f@O2S8tQ1zf@!+F,1Dg00^CS8u!s7%S8v!+Gk+9!+D:%!+Gh%fCO2fAO!+GV,!+LI+!+dP$zf=!+Kz01sQ!t$,w!+M{'fC!t$0ofDO2f>!t$-!u2/A!t$%A!u/1!tv/<!tv2DO2S8xfB!ty4!uy+!tr/!tf/D!tf2E!uh2!tf/;!tf%;!tf<!+cd$!+bL+!tm'EO2f<!s{:?O2S8yQ1zf?!s~@B!+d%'Q1WQ8xf@!w^:>!tt%>!uj=B!#Q\%z!um,CO2S8{f?!v_5!ti'!ss8!si%8{!t[13Q10f@fA!s8'!s+~B1125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0f2f9f1f@fGf?fNf8fFfUfifjf\fTfcfMf[fbf6f7f=f>fDfEfKfLfRfSfYfZf`fafgfhORi2G7__arithpB212Gi2H2r6!s2$Hi2I2q!s2%Ii2J3H38!s3$Ji2K3H37!s3$Ki2L3H3!sM%Li2M3H35!s3$Mi2N3H34!s3$Ni2O2r!s?%Oi2P2q!s2%Pi2Q3H33!s3$Qi2R3H32!s3$Ri2S3H31!s3$Si2T3H30!s3$Ti2U3H29!s3$Ui2V2r!t3%Vi2W2q!s2%Wi2X3H2!u$%Xi2Y3H2!u$%Yi2Z3H2!u$%Zi2[3H2!t[%[i2\3H2!sg%\i2]2r!tg%]i2^2q!s2%^i2_3H2!s3%_i2`3H2!u$%`i2a3H2!u$%ai2b3H2!u$%bi2c3H1!u$%ci2d2r!sY%di2e2q!s2%ei2f3H1!u$%fi2g3H1!u$%gi2h3H1!u$%hi2i3H1!u$%ii2j3H1!u$%ji2k2r!tM%ki2l2q!s2%li2m3H1!u$%mi2n3H1!tA%ni2o3H1!sM%oi2p3H1!u$%pi2q2H!u#%qi2r2r!s>%ri2s2q!s2%si2t2H!t~%ti2u2H!t}%ui2v2H!t|%vi2w2H!t{%wi2x2H!tz%xi2y1r!s1$yi2z1q!s1$zi2{2H!tw%{i2|2H!tv%|i2}2H!tu%}i2~2H!tP%~i301HpB2130Q1Ug00^`S8|Q1TO1O6Q1NQ8|f0!s2%HQ8|f1!s2%PQ8|Q1OO1O6O8!,96&PO2g00`]Q1P!sL%!,;^91O1!,<+%!#hA$!,<e&!#mC$3eQ1B!sY$C!sL'1!t#$bIS8}!s9&g00dBS8~!sk&6Q1DQ!sC%1O1Q8~!tv$2O!#=6$1i311apB0131o").
Qed.

(* [comment removed for export] *)
Lemma cell_read_hdr_havoc_old : forall st b o,
  snd b mod 16 = 0 -> 0 <= o < 12 ->
  (forall v t, (r_cells (get_shadow st (fst b))) !! (snd b + o) = Some (v, t) -> (t < s_tick st)%N) ->
  exists h, cell_read (get_shadow (hdr_havoc b st) (fst b)) (snd b + o) = Unknown h.
Proof.
  intros st b o B16 Ho OLD. unfold hdr_havoc, upd_shadow. unfold get_shadow at 1. cbn [s_shadow set_shadow].
  rewrite lookup_insert_eq. cbn [default from_option id].
  unfold cell_read. cbn [r_cells r_hav r_havp].
  replace ((snd b + o) / 16) with (snd b / 16) by (Z.div_mod_to_equations; lia).
  rewrite lookup_insert_eq. cbn [default from_option id].
  replace ((snd b + o) mod 16) with o by (Z.div_mod_to_equations; lia).
  unfold hav_add. unfold stale. cbn [existsb fst snd].
  replace (o <? 12) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
  destruct (r_cells (get_shadow st (fst b)) !! (snd b + o)) as [[v t]|] eqn:E.
  - specialize (OLD v t eq_refl). replace (t <? s_tick st)%N with true by (symmetry; apply N.ltb_lt; exact OLD).
    cbn [orb]. rewrite Bool.orb_true_r. eexists; reflexivity.
  - cbn [orb]. rewrite Bool.orb_true_r. eexists; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section TAIL.
Variables (stT : mstate) (sc cnt ai ml : Z) (mt p : aptr) (r : region).
Let G := conc stT mt.
Let P := conc stT p.
Let AV := mask_upto ai.
Let FR := mask_upto (cnt - 1) - mask_upto ai.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CNT : 1 <= cnt <= 32.
Hypothesis AI : 0 <= ai <= cnt - 1.
Hypothesis ML : 0 <= ml < 2^52.
Hypothesis MST : meta_slot stT mt.
Hypothesis REC : get_meta_rec stT mt = mkMeta None None None 0 0 0 0 0 ml.
Hypothesis Hr : (s_regions stT) !! (fst p) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis P0 : 0 <= snd p.
Hypothesis P16 : snd p mod 16 = 0.
Hypothesis PEND : snd p + 16 <= round_up_pg (r_len r).
Hypothesis GNONE : (s_groups stT) !! p = None.
Hypothesis NOGRP : forall b' gh, (s_groups stT) !! b' = Some gh -> fst b' = fst p -> snd b' + 9 <= snd p \/ snd p + 9 <= snd b'.
Hypothesis OLD12 : forall o v t, snd p <= o < snd p + 12 ->
  (r_cells (get_shadow stT (fst p))) !! o = Some (v, t) -> (t < s_tick stT)%N.
Hypothesis UR : 0 <= usage stT sc < 2^60.
Hypothesis ACT : active stT sc = None.
Hypothesis TK : ticks_ok stT.

(* [comment removed for export] *)
Definition stA : mstate := hdr_havoc p stT.
Definition stB : mstate := set_usage sc (usage stT sc + cnt) stA.
Definition recA : meta := mkMeta None None (Some p) AV FR 0 0 0 ml.
Definition stC : mstate := put_meta mt recA stB.
Definition stD : mstate := put_group p (Some mt) ai stC.
Definition recF : meta := mkMeta (Some mt) (Some mt) (Some p) (AV - 1) FR (cnt - 1) 1 sc ml.
Definition stE : mstate := put_meta mt recF stD.
Definition stFin : mstate := set_active sc (Some mt) stE.

(* [comment removed for export] *)
Definition st_model : mstate :=
  let st := hdr_havoc p stT in
  let st1 := set_usage sc (usage st sc + cnt) st in
  let avail := mask_upto ai in
  let freed := mask_upto (cnt - 1) - avail in
  let st2 := upd_meta mt (fun r =>
               m_set_sizeclass sc (m_set_freeable 1 (m_set_last_idx (cnt - 1)
               (m_set_mem (Some p) (m_set_freed freed (m_set_avail avail r)))))) st1 in
  let st3 := put_group p (Some mt) ai st2 in
  let st4 := add_slots mt p (get_stride (get_meta_rec st3 mt)) cnt st3 in
  let st5 := upd_meta mt (fun r => m_set_avail (m_avail r - 1) r) st4 in
  let st6 := upd_meta mt (fun r => m_set_prev (Some mt) (m_set_next (Some mt) r)) st5 in
  set_active sc (Some mt) st6.

Lemma mask_upto_range k : 0 <= k <= 31 -> 1 <= mask_upto k < 2^32 /\ 2^k <= mask_upto k.
Proof.
  intros Hkk. unfold mask_upto. rewrite Z.pow_add_r by lia. change (2^1) with 2.
  assert (1 <= 2^k) by (change 1 with (2^0); apply Z.pow_le_mono_r; lia).
  assert (2^k <= 2^31) by (apply Z.pow_le_mono_r; lia).
  change (2^32) with (2 * 2^31). lia.
Qed.

Lemma AV_FR_range : 1 <= AV < 2^32 /\ 0 <= FR < 2^32 /\ 0 <= AV - 1 < 2^32.
Proof.
  pose proof (mask_upto_range ai ltac:(lia)) as [A1 A2]. pose proof (mask_upto_range (cnt - 1) ltac:(lia)) as [C1 C2].
  assert (mask_upto ai <= mask_upto (cnt - 1)).
  { unfold mask_upto. apply Z.sub_le_mono_r. apply Z.pow_le_mono_r; lia. }
  unfold AV, FR. lia.
Qed.

Lemma rec_set_slots st v q : get_meta_rec (set_slots v st) q = get_meta_rec st q. Proof. reflexivity. Qed.
Lemma rec_put_group st b g a q : get_meta_rec (put_group b g a st) q = get_meta_rec st q. Proof. reflexivity. Qed.
Lemma rec_hdr_havoc st b q : get_meta_rec (hdr_havoc b st) q = get_meta_rec st q. Proof. reflexivity. Qed.

Lemma st_model_eq_rec q : get_meta_rec st_model q = get_meta_rec stFin q.
Proof.
  unfold st_model, stFin, stE, stD, stC, stB, stA. cbv zeta. unfold upd_meta, add_slots.
  rewrite !rec_set_active.
  destruct (decide (q = mt)) as [->|NE].
  - rewrite !get_meta_rec_put_same, rec_set_slots, rec_put_group, get_meta_rec_put_same, rec_set_usage, rec_hdr_havoc, REC.
    unfold recF. cbv [m_set_prev m_set_next m_set_avail m_set_sizeclass m_set_freeable m_set_last_idx m_set_mem m_set_freed m_prev m_next m_mem m_avail m_freed m_last_idx m_freeable m_sizeclass m_maplen].
    replace (Z.land (cnt - 1) 31) with (cnt - 1) by (change 31 with (Z.ones 5); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
    replace (Z.land sc 63) with sc by (change 63 with (Z.ones 6); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
    change (Z.land 1 1) with 1. reflexivity.
  - rewrite !get_meta_rec_put_other, rec_set_slots, !rec_put_group, !get_meta_rec_put_other by congruence. reflexivity.
Qed.

(* [comment removed for export] *)
Definition tailW : list (Z * Z) :=
  [(CTX + 464 + 8 * sc, CTX + 464 + 8 * sc + 8); (G, G + 40); (P, P + 9); (CTX + 80 + 8 * sc, CTX + 80 + 8 * sc + 8)]%Z.
End TAIL.


End CANSEC1.
End ASlot_W14.

Module F_free_C.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
Import MM15. Import MM15.MallocRep. Import MM15.F_malloc_free. Import MM12. Import MM12.F_mm_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocTree.
Import MM13. Import MM13.MallocKit_B. Import MM12. Import MM12.MallocModel_B. Import MM14. Import MM14.MallocKit_B3. Import MM10. Import MM10.F_ntf_D.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Lemma le4_sx32 (v : word) : le4 (sx32 v) = le4 v.
Proof.
  apply le4_congr. unfold sx32. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite mod64_mod32, swrap32_eq'.
  set (u := bv_unsigned v) in *. clearbody u. Z.div_mod_to_equations. lia.
Qed.

End CANSEC1.
End F_free_C.
