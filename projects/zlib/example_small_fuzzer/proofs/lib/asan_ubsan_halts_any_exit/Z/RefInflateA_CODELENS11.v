(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateRel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_DIST1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateArmLib3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_HCRC.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_NAME.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_FLAGS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_LENLENS1.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_LENLENS2.
Module RefInflateA_LENLENS2 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_LENLENS2.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_LENLENS2.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_LENLENS4.
Module RefInflateA_LENLENS4 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_LENLENS4.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_LENLENS4.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_LENLENS3.
Module RefInflateA_LENLENS3 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_LENLENS3.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_LENLENS.
Module RefInflateA_LENLENS := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_LENLENS.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_LENLENS.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS1.
Module RefInflateA_CODELENS1 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS1.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS1.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS2.
Module RefInflateA_CODELENS2 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS2.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS2.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS3.
Module RefInflateA_CODELENS3 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS3.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS3.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS4.
Module RefInflateA_CODELENS4 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS4.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS4.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS5.
Module RefInflateA_CODELENS5 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS5.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS5.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS6.
Module RefInflateA_CODELENS6 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS6.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS6.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS7.
Module RefInflateA_CODELENS7 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS7.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS7.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS8.
Module RefInflateA_CODELENS8 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS8.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS8.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS9.
Module RefInflateA_CODELENS9 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS9.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS9.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS10.
Module RefInflateA_CODELENS10 := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS10.

Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS10.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItGen.

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_TABLE.
Module RefInflateA_TABLE := OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_TABLE.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac inl_tac := cbn; repeat (first [left; reflexivity | right]).

(* [comment removed for export] *)
Lemma same_blocks_tab1 : forall s tbl nxt lb wk m, same_blocks s (iset_mode (cl_tab1 s tbl nxt lb wk) m).
Proof. intros. unfold same_blocks; repeat split; reflexivity. Qed.
Lemma same_blocks_tab2 : forall s tbl nxt lb wk tbl2 nxt2 db wk2 m,
  same_blocks s (iset_mode (cl_tab2 (cl_tab1 s tbl nxt lb wk) tbl2 nxt2 db wk2) m).
Proof. intros. unfold same_blocks; repeat split; reflexivity. Qed.
Lemma leave_okb_tab2 : forall s tbl nxt lb wk tbl2 nxt2 db wk2 m,
  leave_okb (iset_mode (cl_tab2 (cl_tab1 s tbl nxt lb wk) tbl2 nxt2 db wk2) m) = leave_okb s.
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)
Definition cl_post_next (flush : Z) (s1 : inflate_state) (c1 : icall) (r1 : iregs) : option iw :=
  if arr_get (is_lens s1) 256 =? 0 then None
  else
    let '(ret, tbl, next, lenbits, work) := inflate_table LENS (is_lens s1) 0 (is_nlen s1) (is_codes s1) 0 9 (is_work s1) in
    if negb (ret =? 0) then None
    else
      let s2 := cl_tab1 s1 tbl next lenbits work in
      let '(ret2, tbl2, next2, distbits, work2) := inflate_table DISTS (is_lens s2) (is_nlen s2) (is_ndist s2) (is_codes s2) (is_next s2) 6 (is_work s2) in
      if negb (ret2 =? 0) then None
      else if flush =? Z_TREES then None
      else Some (mkW (iset_mode (cl_tab2 s2 tbl2 next2 distbits work2) LEN_) c1 (irset_ret (irset_ret r1 ret) ret2)).
Lemma codelens_next_eq : forall flush w,
  codelens_next flush w =
  match codelens_while 321 w with
  | ARun _ (mkW s1 c1 r1) => if is_mode s1 =? BAD then None else cl_post_next flush s1 c1 r1
  | _ => None
  end.
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)
Lemma szwrap32_lt_small : forall h n, 0 <= h < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  szwrap 32 h mod 2 ^ 64 < szwrap 32 n mod 2 ^ 64 -> h < n /\ szwrap 32 h = h.
Proof.
  intros h n Hh Hn Hlt. rewrite (szwrap32_small n) in Hlt by (clear - Hn; lia). rewrite (Z.mod_small n) in Hlt by (clear - Hn; lia).
  destruct (Z_lt_le_dec h (2 ^ 31)) as [Hs|Hb].
  - rewrite (szwrap32_small h) in Hlt |- * by (clear - Hh Hs; lia). rewrite (Z.mod_small h) in Hlt by (clear - Hh Hs; lia). clear - Hlt; lia.
  - exfalso. unfold szwrap in Hlt. change (2 ^ (32 - 1)) with 2147483648 in Hlt. change (2 ^ 31) with 2147483648 in Hb.
    clear - Hh Hn Hb Hlt. Z.to_euclidean_division_equations; lia.
Qed.
Lemma szwrap32_ge_small : forall h n, 0 <= h < 2 ^ 32 -> 0 <= n < 2 ^ 31 ->
  szwrap 32 n mod 2 ^ 64 <= szwrap 32 h mod 2 ^ 64 -> n <= h.
Proof.
  intros h n Hh Hn Hge. rewrite (szwrap32_small n) in Hge by (clear - Hn; lia). rewrite (Z.mod_small n) in Hge by (clear - Hn; lia).
  destruct (Z_lt_le_dec h (2 ^ 31)) as [Hs|Hb].
  - rewrite (szwrap32_small h) in Hge by (clear - Hh Hs; lia). rewrite (Z.mod_small h) in Hge by (clear - Hh Hs; lia). clear - Hge; lia.
  - change (2 ^ 31) with 2147483648 in Hb. clear - Hn Hb. lia.
Qed.

(* [comment removed for export] *)
Lemma clw_chk_S : forall k s c r,
  clw_chk (S k) s c r =
  (if is_have s <? is_nlen s + is_ndist s then
     decode_okb cl_two s c r (is_lencode s) (is_lenbits s) &&
     match codelens_body (mkW s c r) with
     | ARun true (mkW s1 c1 r1) => clw_chk k s1 c1 r1
     | _ => true
     end
   else true).
Proof. intros. reflexivity. Qed.

Section ArmCL11.
  Variable arm_ok : Z -> iw -> bool.
  Hypothesis OK_CODELENS : forall flush w, is_mode (w_s w) = CODELENS -> arm_ok flush w = true ->
    leave_okb (w_s w) = true /\ codelens_okb w = true.
  (* [comment removed for export] *)
  Hypothesis OK_CODELENS_next : forall flush w w2, is_mode (w_s w) = CODELENS -> arm_ok flush w = true ->
    codelens_next flush w = Some w2 -> arm_ok flush w2 = true.
End ArmCL11.
