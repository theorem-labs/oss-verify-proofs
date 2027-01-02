(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 1f4451ca0fff56a60b1ad61f988260c2 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Asan.P.Z_tr_bt_iface Core.P.Z_tr_kit Core.P.Z_tr_rod
  Asan.P.Z_tr_emit Asan.P.Z_tr_scan1 Asan.P.Z_tr_cb3 Asan.P.Z_tr_bt1 Asan.P.Z_tr_bt2 Asan.P.Z_tr_bt10
  ubsan_halts.P.Z_tr_bt12.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.TreeModel
  ubsan_halts.Z.BuildTreeModel ubsan_halts.Z.GenBitlenModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).


Definition gbR (L : dlay) (T h ovf base mc ML stp xp : Z) (ra sp gp tp t0 t1 t2 a6 a7 s6 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 (wz (dl_As L + 2976)) (wz (dl_As L)) (wz ovf) (wz 2976) (wz 4294967295) (wz (h + 1)) (wz (dl_As L + 3008 + 4 * h)) (wz 573) a6 a7
      (wz T) (wz mc) (wz (dl_As L + 5300)) (wz base) s6 (wz T) (wz mc) (wz ML) (wz stp) (wz xp) t3 t4 t5 t6.






Lemma wz_wrap64 : forall x, wz (wrap64 x) = wz x.
Proof. intros. apply Z_to_bv_eqm. rewrite wrap64_mod, Z.mod_mod by lia. reflexivity. Qed.

Notation Wgl L := [(dl_As L + 5881, dl_As L + 5968)] (only parsing).



Lemma slt_lxor : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> (Z.lxor a 9223372036854775808 <? Z.lxor b 9223372036854775808) = (a <? b).
Proof.
  intros a b Ha Hb. change 9223372036854775808 with (2^63). rewrite !lxor_sign by lia.
  destruct (Z.ltb_spec (a + 2^63) (b + 2^63)); destruct (Z.ltb_spec a b); try reflexivity; lia.
Qed.
Lemma ovf_incr : forall ML dlen, Z.lxor (Z.b2z (dlen <? ML)) 1 = (if ML <=? dlen then 1 else 0).
Proof. intros. destruct (Z.ltb_spec dlen ML); destruct (Z.leb_spec ML dlen); try reflexivity; lia. Qed.



Notation Wgb L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 2976, dl_As L + 3008); (dl_As L + 5881, dl_As L + 5968)] (only parsing).




