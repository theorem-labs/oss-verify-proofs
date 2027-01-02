(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 a78bc5930c212d46815d7264ff2ee878 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_tr_kit Asan.P.Z_tr_emit Core.P.Zg_defl_iface ubsan_halts.P.Zg_sto_model Asan.P.Zg_sto_ole Asan.P.Zg_sto_kit
  Asan.P.Zg_sto_head Asan.P.Zg_sto_emit Asan.P.Zg_sto_read2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored1 ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8
  ubsan_halts.Z.RefDeflStored9 ubsan_halts.Z.RefDeflSafeS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_COND2 : Z := 0x1ae78.
Definition Z_STO_EMITF : Z := 0x1aea8.

Lemma hdr_mach : forall x, 0 <= x < 2^30 -> Z.shiftr (Z.shiftl x 29 mod 18446744073709551616) 32 = x / 2^3.
Proof.
  intros x Hx. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by (split; [lia|]; change 18446744073709551616 with (2^35 * 2^29); apply Z.mul_lt_mono_pos_r; lia).
  change (2^32) with (2^29 * 2^3). rewrite <- Z.div_div by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

Lemma cond2_mach : forall flush a b, 0 <= flush <= 5 -> 0 <= a -> 0 <= b ->
  Z.lor (Z.b2z ((flush + -4) mod 18446744073709551616 <? 1)) (Z.b2z (0 <? Z.lxor a b)) = (if negb (a =? b) || (flush =? 4) then 1 else 0).
Proof.
  intros flush a b Hf Ha Hb.
  assert (E1 : ((flush + -4) mod 18446744073709551616 <? 1) = (flush =? 4)).
  { assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
    destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity. }
  rewrite E1.
  assert (E2 : (0 <? Z.lxor a b) = negb (a =? b)).
  { pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)) as N.
    destruct (Z.eqb_spec a b) as [E|NE].
    - subst. rewrite Z.lxor_nilpotent. reflexivity.
    - cbn [negb]. apply Z.ltb_lt. destruct (Z.eq_dec (Z.lxor a b) 0) as [Z0|Z0]; [|lia]. exfalso. apply NE. apply (proj1 (Z.lxor_eq_0_iff a b)). exact Z0. }
  rewrite E2. destruct (a =? b), (flush =? 4); reflexivity.
Qed.

Lemma cond2_mach' : forall flush a b, 0 <= a -> 0 <= b ->
  Z.lor (if flush =? 4 then 1 else 0) (Z.b2z (0 <? Z.lxor a b)) = (if negb (a =? b) || (flush =? 4) then 1 else 0).
Proof.
  intros flush a b Ha Hb.
  assert (E2 : (0 <? Z.lxor a b) = negb (a =? b)).
  { pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)) as N.
    destruct (Z.eqb_spec a b) as [E|NE].
    - subst. rewrite Z.lxor_nilpotent. reflexivity.
    - cbn [negb]. apply Z.ltb_lt. destruct (Z.eq_dec (Z.lxor a b) 0) as [Z0|Z0]; [|lia]. exfalso. apply NE. apply (proj1 (Z.lxor_eq_0_iff a b)). exact Z0. }
  rewrite E2. destruct (a =? b), (flush =? 4); reflexivity.
Qed.


Section FIN.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : 0 <= flush <= 5.




Variables (X : deflate_state).
Let left := ds_strstart X - ds_block_start X.
Hypothesis HV : so_inv X.
Hypothesis WS : ds_w_size X = 32768.
Hypothesis PBS : ds_pending_buf_size X = 65536.
Hypothesis LBS : ds_lit_bufsize X = 16384.
Hypothesis RAI : cs_avail_in (ds_strm X) < 2^31.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis FOK : so_final_ok X flush.
Hypothesis RMF : Box (length (cs_out_rev (ds_strm (fst (st_final X flush)))) <= length rest0)%nat.


End FIN.
