(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 4ff2a113184834ef1b22bff89e603b24 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_tr_kit Asan.P.Z_tr_emit Core.P.Zg_defl_iface ubsan_halts.P.Zg_sto_model Asan.P.Zg_sto_kit
  Asan.P.Zg_sto_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6
  ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_COPY : Z := 0x1aa78.

Lemma dlay_below_lower : forall L lo hi hi', dlay_below L lo hi -> hi' <= hi -> dlay_below L lo hi'.
Proof. exact dlay_below_mono. Qed.

Lemma patb0 : forall len, bv_unsigned (wz len) mod 2^8 = wrap8 len mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma patb1 : forall len, 0 <= len -> bv_unsigned (wz (Z.shiftr len 8)) mod 2^8 = wrap8 (Z.shiftr len 8) mod 2^8.
Proof. intros len H. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma patb2 : forall len, 0 <= len -> bv_unsigned (wz (Z.lxor len 18446744073709551615)) mod 2^8 = wrap8 (Z.lnot len) mod 2^8.
Proof. intros len H. rewrite lo8_unsigned_wz. change 18446744073709551615 with (Z.ones 64). bits8. Qed.
Lemma patb3 : forall len, 0 <= len ->
  bv_unsigned (wz (Z.shiftr (Z.lxor len 18446744073709551615) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8) mod 2^8.
Proof. intros len H. rewrite lo8_unsigned_wz. unfold wrap32. change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32). bits8. Qed.

Lemma lastv_mach : forall flush len v, 0 <= flush <= 5 -> 0 <= len < 2^16 -> 0 <= v < 2^32 ->
  Z.b2z (Z.lor (Z.lxor flush 4) (Z.lxor len ((bv_swrap 32 v) mod 18446744073709551616)) <? 1) = (if (flush =? 4) && (len =? v) then 1 else 0).
Proof.
  intros flush len v Hf Hl Hv.
  set (u := bv_swrap 32 v mod 18446744073709551616).
  assert (Hu : 0 <= u /\ (u = len <-> v = len)).
  { subst u. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
    change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296 in Hv. change (2^16) with 65536 in Hl.
    Z.div_mod_to_equations. lia. }
  clearbody u. destruct Hu as [Hu0 Huv].
  assert (N1' : 0 <= Z.lxor flush 4) by (apply (proj2 (Z.lxor_nonneg flush 4)); lia).
  assert (N2' : 0 <= Z.lxor len u) by (apply (proj2 (Z.lxor_nonneg len u)); lia).
  assert (N3 : 0 <= Z.lor (Z.lxor flush 4) (Z.lxor len u)) by (apply (proj2 (Z.lor_nonneg _ _)); split; assumption).
  destruct (Z.ltb_spec (Z.lor (Z.lxor flush 4) (Z.lxor len u)) 1) as [LT|GE].
  - assert (E0 : Z.lor (Z.lxor flush 4) (Z.lxor len u) = 0) by lia.
    apply Z.lor_eq_0_iff in E0. destruct E0 as [E1 E2]. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E1. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E2.
    replace (flush =? 4) with true by (symmetry; apply Z.eqb_eq; exact E1).
    replace (len =? v) with true by (symmetry; apply Z.eqb_eq; symmetry; apply Huv; symmetry; exact E2). reflexivity.
  - destruct (Z.eqb_spec flush 4) as [EF|NF]; [|reflexivity]. destruct (Z.eqb_spec len v) as [EL|NL]; [|reflexivity].
    exfalso. rewrite EF in GE. assert (Eu : u = len) by (apply (proj2 Huv); symmetry; exact EL). rewrite Eu in GE.
    rewrite !Z.lxor_nilpotent in GE. change (Z.lor 0 0) with 0 in GE. lia.
Qed.



Section EMIT.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : 0 <= flush <= 5.


Variables (Q : machine_state -> Prop) (X : deflate_state).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis LBS : ds_lit_bufsize X = 16384.
Hypothesis HH : sb_hdr X <= cs_avail_out (ds_strm X).
Hypothesis EOK : so_emit_ok X flush.
Hypothesis RM4 : Box (length (cs_out_rev (ds_strm (st_emit1 X flush))) <= length rest0)%nat.

End EMIT.
