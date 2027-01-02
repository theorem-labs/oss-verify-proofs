(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 eda302d830a8ccd53ee4dc6678021cdd *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_tr_kit Core.P.Zg_defl_iface ubsan_halts.P.Zg_sto_model Asan.P.Zg_sto_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_EMIT : Z := 0x1a99c.

Section PURE.
Variable X : deflate_state.
Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.

Lemma sb_left_eq' : 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= 65536 -> sb_left X = ds_strstart X - ds_block_start X.
Proof using have v. intros H1 H2. unfold sb_left. rewrite wrap32_mod. apply Z.mod_small. lia. Qed.

Lemma sb_len1_mach : 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= 65536 -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  sb_len1 X = (if v <? 65535 then v else 65535).
Proof using have.
  intros H1 H2 H3. unfold sb_len1. rewrite sb_left_eq' by assumption. subst v.
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535); [|reflexivity].
  rewrite wrap32_mod. apply Z.mod_small. lia.
Qed.

Lemma sb_len_mach : sb_len X = (if have <? sb_len1 X then have else sb_len1 X).
Proof using. reflexivity. Qed.
End PURE.

Lemma swrap32_big : forall v, 2^31 <= v < 2^32 -> wz (bv_swrap 32 v) = wz (v + 2^64 - 2^32).
Proof.
  intros v Hv. apply Z_to_bv_eqm. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div]. change (4294967296 / 2) with 2147483648.
  change (2^31) with 2147483648 in Hv. change (2^32) with 4294967296 in Hv.
  Z.div_mod_to_equations. lia.
Qed.

Lemma eqb_swrap32 : forall a v, 0 <= a < 2^31 -> 0 <= v < 2^32 -> bv_eqb (wz a) (wz (bv_swrap 32 v)) = (a =? v).
Proof.
  intros a v Ha Hv. unfold bv_eqb.
  destruct (Z_lt_le_dec v (2^31)).
  - rewrite bv_swrap32_id by lia. rewrite !unsigned_lit by lia. reflexivity.
  - rewrite swrap32_big by lia. rewrite !unsigned_lit by lia.
    destruct (Z.eqb_spec a (v + 2^64 - 2^32)); destruct (Z.eqb_spec a v); first [reflexivity| exfalso; lia].
Qed.

Lemma hdr_srlw : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 3) = Z.shiftr x 3.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N]; apply Z.mod_small; lia).
  rewrite E. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 <= x / 2^3 <= x) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]). apply bv_swrap32_id. lia.
Qed.


Lemma land_brk : forall (b1 b2 b3 : bool) (e : Z), (e = 0 \/ e = 1) ->
  Z.land (Z.land (if b1 then 0 else 1) (Z.lor (if b2 then 1 else 0) (Z.b2z b3))) e = if negb b1 && (b2 || b3) && (e =? 1) then 1 else 0.
Proof. intros b1 b2 b3 e H. destruct b1, b2, b3; destruct H as [-> | ->]; reflexivity. Qed.

Lemma brk_bool : forall (f len w : Z), 0 <= len ->
  ((len =? 0) && negb (f =? 4) || (f =? 0) || negb (len =? w)) =
  negb (negb (f =? 0) && ((f =? 4) || (0 <? len)) && ((if len =? w then 1 else 0) =? 1)).
Proof.
  intros f len w H. destruct (f =? 0), (f =? 4), (len =? w); destruct (Z.eqb_spec len 0); destruct (Z.ltb_spec 0 len); cbn; try reflexivity; lia.
Qed.

Lemma lxor_b2z : forall a b, 0 <= a -> 0 <= b -> Z.b2z (Z.lxor a b <? 1) = if a =? b then 1 else 0.
Proof.
  intros a b Ha Hb. pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)) as N.
  destruct (Z.eqb_spec a b) as [E|NE].
  - subst. rewrite Z.lxor_nilpotent. reflexivity.
  - destruct (Z.eq_dec (Z.lxor a b) 0) as [Z0|Z0].
    + exfalso. apply NE. apply (proj1 (Z.lxor_eq_0_iff a b)). exact Z0.
    + replace (Z.lxor a b <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Section HEAD.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis HFL : 0 <= flush <= 5.


Variables (Q : machine_state -> Prop) (X : deflate_state).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.

Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.



End HEAD.
