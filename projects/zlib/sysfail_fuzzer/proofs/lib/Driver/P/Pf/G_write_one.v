(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

Lemma set_next_in_same : forall g, gz_set_next_in (gz_next_in g) g = g.
Proof. intros g. destruct g; reflexivity. Qed.

Lemma gz_write_one : GzWrite_m.gz_write_one_stmt.
Proof.
  unfold GzWrite_m.gz_write_one_stmt. intros G hk gzerr strerr g a b s SK S1 SU. cbv zeta. intros H0 HL.
  unfold gz_u32 in SU.
  assert (E1 : (gz_size g =? 0) = false) by (apply Z.eqb_neq; lia).
  assert (E2 : (1 <? gz_size g) = true) by (apply Z.ltb_lt; lia).
  unfold GzWrite_m.gz_write_m. rewrite E1.
  cbn -[GzWrite_m.gz_comp_m GzWrite_m.gz_zero_m GzWrite_m.gz_init_m GzWrite_m.wbuf_loop GzWrite_m.wdir_loop
        gz_set_pos gz_set_avail_in gz_set_in gz_set_next_in SysState.s64 GzWrite_m.splice].
  rewrite SK.
  cbn -[GzWrite_m.gz_comp_m GzWrite_m.gz_zero_m GzWrite_m.gz_init_m GzWrite_m.wbuf_loop GzWrite_m.wdir_loop
        gz_set_pos gz_set_avail_in gz_set_in gz_set_next_in SysState.s64 GzWrite_m.splice].
  rewrite E2.
  cbn [GzWrite_m.wbuf_loop].
  revert H0 HL.
  destruct (gz_avail_in g =? 0) eqn:A0; intros H0 HL.
  - cbn -[GzWrite_m.gz_comp_m GzWrite_m.wbuf_loop gz_set_pos gz_set_avail_in gz_set_in SysState.s64 GzWrite_m.splice] in *.
    match goal with |- context [Z.min ?x 1] =>
      replace (Z.min x 1) with 1
        by (symmetry; apply Z.min_r; unfold GzWrite_m.UINT_MAX in *;
            rewrite Z.mod_small; cbn -[gz_size gz_avail_in] in *; lia) end.
    cbn -[GzWrite_m.gz_comp_m GzWrite_m.wbuf_loop gz_set_pos gz_set_avail_in gz_set_in SysState.s64 GzWrite_m.splice].
    reflexivity.
  - rewrite set_next_in_same.
    cbn -[GzWrite_m.gz_comp_m GzWrite_m.wbuf_loop gz_set_pos gz_set_avail_in gz_set_in SysState.s64 GzWrite_m.splice] in *.
    match goal with |- context [Z.min ?x 1] =>
      replace (Z.min x 1) with 1
        by (symmetry; apply Z.min_r; unfold GzWrite_m.UINT_MAX in *;
            rewrite Z.mod_small; cbn -[gz_size gz_avail_in] in *; lia) end.
    cbn -[GzWrite_m.gz_comp_m GzWrite_m.wbuf_loop gz_set_pos gz_set_avail_in gz_set_in SysState.s64 GzWrite_m.splice].
    reflexivity.
Qed.
