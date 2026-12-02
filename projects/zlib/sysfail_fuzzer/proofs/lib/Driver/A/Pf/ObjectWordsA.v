(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V6_SUB6_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_vop_u64F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
Import ListNotations.
Local Open Scope Z_scope.
Module W := SA_V6_SUB6_walk.
Module Q := A_vop_u64F.
Definition byte_at := USpTac.zbyte_at.
Lemma half fe p bs : p+2<=fe ->
  H_u16.u16_fun fe bs p = (byte_at bs p+256*byte_at bs (p+1),p+2).
Proof.
  intro B. unfold H_u16.u16_fun, U_u32.obyte.
  rewrite (proj2 (Z.ltb_lt p fe) ltac:(lia)),(proj2 (Z.ltb_lt (p+1) fe) ltac:(lia)).
  unfold byte_at;f_equal;lia.
Qed.
Lemma four fe p bs : p+4<=fe -> U_u32.u32_fun fe bs p =
  (byte_at bs p+256*byte_at bs (p+1)+65536*byte_at bs (p+2)+16777216*byte_at bs (p+3),p+4).
Proof.
  intro B. unfold U_u32.u32_fun,U_u32.obyte.
  repeat match goal with |- context [if ?a <? ?b then _ else _] =>
    rewrite (proj2 (Z.ltb_lt a b) ltac:(lia));cbn [fst snd] end.
  replace (p+1+1) with (p+2) by lia. replace (p+2+1) with (p+3) by lia.
  unfold byte_at;f_equal;lia.
Qed.
Lemma set_twice c p q : set_pc (set_pc c p) q = set_pc c q.
Proof. destruct c;reflexivity. Qed.
Lemma half_vm c p bs : p+2<=mv_frame_end c ->
  Q.vu1 (set_pc c p) bs = set_pc c (p+2).
Proof. intro H. unfold Q.vu1,H_u16.u16_pc;cbn [set_pc mv_pc mv_frame_end];rewrite half by lia. apply set_twice. Qed.
Lemma operands c bs : mv_pc c+14<=mv_frame_end c ->
  Q.vu4 (W.v6_SA c) bs=set_pc c (mv_pc c+14) /\
  W.wn_SA c bs=U_u32.u32_val (set_pc c (mv_pc c+2)) bs /\
  W.wh_SA c bs=U_u32.u32_val (set_pc c (mv_pc c+6)) bs+2^32*U_u32.u32_val (set_pc c (mv_pc c+10)) bs /\
  0<=W.wn_SA c bs<2^32 /\ 0<=W.wh_SA c bs<2^64.
Proof.
  intro B. set (p:=mv_pc c) in *.
  assert (H : Q.vu4 (W.v6_SA c) bs = set_pc c (p+14)).
  { unfold Q.vu4,Q.vu3,Q.vu2,W.v6_SA;fold p. rewrite !half_vm by lia. f_equal;lia. }
  split;[exact H|].
  assert (WN : W.wn_SA c bs = U_u32.u32_val (set_pc c (p+2)) bs).
  { unfold W.wn_SA,W.ob_SA;fold p. unfold U_u32.u32_val. cbn [set_pc mv_pc mv_frame_end];rewrite four by lia.
    cbn [fst];unfold byte_at; repeat match goal with |-context [(p+?u+?v)%Z] => let d := eval vm_compute in (u+v) in replace (p+u+v) with (p+d) by lia end;ring. }
  split;[exact WN|].
  assert (WH : W.wh_SA c bs = U_u32.u32_val (set_pc c (p+6)) bs+2^32*U_u32.u32_val (set_pc c (p+10)) bs).
  { unfold W.wh_SA,Q.u64_val4,Q.vu3,Q.vu2,W.v6_SA;fold p. rewrite !half_vm by lia.
    unfold H_u16.u16_val,U_u32.u32_val. cbn [set_pc mv_pc mv_frame_end];rewrite !half,!four by lia.
    cbn [fst]; repeat match goal with |-context [(p+?u+?v)%Z] => let d := eval vm_compute in (u+v) in replace (p+u+v) with (p+d) by lia end;ring. }
  split;[exact WH|]. rewrite WN,WH;unfold U_u32.u32_val;cbn [set_pc mv_pc mv_frame_end].
  pose proof (U_u32.u32_bounds (mv_frame_end c) bs (p+2) ltac:(lia)).
  pose proof (U_u32.u32_bounds (mv_frame_end c) bs (p+6) ltac:(lia)).
  pose proof (U_u32.u32_bounds (mv_frame_end c) bs (p+10) ltac:(lia)). lia.
Qed.
