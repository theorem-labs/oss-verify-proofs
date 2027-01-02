(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                           (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmStored — pair I8 of           STORED, COPY_ and COPY.

    STORED byte-aligns, reads LEN/NLEN and falls through to COPY_ then COPY.  COPY moves
    [min(length, have, left)] bytes straight from the input to the output (S5: [arr_blit]
    on its arrays; RT: [zcopy] on closures), and sets TYPE once [length] is 0. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmTypeKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* COPY, evaluated                                                           *)
(* ------------------------------------------------------------------------- *)

(** [copy = min(length, have, left)] as both arms compute it. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition copy_amt (have left len : Z) : Z :=
  let c1 := if have <? len then have else len in
  if left <? c1 then left else c1.

Lemma copy_amt_bounds : forall have left len, 0 <= have -> 0 <= left -> 0 <= len ->
  0 <= copy_amt have left len /\ copy_amt have left len <= have
  /\ copy_amt have left len <= left /\ copy_amt have left len <= len.
Proof.
  intros have left len H1 H2 H3. unfold copy_amt. cbv zeta.
  destruct (Z.ltb_spec have len); destruct (Z.ltb_spec left have); destruct (Z.ltb_spec left len);
    lia.
Qed.

(** S5's state after a copy of [cp] bytes. *)
Definition copy_w (w : ubsan_halts.ZlibSpec.zmodel.InflateState.iw) (cp : Z) :
  ubsan_halts.ZlibSpec.zmodel.InflateState.iw :=
  let s := ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w in let r := ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w in
    let c := ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w in
  ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s
    (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_r
       (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_c w (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_outbuf c
         (arr_blit (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf c)
         (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input c)
                                                 (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r) cp)))
       (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_put (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_left
         (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_next (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_have r
         ((ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have r - cp)))
                                                   (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next r + cp))
                                    ((ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r - cp)))
                     (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r + cp)))
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length s (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length
      s - cp))).

(** RT's. *)
Definition copy_q (q : UB.Spec.PngModel.Inflate.InfSt) (cp : Z) : UB.Spec.PngModel.Inflate.InfSt :=
  let st := UB.Spec.PngModel.Inflate.q_st q in let b := UB.Spec.PngModel.Inflate.q_br q in let o :=
    UB.Spec.PngModel.Inflate.q_ob q in
  UB.Spec.PngModel.Inflate.qset_ob
    (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_length st
      (Base.u32 (UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur st) - cp))))
                (ZBitsIn.mkBR (ZBitsIn.br_in b) (ZBitsIn.br_have b - cp) (ZBitsIn.br_next b + cp) (ZBitsIn.br_hold b)
                         (ZBitsIn.br_bits b)))
    (UB.Spec.PngModel.Inflate.mkOB (UB.Spec.PngModel.Inflate.zcopy (Z.to_nat cp) (UB.Spec.PngModel.Inflate.o_buf o)
      (UB.Spec.PngModel.Inflate.o_put o) (ZBitsIn.br_in b) (ZBitsIn.br_next b))
             (UB.Spec.PngModel.Inflate.o_put o + cp) (UB.Spec.PngModel.Inflate.o_left o - cp)).

Lemma arm_COPY_eval : forall w,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_COPY w =
  if negb (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =? 0)
    then
    let cp := copy_amt (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r
      w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) in
    if cp =? 0 then ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave w else ubsan_halts.ZlibSpec.zmodel.InflateState.ARun
      tt (copy_w w cp)
  else ubsan_halts.ZlibSpec.zmodel.InflateState.ARun tt (ubsan_halts.ZlibSpec.zmodel.InflateState.wset_s w
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)
    ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE)).
Proof.
  intros w. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_COPY,
    ubsan_halts.ZlibSpec.zmodel.InflateState.abind, ubsan_halts.ZlibSpec.zmodel.InflateState.gs,
    ubsan_halts.ZlibSpec.zmodel.InflateState.gr. cbv zeta.
  destruct (negb (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =?
    0)); [|reflexivity].
  unfold copy_amt. cbv zeta.
  destruct (_ =? 0); reflexivity.
Qed.

Lemma inf_COPY_eval : forall q, UB.Spec.PngModel.Inflate.inf_COPY q =
  if UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) =? 0 then
    UB.Spec.PngModel.Inflate.InfCont (UB.Spec.PngModel.Inflate.qmode q UB.Spec.PngModel.Inflate.M_TYPE)
  else
    let cp := copy_amt (ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q)) (UB.Spec.PngModel.Inflate.o_left
      (UB.Spec.PngModel.Inflate.q_ob q))
                       (UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st
                         q))) in
    if cp =? 0 then UB.Spec.PngModel.Inflate.InfLeave q else UB.Spec.PngModel.Inflate.InfCont (copy_q q cp).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The copy keeps icore                                                      *)
(* ------------------------------------------------------------------------- *)

(** [arr_blit] against [zcopy] on the whole live output range [[0, put + left)]. *)
Lemma blit_zcopy : forall ob obuf put left inp brin nx cp,
  arr_len ob = put + left -> 0 <= put -> 0 <= cp <= left -> 0 <= nx ->
  arr_rel ob obuf 0 put -> arr_rel ob obuf put (put + left) ->
  (forall i, 0 <= i -> arr_get inp i = brin i) ->
  arr_rel (arr_blit ob put inp nx cp) (UB.Spec.PngModel.Inflate.zcopy (Z.to_nat cp) obuf put brin nx) 0 (put + left).
Proof.
  intros ob obuf put left inp brin nx cp Hl Hp Hc Hn H1 H2 Hi j Hj.
  rewrite arr_get_blit.
  assert (Hinb : arr_inb ob j = true) by (apply arr_inb_spec; lia).
  rewrite Hinb, andb_true_r.
  destruct (Z.leb_spec put j) as [L1|L1]; destruct (Z.ltb_spec j (put + Z.max 0 cp)) as [L2|L2];
    cbn [andb].
  - assert (E : UB.Spec.PngModel.Inflate.zcopy (Z.to_nat cp) obuf put brin nx (put + Z.of_nat (Z.to_nat (j - put)))
                = brin (nx + Z.of_nat (Z.to_nat (j - put)))) by (apply UB.Spec.PngModel.Inflate.zcopy_hit; lia).
    rewrite Z2Nat.id in E by lia.
    replace (put + (j - put)) with j in E by lia.
    rewrite E, Hi by lia. reflexivity.
  - rewrite UB.Spec.PngModel.Inflate.zcopy_miss by (intros m Hm; lia). apply H2; lia.
  - rewrite UB.Spec.PngModel.Inflate.zcopy_miss by (intros m Hm; lia). apply H1; lia.
  - rewrite UB.Spec.PngModel.Inflate.zcopy_miss by (intros m Hm; lia). apply H1; lia.
Qed.

Lemma blit_rel2 : forall ob obuf put left inp brin nx cp,
  arr_len ob = put + left -> 0 <= put -> 0 <= cp <= left -> 0 <= nx ->
  arr_rel ob obuf 0 put -> arr_rel ob obuf put (put + left) ->
  (forall i, 0 <= i -> arr_get inp i = brin i) ->
  arr_rel (arr_blit ob put inp nx cp) (UB.Spec.PngModel.Inflate.zcopy (Z.to_nat cp) obuf put brin nx) 0 (put + cp)
  /\ arr_rel (arr_blit ob put inp nx cp) (UB.Spec.PngModel.Inflate.zcopy (Z.to_nat cp) obuf put brin nx)
             (put + cp) (put + cp + (left - cp)).
Proof.
  intros ob obuf put left inp brin nx cp Hl Hp Hc Hn H1 H2 Hi.
  pose proof (blit_zcopy ob obuf put left inp brin nx cp Hl Hp Hc Hn H1 H2 Hi) as Hb.
  split; apply (arr_rel_narrow _ _ 0 (put + left)); try lia; exact Hb.
Qed.

Lemma icore_copy : forall w q cp,
  icore w q -> 0 < cp ->
  cp <= ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) -> cp <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) -> cp <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) ->
  icore (copy_w w cp) (copy_q q cp).
Proof.
  intros w q cp H Hc0 Hcl Hch Hcf.
  pose proof (icore_length_eq w q H) as El.
  pose proof (icore_core w q H) as Hcr.
  icore_destr H.
  (* P6b: copy_w no longer wraps have / left (U-model), so the identity facts the live text kept are gone *)
  assert (Ecr : ist_core_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) (wrap32 (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) - cp)))
                  (UB.Spec.PngModel.Inflate.set_length (UB.Spec.PngModel.Inflate.q_st q) (Base.u32
                    (UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st
                    q)) - cp))))
    by (rewrite <- El, <- wrap32_u32; exact (icr_length _ _ _ Hcr)).
  assert (Hcd : forall i, code_rng (UB.Spec.PngModel.Inflate.t_codes (UB.Spec.PngModel.Inflate.s_tab
    (UB.Spec.PngModel.Inflate.set_length (UB.Spec.PngModel.Inflate.q_st q)
                  (Base.u32 (UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur
                    (UB.Spec.PngModel.Inflate.q_st q)) - cp)))) i))
    by exact Hcodes.
  pose proof (blit_rel2 (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) (UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q))
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
                (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
                  (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w))
                  (ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q))
                (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) cp
                  Hol Hp0 ltac:(lia) Hn0 Hor Hot
                (fun i Hi => proj1 (Hin i Hi))) as [Hb1 Hb2].
  assert (Hz' : forall v, zstrm_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_outbuf
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w) v) (UB.Spec.PngModel.Inflate.q_z q))
    by (intros v; unfold zstrm_rel in *; autorewrite with s5ic_outbuf; exact Hz).
  unfold copy_w, copy_q, icore, iw_rel. cbv zeta.
  autorewrite with s5w s5ic_outbuf s5ir_put s5ir_left s5ir_next s5ir_have s5i_length.
  cbn [UB.Spec.PngModel.Inflate.qset_ob UB.Spec.PngModel.Inflate.qset_br UB.Spec.PngModel.Inflate.qset_st
    UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.q_z UB.Spec.PngModel.Inflate.q_br
    UB.Spec.PngModel.Inflate.q_ob UB.Spec.PngModel.Inflate.q_in UB.Spec.PngModel.Inflate.q_out
    UB.Spec.PngModel.Inflate.q_ret
       ZBitsIn.br_in ZBitsIn.br_have ZBitsIn.br_next ZBitsIn.br_hold ZBitsIn.br_bits UB.Spec.PngModel.Inflate.o_buf
         UB.Spec.PngModel.Inflate.o_put UB.Spec.PngModel.Inflate.o_left].
  rewrite arr_len_blit, <- Hput, <- Hn, <- Hv, <- Hleft, <- Hh, <- Hbt.
  assert (Hzb : zbytes (UB.Spec.PngModel.Inflate.zcopy (Z.to_nat cp) (UB.Spec.PngModel.Inflate.o_buf
    (UB.Spec.PngModel.Inflate.q_ob q)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
                           (ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q))
                             (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
                             (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)))).
  { apply zbytes_zcopy; [exact Hobyte|]. intros i Hi0. apply (Hin i). lia. }
  unfold zbytes in Hzb.
  csplit; try apply Hz'; try reflexivity; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The three arms                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma arm_COPY_ok : forall w q,
  icore w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_COPY -> 0 <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) < 65536 ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_COPY w)
    (UB.Spec.PngModel.Inflate.inf_COPY q).
Proof.
  intros w q H Hm Hlen.
  assert (Hq : UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD) by (rewrite Hm; discriminate).
  pose proof (icore_length_eq w q H) as El.
  pose proof H as H'. icore_destr H'.
  rewrite arm_COPY_eval, inf_COPY_eval. cbv zeta.
  assert (E0 : (UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur (UB.Spec.PngModel.Inflate.q_st q)) =?
    0) = (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =? 0))
    by (rewrite El; reflexivity).
  rewrite E0.
  destruct (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =? 0)
    eqn:EZ; cbn [negb].
  - (* length = 0: TYPE *)
    apply step_cont_ok. split.
    + exact (icore_modez _ _ UB.Spec.PngModel.Inflate.M_TYPE ubsan_halts.ZlibSpec.zmodel.InflateState.TYPE H eq_refl
      Hq).
    + apply imode_type. reflexivity.
  - assert (Ecp : copy_amt (ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br q)) (UB.Spec.PngModel.Inflate.o_left
    (UB.Spec.PngModel.Inflate.q_ob q))
                           (UB.Spec.PngModel.Inflate.u_length (UB.Spec.PngModel.Inflate.s_cur
                             (UB.Spec.PngModel.Inflate.q_st q)))
                  = copy_amt (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
                    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
                    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
                    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
                    w)))
      by (rewrite <- Hv, <- Hleft, <- El; reflexivity).
    rewrite Ecp.
    pose proof (copy_amt_bounds (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
      (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
                  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w))
                    Hv0 Hl0 (proj1 Hlen)) as Hcb.
    set (cp := copy_amt (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r
      w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)))
      in *.
    destruct (cp =? 0) eqn:E2.
    + (* nothing to copy: a leave with Z_OK *)
      apply step_leave_ok. exact Hret.
    + apply Z.eqb_neq in E2.
      apply step_cont_ok. split.
      * apply icore_copy; [exact H | lia | lia | lia | lia].
      * apply imode_copy; [exact Hm|].
        unfold copy_w. cbv zeta. autorewrite with s5w s5i_length.
        rewrite ?wrap32_id by lia. lia.
Qed.

Lemma arm_COPY__ok : forall w q,
  icore w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_COPY_ -> 0 <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_length (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) < 65536 ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_COPY_ w)
    (UB.Spec.PngModel.Inflate.inf_COPY_ q).
Proof.
  intros w q H Hm Hlen.
  assert (Hq : UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD) by (rewrite Hm; discriminate).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_COPY_,
    UB.Spec.PngModel.Inflate.inf_COPY_. s5red.
  apply arm_COPY_ok.
  - exact (icore_modez _ _ UB.Spec.PngModel.Inflate.M_COPY ubsan_halts.ZlibSpec.zmodel.InflateState.COPY H eq_refl Hq).
  - reflexivity.
  - autorewrite with s5w s5i_mode. exact Hlen.
Qed.

Lemma arm_STORED_ok : forall c w q,
  ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_STORED ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_STORED
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w) (UB.Spec.PngModel.Inflate.inf_STORED c q).
Proof.
  intros c w q [Hfl _] [H _] Hm.
  assert (Hq : UB.Spec.PngModel.Inflate.q_mode q <> UB.Spec.PngModel.Inflate.M_HEAD) by (rewrite Hm; discriminate).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.ZlibSpec.zmodel.InflateArmsU.arm_STORED,
    UB.Spec.PngModel.Inflate.inf_STORED. cbv zeta.
  rewrite Hfl, fl_trees_s5, fl_trees_rt.
  destruct (icore_bytebits w q _ H eq_refl) as (Eb & H1).
  s5step Eb.
  destruct (UB.Spec.PngModel.Inflate.inf_nb 32 (ZBitsIn.br_bytebits (UB.Spec.PngModel.Inflate.q_br q))) as [b|b]
    eqn:Enb.
  2: { apply step_leave_ok. exact (icore_ret w q H). }
  destruct (icore_needbits _ _ (ZBitsIn.br_bytebits (UB.Spec.PngModel.Inflate.q_br q)) b 32 H1 eq_refl ltac:(lia) Enb)
    as (E2 & H2 & L2).
  s5step E2.
  s5step (icore_hold _ _ b H2 eq_refl).
  destruct (negb (Z.land (ZBitsIn.br_hold b) 65535 =? Z.lxor (Z.shiftr (ZBitsIn.br_hold b) 16) 65535)) eqn:EB;
    s5red.
  - (* LEN/NLEN mismatch: BAD *)
    apply step_bad_ok. reflexivity.
  - rewrite (wrap32_u32 (ZBitsIn.br_hold b)).
    pose proof (icore_length _ _ (Z.land (Base.u32 (ZBitsIn.br_hold b)) 65535) H2) as H3.
    destruct (icore_initbits _ _ b H3 eq_refl) as (Ei & H4).
    s5step Ei.
    pose proof (icore_modez _ _ UB.Spec.PngModel.Inflate.M_COPY_ ubsan_halts.ZlibSpec.zmodel.InflateState.COPY_ H4
      eq_refl Hq) as H5.
    apply arm_COPY__ok; [exact H5 | reflexivity |].
    rewrite wbr_s. autorewrite with s5w s5i_mode s5i_length.
    exact (wrap16_range _).
Qed.

End RtBudS.
