(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_stages.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import DslZlib.
Import -(notations) DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
Module Model := SU_A08_stages.HT8.
Lemma result ds id ds' r : deflateSetHeader_m ds id=(ds',r) ->
  LibRepA.def_blksA ds'=LibRepA.def_blksA ds /\
  ((ds'=set_gzhead ds id /\ r=Z_OK) \/ (ds'=ds /\ r=Z_STREAM_ERROR)).
Proof.
 unfold deflateSetHeader_m. destruct (_ || _)%bool;intros h;inversion h;subst;split;auto.
Qed.
Lemma slot t z ds ds' hn id r text time os xf crc ex nm cm :
 let gh:=Model.hdr_rec8 text time os xf crc ex nm cm in
 LibRepA.zt_slot_okA t {|h_kind:=K_DEF;h_p:=Some(ZO_def z ds);h_n:=hn|} ->
 deflateSetHeader_m ds id=(ds',r) -> (Z.land hn DEF_USED=0 \/ WB_OF hn<=15) ->
 In id (map fst (zt_heads t)) -> hd_lookup (zt_heads t) id=gh -> ~In id (map fst (zt_ibufs t)) ->
 (forall l,nm=Some l -> In 0 l) -> (forall l,cm=Some l -> In 0 l) ->
 LibRepA.zt_slot_okA t {|h_kind:=K_DEF;h_p:=Some(ZO_def z ds');h_n:=hn|}.
Proof.
 intros gh prior step reset member lookup unused name comment.
 destruct (proj2 (result _ _ _ _ step)) as [(-> & _)|(-> & _)];[|exact prior].
 unfold LibRepA.zt_slot_okA in prior |- *;cbn [h_p h_n] in prior |- *. split.
 - right. change (ds_gzhead (set_gzhead ds id)) with id.
   split;[exact member|]. rewrite lookup. split;[split;assumption|]. split;[|exact unused].
   intros bytes extra. unfold gh,Model.hdr_rec8 in *;cbn [gzh_extra gzh_extra_len] in *. subst ex.
   change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_le (zlength bytes) (2^16)) as bound. apply bound;unfold zlength;lia.
 - exact (A_deffU.dho_newrec _ hn ds (set_gzhead ds id) (proj2 prior) reset eq_refl eq_refl).
Qed.
