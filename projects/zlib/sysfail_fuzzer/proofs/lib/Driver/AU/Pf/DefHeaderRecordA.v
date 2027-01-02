(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderNewTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Import -(notations) DslZlib DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation ablk3 := (aptrA*Z*Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderRangesA HeaderCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderObjectsA HeaderBufferTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A08_stages.
Module Model := SU_A08_stages.HT8.
Section Header.
Context {rc:runConstT}.
Lemma register F R base lb ps (d:DS) s m pre (p:aptrA) A text time os xf crc ex nm cm exa nma cma :
 let gh:=Model.hdr_rec8 text time os xf crc ex nm cm in let id:=zt_next_hid (d_t d) in
 AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F (pre++base) lb) m ->
 LR m d ps base lb -> actx_siteA F ->
 a8A_bufsA pre (p,A,96) m ex nm cm exa nma cma ->
 rw_cells psegsAUS m (A+16) (header_cells gh exa nma cma) ->
 0<=time<2^32 -> (os<256)%N -> (xf<256)%N ->
 exists HA, HA id=Some (A+16) /\ 0<id
 /\ LibRepFullA.librepFullAH HA m (sd_t d (snd (zt_new_head (d_t d) gh))) ps (pre++base) lb
 /\ In id (map fst (zt_heads (snd (zt_new_head (d_t d) gh))))
 /\ hd_lookup (zt_heads (snd (zt_new_head (d_t d) gh))) id=gh
 /\ ~In id (map fst (zt_ibufs (d_t d))).
Proof.
 intros gh id heap rep site buffers cells tym osr xfr.
 assert (size:0<=olenA ex<=256).
 { destruct buffers as (qe & qn & qc & _ & extra & _).
   destruct ex as [bytes|];[destruct extra as (_ & _ & _ & _ & _ & _ & bound);unfold olenA,zlength in *;lia|cbn;lia]. }
 destruct (HeaderObjectsA.from_blocks F R base lb ps d s m pre p A gh exa nma cma heap rep site buffers)
   as (HA & pinned & idpos & _ & _ & _ & recorded & hd & fresh & unused).
 - intros HA low align top ep np cp. apply (HeaderCellsA.representation m HA id (A+16) gh exa nma cma);
     first [exact cells|exact low|exact align|exact top|exact ep|exact np|exact cp|idtac].
   all: unfold gh,Model.hdr_rec8;cbn;try solve [lia | destruct text,crc; cbn;lia].
   change (0<=olenA ex<2^32);lia.
 - exists HA. split;[exact pinned|]. split;[exact idpos|]. split;[exact recorded|]. rewrite hd.
   split;[rewrite map_app,in_app_iff;right;now left|].
   split;[now apply HeaderBufferTableA.hd_lookup_snocA|exact unused].
Qed.
End Header.
