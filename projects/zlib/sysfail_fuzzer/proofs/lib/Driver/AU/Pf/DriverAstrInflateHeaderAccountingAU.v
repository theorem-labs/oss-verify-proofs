(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFiledAU DriverAstrInflateHeaderPreparedAU GzipPrintfPreservationAU HeaderAccountingA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFiledAU DriverAstrInflateHeaderPreparedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA LibRepAP A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderStoredTableAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateTableFrameA DeflateDictionarySlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlib DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
Section File.
Context {rc:runConstT}.
Lemma finish (d:DS) HA' hid hs pe pn pcm g :
 0<hid -> HA' hid=Some hs ->
 hd_lookup (zt_heads (d_t d)) hid=g -> In hid (map fst (zt_heads (d_t d))) ->
 (exists views, zt_ibufs(d_t d)=ib_update views hid (DriverAstrInflateHeaderPreparedAU.view_of g)) ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.obuf_ptrA HA' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hkeyA hid 1) (gzh_extra g) pe ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.obuf_ptrA HA' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hkeyA hid 2) (gzh_name g) pn ->
 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.obuf_ptrA HA' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.hkeyA hid 3) (gzh_comment g) pcm ->
 (forall l,gzh_extra g=Some l -> Z.of_nat (length l)=gzh_extra_max g) -> (forall l,gzh_name g=Some l -> Z.of_nat (length l)=gzh_name_max g) -> (forall l,gzh_comment g=Some l -> Z.of_nat (length l)=gzh_comm_max g) ->
 DriverAstrInflateHeaderFiledAU.complete (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed HA') d hs pe pn pcm (gzh_extra_max g) (gzh_name_max g) (gzh_comm_max g) hid.
Proof.
 intros hid_pos pinned lookup included views extra name comment extra_size name_size comment_size.
 intros m1 m2 d1 ps1 la lb [original buffer] handles target blocks arena heap record writes mono.
 split.
 - exact (HeaderAccountingA.finish d HA' hid hs pe pn pcm g hid_pos pinned lookup included views extra name comment extra_size name_size comment_size
          m1 m2 d1 ps1 la lb original handles target blocks arena heap record writes mono).
 - eapply GzipPrintfPreservationAU.outside_writes;[exact writes|exact mono| |exact buffer].
   cbn [disjoint_from fst snd]. split;[first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]|exact I].
  Qed.
End File.
