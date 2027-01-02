(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipLookCopyAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module Seq:=GzDpostSeqAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation image:=psegsAUS.
Local Ltac cover:=rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity.
Local Ltac law:=first [solve [cover]|solve [split;cover]|solve [split;apply Z.leb_le;reflexivity]|solve [apply Z.leb_le;reflexivity]].

Lemma advance {rc:runConstT} resv D T L R Rx m st d lb lib fk ra sp tp fc lo B sx dx mx libx fcx mf low X writes :
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  F.post D sp tp L R lb lib fk X lo m sx dx mx libx fcx B Rx ->
  lo<=low<=bv_unsigned sp -> munch writes mx mf -> wmono image mx mf -> mem_inv image mf -> stk image mf lo (bv_unsigned sp) ->
  Seq.gz_wfx_okA (GzCallAU.gz_blocksA lb libx fk) low (bv_unsigned sp) X writes ->
  F.post D sp tp L R lb lib fk X lo m sx dx mf libx fcx B Rx.
Proof.
  intros pre parent room stores mono valid stack fx.
  pose proof pre as [(_ & _ & _ & _ & upper & sys & _ & _ & page & _) (thread & _ & _ & _ & bound & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & depth).
  pose proof parent as [(fpk & _ & _ & aux & hp & layout & history & cells & errno & sched & keep & rt & glob & shz & shw) (frm & unique & ids)].
  set (top:=bv_unsigned sp) in *. set (blocks:=GzCallAU.gz_blocksA lb libx fk) in *.
  assert (ceiling:top<=2^47) by lia. change (ATOP+4096<=lo) in page.
  pose proof (Seq.wfx_wr_okA blocks lo low top X writes (proj1 room) fx) as allowed.
  pose proof (C.gzc_stksh_wrA AI L Rx _ _ mx mf lo top writes D shz shw hp page ceiling depth stores mono allowed) as sh.
  assert (pure:F.post D sp tp L Rx lb libx fk X lo mx sx dx mf libx fcx B Rx).
  { split;[|exact (conj frm (conj unique ids))]. split;[apply AFpZone.fpk_refl|].
    split;[exact valid|]. split;[exact stack|]. split.
    - eapply C.gzc_rauxv_wrA;first [exact aux|exact hp|exact page|exact ceiling|exact upper|exact stores|exact mono|exact allowed|law].
    - split.
      + eapply C.gzc_aheap_wrA;first [exact hp|exact page|exact ceiling|exact stores|exact mono|exact allowed|law].
      + split;[exact layout|]. split.
        * eapply (C.gzc_apres_wr_lawA AI blocks low top _ writes mx mf);[pose proof (@ATOP_lo rc);lia| |exact stores|exact mono|].
          -- intros k member;exact (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ k hp member))).
          -- eapply Seq.wfx_apres_okA with (X:=X);[intros a inside;exact (or_introl inside)|exact fx].
        * split;[eapply C.gzc_sys_wrA;first [exact cells|exact hp|exact page|exact ceiling|exact stores|exact mono|exact allowed|law]|].
          split;[eapply C.gzc_errno_wrA;first [exact errno|exact hp|exact page|exact ceiling|exact thread|exact stores|exact mono|exact allowed|law]|].
          split;[eapply C.gzc_sched_wrA;first [exact sched|exact hp|exact page|exact ceiling|exact stores|exact mono|exact allowed|law]|].
          split;[intros k present;now left|]. split;[eapply C.gzc_rt_wrA;first [exact rt|exact hp|exact page|exact ceiling|exact stores|exact mono|exact allowed|law]|].
          split;[eapply C.gzc_glob_wrA;first [exact glob|exact hp|exact page|exact ceiling|exact stores|exact mono|exact allowed|law]|exact sh]. }
  eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|
    eapply Seq.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact parent|exact pure]|
    intros a [left|right];assumption].
Qed.
