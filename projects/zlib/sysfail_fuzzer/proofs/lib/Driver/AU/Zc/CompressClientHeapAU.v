(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AInstanceIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
Module AM := AMalloc_iface.

Section WithEntryShadow.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  Variable entry : word -> option byte.

  Definition heap L RNG st LB m := AM.AHEAP AI L RNG st LB m /\ CompressClientShadowAU.keep entry m.

  Local Ltac post_registers post state :=
    destruct post as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & EQ & MI & ST & PR & AH);
    subst state; exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m';
    split; [reflexivity|]; split; [exact MI|]; split; [exact ST|]; split; [exact PR|].

  Lemma malloc : AM.amalloc_stmt (AM.aci AI) heap.
  Proof.
    pose proof (AM.AI_malloc AI) as call. unfold AM.amalloc_stmt. intros until RESV.
    intros [HP SH] MI0 STACK LOW SPACE TP SIZE LIMIT TRACE FRAME RALO RANE ALIGN RANGE RES.
    eapply ITreeAU2.implF_epost_mono.
    { eapply call; eassumption. }
    intros [st' p] RNG' ms' P. destruct P as [FP P]. split; [exact FP|].
    post_registers P ms'. destruct p as [p|]; [|exact AH]. cbn [snd fst] in AH |- *.
    destruct AH as (addr & junk & RET & BOUNDS & HP' & CELLS & REST).
    exists addr, junk. split; [exact RET|]. split; [exact BOUNDS|]. split; [|exact (conj CELLS REST)].
    split; [exact HP'|]. eapply CompressClientShadowAU.keep_trans; [exact SH|eapply CompressClientShadowAU.keep_of_clients; exact PR].
  Qed.

  Lemma free : AM.afree_stmt (AM.aci AI) heap.
  Proof.
    pose proof (AM.AI_free AI) as call. unfold AM.afree_stmt. intros until tr.
    intros [HP SH] BLOCK MI0 STACK LOW SPACE TP ARG TRACE FRAME RALO RANE ALIGN RANGE.
    eapply ITreeAU2.implF_epost_mono.
    { eapply call; eassumption. }
    intros r RNG' ms' P. destruct P as [FP P]. split; [exact FP|].
    post_registers P ms'. split; [exact AH|]. eapply CompressClientShadowAU.keep_trans; [exact SH|eapply CompressClientShadowAU.keep_of_clients; exact PR].
  Qed.

  Lemma free_null : AM.afree_null_stmt (AM.aci AI) heap.
  Proof.
    pose proof (AM.AI_free_null AI) as call. unfold AM.afree_null_stmt. intros until tr.
    intros [HP SH] MI0 STACK LOW SPACE TP ARG TRACE FRAME RALO RANE ALIGN RANGE.
    eapply ExecF.evtF_mono.
    { eapply call; eassumption. }
    intros ms' P. unfold AM.afree_null_post in *.
    post_registers P ms'. split; [exact AH|]. eapply CompressClientShadowAU.keep_trans; [exact SH|eapply CompressClientShadowAU.keep_of_clients; exact PR].
  Qed.

  Local Ltac base_law law := intros; match goal with H : heap _ _ _ _ _ |- _ => destruct H as [HP _] end;
    eapply (law AI); eassumption.

  Definition allocator : AM.AMallocIface.
  Proof.
    refine {| AM.aci := AM.aci AI; AM.AHEAP := heap;
              AM.AI_aci_img := AM.AI_aci_img AI; AM.AI_aci_lo := AM.AI_aci_lo AI;
              AM.AI_malloc := malloc; AM.AI_free := free; AM.AI_free_null := free_null |}.
    - intros L RNG RNG' st LB m LE [HP SH]. split; [eapply (AM.AI_rng_mono AI); eassumption|exact SH].
    - intros L RNG st LB LB' m PERM [HP SH]. split; [eapply (AM.AI_perm AI); eassumption|exact SH].
    - intros L RNG st LB m m' W [HP SH] MUNCH WM FR. split; [eapply (AM.AI_frame AI); eassumption|].
      eapply CompressClientShadowAU.keep_trans; [exact SH|apply CompressClientShadowAU.keep_of_wmono; exact WM].
    - base_law AM.AI_block.
    - base_law AM.AI_block_bounds.
    - base_law AM.AI_blocks_disjoint.
    - base_law AM.AI_blocks_nodup.
    - base_law AM.AI_hb_ids.
    - base_law AM.AI_layout.
    - base_law AM.AI_zone.
    - base_law AM.AI_fakez.
    - base_law AM.AI_relro.
    - base_law AM.AI_rtcells.
  Defined.
  Lemma free_stdout : AFreeIshzSAU.AFREE_ISHZ allocator.
  Proof.
    unfold AFreeIshzSAU.AFREE_ISHZ, AFreeIshzSAU.afree_ishz_stmt. intros until tr.
    intros [HP SH] BLOCK MI0 STACK LOW SPACE TP ARG TRACE FRAME RALO RANE ALIGN RANGE.
    eapply ITreeAU2.implF_epost_mono.
    { eapply AInstanceIshzSAU.AI_SA_free_ishz; eassumption. }
    intros r R' ms' (FP & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
        & m' & -> & MI & ST & PR & stdout & AH).
    split; [exact FP|]. exists t0',t1',t2',a0',a1',a2',a3',a4',a5',a6',a7',t3',t4',t5',t6',m'.
    split; [reflexivity|]. split; [exact MI|]. split; [exact ST|]. split; [exact PR|]. split; [exact stdout|].
    split; [exact AH|]. eapply CompressClientShadowAU.keep_trans; [exact SH|].
    eapply CompressClientShadowAU.keep_of_clients. exact PR.
  Qed.
End WithEntryShadow.
