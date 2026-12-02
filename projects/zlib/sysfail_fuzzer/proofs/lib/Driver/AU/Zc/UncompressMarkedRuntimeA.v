(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA FrameShA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AImg AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA FrameOccA SmOcc6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflLoopTH6a ItRec6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX5 A_infwK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHpA UncompressDecodeLayoutA.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressDecodeLayoutA.
Module F := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.
Module S := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.SmOcc6a.
Module FX := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.
Module A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.
Module SK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.
Module HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.
Module T := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflLoopTH6a.

Section Runtime.
  Context {rc : runConstT}.
  Variable AI : AM.AMallocIface.
  Variable preserved : (word -> option byte) -> Prop.
  Hypothesis clients : AM.aci AI = AM.aci I.AI_SA.
  Hypothesis heap : forall L R st blocks m,
    AM.AHEAP AI L R st blocks m <-> AM.AHEAP I.AI_SA L R st blocks m /\ preserved m.
  Hypothesis writable : forall m m', preserved m -> wmono A.asegs m m' -> preserved m'.

  Lemma release : FX.fake_release_a (AM.AHEAP AI).
  Proof.
    intros layout R st blocks m m' c frame H agree grow flag. apply heap in H as [raw keep].
    apply heap. split; [eapply F.gzv_frel_SA; eassumption|].
    eapply writable; [exact keep|apply SK.wmono_grow; exact grow].
  Qed.

  Lemma flag : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.
  Proof.
    intros layout R st blocks m c frame size H member. apply heap in H as [raw keep].
    rewrite clients. exact (F.gzv_fake_flag_SA layout R st blocks m c frame size raw member).
  Qed.

  Lemma shadow : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwX5.frame_sh_aX AI.
  Proof.
    intros layout R st blocks m m' W H keep mono areas hdr flags. apply heap in H as [raw known].
    rewrite clients in areas. apply heap. split; [exact (L.shadow layout R st blocks m m' W raw keep mono areas hdr flags)|].
    eapply writable; eassumption.
  Qed.

  Lemma blocks : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwK.frame_blk_aX AI.
  Proof. intros layout R st listed m b H member. apply heap in H as [raw _]. exact (L.blocks layout R st listed m b raw member). Qed.

  Lemma heap_blocks : FrameShA.frame_hb_a AI.
  Proof. intros layout R st listed m p addr n H member. apply heap in H as [raw _]. exact (L.heap_blocks layout R st listed m p addr n raw member). Qed.

  Lemma geometry : FrameShA.frame_geo_a AI.
  Proof. intros layout R st listed m H. apply heap in H as [raw _]. exact (L.geometry layout R st listed m raw). Qed.

  Lemma occupied c : O.stack_malloc_occ6a (AM.AHEAP I.AI_SA) c -> O.stack_malloc_occ6a (AM.AHEAP AI) c.
  Proof.
    intros rawcall. unfold O.stack_malloc_occ6a. intros until lo.
    intros class H uart base mi low high stk mapped bounds reg tpreg stack room image fake free.
    apply heap in H as [raw keep].
    eapply evtF_mono; [eapply rawcall; eassumption|]. intros state result.
    destruct result as (f & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & eq & agree & outside & grow & shadow' & mi' & pos & align & region & lower & upper & raw' & rest).
    exists f, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
    split; [exact eq|]. split; [exact agree|]. split; [exact outside|]. split; [exact grow|].
    split; [exact shadow'|]. split; [exact mi'|]. split; [exact pos|]. split; [exact align|].
    split; [exact region|]. split; [exact lower|]. split; [exact upper|]. split; [|exact rest].
    apply heap. split; [exact raw'|]. eapply writable; [exact keep|apply SK.wmono_grow; exact grow].
  Qed.

  Lemma stack0 : O.stack_malloc_occ6a (AM.AHEAP AI) 0.
  Proof. apply occupied. rewrite I.AI_SA_E. exact S.stack_malloc_occ6a_0. Qed.
  Lemma stack2 : O.stack_malloc_occ6a (AM.AHEAP AI) 2.
  Proof. apply occupied. rewrite I.AI_SA_E. exact S.stack_malloc_occ6a_2. Qed.

  Lemma loop fx : @T.loop_stmtATH fx (HP.HPZ I.AI_SA) -> @T.loop_stmtATH fx (HP.HPZ AI).
  Proof.
    intros raw v R w regs m tabs carry. apply (raw v R w regs m tabs).
    intros p m' bound frame. destruct (carry p m' bound frame) as [context [st table]].
    split.
    - unfold HP.hctxZ in context |- *. rewrite clients in context. exact context.
    - exists st. destruct table as [H lb le db de stack]. apply heap in H as [raw_heap _].
      constructor; assumption.
  Qed.
End Runtime.
