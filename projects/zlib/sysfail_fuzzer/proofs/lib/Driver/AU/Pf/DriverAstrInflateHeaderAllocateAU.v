(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewFrameAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderScopeAU DriverAstrRetainedGrantAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrNewStreamStateAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module O := HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedGrantAU DriverAstrDeflateNewFrameAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderReadWalkAU HeaderAllocWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NewStreamStateA StreamAreaA A_sitesA AFpZoneSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Allocate.
 Context {rc:runConstT}.
 Variable resv:list(Z*Z).
 Local Notation ctx18:=(O.ctx18 resv).
 Local Notation st18c:=(O.st18c LR HP AI).
 Local Notation room18:=O.room18. Local Notation src18:=O.src18.
 Local Notation mZA18:=(O.mZA18 resv).
 Local Notation zas_post18:=(O.zas_post18 LR HP AI DriverAstrInflateHeaderScopeAU.pending).
 Lemma node :  forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (w72 w80 hw : word) (slot : N) (hn : Z) (z : zstrm) (st : inflate_state) (pv k : Z) (n : N)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx18 F FB sv -> st18c F FB RNG d s m c sv w72 w80 hw -> room18 d0 k d -> 0 <= k -> frm0 fc ->
    src18 d c slot hn z st pv hw -> Z.of_N n = 80 ->
    implMDA RNG (mZA18 n d) s
      (fun r s' RNG' ms' => zas_post18 F FB RNG d0 k m sv hw slot hn z st pv s6 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 2) (wz alloc_ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz 80)
             a2 a3 a4 a5 a6 a7 s6 (wz pv) s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS)).

 Proof.
  intros F FB R d0 d s m c sv w72 w80 hw slot hn z st pv k n t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
   (ctx & top & fake & len & reserved) (fp & closed & ((lo & mid & df) & cell72 & cell80 & hncell) & fk & valid & global)
   (base_room & gz & frame & di) kbound f0 source size.
  assert (n=80%N) by lia. subst n.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LR HP AI _ _ _ _ _ _) closed) as (LA & LBL & er & inv).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake)) as site.
  pose proof inv as (_ & _ & _ & original_chain & _). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_chain_blocks_ofA m (mv_arena c) d LA original_chain) as original_blocks.
  unfold O.mZA18,arm_regsSAU. replace (ac_s1 F) with (ac_s1 F-0) at 1 by lia.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (DriverAstrRetainedGrantAU.call resv F FB R d s m c 80 0 LA LBL er);first [exact ctx|exact top|exact fake|exact fp|exact inv|exact reserved|lia|reflexivity].
  - intros [ok dx] sx Rx ms (grow & y5 & y6 & y7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & mx & -> & common & hull & branch).
    rewrite Z.sub_0_r in *. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ grow) as grown.
    assert (fpx:fpA F Rx) by (change (fpA (arm_ctxA F FB) Rx);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grown|exact fp]).
    pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & above & pres & _).
    pose proof ctx as (_ & low & depth & height & ceiling & _). unfold SAU_DS_FRAME,ARM_STACK_A in top,depth.
    assert (cells:DriverAstrDeflateNewFrameAU.above F m mx) by (intros a cs lb ub data;exact (above a cs data lb ub)).
    destruct (DriverAstrDeflateNewFrameAU.keep F FB R d s m mx c LR lo mid sv ctx top fake len closed df fk cells pres) as (dfx & fkx & pr).
    pose proof (above _ _ cell72 ltac:(lia) ltac:(cbn;lia)) as c72. pose proof (above _ _ cell80 ltac:(lia) ltac:(cbn;lia)) as c80.
    pose proof (above _ _ hncell ltac:(lia) ltac:(cbn;lia)) as chn.
    assert (pcback:MState.ret_pc (wz alloc_ret)=wz alloc_ret) by (apply bv_eq;vm_compute;reflexivity).
    rewrite pcback. unfold O.zas_post18;cbn [fst snd]. split;[exact grown|]. destruct ok.
    + destruct branch as (p & a & -> & -> & block & live & vat & rel & wf & chain & scratch & heap & original & fresh & _).
      set (cg:=set_arena c a (mv_live c+96)).
      assert (opened:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI (arm_ctxA F FB) Rx (FilingModel.grant d p 96) sx mx cg ((p,a,96)::LA) LBL er).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.close (arm_ctxA F FB) d s sx R Rx m mx c LA LBL er (ac_s1 F) site inv grow hull common);
        first [exact vat|exact rel|exact wf|exact chain|exact scratch|exact heap|solve [intros X;exact X]|reflexivity|idtac].
        eapply (DriverAstrStreamLawsAU.arena);[reflexivity|reflexivity|reflexivity|reflexivity|exact original]. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) Rx sx mx p a LA LBL 80 ltac:(lia) heap) as (_ & pos & _).
      exists (a+16),fc,mx. split;[unfold O.ret18;do 16 eexists;reflexivity|]. split;[exact f0|]. split;[exact pr|].
      split;[split;[exact base_room|];split;[exact gz|];split;[|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zgrantA_dinv;[exact di|lia|exact live]]|].
      { replace k with (k+0) by lia. eapply ArmKitPA.mf_transA;[exact frame|apply FilingModel.granted;exact (proj1 (proj2(vw_cur _ (di_wf _ di))))|lia|lia]. }
      split;[exact pos|]. exists w80,cg,p,[],LA,LBL,er,w72,d. cbn [app]. replace (a+16-16) with a by lia.
      split;[apply DriverAstrInflateHeaderScopeAU.empty|]. split.
      { intros p' a' sz [eq|[]]. injection eq as <- <- <-. exact fresh. }
      split;[exact opened|]. split;[exact original|]. split;[exact original_blocks|].
      split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
      destruct source as (pvpos & -> & small & nr & found & word). split;[exact (conj pvpos (conj eq_refl (conj small (conj nr (conj found word)))))|].
      split;[exact fpx|]. split;[exact (conj (ex_intro _ lo (ex_intro _ mid dfx)) (conj c72 (conj c80 chn)))|exact fkx].
    + destruct branch as (-> & -> & vat & chain & scratch & heap & original).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.refused (arm_ctxA F FB) d s sx R Rx m mx c LA LBL er (ac_s1 F) site inv grow hull common vat chain scratch heap original) as reopened.
      exists 0,fc,mx. split;[unfold O.ret18;do 16 eexists;reflexivity|]. split;[exact f0|]. split;[exact pr|]. split;[exact (conj base_room (conj gz (conj frame di)))|].
      split;[reflexivity|]. exists c. eapply DriverAstrInflateHeaderFrameAU.complete;[exact ctx|exact top|exact fpx| |exists lo,mid;exact dfx|exact chn|exact fkx].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff. now exists LA,LBL,er.
 Qed.
End Allocate.
