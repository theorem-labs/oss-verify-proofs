(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzPutSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m GzRunFacts GzRunNoWf.
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS GzWriteRun GzWrite_m GzWriteRunPf GzWriteRunNoWf GzErrorS GzErrorRun GzRunS GzZeroModelL StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzWriteSAU ZliftDexitA ZliftTblA GzLiftSeqA GzKeepTransAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterDirectModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
Open Scope Z_scope.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation state := ModelA.PStateA.
Local Notation footprint := ExecF.footprint.
Local Notation clearing hk g := (GzErrorS.gz_error_h hk g ZIface.Z_OK None).
Local Notation cleared g := (gz_error_m g ZIface.Z_OK None None).
Local Notation write hk g buf src len := (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g buf src len).
Section Calls.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

  Lemma after_clear R st (d:DS) ms g buf src sz ni
      (Q1:gzst*DS->state->footprint->machine_state->Prop)
      (Q:(Z*gzst)*DS->state->footprint->machine_state->Prop):
    let len:= sz*ni in
    gz_mode g=GZ_WRITE -> (gz_err g=ZIface.Z_OK \/ gz_again g<>0) ->
    GzWriteRun.gz_wokw g -> 0<len<2^31 -> len<=GzWrite_m.zlen src -> GzWrite_m.byte_list src ->
    ImplA.implMDA R (lift (fun hk=>clearing hk g) d) st Q1 ms ->
    (forall d1 st1 R1 ms1, Q1 (cleared g,d1) st1 R1 ms1 ->
      DState.d_sched32 d1=DState.d_sched32 d -> DState.d_cfg d1=DState.d_cfg d ->
      DState.d_alloc_n d1=DState.d_alloc_n d ->
      ImplA.implMDA R1 (lift (fun hk=>write hk (cleared g) buf src len) d1) st1 (fun x=>Q ((fst(fst x)/sz,snd(fst x)),snd x)) ms1) ->
    ImplA.implMDA R (GzPutSAU.gzfwrite_zAU resv g buf src sz ni d) st Q ms.
  Proof.
    intros len MODE GO WW LEN SRC BS IMPLEMENT K.
    pose proof WW as (_ & EQ & _).
    pose proof (GzWriteRunNoWf.gz_error_none_runL_nowf ZHooksD.G0 g ZIface.Z_OK (gz_blks g) EQ (Permutation_refl _)) as C.
    destruct (C (ZHooksS.gs0 d)) as (r & gh & es & RUN & _).
    assert (OUT:r=cleared g /\ ZHooksS.gs_tick gh=DState.d_alloc_n d).
    { unfold GzErrorS.gz_error_h,ZIface.sbind,GzErrorS.gz_msg_free_h in RUN.
      destruct (gz_msg_freed g);cbn in RUN;injection RUN as <- <-;split;reflexivity. }
    destruct OUT as (-> & T).
    pose proof (ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
       (fun hk=>clearing hk g) d _ gh st Q1 ms RUN IMPLEMENT) as CLEAR.
    assert (GUARD:GzPut_m.gz_guard_w g=true).
    { unfold GzPut_m.gz_guard_w. rewrite MODE,Z.eqb_refl.
      destruct GO as [E|E];[rewrite E,Z.eqb_refl|rewrite (proj2 (Z.eqb_neq _ _) E),Bool.orb_true_r];reflexivity. }
    set (items:=(fun r:Z*gzst=>(fst r/sz,snd r))).
    set (body:=(fun (x:gzst) (hk:ZHooksS.gzhooks ZHooksS.zgS)=>ZIface.sbind (write hk x buf src len) (fun r=>ZIface.sret(items r)))).
    eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (fun hk=>ZIface.sbind (clearing hk g) (fun x=>body x hk))).
    { cbv beta. unfold GzPut_m.gzfwrite_m. rewrite GUARD. cbn [negb].
      change (sz*ni) with len. assert (SZT:len<GzPut_m.SIZE_T_MOD) by (unfold GzPut_m.SIZE_T_MOD;lia). rewrite (proj2(Z.leb_gt _ _) SZT),Bool.andb_false_r,
        (proj2(Z.eqb_neq len 0) ltac:(lia)).
      unfold body,items,ZIface.sbind. rewrite RUN. cbn [Prog.mbind].
      pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None WW) as WW1.
      destruct (GzWriteRunNoWf.gz_write_runL_nowf (cleared g) buf src len WW1 LEN SRC BS gh)
        as ([r gr] & gh2 & es2 & WRITE & _). rewrite WRITE. reflexivity. }

    eapply (GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (fun hk=>clearing hk g) body d 0 0 8 8 (gz_blks g) _ gz_blks (fun _ _ _=>True)).
    - exact C.
    - intros x kept [_ ->]. unfold body.
      eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0);[lia| |].
      + apply GzWriteRunNoWf.gz_write_runL_nowf;try assumption. now apply GzErrorRun.gz_error_m_wokw.
      + intros;apply GzRunNoWf.gz_runL_ret_nowf;auto;lia.
    - intros x. apply GzRunFacts.gz_lfr_bind;[apply GzWriteRunPf.lfr_write|intros;apply GzRunFacts.gz_lfr_ret].
    - exact CLEAR.
    - intros x d1 st1 R1 ms1 (POST & E & DS1 & DC1 & DT1). cbn [fst snd] in *. subst x.
      unfold body. eapply (GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD resv) ModelA.afreeD R1 _ _ ZHooksD.G0
        (fun hk=>write hk (cleared g) buf src len) (fun r _=>ZIface.sret(items r))
        d1 8 8 0 0 (gz_blks(cleared g)) _ (fun r=>gz_blks(snd r)) (fun _ _ _=>True)).
      + apply GzWriteRunNoWf.gz_write_runL_nowf;try assumption. now apply GzErrorRun.gz_error_m_wokw.
      + intros;apply GzRunNoWf.gz_runL_ret_nowf;auto;lia.
      + intros;apply GzRunFacts.gz_lfr_ret.
      + eapply K;eassumption || congruence.
      + intros [r gr] d2 st2 R2 ms2 P. eapply ZliftSKitA.zliftS_idleA;[reflexivity|]. apply ExecF.evtF_done. exact P.
  Qed.
End Calls.
