(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzPutSAU ZliftSKitA GzCallAU DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m GzRunFacts GzRunNoWf.
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS GzWriteRun GzWrite_m GzWriteRunPf GzWriteRunNoWf GzErrorS GzErrorRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftDexitA ZliftTblA GzLiftSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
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

  Local Notation count n put := (if negb (n =? 0) && (put =? 0) then -1 else put).
  Lemma after_clear R st (d:DS) ms g buf src
      (Q1:gzst*DS->state->footprint->machine_state->Prop)
      (Q:(Z*gzst)*DS->state->footprint->machine_state->Prop):
    let len:=GzWrite_m.zlen src in
    gz_mode g=GZ_WRITE -> (gz_err g=ZIface.Z_OK \/ gz_again g<>0) ->
    GzWriteRun.gz_wokw g -> len<2^31 -> GzWrite_m.byte_list src ->
    ImplA.implMDA R (lift (fun hk=>clearing hk g) d) st Q1 ms ->
    (forall d1 st1 R1 ms1, Q1 (cleared g,d1) st1 R1 ms1 ->
      DState.d_sched32 d1=DState.d_sched32 d -> DState.d_cfg d1=DState.d_cfg d ->
      DState.d_alloc_n d1=DState.d_alloc_n d ->
      ImplA.implMDA R1 (lift (fun hk=>write hk (cleared g) buf src len) d1) st1 (fun x=>Q ((count len (fst(fst x)),snd(fst x)),snd x)) ms1) ->
    ImplA.implMDA R (GzPutSAU.gzputs_zAU resv g buf src d) st Q ms.
  Proof.
    intros len MODE GO WW LEN BS IMPLEMENT K.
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
    set (result := (fun r:Z*gzst => (count len (fst r), snd r))).
    assert (LEN0 : 0 <= len) by (unfold len, GzWrite_m.zlen; lia).
    assert (WRUN : forall x, GzWriteRun.gz_wokw x ->
      GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0 (fun hk=>write hk x buf src len) (gz_blks x)
        (fun r kept=>GzWriteRun.wrel x r kept /\ 0<=fst r<=len)).
    { intros x W. destruct (Z.eq_dec len 0) as [Z0|NZ].
      - rewrite Z0. unfold GzWrite_m.gz_write_m. cbv beta iota. rewrite Z.eqb_refl.
        apply GzRunNoWf.gz_runL_ret_nowf; [lia|lia|].
        split; [split;[exact W|split;[apply Permutation_refl|split;auto]]|cbn;lia].
      - apply GzWriteRunNoWf.gz_write_runL_nowf;auto;lia. }
    set (body:=(fun (x:gzst) (hk:ZHooksS.gzhooks ZHooksS.zgS)=>ZIface.sbind (write hk x buf src len) (fun r=>ZIface.sret(result r)))).
    eapply (ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
      (fun hk=>ZIface.sbind (clearing hk g) (fun x=>body x hk))).
    { cbv beta. unfold GzPut_m.gzputs_m. rewrite GUARD. cbn [negb]. fold len.
      rewrite (proj2 (Z.leb_gt 2147483648 len) LEN).
      unfold body,result,ZIface.sbind. rewrite RUN. cbn [Prog.mbind].
      pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None WW) as WW1.
      destruct (WRUN (cleared g) WW1 gh)
        as ([r gr] & gh2 & es2 & WRITE & _). rewrite WRITE. reflexivity. }

    eapply (GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
      (fun hk=>clearing hk g) body d 0 0 8 8 (gz_blks g) _ gz_blks (fun _ _ _=>True)).
    - exact C.
    - intros x kept [_ ->]. unfold body.
      eapply (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0);[lia| |].
      + apply WRUN. now apply GzErrorRun.gz_error_m_wokw.
      + intros;apply GzRunNoWf.gz_runL_ret_nowf;auto;lia.
    - intros x. apply GzRunFacts.gz_lfr_bind;[apply GzWriteRunPf.lfr_write|intros;apply GzRunFacts.gz_lfr_ret].
    - exact CLEAR.
    - intros x d1 st1 R1 ms1 (POST & E & DS1 & DC1 & DT1). cbn [fst snd] in *. subst x.
      unfold body. eapply (GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD resv) ModelA.afreeD R1 _ _ ZHooksD.G0
        (fun hk=>write hk (cleared g) buf src len) (fun r _=>ZIface.sret(result r))
        d1 8 8 0 0 (gz_blks(cleared g)) _ (fun r=>gz_blks(snd r)) (fun _ _ _=>True)).
      + apply WRUN. now apply GzErrorRun.gz_error_m_wokw.
      + intros;apply GzRunNoWf.gz_runL_ret_nowf;auto;lia.
      + intros;apply GzRunFacts.gz_lfr_ret.
      + eapply K;eassumption || congruence.
      + intros [r gr] d2 st2 R2 ms2 P. eapply ZliftSKitA.zliftS_idleA;[reflexivity|]. apply ExecF.evtF_done. exact P.
  Qed.
  Lemma after_write R st (d0 d:DS) ms g buf src len
      (P Q:(Z*gzst)*DS->state->footprint->machine_state->Prop):
    GzWriteRun.gz_wokw g -> 0<=len<2^31 -> len<=GzWrite_m.zlen src -> GzWrite_m.byte_list src ->
    GzCallAU.gz_ids_okA (DState.d_blocks d0) (DState.d_alloc_n d0) ->
    DState.d_alloc_n d0<=DState.d_alloc_n d -> 0<=DState.d_alloc_n d -> DState.d_alloc_n d+8<2^31 ->
    List.NoDup (map fst (DState.d_blocks d)) ->
    ImplA.implMDA R (lift (fun hk=>write hk g buf src len) d) st P ms ->
    (forall r gr d2 st2 R2 ms2, P ((r,gr),d2) st2 R2 ms2 -> 0<=r<=len ->
       (forall x e,ZHooksD.blk_lookup x (DState.d_blocks d0)=Some e ->
          ZHooksD.blk_lookup x (DState.d_blocks d2)=Some e -> ZHooksD.blk_lookup x (DState.d_blocks d)=Some e) ->
       ExecF.evtF DAUSImg.psegsAUS R2 (Q ((r,gr),d2) st2 R2) ms2) ->
    ImplA.implMDA R (lift (fun hk=>write hk g buf src len) d) st Q ms.
  Proof.
    intros W L SL BY IDS AGE AN UPPER ND RUN K.
    destruct (Z.eq_dec len 0) as [->|NZ].
    - change (ImplA.implMDA R (lift (fun _=>ZIface.sret (0,g)) d) st P ms) in RUN.
      apply (proj1 (ZliftSKitA.zliftS_retA (ModelA.amallocD resv) ModelA.afreeD _ _ _ _ _ _ _ _)) in RUN.
      eapply ZliftSKitA.zliftS_idleA;[reflexivity|].
      eapply ExecF.evtF_cut;[exact RUN|].
      intros ms' POST. apply K;[exact POST|lia|intros x e _ E;exact E].
    - eapply (PublicWriteModelAU.after_write resv);try eassumption;lia.
  Qed.
End Calls.
