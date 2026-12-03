(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMalloc_iface RMalloc_ifaceP GzCallConcP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation RHEAPS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP.

 
Lemma heap_not_img48 : 65536 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.seg2_lo
                       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.img_hi <= 1683456.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma nodup_app_ne_n : forall (l1 l2 : list block) a b, List.NoDup (map blk_id (l1 ++ l2)) -> In a l1 -> In b l2 ->
  blk_id a <> blk_id b.
Proof.
  induction l1 as [|x l1 IH]; intros l2 a b ND Ha Hb E; [destruct Ha|].
  cbn [app map] in ND. inversion ND as [|y ys NI ND' EY]; subst.
  destruct Ha as [<-|Ha].
  - apply NI. rewrite E. apply in_map. apply in_or_app. right. exact Hb.
  - exact (IH l2 a b ND' Ha Hb E).
Qed.

Section NarrowS.
  Context {rc : runConstT}.

  Lemma gz_call_post_narrowS : forall (sp tp : word) (LB LBL : list block) (d : DS) (p : Z) (g g' : GzStateS.gzst)
      (lo : Z) (m : mem) (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    ATOP <= bv_unsigned sp ->
    GzCallP.gz_call_post DPSImg.psegsS AddrPS.d_fabsent RHEAPS PSpPres.rpres LibBlkMap.lbl_rel
      GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok sp tp LB LBL
      (fun a => GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a
                \/ GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d') LBL') p g' a)
      lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_call_post DPSImg.psegsS AddrPS.d_fabsent RHEAPS PSpPres.rpres LibBlkMap.lbl_rel
      GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok sp tp LB LBL
      (fun a => GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a
                \/ (GzStateP.gzfp (LibBlkMap.bmap (DState.d_blocks d') LBL') p g' a /\ in_block LBL a))
      lo m st' d' m' LBL' fc' B.
  Proof.
    intros sp tp LB LBL d p g g' lo m st' d' m' LBL' fc' B HA
           ((MI & STK & AUX & RH & LR & RP & SC & EC & SR & KB) & XP & NDD & IDS).
    split; [| exact (conj XP (conj NDD IDS))].
    split; [exact MI|]. split; [exact STK|]. split; [exact AUX|]. split; [exact RH|]. split; [exact LR|].
    split.
    {  
      intros a Ha HC NX. cbv beta in NX. apply RP; [exact Ha| exact HC|]. cbv beta. intros [[X1|X2]|XS].
      - apply NX. left. left. exact X1.
      - assert (NIB : ~ in_block LBL a) by (intros IB; apply NX; left; right; split; [exact X2| exact IB]).
        destruct X2 as [Hp|(b & k & Hb & Hk0 & Lk & Hr)].
        + apply NX. left. left. left. exact Hp.
        + pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH
                        (in_or_app _ _ _ (or_intror KIN))) as (R1 & R2 & R3 & R4 & R5).
          destruct HC as [HS|[HI|(b0 & Hb0 & Hr0)]].
          * clear - HS HA Hr R4. lia.
          * pose proof heap_not_img48 as (IMG1 & IMG2). destruct HI as (HI & _). clear - HI Hr R5 IMG1 IMG2. lia.
          * apply in_app_or in Hb0. destruct Hb0 as [Hb0|Hb0].
            -- pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH) as ND.
               pose proof (nodup_app_ne_n _ _ b0 k ND Hb0 KIN) as NE.
               destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b0 k RH
                           (in_or_app _ _ _ (or_introl Hb0)) (in_or_app _ _ _ (or_intror KIN)) NE) as [DJ|DJ];
                 clear - DJ Hr Hr0; lia.
            -- exact (NIB (ex_intro _ b0 (conj Hb0 Hr0))).
      - apply NX. right. exact XS. }
    split; [exact SC|]. split; [exact EC|]. split; [exact SR|].
     
    intros k Hk. destruct (KB k Hk) as [H|H]; [left; exact H| right].
    intros a Ha. destruct (H a Ha) as [X1|X2]; [left; exact X1|].
    right. split; [exact X2| exists k; split; [exact Hk| exact Ha]].
  Qed.
End NarrowS.
