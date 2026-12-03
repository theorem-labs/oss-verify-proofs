(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap LibBlkMapKeep GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP ZliftSKitP ZliftReplayZF SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE RF_freeE RDriver_facts GzCallConcU DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocKit_B.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.

 
 
 
Lemma free_runU : forall garb (d : DS) b,
  ZHooksS.gh_free (ZHooksS.hooksS garb) b (ZHooksS.gs0 d) =
    Prog.MRet (tt, ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                     (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]).
Proof. intros garb d b. reflexivity. Qed.

Definition free_dexitU (d : DS) (b : N) : DS :=
  ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                      (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
    (sd_blocks d (ZHooksD.blk_remove b (d_blocks d))).

 
Section LiftBindU.
  Context {St ptr T H : Type} (segs : list Segment).
  Lemma liftP_bindU : forall {A B} (m : Monad.M St A) (f : A -> MD St ptr T H B) (d : dstate ptr T H) s Q ms,
    implM segs m s (fun a s' ms' => implM segs (f a d) s' Q ms') ms ->
    implM segs (bindD (liftP m) f d) s Q ms.
  Proof using Type.
    intros A B m f d s Q ms H0. unfold bindD, liftP.
    refine (implM_bind segs _ _ s (fun p s' ms' => implM segs (f (fst p) (snd p)) s' Q ms') Q ms _ _).
    - refine (implM_bind segs _ _ s (fun a s' ms' => implM segs (f a d) s' Q ms') _ ms H0 _).
      intros a s' ms' Ha. apply implM_ret. apply evt_done. exact Ha.
    - intros p s' ms' Hp. exact Hp.
  Qed.
End LiftBindU.

Lemma free_implMU : forall (d : DS) st (Q : unit * DS -> PState -> machine_state -> Prop) ms b pid n,
  ZHooksD.blk_lookup b (d_blocks d) = Some (pid, n) ->
  implM psegsUS (raw_free pid) st (fun _ s1 ms1 => evt psegsUS (Q (tt, free_dexitU d b) s1) ms1) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZHooksS.gh_free hk b) d) st Q ms.
Proof.
  intros d st Q ms b pid n Hlk HFREE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => ZHooksS.gh_free hk b) d tt _ st Q ms (free_runU ZHooksD.G0 d b))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
  apply (ZliftReplayZF.zliftS_replay_ZF raw_malloc raw_free psegsUS b [] _ _ d pid n st Q ms Hlk).
  apply ZcLift.implMD_assoc_l. apply liftP_bindU.
  eapply implM_mono; [exact HFREE|]. intros [] s1 ms1 H1. cbv beta.
  apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. cbn [ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. apply implM_ret. exact H1.
Qed.

 
 
 
Lemma bptr_eqb_trueU : forall p q : bptr, bptr_eqb p q = true <-> p = q.
Proof.
  intros [a i] [b j]. unfold bptr_eqb. cbn [fst snd]. rewrite andb_true_iff, MallocKit_B.aptr_eqb_eq, Z.eqb_eq.
  split; [intros [-> ->]; reflexivity| intros E; injection E as -> ->; tauto].
Qed.

Lemma In_lb_remove_keepU : forall pid l k, In k l -> blk_id k <> pid -> In k (lb_remove pid l).
Proof.
  intros pid l k. unfold lb_remove. induction l as [|b l IH]; intros Hk Hn; [destruct Hk|].
  rewrite filter_cons. destruct Hk as [->|Hk].
  - destruct (decide _) as [Y|N]; [left; reflexivity|].
    exfalso. apply N. destruct (bptr_eqb (blk_id k) pid) eqn:E; [apply bptr_eqb_trueU in E; contradiction| exact I].
  - destruct (decide _); [right|]; apply IH; assumption.
Qed.

Lemma lb_remove_app_lU : forall pid LB LBL, ~ In pid (map blk_id LB) -> lb_remove pid (LB ++ LBL) = LB ++ lb_remove pid LBL.
Proof.
  intros pid LB LBL. unfold lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
  cbn [app map] in H |- *. rewrite filter_cons. destruct (decide _) as [Y|N].
  - f_equal. apply IH. intros H'. apply H. right. exact H'.
  - exfalso. apply N. destruct (bptr_eqb (blk_id b) pid) eqn:Eb; [| exact I].
    apply bptr_eqb_trueU in Eb. apply H. left. exact Eb.
Qed.

Lemma lrem_lb_removeU : forall b bl LBL k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  LibBlkMap.bmap bl LBL b = Some k -> LibBlkMap.lrem b bl LBL = lb_remove (blk_id k) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] k Hr ND Hm; cbn in Hr, Hm; try contradiction; try discriminate.
  cbn [LibBlkMap.lrem]. destruct (i =? b)%N eqn:E.
  - injection Hm as <-. symmetry. exact (RDriver_facts.lb_remove_head blk LBL ND).
  - pose proof (LibBlkMap.bmap_In _ _ _ _ Hm) as Hk.
    cbn [map] in ND. pose proof ND as ND0. apply NoDup_cons_iff in ND0. destruct ND0 as [NI ND'].
    assert (NE : blk_id blk <> blk_id k) by (intros Ex; apply NI; rewrite Ex; apply in_map; exact Hk).
    unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
    + f_equal. apply IH; [tauto| exact ND'| exact Hm].
    + exfalso. apply N. destruct (bptr_eqb (blk_id blk) (blk_id k)) eqn:Eb; [apply bptr_eqb_trueU in Eb; contradiction| exact I].
Qed.

Lemma blk_remove_inclU : forall b (bl : list (N * (bptr * Z))) x, In x (ZHooksD.blk_remove b bl) -> In x bl.
Proof.
  intros b bl x. induction bl as [|[i pq] bl IH]; cbn; [tauto|].
  destruct (i =? b)%N; [intros H; right; exact H| intros [H|H]; [left; exact H| right; apply IH; exact H]].
Qed.

Lemma lookup_notinU : forall b (bl : list (N * (bptr * Z))), ~ In b (map fst bl) -> ZHooksD.blk_lookup b bl = None.
Proof.
  intros b bl. induction bl as [|[b' pq] bl IH]; cbn; intros H; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|_]; [exfalso; apply H; left; reflexivity| apply IH; intros H'; apply H; right; exact H'].
Qed.

Lemma lookup_remove_neU : forall b x (bl : list (N * (bptr * Z))), x <> b ->
  ZHooksD.blk_lookup x (ZHooksD.blk_remove b bl) = ZHooksD.blk_lookup x bl.
Proof.
  intros b x bl NE. induction bl as [|[b' pq] bl IH]; cbn; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NEb].
  - destruct (N.eqb_spec b x) as [Ex|_]; [exfalso; apply NE; symmetry; exact Ex| reflexivity].
  - cbn. destruct (b' =? x)%N; [reflexivity| exact IH].
Qed.

 
Lemma lookup_blk_removeU : forall b x (bl : list (N * (bptr * Z))), List.NoDup (map fst bl) ->
  ZHooksD.blk_lookup x (ZHooksD.blk_remove b bl) = if existsb (N.eqb x) [b] then None else ZHooksD.blk_lookup x bl.
Proof.
  intros b x bl ND. cbn [existsb]. rewrite orb_false_r. destruct (N.eqb_spec x b) as [->|NE].
  - induction bl as [|[i pq] bl IH]; cbn; [reflexivity|]. cbn [map] in ND. inversion ND as [|i0 l0 NI ND']; subst.
    destruct (N.eqb_spec i b) as [->|NEi].
    + exact (lookup_notinU b bl NI).
    + cbn. destruct (N.eqb_spec i b) as [E|_]; [contradiction| exact (IH ND')].
  - exact (lookup_remove_neU b x bl NE).
Qed.

 
Lemma free_dexit_eqU : forall (d : DS) b, free_dexitU d b = sd_blocks d (d_blocks (free_dexitU d b)).
Proof.
  intros d b. unfold free_dexitU, ZliftSKitP.zexit. destruct d. cbn.
  match goal with t : DslZlibS.zt |- _ => destruct t end. reflexivity.
Qed.

 
 
 
Section FreeCalleeU.
  Context {rc : runConstT}.

  Theorem free_spec_zSU :
    @GzCloseCalleeS.free_spec_zS_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      RMalloc_iface.RFREE_SYM RMalloc_iface.RFREE_STACK.
  Proof using Type.
    unfold GzCloseCalleeS.free_spec_zS_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL b k
           lo B IL BM A0 PRE.
    destruct PRE as (Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
    pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ HL0 BM) as Hlk.
    apply (free_implMU d st _ _ b (blk_id k) (blk_size k) Hlk).
    pose proof (LibBlkMap.bmap_In _ _ _ _ BM) as HkL.
    assert (HkR : RMalloc_iface.rblock_range (blk_addr k) (blk_size k))
      by (apply (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k HR0); apply in_or_app; right; exact HkL).
    unfold RMalloc_iface.rblock_range in HkR.
    destruct k as [[pid A] n]. cbn [blk_id blk_addr blk_size fst snd] in *.
    pose proof (@ATOP_lo rc) as AL.
     
    eapply implM_mono.
    { apply (RF_freeE.rfree_spec_e ra sp gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st (LB ++ LBL) pid A n lo B
               (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))).
      - exact HR0.
      - apply in_or_app. right. exact HkL.
      - exact HAUX.
      - exact HSPB.
      - exact HSTK.
      - exact HATL.
      - unfold RMalloc_iface.RFREE_STACK in *. lia.
      - exact HERR.
      - exact HMI.
      - reflexivity.
      - rewrite <- A0. symmetry. apply Z_to_bv_bv_unsigned. }
    intros [] s1' ms1 [HPOST HBRK'].
    destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & Ems
                       & MI3 & ST3 & ERR3 & AUX3 & PRES & FA & SO & RH3).
    subst ms1. apply evt_done.
    assert (AG : magree psegsUS (RMalloc_iface.rclient_addr (lb_remove pid (LB ++ LBL)) (bv_unsigned sp)) m m3)
      by exact PRES.
    unfold GzCloseCalleeS.callee_post. cbv beta iota.
    exists u0, u1, u2, ua0, ua1, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, F, fc, m3,
           (LibBlkMap.lrem b (DState.d_blocks d) LBL).
    split; [reflexivity|].
    destruct (ZliftSKitP.zexit_fields
                (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                   (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
                (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) as (D1 & D2 & D3 & D4 & D5 & D6 & _).
    assert (EBL : DState.d_blocks (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))
                  = ZHooksD.blk_remove b (DState.d_blocks d)) by reflexivity.
    rewrite EBL in D4. fold (free_dexitU d b) in D1, D2, D3, D4, D5, D6.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR0) as NDI0.
    pose proof NDI0 as NDI. rewrite map_app in NDI.
    assert (NDL : List.NoDup (map blk_id LBL)) by exact (NoDup_app_remove_l _ _ NDI).
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      assert (NIB : ~ In pid (map blk_id LB)).
      { intros Hin. assert (Hpl : In pid (map blk_id LBL)) by (change pid with (blk_id (pid, A, n)); apply in_map; exact HkL).
        clear - NDI Hin Hpl. induction LB as [|k' LB IH]; [destruct Hin|]. cbn [map app] in NDI, Hin.
        apply NoDup_cons_iff in NDI. destruct NDI as [NI ND'].
        destruct Hin as [E|Hin]; [apply NI; rewrite E; apply in_or_app; right; exact Hpl| exact (IH ND' Hin)]. }
      assert (ELB : LB ++ LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove pid (LB ++ LBL)).
      { rewrite (lrem_lb_removeU b _ LBL (pid, A, n) HL0 NDL BM). cbn [blk_id fst].
        symmetry. exact (lb_remove_app_lU pid LB LBL NIB). }
      refine (conj _ (conj (conj HFRM (HBRK' HBRK)) (conj _ _))).
      - split; [exact MI3|]. split; [exact ST3|]. split; [exact AUX3|].
        split; [rewrite ELB; exact RH3|].
        split; [rewrite D4; exact (LibBlkMap.lbl_rel_rem b _ LBL HL0)|].
        split.
        {  
          unfold USpPres.rpres. intros a Ha Hcl Hx. apply AG; [exact Ha|].
          destruct Hcl as [Hc1|[Hc1|(kb & Hkb & Hr)]]; [left; exact Hc1| right; left; exact Hc1|].
          right. right. exists kb. split; [|exact Hr]. apply In_lb_remove_keepU; [exact Hkb|].
          intros E. apply Hx. left. exists b, (pid, A, n). split; [left; reflexivity|]. split; [exact BM|].
          assert (Ek : kb = (pid, A, n))
            by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kb (pid, A, n) NDI0 Hkb
                         ltac:(apply in_or_app; right; exact HkL)); exact E).
          subst kb. cbn [blk_addr blk_size fst snd] in Hr |- *. exact Hr. }
        split.
        {  
          rewrite D1. cbn [ZHooksS.gs_sys ZHooksS.gs_with ZHooksS.gs0].
          eapply SysCellsP.sys_cells_magree; [exact AG| | exact HSYS]. intros a Ha. right. left.
          unfold PLAN_TAB, SYS_END in Ha. split; [clear - Ha; lia|].
          unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
            RMallocRep.RGOT_SSP. clear - Ha; lia. }
        split.
        {  
          rewrite D2. cbn [ZHooksS.gs_errno ZHooksS.gs_with ZHooksS.gs0]. exact ERR3. }
        split.
        {  
          assert (SCH3 : SchedRepSU.sched_repSU m3 d).
          { eapply SchedRepSU.sched_repSU_magree; [exact AG| | exact HSCH]. intros a Ha. right. left.
            unfold SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in Ha. split; [clear - Ha; lia|].
            unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
              RMallocRep.RGOT_SSP. clear - Ha; lia. }
          eapply GzCallConcU.gzc_sched_dstateU; [exact SCH3| rewrite D5; reflexivity| rewrite D3; reflexivity|
                                                rewrite D6; reflexivity]. }
         
        intros k' Hk'.
        pose proof (Permutation_in _ (Permutation_sym (LibBlkMap.lrem_perm b _ LBL _ HL0 BM)) Hk') as Hk''.
        destruct Hk'' as [E|Hk'']; [right| left; exact Hk''].
        subst k'. cbn [blk_addr blk_size fst snd]. intros a Ha.
        exists b, (pid, A, n). split; [left; reflexivity|]. split; [exact BM|]. exact Ha.
      - rewrite D4. rewrite <- LibBlkMap.brem_remove. apply LibBlkMap.NoDup_brem. exact HND.
      - unfold GzCallP.gz_ids_ok in *. destruct HIDS as [HID1 HID2]. rewrite D4. split.
        + rewrite D3. cbn [ZHooksS.gs_tick ZHooksS.gs_with ZHooksS.gs0]. rewrite Forall_forall in *. intros x Hx.
          apply HID1. exact (blk_remove_inclU b _ x Hx).
        + rewrite <- LibBlkMap.brem_remove. apply LibBlkMap.NoDup_brem. exact HID2. }
    split; [| exact I].
     
    unfold GzCloseCalleeS.freed_post.
    split; [exact (free_dexit_eqU d b)|].
    split; [intros x; rewrite D4; exact (lookup_blk_removeU b x _ HND)|].
    split.
    { intros k0 Hk0 Hn.
      destruct (Permutation_in _ (Permutation_sym (LibBlkMap.lrem_perm b _ LBL _ HL0 BM)) Hk0) as [E|H]; [| exact H].
      exfalso. apply (Hn b ltac:(left; reflexivity)). rewrite BM. f_equal. exact E. }
    intros x k0 Hx Hm. rewrite D4.
    rewrite (LibBlkMap.bmap_rem b (DState.d_blocks d) LBL x HND ltac:(intros E; apply Hx; left; symmetry; exact E) HL0).
    exact Hm.
  Qed.
End FreeCalleeU.
