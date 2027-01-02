(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc EquivShared.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP GzStateP GzInHeapS GzLocaleP GzCallP SchedRepS TrampSysStmt GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadFuel GzGetsM GzReadM GzReadRun GzRdSFuel SysState LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsCFrame GzReadSkipW GzReadPW2 GzReadPW2C GzCallConcP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_kit gzgets_siteP_kit2 gzgets_siteP_facts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_factsFrame gzgets_siteP_loop gzgets_siteP_close.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_closePf gzgets_siteP_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_factsRep gzgets_siteP_inv gzgets_siteP_exits gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_agg gzgets_siteP_prefacts gzgets_siteP_nx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCP0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import gzgets_siteP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_walk.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC.
#[local] Abbreviation rhC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC.
#[local] Abbreviation whC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_whinvC.

 
 
 
 
Definition gzt_rdg (g : gzst) : Prop :=
  GzStateS.gz_mode g = GzStateS.GZ_READ ->
  GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
  /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
  /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 ->
      GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).

 
 
 
 
Lemma gzt_im_walk : forall {A} (c : Monad.M PState A) s Q ms,
  evt psegsS (fun ms' => implM psegsS c s Q ms') ms -> implM psegsS c s Q ms.
Proof. intros A c s Q ms H. eapply Monad.implM_evt; [exact H|]. intros ms' X. exact X. Qed.

 
Lemma gzt_io0 : forall {rc : runConstT} (m : mem), sbufs_cellsS m ->
  exists junk, rw_cells psegsS m S_SC_IO [CB (length (@nil Z)) (to_bytes []); CB (32769 - length (@nil Z)) junk].
Proof.
  intros rc m ((io & [[W B] R]) & _). exists io. cbn [length]. rewrite Nat.sub_0_r.
  split; [split|].
  - split; [reflexivity | exact W].
  - exact B.
  - exact R.
Qed.

Section Top.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Local Ltac wzU := unfold MallocRep.wz, KLink.wz in *.

   
  Lemma gzt_minvnl_stk : forall F (d : DS) st (m m' : mem) c LA LBL errv lo hi,
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL errv ->
    munch [(lo, hi)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> ac_lo F <= lo -> hi <= ac_sp F - S_DS_FRAME ->
    stk psegsS m' (ac_lo F) (ac_sp F) ->
    MemInvScNL hp F d st m' c LA LBL errv.
  Proof using Type.
    intros F d st m m' c LA LBL errv lo hi AOK MC MU WM MI' LO HI ST'.
    pose proof MC as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                      & MEMI & ST & AUX & RU).
    assert (WB : PA_fr_lib.wbelow [(lo, hi)] (ac_lo F) (ac_sp F + S_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF, S_DS_FRAME in *; lia| apply Forall_nil]. }
    assert (CEND : ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (unfold zlength in *; lia).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    assert (V' : VAT psegsS m' (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      apply gzgets_siteP_proof.gzs_disjoint.
      apply Forall_cons; [cbn [fst snd]; unfold S_V_OFF, S_DS_FRAME in *; lia| apply Forall_nil]. }
    unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME in *.
    split; [exact V'|]. split; [exact REL|]. split; [exact WF|].
    split. { eapply (PA_fr_lib.arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (PA_fr_lib.scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| reflexivity| exact HP| | exact MU| exact WM| eapply PA_fr_lib.wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split; [exact CB|].
    split. { eapply PA_fr_lib.aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply PA_fr_lib.stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (PA_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite EquivShared.to_bytes_length. lia. }
    split. { eapply (PA_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite EquivShared.to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply PA_fr_lib.wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply PA_fr_lib.stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply PA_fr_lib.prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split. { eapply PA_fr_lib.sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]. }
    split; [eapply PA_fr_lib.sbufs_cellsS_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [| destruct RU as [RU1 RU2]; split; [exact RU1|];
              unfold astr_okS, S_SC_ASTR in RU2 |- *; destruct RU2 as (sa5 & B5 & AO5); exists sa5; split; [| exact AO5];
              eapply rw_cells_transport; [exact B5| exact MU| exact WM|]; eapply PA_fr_lib.wbelow_disjoint; [exact WB|];
              replace (Z.of_nat (cells_size [Cells.CB 40001 sa5])) with 40001 by (vm_compute; reflexivity); lia].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  Hypothesis LRK : LR_KINDS_lawS drC irC rhC whC librep hp.
  Hypothesis LRB : LR_BLKS_lawS librep.

  

  Lemma gzs_entry_li0 : forall (F : actxS) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block)
      (slot : N) (hnv : Z) (g : gzst) (len : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word) (fc : bv 32)
      (AG : DS -> PState -> mem -> list block -> gzst -> Prop),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (wz (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    dinv d -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := DslZlibS.K_GZ; h_p := Some (DslZlibS.ZO_gz g); h_n := hnv |} ->
    0 < len <= 32769 -> ac_lo F + GZGETS_STACK_S <= ac_sp F - S_DS_FRAME -> frm0 fc ->
    GzLocaleP.LOCALE_OK psegsS m (wz RATP) ->
    (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d)) (gz_fd g) <> None ->
       SysState.s_size (DslZlibS.zt_sys (DState.d_t d)) <= GzReadM.GZ_RD_FILE_MAX) ->
    - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d) < 2 ^ 31 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    gz_mode g = GZ_READ -> GzBoundS.gz_bndU g -> (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0) -> gzt_rdg g ->
    munch [(ac_sp F - S_DS_FRAME + -96, ac_sp F - S_DS_FRAME)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
    rw_cells psegsS m' (ac_sp F - S_DS_FRAME + -96) (gzgets_siteP_loop.frame12 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26) ->
    AG d st m' LBL g ->
    gzgets_siteP_loop.LI0 hp F c LA (nthN slot (pws c) 0) len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG m []
      g d st m' LBL fc.
  Proof using LRK LRB.
    intros F d st m m' c LA LBL slot hnv g len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 fc AG
           AOK NL LR DI HS HN LEN STK FC LOC F2 ERRR SWF MR GZBND SZ RDG MU WM MI' FRC AGH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof NL as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & ST & _).
    unfold GZGETS_STACK_S in STK.
     
    assert (HP0 : h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)) by (rewrite HN; reflexivity).
    destruct (LRK _ _ _ _ _ LR) as (_ & HI & _).
    pose proof (HI slot g HS HP0) as HINV.
    destruct (RDG MR) as (RH & WQ & UI & MSG & RWB & CPY & _).
    destruct HINV as (REP & RINV & _).
    pose proof (RINV MR) as RC. unfold GzRepsC.gz_rhinvC in RC. destruct RC as (_ & WQO & _).
    destruct (LRB _ _ _ _ _ LR) as [PERM LREL].
    pose proof (di_ids _ DI) as IDS.
    pose proof IDS as [_ NDI].
    assert (MC : MemInvSc librep hp F d st m c)
      by (apply (proj2 (MemInvSc_NL librep hp F d st m c)); exists LA, LBL; split; [exact NL| exact LR]).
    pose proof (gzgets_siteP_proof.gzs_p_range librep hp LRK LRB F d st m c slot g hnv MC DI HS HN) as [P0 PA].
     
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND0.
    rewrite !map_app in ND0.
    apply GzInHeapS.nodup_app_split in ND0 as [_ ND1]. apply GzInHeapS.nodup_app_split in ND1 as [_ NDB].
    pose proof (GzInHeapS.gz_in_heap_slotS d (ac_lb F ++ LA) LBL slot g HP0 NDI PERM LREL NDB) as INH.
     
    assert (KEEP : forall a, 0 <= a < ATOP -> m' (wa a) = m (wa a)).
    { intros a Ha. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. lia. }
     
    destruct (stk_split psegsS m (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F) ST
                ltac:(unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [STL STH].
    destruct (stk_split psegsS m (ac_lo F) (ac_sp F - S_DS_FRAME + -96) (ac_sp F - S_DS_FRAME) STL
                ltac:(unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [STL0 _].
    assert (STK' : stk psegsS m' (ac_lo F) (ac_sp F)).
    { eapply (gzgets_siteP_proof.gzs_stk_back F m m' (ac_sp F - S_DS_FRAME) _ STL0 STH);
        [unfold ARM_STACK_S, S_DS_FRAME in *; lia| unfold S_DS_FRAME; lia| exact MU| exact WM| exact FRC| reflexivity]. }
    assert (NL' : MemInvScNL hp F d st m' c LA LBL (wz (DslZlibS.zt_errno (d_t d)))).
    { eapply (gzt_minvnl_stk F d st m m' c LA LBL _ (ac_sp F - S_DS_FRAME + -96) (ac_sp F - S_DS_FRAME) AOK NL MU WM MI');
        [unfold ARM_STACK_S, S_DS_FRAME in *; lia| lia| exact STK']. }
    pose proof NL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SB' & _).
     
    assert (LOC' : GzLocaleP.LOCALE_OK psegsS m' (wz RATP)).
    { eapply (gzgets_siteP_factsFrame.locale_keep hp F d st m m' c LA LBL _ (ac_sp F - S_DS_FRAME + -96)
                (ac_sp F - S_DS_FRAME) AOK NL LOC); [| exact MU| exact WM].
      right; right. unfold ARM_STACK_S, S_DS_FRAME in *. split; lia. }
     
    assert (REP' : GzStateP.gzrep psegsS drC irC m' (LibBlkMap.bmap (d_blocks d) LBL) (nthN slot (pws c) 0) g).
    { apply (GzRepsCFrame.gzrepC_agree m m' _ _ _ g REP); [intros b _; reflexivity|].
      intros a [Ha|(b & k & Hb & _ & Hk & Ha)].
      - apply KEEP. lia.
      - apply KEEP. pose proof INH as (_ & INB' & _). destruct (INB' b Hb) as (k' & Hk' & Ink).
        rewrite Hk in Hk'. injection Hk' as <-. rewrite <- app_assoc in Ink.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ink) as (Q1 & _ & _ & Q4 & _). lia. }
    assert (SUM : gz_pos g + gz_skip g + (len - 1 - Z.of_nat (length (@nil Z))) + 2^17
                  <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP).
    { pose proof RH as (_ & _ & _ & HV0 & _). destruct GZBND as [_ SB].
      unfold GzBoundS.gz_sum, GzBoundS.GZ_STEP in *. cbn [length Z.of_nat]. lia. }
    assert (M0K : @nil Z = [] -> forall a, S_SC_IO <= a < S_SC_IO + 32769 -> m' (wa a) = m (wa a)).
    { intros _ a Ha. apply MU. rewrite wa_unsigned by (unfold S_SC_IO in Ha; lia). cbn [outside]. split; [| exact I].
      unfold S_SC_IO in Ha. unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. lia. }
    unfold gzgets_siteP_loop.LI0.
    refine (conj NL' (conj LREL (conj NDI (conj IDS (conj FRC (conj LOC' (conj REP' (conj INH (conj MR
              (conj (conj (conj RH MSG) (conj RWB (conj WQ UI))) (conj CPY (conj (gzgets_siteP_kit2.gzs_rep_lowU _ _ _ _ REP)
              (conj SUM (conj (conj F2 (conj SWF ERRR)) (conj (gzt_io0 m' SB') (conj M0K (conj (Forall_nil _)
              (conj FC (conj WQO (conj SZ AGH)))))))))))))))))))).
  Qed.

  Hypothesis LRF : LR_FRAME_lawS librep.
  Hypothesis LRR : LR_REFILE_GZ_lawS drC irC rhC whC librep.
  Hypothesis LRZ : LR_ZTINV_lawS librep.
   
  Hypothesis LRNZ : LR_HP_NZ_lawS hp.
  Hypothesis LRSOME : LR_HP_SOME_lawS hp.
   
  Variable DF : Z.
  Hypothesis GZF : @GzReadPW2C.gz_fetch_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
    drC irC AddrPS.f_gz_fetch DF.
  Hypothesis DFB : 0 <= DF /\ DF + 96 <= GZGETS_STACK_S.
  Variable DE : Z.
  Hypothesis GZE : forall (F : actxS) (LA : list block),
    @GzOpenS.gz_error_spec_s_stmtD rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      GzCallConcP.gzc_rclient AddrPS.f_gz_error GzCallConcP.gzc_bmap drC irC DE.
  Hypothesis DEB : 0 <= DE /\ DE + 96 <= GZGETS_STACK_S.

  

  Lemma gzs_go : gzgets_siteP_proof.gzs_go_case librep hp.
  Proof using LRK LRB LRF LRR LRZ LRNZ LRSOME GZF DFB GZE DEB.
    unfold gzgets_siteP_proof.gzs_go_case.
    intros F d st m c slot hnv g len io x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
           x29 x30 x31 FR fc.
    cbv zeta. intros AOK MC DI ROOM HS HN BU RU SZ0 RDG IO LEN STK FC LOC F2 ERRR SWF LP MR GO f sf Hf Hsf.
    wzU.
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    apply (gzgets_siteP_closePf.gzs_close librep hp LRF LRK LRR LRZ LRB LRNZ LRSOME F d st m c slot hnv g len io
             x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
             AOK MC DI ROOM HS HN RDG IO LEN STK FC LOC F2 SWF BU RU f sf Hf Hsf LA LBL NL LR).
    set (SPD := ac_sp F - S_DS_FRAME).
    pose proof (gzgets_siteP_proof.gzs_p_range librep hp LRK LRB F d st m c slot g hnv MC DI HS HN) as [P0 PA].
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof NL as (_ & _ & WF & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & ST & _).
    assert (SPR : 2^40 <= SPD < 2^47) by (unfold SPD, S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *; lia).
    assert (SP16 : SPD mod 16 = 0) by (unfold SPD, S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    destruct (stk_split psegsS m (ac_lo F) SPD (ac_sp F) ST ltac:(unfold SPD, S_DS_FRAME, GZGETS_STACK_S in *; lia))
      as [STL STH].
    unfold GZGETS_STACK_S in STK.
    carve_frame 96%nat STL.
     
    assert (LP' : 0 < len < 2^31) by lia.
    assert (HP0 : h_p (nthN slot (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)) by (rewrite HN; reflexivity).
    destruct (LRK _ _ _ _ _ LR) as (_ & HI & _).
    pose proof (HI slot g HS HP0) as HINV.
    destruct (RDG MR) as (RH & _).
    pose proof RH as (_ & _ & _ & H0 & HNX & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
    assert (HV : 0 <= gz_have g < 2^31)
      by (destruct (Z.ltb_spec 0 (gz_have g)) as [Hp|Hp]; [destruct (HNX Hp); lia| lia]).
    pose proof HINV as (REP & _ & _).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & Lp1 & Lp2 & Lp3 & Lp4 & RG & _).
    pose proof RG as (RHv & _ & _ & _ & _ & _ & _ & _ & _ & RAg & _ & _ & _ & _ & _ & _ & _ & _ & REr & _ & _).
    unfold gz_u32, gz_s32 in RHv, RAg, REr.
    assert (CSG : Z.of_nat (cells_size (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 248)
      by (vm_compute; reflexivity).
    assert (HcT : forall m', munch [(SPD + -96, SPD)] m m' -> wmono psegsS m m' ->
                  rw_cells psegsS m' (nthN slot (pws c) 0)
                    (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { intros m' MU WM. eapply rw_cells_transport; [exact Hc| exact MU| exact WM|]. apply gzgets_siteP_proof.gzs_disjoint.
      apply Forall_cons; [cbn [fst snd]; left; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia| apply Forall_nil]. }
    assert (IO0 : bv_unsigned (Z_to_bv 64 S_SC_IO) <> 0) by (rewrite unsigned_lit by (unfold S_SC_IO; lia); unfold S_SC_IO; lia).
     
    apply gzt_im_walk.
    eapply (gzgets_siteP_walk.gzw1_go _ SPD (nthN slot (pws c) 0) len junk m FR fc x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
              x5 x6 x7 x8 x9 (Z_to_bv 64 S_SC_IO) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
      [ exact SP16 | exact SPR | exact MEMI | first [solve [clear - P0 PA AH; lia] | lia] | exact IO0 | exact LP'
      | exact FR0 | ].
    intros m' MU WM MI' FRC.
     
    eapply (gzgets_siteP_walk.gzw2_go _ SPD (nthN slot (pws c) 0) m' FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 S_SC_IO) (Z_to_bv 64 len)
              (Z_to_bv 64 0) (Z_to_bv 64 S_SC_IO) (Z_to_bv 64 len) x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
              x28 x29 x30 x31);
      [ exact MI' | first [solve [clear - P0; lia] | lia] | first [solve [clear - PA AH; lia] | lia]
      | exact (HcT m' MU WM) | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact MR
      | first [solve [clear - REr; lia] | lia] | first [solve [clear - RAg; lia] | lia]
      | first [solve [clear - RHv; lia] | lia] | | ].
    { destruct GO as [E|[E|[E|E]]]; [right; left| left| right; right; left| right; right; right]; exact E. }
    intros a0' a1'. apply evt_done.
     
    assert (LEN0 : 0 < len <= 32769) by lia.
    assert (LEN1 : 1 <= len <= 32769) by lia.
    pose proof (gzs_entry_li0 F d st m m' c LA LBL slot hnv g len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 fc (fun _ _ _ _ _ => True)
                  AOK NL LR DI HS HN LEN0 STK FC LOC F2 ERRR SWF MR BU (SZ0 MR) RDG MU WM MI' FRC I) as LT.
    destruct LT as (NL' & LBR' & _ & IDS' & _ & _ & REP' & INH' & _).
    pose proof (gzgets_siteP_agg.gzs_AG_init hp F c LA (nthN slot (pws c) 0) d st m LBL g AOK m' fc NL' LBR' IDS' FC REP' INH'
                  MR MU WM) as AG0.
    pose (AG := gzgets_siteP_agg.gzs_AG hp F c LA (nthN slot (pws c) 0) d st m LBL g).
    pose (POST := gzgets_siteP_close.QNL F d st m c LA LBL (nthN slot (pws c) 0) g len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
    pose proof (gzs_entry_li0 F d st m m' c LA LBL slot hnv g len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 fc AG
                  AOK NL LR DI HS HN LEN0 STK FC LOC F2 ERRR SWF MR BU (SZ0 MR) RDG MU WM MI' FRC AG0) as LIZ.
     
    pose proof (gzgets_siteP_agg.gzs_AG_io hp F c LA (nthN slot (pws c) 0) d st m LBL g AOK
                  (gzgets_siteP_factsFrame.io_minv hp) (gzgets_siteP_factsFrame.io_rep hp)) as AGIO.
    pose proof (gzgets_siteP_agg.gzs_AG_state hp F c LA (nthN slot (pws c) 0) d st m LBL g AOK
                  (gzgets_siteP_factsFrame.state_minv hp)) as AGST.
    pose proof (gzgets_siteP_agg.gzs_AG_fetch hp F c LA (nthN slot (pws c) 0) d st m LBL g AOK len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 m) as AGFE.
    pose proof (gzgets_siteP_agg.gzs_AGC hp F c LA (nthN slot (pws c) 0) d st m LBL g) as AGCC.
    pose proof (gzgets_siteP_agg.gzs_AG_err hp F c LA (nthN slot (pws c) 0) d st m LBL g AOK len x1 x8 x9 x18 x19 x20 x21 x22
                  x23 x24 x25 x26 m) as AGER.
     
    pose proof (gzgets_siteP_exits.gzs_ex_some hp F c LA (nthN slot (pws c) 0) len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 d st m LBL g AG
                  AOK LEN1 AGIO AGCC) as EXS.
    pose proof (gzgets_siteP_exits.gzs_ex_null hp F c LA (nthN slot (pws c) 0) len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 d st m LBL g AG
                  LEN1 AGCC) as EXN.
     
    pose proof (vw_alloc_n _ WF) as WA. pose proof ROOM as (_ & RM & _). unfold ARM_TICKS_MAX in RM.
    assert (TMAXR : 0 <= d_alloc_n d + 8 /\ d_alloc_n d + 8 + 8 < 2^31) by lia.
    assert (PRp : 0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 248 <= ATOP) by (split; assumption).
    pose proof DFB as [DF0 DF1]. pose proof DEB as [DE0 DE1]. unfold GZGETS_STACK_S in DF1, DE1.
    assert (DFE : ac_lo F + DF <= ac_sp F - S_DS_FRAME + -96)
      by (clear - STK DF1; try unfold SPD in *; try unfold GZGETS_STACK_S in *; lia).
    assert (DER : ac_lo F + DE <= ac_sp F - S_DS_FRAME + -96)
      by (clear - STK DE1; try unfold SPD in *; try unfold GZGETS_STACK_S in *; lia).
     
    assert (LOOPH : 2 <= len -> forall fuel,
              gzgets_siteP_loop.LOOPS hp F c LA (nthN slot (pws c) 0) len f x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (d_alloc_n d + 8) POST AG m fuel).
    { intros L2 fuel. assert (L2' : 2 <= len <= 32769) by lia.
      exact (gzgets_siteP_loop.gzs_loop hp DF GZF DF0 F c LA (nthN slot (pws c) 0) len f x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (d_alloc_n d + 8) POST AG m
               gzgets_siteP_factsRep.eol_find AOK L2' PRp EXS EXN
               (gzgets_siteP_inv.li_cc hp F c LA (nthN slot (pws c) 0) len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG m gzgets_siteP_factsRep.consume_rep
                  gzgets_siteP_factsRep.out_bytes AOK L2' PRp AGIO AGST)
               (gzgets_siteP_inv.li_rd hp F c LA (nthN slot (pws c) 0) len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG m gzgets_siteP_factsRep.out_bytes L2' PRp)
               TMAXR Hf DFE
               (gzgets_siteP_inv.fk_h hp F c LA (nthN slot (pws c) 0) len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG m)
               (gzgets_siteP_inv.li_fetch hp F c LA (nthN slot (pws c) 0) len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG m L2' PRp AGFE)
               (gzgets_siteP_inv.li_past hp F c LA (nthN slot (pws c) 0) len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG m AOK L2' PRp AGST)
               fuel). }
     
    assert (EAg : GzEAKeepLoad.gz_ea g)
      by exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (RDG MR))))))).
     
    exact (gzgets_siteP_prefix.gzs_prefix hp DF GZF DF0 DE GZE DE0 F c LA (nthN slot (pws c) 0) len f sf x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             (d_alloc_n d + 8) POST AG m GzEAKeepLoad.gz_ea (gzgets_siteP_factsFrame.state_minv hp)
             (gzgets_siteP_factsFrame.locale_keep hp) gzgets_siteP_prefacts.skiphave_rep gzgets_siteP_prefacts.eofres_rep
             (gzgets_siteP_prefacts.fetch_ps f) AOK LEN1 PRp Hf TMAXR DFE DER AGFE AGST AGER EXS EXN LOOPH
             (gzgets_siteP_nx.nx_skip f) gzgets_siteP_prefacts.ea_err_body
             (gzgets_siteP_prefacts.msg_pre hp F c LA (nthN slot (pws c) 0) len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG m)
             g d st m' LBL fc FR x1 x5 x6 x7 a0' a1' (Z_to_bv 64 len) x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26
             x28 x29 x30 x31 LIZ ltac:(lia) EAg Hsf GO).
  Qed.
End Top.

 
 
 


Definition gzgets_siteP_stmt_given {rc : runConstT} : Prop :=
  forall DF : Z,
    @GzReadPW2C.gz_fetch_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
      drC irC AddrPS.f_gz_fetch DF ->
    0 <= DF /\ DF + 96 <= GZGETS_STACK_S ->
  forall DE : Z,
    (forall (F : actxS) (LA : list block),
       @GzOpenS.gz_error_spec_s_stmtD rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
         GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
         GzCallConcP.gzc_rauxv_ok (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
         GzCallConcP.gzc_rclient AddrPS.f_gz_error GzCallConcP.gzc_bmap drC irC DE) ->
    0 <= DE /\ DE + 96 <= GZGETS_STACK_S ->
    gzgets_siteP_stmt.

Theorem gzgets_siteP_proof_given {rc : runConstT} : gzgets_siteP_stmt_given.
Proof.
  intros DF GZF DFB DE GZE DEB librep hp LRF LRK NZ SOME LRR LRZ LRB.
  apply (gzgets_siteP_proof.gzs_body_of_go librep hp LRF LRK LRB).
  exact (gzs_go librep hp LRK LRB LRF LRR LRZ NZ SOME DF GZF DFB DE GZE DEB).
Qed.
