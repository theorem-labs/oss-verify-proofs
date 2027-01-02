(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Exec RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzPathS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS ZliftSKitP ZliftReplayZF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzErrorWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzRepsCFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzStateRebuildCU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocTree RMallocE SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampMallocSiteSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStrKeptRoP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRheapLawsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzErrorCaseSU GzErrorCaseCSU GzErrorCaseDSU GzErrorCaseOkSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation EA := (errno_addr (Z_to_bv 64 RMallocRep.RATP)) (only parsing).
Local Notation PB := DUSImg.PAEF_BLOCK (only parsing).

Ltac znat_in3 H := repeat match type of H with context [Z.of_nat ?k] =>
  let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v in H end.

Definition ge_g1B (d : DS) (b : N) : ZHooksS.zgS :=
  ZHooksS.gs_with (ZHooksS.gs0 d) (DslBytes.m32 (DState.d_alloc_n d + 1)) (DslZlibS.zt_sys (DState.d_t d)) 12
    [ZHooksD.ZD (DState.d_alloc_n d); ZHooksD.ZF b].

Lemma ge_logB : forall (d : DS) b, rev (ZHooksS.gs_log (ge_g1B d b)) = [ZHooksD.ZF b; ZHooksD.ZD (DState.d_alloc_n d)].
Proof. intros d b. reflexivity. Qed.

Lemma ge_dB_blocks : forall (d : DS) b bl, DState.d_blocks (ZliftSKitP.zexit (ge_g1B d b) (DState.sd_blocks d bl)) = bl.
Proof. intros d b bl. destruct d. reflexivity. Qed.
Lemma ge_dB_sys : forall (d : DS) b bl,
  DslZlibS.zt_sys (DState.d_t (ZliftSKitP.zexit (ge_g1B d b) (DState.sd_blocks d bl))) = DslZlibS.zt_sys (DState.d_t d).
Proof. intros d b bl. destruct d. destruct d_t. reflexivity. Qed.
Lemma ge_dB_errno : forall (d : DS) b bl,
  DslZlibS.zt_errno (DState.d_t (ZliftSKitP.zexit (ge_g1B d b) (DState.sd_blocks d bl))) = 12.
Proof. intros d b bl. destruct d. destruct d_t. reflexivity. Qed.
Lemma ge_dB_alloc : forall (d : DS) b bl,
  DState.d_alloc_n (ZliftSKitP.zexit (ge_g1B d b) (DState.sd_blocks d bl)) = DslBytes.m32 (DState.d_alloc_n d + 1).
Proof. intros d b bl. destruct d. reflexivity. Qed.
Lemma ge_dB_sched : forall (d : DS) b bl,
  DState.d_sched32 (ZliftSKitP.zexit (ge_g1B d b) (DState.sd_blocks d bl)) = DState.d_sched32 d
  /\ DState.d_cfg (ZliftSKitP.zexit (ge_g1B d b) (DState.sd_blocks d bl)) = DState.d_cfg d.
Proof. intros d b bl. destruct d. split; reflexivity. Qed.

Lemma gzerr_run_CoomB : forall garb g err s (d : DS) b,
  gz_msg_freed g = Some b -> err <> Z_MEM_ERROR ->
  DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = true ->
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err (Some s) (ZHooksS.gs0 d)
  = Prog.MRet (gz_error_m g err (Some s) None, ge_g1B d b).
Proof.
  intros garb g err s d b HF Hne AB. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. rewrite HF.
  unfold ZIface.sbind, ZIface.sret. cbn [ZHooksS.hooksS ZHooksS.gh_free ZHooksS.gh_malloc]. unfold ZHooksS.tramp_free.
  cbn [Prog.mbind fst snd].
  destruct (Z.eqb_spec err Z_MEM_ERROR) as [E|_]; [contradiction|].
  unfold ZHooksS.tramp_alloc.
  cbn [ZHooksS.gs_with ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno
       ZHooksS.gs_log].
  rewrite AB. reflexivity.
Qed.

Lemma gzerr_CoomB_implM : forall (g : gzst) err s (d : DS) st (Q : gzst * DS -> PState -> machine_state -> Prop) ms b pid n,
  gz_msg_freed g = Some b -> err <> Z_MEM_ERROR ->
  DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = true ->
  ZHooksD.blk_lookup b (DState.d_blocks d) = Some (pid, n) ->
  implM psegsUS (raw_free pid) st
    (fun _ s1 ms1 =>
       implM psegsUS (bindD (ZHooksD.replayD raw_malloc raw_free [ZHooksD.ZD (DState.d_alloc_n d)])
                       (fun _ => bindD (modifyD (ZliftSKitP.zexit (ge_g1B d b)))
                                   (fun _ => retD (gz_error_m g err (Some s) None)))
                       (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) s1 Q ms1) ms ->
  implM psegsUS (GzOpenS.gz_error_z g err (Some s) d) st Q ms.
Proof.
  intros g err s d st Q ms b pid n HF Hne AB Hlk HFR. unfold GzOpenS.gz_error_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g err (Some s)) d (gz_error_m g err (Some s) None) (ge_g1B d b) st Q ms
                  (gzerr_run_CoomB ZHooksD.G0 g err s d b HF Hne AB))).
  first [rewrite ge_logB| idtac].
  apply (ZliftReplayZF.zliftS_replay_ZF raw_malloc raw_free psegsUS b [ZHooksD.ZD (DState.d_alloc_n d)] _ _ d pid n st Q ms
           Hlk).
  apply ZcLift.implMD_assoc_l. apply ge_implMD_liftP_bind.
  eapply implM_mono; [exact HFR|]. intros [] s1 ms1 H1. cbv beta in H1 |- *.
  apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. exact H1.
Qed.

Lemma gzerr_m_CoomB : forall g err s, err <> Z_MEM_ERROR ->
  gz_error_m g err (Some s) None = gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g).
Proof.
  intros g err s Hne. unfold gz_error_m. destruct (Z.eqb_spec err Z_MEM_ERROR) as [E|_]; [contradiction| reflexivity].
Qed.

Lemma ge_o37 : forall SPw p a, ~ (p + 128 <= a < p + 136) -> ~ (p + 120 <= a < p + 124) ->
  ~ (SPw - 48 - 16 <= a < SPw - 48) -> ~ (PB + 8 <= a < PB + 12) -> ~ (EA <= a < EA + 4) ->
  outside [(p + 128, p + 136); (p + 120, p + 124); (SPw - 48 - 16, SPw - 48); (PB + 8, PB + 12); (EA, EA + 4);
           (p + 128, p + 136); (p + 120, p + 124)] a.
Proof. intros. cbn [outside]. tauto. Qed.

Section CaseOomB.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation L0 d LBL := (LibBlkMap.bmap (DState.d_blocks d) LBL).
  Hypothesis STRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis HFREE : @RMallocE.rfree_stmt_e rc.

  Lemma gzerr_caseD_oomB :
    forall (D : Z), 8240 <= D ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (s : list Z) (lo B : Z) (str_out : Z -> Z -> Prop) (b : N) (sm : list Z),
      gz_msg g = GzMsg b sm -> err <> Z_MEM_ERROR ->
      DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = true ->
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
      (GzCallP.cstr_at psegsUS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
       /\ exists slack : list byte, GzOpenS.msg_slack psegsUS m (bv_unsigned a2) s slack
            /\ GzStrKeptRoP.gz_str_kept_ro psegsUS AddrUS.d_fabsent SchedRepSU.sched_fpSU RMalloc_iface.rclient_addr
                 (LB ++ LBL) sp tp (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ GzOpenS.msg_avoids_x (L0 d LBL) p g (bv_unsigned a2)
                 (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47) ->
      GzPathS.gz_path_ok g ->
      gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (L0 d LBL) p g ->
      gz_in_heap (L0 d LBL) g LBL ->
      @GzOpenS.cpre rc psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtSU.prelro_cells0
        D GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GzOpenS.gz_error_z g err (Some s) d) st
        (GzOpenS.gz_error_postD psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel
           (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU RMallocTree.rauxv_ok LibBlkMap.bmap
           GzRepsC.gz_defrepC GzRepsC.gz_infrepC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (L0 d LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
  Proof.
    intros D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err s lo B str_out b sm Em Hne AB Ha0 Hal Ha1 Herr
           (HCS & HQ0 & HS40 & slack & HMS & HKR & HAV & _) HPO Hrep Hheap Hpre.
    apply gz_error_postD_of_C.

    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hcl & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof Hrest as (Hpb & Hpc & Hmsgok & Hbuf & Hstok).
    unfold msg_ok in Hmsgok. rewrite Em in Hmsgok. destruct Hmsgok as (Hne0 & (k & Hk & HkA & HkN) & Hmc).
    clear Hbuf Hstok Hmc HkN.
    assert (HPB : Forall (fun c => 0 < c < 256) (gz_path g)) by (clear - HRG; unfold gz_ranges, gz_bytes_ok in HRG; tauto).
    assert (ERg : gz_s32 (gz_err g)) by (clear - HRG; unfold gz_ranges in HRG; tauto).
    unfold gz_s32 in ERg.
    assert (PK : ge_pack ((gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
                          /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
                          /\ length pad1 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat))
      by exact (conj Hbf (conj Hmd (conj L1 (conj L3 L4)))).
    clear Hbf Hmd L1 L3 L4.
    assert (HF : gz_msg_freed g = Some b).
    { unfold gz_msg_freed. rewrite Em. destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR); [contradiction| reflexivity]. }
    pose proof Hheap as (HNDB & HIN & HINJ).
    destruct HS as (kS & HL1 & HA1 & HN1).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1' & HL2 & HkS).
    rewrite HL1 in HL2. injection HL2 as <-.
    destruct Hpb as (kp & HLp & HAp & HNp).
    assert (Hpg : In (gz_path_blk g) (gz_blks g)) by (cbn [gz_blks app]; right; left; reflexivity).
    destruct (HIN (gz_path_blk g) Hpg) as (kp1 & HLp1 & HIp).
    rewrite HLp in HLp1. injection HLp1 as <-.
    pose proof (Hap (gz_path_blk g) kp ltac:(unfold gz_owned; cbn [gz_blks app tl]; left; reflexivity) HLp) as HPA.
    assert (Hbo : In b (gz_owned g)) by exact (in_owned_msg g b sm Em).
    assert (Hbg : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Hbo).
    pose proof (Hap b k Hbo Hk) as HAPk.
    assert (Hpbn : gz_path_blk g <> b).
    { intros E. pose proof HNDB as ND. apply NoDup_ListNoDup in ND. unfold gz_blks in ND. rewrite Em in ND.
      cbn [app] in ND. rewrite app_assoc in ND. apply (nodup_drop_mid _ _ _ _ _ ND). left. exact E. }
    destruct (gz_cells_parts m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hcl)
      as (_ & CE & _ & CM & _).
    pose proof (rw_cells_bytes_at psegsUS m pa _ Hpc) as BP0. cbn [cells_bytes cbytes] in BP0. rewrite app_nil_r in BP0.
    assert (BP0' : bytes_at psegsUS m pa (zbytes (gz_path g) ++ [Z_to_bv 8 0])).
    { unfold zbytes in BP0 |- *. rewrite map_app in BP0. exact BP0. }
    clear BP0.
    assert (HSB : Forall (fun c => 0 < c < 256) s) by (destruct HCS as (_ & HSB & _); exact HSB).
    ge_hide Hrep. ge_hide Hheap. ge_hide Hrest. ge_hide Hcl. ge_hide HIN. ge_hide HINJ. ge_hide HNDB. ge_hide Hap.
    ge_hide L2. ge_hide HRG. ge_hide HKR. ge_hide HCS. ge_hide HMS. ge_hide HAV.

    unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in Hpre.
    destruct Hpre as ((HR & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK) & (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG
                       & HIDS)).
    subst tp.
    unfold GzOpenS.GZERROR_TICKS in HANT.
    clear HPRE HLOC HRA HSP16 HTP.

    pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ HL0 Hk) as Hlk.
    apply (gzerr_CoomB_implM g err s d st _ _ b (blk_id k) (blk_size k) HF Hne AB Hlk).
    rewrite (gzerr_m_CoomB g err s Hne).

    pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as HkL.
    assert (HK0 : In kS (LB ++ LBL)) by (apply in_or_app; right; exact HkS).
    assert (HkLB : In k (LB ++ LBL)) by (apply in_or_app; right; exact HkL).
    assert (HKp : In kp (LB ++ LBL)) by (apply in_or_app; right; exact HIp).
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m kS HR HK0) as (B0 & B1 & B2).
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR HkLB) as (K0 & K1 & K2).
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m kp HR HKp) as (Bp0 & Bp1 & Bp2).
    pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m kS HR HK0) as BP.
    pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m k HR HkLB) as KP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (P0 : 0 < p) by (clear - BP HA1; lia).
    assert (PB : p + 248 <= ATOP) by (clear - B2 HA1 HN1; lia).
    assert (PB64 : p + 248 <= 2^64) by (clear - PB AH; lia).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR) as NDI.
    assert (Hid : blk_id kS <> blk_id k).
    { intros E. assert (Ek : kS = k)
        by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kS k NDI HK0 HkLB); exact E).
      subst kS. clear - HAPk HA1 HN1. lia. }
    assert (Hbs0 : b <> gz_self g).
    { intros E. rewrite E in Hk. rewrite HL1 in Hk. injection Hk as <-. exact (Hid eq_refl). }
    assert (Hidp : blk_id kp <> blk_id k).
    { intros E. apply Hpbn. exact (HINJ (gz_path_blk g) b kp k Hpg Hbg HLp Hk E). }
    pose proof (GzCallConcU.gzc_rheap_disjU st (LB ++ LBL) m kp k HR HKp HkLB Hidp) as DKp.
    assert (HBLW : forall k', In k' (LB ++ LBL) -> blk_addr k' + blk_size k' <= ATOP)
      by (intros k' Hk'; exact (proj2 (proj2 (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k' HR Hk')))).
    assert (HPX : forall x, p <= x < p + 248 ->
              ~ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) x).
    { intros x Hx. apply (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m x HR). exists kS.
      split; [exact HK0| clear - Hx HA1 HN1; lia]. }
    assert (HKX : forall x, blk_addr k <= x < blk_addr k + blk_size k ->
              ~ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) x).
    { intros x Hx. apply (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m x HR). exists k. split; [exact HkLB| exact Hx]. }
    pose proof (bv_unsigned_in_range 64 a2) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64) with (2^64) in Rq.
    set (q := bv_unsigned a2) in *.
    set (SPw := bv_unsigned sp) in *.
    assert (LO : lo <= SPw - 8240) by (clear - HLOD HD; lia).
    assert (SPHI : SPw <= 2^47) by (clear - HSPB HB47; lia).
    assert (USP : bv_unsigned (wz (SPw + -48)) = SPw - 48)
      by (rewrite unsigned_lit by (clear - SPHI LO HATL AL; lia); clear; lia).
    assert (Esp : wz SPw = sp) by (unfold SPw; apply Z_to_bv_bv_unsigned).
    assert (Ea0 : wz p = a0) by (rewrite <- Ha0; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : wz err = a1) by (rewrite <- Ha1; apply ge_wz_signed).
    assert (Ea2 : wz q = a2) by (unfold q; apply Z_to_bv_bv_unsigned).
    assert (ER : -2^31 <= err < 2^31) by (unfold gz_s32 in Herr; lia).
    assert (Hne' : err <> -4) by exact Hne.
    assert (HPL : Z.of_nat (length (gz_path g)) <= 65535)
      by (clear - HPO; unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HPO; lia).
    rewrite <- Ea0, <- Ea1, <- Ea2.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    match goal with |- evt _ ?P _ => set (PP := P) end.
    rewrite <- Esp.

    assert (CM0 : rw_cells psegsUS m (p + 128) [C8 (wz (blk_addr k))]) by (rewrite HkA; exact CM).
    assert (KR : 0 < blk_addr k < 2^64) by (clear - KP K1 K2 AH; lia).
    assert (LO48 : lo <= SPw - 48) by (clear - LO; lia).
    assert (SEP1 : p + 248 <= SPw - 48 \/ SPw <= p) by (left; clear - PB HATL LO48; lia).
    apply (ge_pro_free PP p err q (blk_addr k) (gz_err g) SPw lo m F fc ra gp (wz RMallocRep.RATP) t0 t1 t2 s0 s1 a3 a4
             a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 P0 PB64 (proj2 Hal) KR ERg Hne0 HMI HSTK LO48 SEP1 CM0 CE).
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    apply ge_jal_free. apply evt_done. unfold PP.
    assert (AGM1 : forall x : word, ~ (SPw + -48 <= bv_unsigned x < SPw) -> m1 x = m x).
    { intros x Hx. apply MU1. cbn [outside]. split; [exact Hx| exact I]. }

    eapply implM_mono.
    { apply (HFREE (wz GZE_48) (wz (SPw + -48)) gp (wz RMallocRep.RATP) t0 t1 t2 (wz q) (wz p) (wz (blk_addr k)) (wz err)
               (wz (gz_err g)) (wz (-4)) a4 a5 a6 a7 (wz err) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st
               (LB ++ LBL) (blk_id k) (blk_addr k) (blk_size k) lo B
               (wz (DslZlibS.zt_errno (DState.d_t d)))).
      - eapply (GzCallConcU.gzc_rheap_frameU st (LB ++ LBL) m m1 HR WM1). intros x Hx. apply AGM1.
        clear - Hx HATL LO; lia.
      - destruct k as [[pid A] n]. exact HkLB.
      - eapply (GzCallConcU.gzc_rauxv_frameU m m1 B HAUX WM1). intros x [Hx|Hx]; apply AGM1; clear - Hx HATL LO HSPB; lia.
      - rewrite USP. clear - HSPB; lia.
      - rewrite USP. replace (SPw - 48) with (SPw + -48) by (clear; lia). exact ST1.
      - exact HATL.
      - rewrite USP. unfold RMalloc_iface.RFREE_STACK. clear - LO; lia.
      - eapply rw_cells_transport; [exact HERR| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add].
        znat. split; [clear - HSEP1 HD; lia| exact I].
      - exact MI1.
      - reflexivity.
      - reflexivity. }
    intros [] s1' ms1 [HPOST HBRK']. cbv beta.
    destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & Ems
                       & MI3 & ST3 & ERR3 & AUX3 & PRES & _ & _ & RH3).
    subst ms1. rewrite USP in ST3.
    assert (AG : DrvAgree.magree psegsUS (RMalloc_iface.rclient_addr (lb_remove (blk_id k) (LB ++ LBL)) (SPw - 48)) m1 m3)
      by (rewrite <- USP; exact PRES).
    clear PRES.
    assert (HkS' : In kS (lb_remove (blk_id k) (LB ++ LBL))) by (apply ge_In_lb_remove_keep; [exact HK0| exact Hid]).
    assert (HKp' : In kp (lb_remove (blk_id k) (LB ++ LBL))) by (apply ge_In_lb_remove_keep; [exact HKp| exact Hidp]).
    assert (FR3 : rw_cells psegsUS m3 (SPw + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply DrvAgree.rw_cells_magree; [exact AG| exact FR1|]. cbn [cells_size csize Nat.add]. znat.
      intros a Ha. left. clear - Ha; lia. }
    assert (Hc1 : rw_cells psegsUS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { eapply rw_cells_transport; [exact Hcl| exact MU1| exact WM1|].
      pose proof (rw_cells_bound psegsUS _ _ _ Hcl) as [_ Bc]. cbn [gz_cells cells_size csize c4 c8] in Bc |- *.
      cbn [disjoint_from]. split; [clear - Bc PB HATL LO48; lia| exact I]. }
    assert (Hc3 : rw_cells psegsUS m3 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { eapply DrvAgree.rw_cells_magree; [exact AG| exact Hc1|]. cbn [gz_cells cells_size csize c4 c8].
      intros a Ha. right. right. exists kS. split; [exact HkS'| clear - Ha HA1 HN1; lia]. }
    destruct (gz_cells_parts m3 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hc3)
      as (_ & CE3 & _ & CM3 & _).
    pose proof (ge_cells_pa m3 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc3) as CP3.
    ge_hide Hc1. ge_hide Hc3.
    rewrite <- HkA in CM3.

    rewrite ge_ret_3c.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    match goal with |- evt _ ?P _ => set (PP2 := P) end.
    apply ge_afree.
    apply (ge_clr PP2 p (wz (blk_addr k)) m3); [exact P0| exact PB64| exact MI3| exact CM3|].
    intros m3a MUa WMa MIa CMa.
    assert (CE3a : rw_cells psegsUS m3a (p + 120) [c4 (gz_err g)]).
    { eapply rw_cells_transport; [exact CE3| exact MUa| exact WMa|]. cbn [disjoint_from cells_size csize c4 Nat.add]. znat.
      split; [clear - P0; lia| exact I]. }
    assert (CP3a : rw_cells psegsUS m3a (p + 32) [c8 pa]).
    { eapply rw_cells_transport; [exact CP3| exact MUa| exact WMa|]. cbn [disjoint_from cells_size csize c8 Nat.add]. znat.
      split; [clear - P0; lia| exact I]. }

    apply (ge_set_go PP2 p err q pa (wz (gz_err g)) m3a); [exact P0| exact PB64| exact ER| exact Hne'|
       clear - HQ0 Rq; lia| clear - Bp0 Bp1 Bp2 HAp AH; lia| exact MIa| exact CE3a| exact CP3a|].
    intros m3b MUb WMb MIb CEb.
    pose proof (ge_munch_cat _ _ _ _ _ MUa MUb) as MUab. cbn [app] in MUab.
    pose proof (wmono_trans psegsUS _ _ _ WMa WMb) as WMab.
    assert (CMb : rw_cells psegsUS m3b (p + 128) [C8 (wz 0)]).
    { eapply rw_cells_transport; [exact CMa| exact MUb| exact WMb|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
      split; [clear - P0; lia| exact I]. }

    assert (MAG : DrvAgree.magree psegsUS
                    (fun a => RMalloc_iface.rclient_addr (LB ++ LBL) SPw a
                              /\ ~ (blk_addr k <= a < blk_addr k + blk_size k)
                              /\ ~ (p + 120 <= a < p + 124) /\ ~ (p + 128 <= a < p + 136)) m m3b).
    { intros a Ha (Hc & Hnk & H1 & H2).
      assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; exact Ha).
      assert (NF : ~ (SPw - 48 <= a < SPw)).
      { intros Hw. destruct Hc as [Hc|[(Hc & _)|(kc & Hkc & Hrc)]]; [clear - Hc Hw; lia| clear - Hc Hw LO HATL AL; lia|].
        pose proof (HBLW kc Hkc) as HBc. clear - Hrc Hw HBc LO HATL; lia. }
      assert (Hc' : RMalloc_iface.rclient_addr (lb_remove (blk_id k) (LB ++ LBL)) (SPw - 48) a).
      { destruct Hc as [Hc|[Hc|(kc & Hkc & Hrc)]]; [left; clear - Hc; lia| right; left; exact Hc|].
        right. right. exists kc. split; [|exact Hrc]. apply ge_In_lb_remove_keep; [exact Hkc|].
        intros E. apply Hnk.
        assert (Ek : kc = k) by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kc k NDI Hkc HkLB); exact E).
        subst kc. exact Hrc. }
      destruct (AG a Ha Hc') as [E31 W31].
      assert (E1 : m1 (wa a) = m (wa a)) by (apply AGM1; rewrite EW; clear - NF; lia).
      split.
      - rewrite (MUab (wa a)) by (rewrite EW; apply ge_o6; [exact H2| exact H1]). rewrite E31. exact E1.
      - intros Hv. apply WMab. apply W31. apply WM1. exact Hv. }

    assert (RH3b : RMalloc_iface.RHEAP s1' (lb_remove (blk_id k) (LB ++ LBL)) m3b).
    { apply (GzCallConcU.gzc_rheap_hstoreU s1' _ m3 m3b RH3 WMab). intros x Hx Hn. apply MUab.
      apply ge_o6; intros Hw; apply Hn; exists kS; (split; [exact HkS'| clear - Hw HA1 HN1; lia]). }
    assert (AUX3b : RMallocTree.rauxv_ok m3b B).
    { apply (GzCallConcU.gzc_rauxv_hstoreU s1' _ m3 m3b B AUX3 RH3 WMab).
      intros x [(Hx & Hn)|Hx]; apply MUab; apply ge_o6.
      - intros Hw. apply Hn. exists kS. split; [exact HkS'| clear - Hw HA1 HN1; lia].
      - intros Hw. apply Hn. exists kS. split; [exact HkS'| clear - Hw HA1 HN1; lia].
      - clear - Hx HSPB PB HATL LO; lia.
      - clear - Hx HSPB PB HATL LO; lia. }

    assert (BP3 : bytes_at psegsUS m3b pa (zbytes (gz_path g) ++ [Z_to_bv 8 0])).
    { apply (ge_bytes_agree_pw m m3b pa _ BP0').
      intros a Ha. rewrite length_app, length_map in Ha. cbn [length] in Ha.
      assert (Hin : blk_addr kp <= a < blk_addr kp + blk_size kp) by (clear - Ha HAp HNp; lia).
      refine (proj1 (MAG a ltac:(clear - Hin Bp0 Bp1 Bp2 AH; lia) _)).
      split; [right; right; exists kp; split; [exact HKp| exact Hin]|].
      split; [clear - Hin DKp; lia|].
      split; clear - Hin HPA; lia. }
    assert (STRP : GzLocaleP.STRSLACK_OK psegsUS m3b pa (zbytes (gz_path g))).
    { first [ exact (@GzRheapLawsU.gz_rheap_slack_U rc s1' _ m3b kp pa (zbytes (gz_path g)) RH3b HKp' BP3
                       ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia))
            | exact (GzRheapLawsU.gz_rheap_slack_U s1' _ m3b kp pa (zbytes (gz_path g)) RH3b HKp' BP3
                       ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia)) ]. }
    destruct STRP as (slp & BSP & SLP).
    apply ge_jal58.
    eapply evt_cut.
    { refine (STRLEN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m3b (zbytes (gz_path g)) slp
                _ _ _ MIb).
      - rewrite unsigned_lit by (clear - Bp0 Bp1 Bp2 HAp AH; lia). exact BSP.
      - exact (ge_zbytes_nonul _ HPB).
      - rewrite unsigned_lit by (clear - Bp0 Bp1 Bp2 HAp AH; lia). exact SLP. }
    intros ms1 (v0 & v1 & v2 & vb1 & vb2 & vb3 & vb4 & vb5 & vb6 & vb7 & v3 & v4 & v5 & v6 & m4 & E4 & MU4 & WM4 & MI4 & _).
    subst ms1. rewrite ge_ret_5c.

    apply ge_s1. apply ge_jal64.
    assert (BSM : bytes_at psegsUS m q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { destruct HCS as (BS0 & _ & _). destruct HMS as (BS1 & _).
      replace (zbytes s ++ Z_to_bv 8 0 :: slack) with ((zbytes s ++ [Z_to_bv 8 0]) ++ slack)
        by (rewrite <- app_assoc; reflexivity).
      apply bytes_at_app. split.
      - replace (zbytes s ++ [Z_to_bv 8 0]) with (zbytes (s ++ [0])) by (unfold zbytes; rewrite map_app; reflexivity).
        exact BS0.
      - rewrite length_app. unfold zbytes. rewrite length_map. cbn [length].
        replace (q + Z.of_nat (length s + 1)) with (q + Z.of_nat (length s) + 1) by (clear; lia). exact BS1. }
    assert (PR3b : USpPres.rpres (LB ++ LBL) SPw
                     (fun x => GzOpenS.gz_error_x (L0 d LBL) p g x
                               \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) x) m m3b).
    { intros a Ha Hc HX. apply (MAG a Ha). split; [exact Hc|].
      split.
      { intros Hw. apply HX. left. unfold GzOpenS.gz_error_x. right. right. exists b. split; [exact HF|].
        exists b, k. split; [left; reflexivity|]. split; [exact Hk| exact Hw]. }
      split; [intros Hw; apply HX; left; left; exact Hw|].
      intros Hw; apply HX; left; right; left; exact Hw. }
    assert (BSM3 : bytes_at psegsUS m3b q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { refine (GzStrKeptRoP.gz_str_kept_ro_bytes psegsUS AddrUS.d_fabsent USpPres.rpres SchedRepSU.sched_fpSU
                RMalloc_iface.rclient_addr GzCallConcU.gzc_rpres_clientU (LB ++ LBL) sp (wz RMallocRep.RATP) q
                (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) (GzOpenS.gz_error_x (L0 d LBL) p g) m m3b _ HKR _ HAV
                PR3b HMI MIb BSM).
      unfold zbytes. rewrite length_app, length_map. cbn [length]. clear; lia. }
    assert (BSM4 : bytes_at psegsUS m4 q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { apply (ge_bytes_agree_munch _ m3b m4 q _ BSM3 MU4). intros a _. exact I. }
    eapply evt_cut.
    { refine (STRLEN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m4 (zbytes s) slack _ _ _ MI4).
      - rewrite unsigned_lit by (clear - Rq; lia). exact BSM4.
      - exact (ge_zbytes_nonul _ HSB).
      - rewrite unsigned_lit by (clear - Rq; lia). unfold zbytes. rewrite length_map. exact (proj2 HMS). }
    intros ms2 (w0 & w1 & w2 & wb1 & wb2 & wb3 & wb4 & wb5 & wb6 & wb7 & w3 & w4 & w5 & w6 & m5 & E5 & MU5 & WM5 & MI5 & _).
    subst ms2. rewrite ge_ret_68.

    apply (ge_s2 PP2 (Z.of_nat (length (zbytes (gz_path g)))) (Z.of_nat (length (zbytes s))));
      [clear; lia| clear; lia| unfold zbytes; rewrite !length_map; clear - HPL HS40; lia|].
    apply ge_jal70.
    apply evt_done. unfold PP2. cbv beta.
    pose proof (ge_munch_cat _ _ _ _ _ MU4 MU5) as MU45. cbn [app] in MU45.
    pose proof (wmono_trans psegsUS _ _ _ WM4 WM5) as WM45.
    pose proof (ge_munch_cat _ _ _ _ _ MUab MU45) as MU35. cbn [app] in MU35.
    pose proof (wmono_trans psegsUS _ _ _ WMab WM45) as WM35.
    assert (ST3b : stk psegsUS m3b lo (SPw + -48)).
    { eapply stk_transport_disjoint; [| exact MUab| exact WMab|].
      - replace (SPw + -48) with (SPw - 48) by (clear; lia). exact ST3.
      - cbn [disjoint_from]. split; [clear - PB HATL LO; lia|]. split; [clear - PB HATL LO; lia| exact I]. }
    assert (ST5 : stk psegsUS m5 lo (SPw + -48)).
    { eapply stk_transport_disjoint; [exact ST3b| exact MU45| exact WM45|]. cbn [disjoint_from]. exact I. }
    assert (RH5 : RMalloc_iface.RHEAP s1' (lb_remove (blk_id k) (LB ++ LBL)) m5)
      by exact (RMalloc_ifaceP.RHEAP_frame_proof s1' _ m3b m5 [] RH3b MU45 WM45 (Forall_nil _)).
    assert (AUX5 : RMallocTree.rauxv_ok m5 B)
      by exact (RMallocTree.rauxv_ok_frame m3b m5 B [] AUX3b MU45 WM45 (Forall_nil _)).
    assert (ER5 : rw_cells psegsUS m5 EA [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))]).
    { apply (ge_rw_agree_munch _ m3 m5 _ _ ERR3 MU35 WM35). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply ge_o6; intros Hw; apply (HPX a ltac:(clear - Hw; lia)); unfold GzCallP.gz_xsys; right; left; clear - Ha; lia. }
    assert (SCH3b : SchedRepSU.sched_repSU m3b d).
    { eapply SchedRepSU.sched_repSU_magree; [exact MAG| | exact HSCH]. intros a Ha. cbv beta.
      split.
      { right. left. unfold SchedRepSU.sched_fpSU in Ha. try unfold DUSImg.PAEF_BLOCK in Ha. try unfold DUSImg.PAEF_EXT in Ha.
        split; [clear - Ha; lia|]. unfold RMalloc_iface.ralloc_static.
        try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
        try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
        clear - Ha; lia. }
      split; [intros Hw; apply (HKX a Hw); unfold GzCallP.gz_xsys; right; right; exact Ha|].
      split; intros Hw; apply (HPX a ltac:(clear - Hw; lia)); unfold GzCallP.gz_xsys; right; right; exact Ha. }
    assert (SCH5 : SchedRepSU.sched_repSU m5 d).
    { apply (GzCallConcU.gzc_sched_frameU m3b m5 d SCH3b WM45). intros x _. apply MU45. exact I. }
    pose proof SCH5 as (SC1 & SC2 & SC3 & (rest & LR & SC4)).
    assert (TS : TrampMallocSiteSU.tm_schedU m5 (DState.d_sched32 d) (DState.d_alloc_n d)
                   (DslState.sched_ext (DState.d_cfg d))).
    { unfold TrampMallocSiteSU.tm_schedU. split; [exact SC1|]. split; [exact SC2|]. split; [exact SC3|].
      split; [exists rest; exact SC4|]. split; [exact HS32|]. split; [clear - HAN0 HANT; lia|].
      exact (ge_sched_ext_ok _ HCFG). }

    pose proof TrampMallocSiteSU.tramp_malloc_deny_siteU as TMD. unfold TrampMallocSiteSU.tramp_malloc_deny_site_stmtU in TMD.
    refine (TMD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m5
              (DState.d_sched32 d) (DState.d_alloc_n d) (DslState.sched_ext (DState.d_cfg d)) lo
              (wz (DslZlibS.zt_errno (DState.d_t d))) _ _ _ [] _
              (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))) s1' _ TS AB _ _ _ eq_refl ER5 MI5 _).
    { rewrite USP. replace (SPw - 48) with (SPw + -48) by (clear; lia). exact ST5. }
    { rewrite USP. clear - LO; lia. }
    { clear - AL HATL; lia. }
    intros m6 y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU6 WM6 MI6 ST6 TK6 ER6.
    unfold TrampMallocSiteSU.tm_windowU in MU6. rewrite USP in MU6, ST6.

    apply ge_replay_nil_exit. rewrite ge_ret_74.
    match goal with |- evt _ ?P _ => set (QQ := P) end.
    assert (RH6 : RMalloc_iface.RHEAP s1' (lb_remove (blk_id k) (LB ++ LBL)) m6).
    { apply (RMalloc_ifaceP.RHEAP_frame_proof s1' _ m5 m6 _ RH5 MU6 WM6).
      constructor; [left; cbn [fst snd]; clear - HATL LO; lia|].
      constructor.
      - right; left. cbn [fst snd]. unfold DUSImg.PAEF_BLOCK.
        unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. clear; lia.
      - constructor; [| constructor].
        right; left. cbn [fst snd].
        unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP.
        unfold RMallocRep.RATP. rewrite unsigned_lit by lia. clear; lia. }
    assert (AUX6 : RMallocTree.rauxv_ok m6 B).
    { apply (RMallocTree.rauxv_ok_frame m5 m6 B _ AUX5 MU6 WM6).
      constructor; [cbn [fst snd]; split; [clear - HSPB; lia| right; unfold DUSImg.RAUXV_CELL; clear - AL HATL LO; lia]|].
      constructor; [cbn [fst snd]; unfold DUSImg.PAEF_BLOCK, DUSImg.RAUXV_CELL; split; clear - AL HATL LO HSPB; lia|].
      constructor; [| constructor].
      cbn [fst snd]. unfold RMallocRep.RATP, DUSImg.RAUXV_CELL. rewrite unsigned_lit by lia.
      split; clear - AL HATL LO HSPB; lia. }
    pose proof (ge_munch_cat _ _ _ _ _ MU45 MU6) as MUb6. cbn [app] in MUb6.
    pose proof (wmono_trans psegsUS _ _ _ WM45 WM6) as WMb6.
    assert (CE6 : rw_cells psegsUS m6 (p + 120) [C4 (wz err)]).
    { apply (ge_rw_agree_munch _ m3b m6 _ _ CEb MUb6 WMb6). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      pose proof (HPX a ltac:(clear - Ha; lia)) as NX.
      apply ge_o5.
      - clear - Ha PB HATL LO; lia.
      - intros Hw. apply NX. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw; lia.
      - intros Hw. apply NX. unfold GzCallP.gz_xsys. right. left. exact Hw. }
    assert (CM6 : rw_cells psegsUS m6 (p + 128) [C8 (wz 0)]).
    { apply (ge_rw_agree_munch _ m3b m6 _ _ CMb MUb6 WMb6). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      pose proof (HPX a ltac:(clear - Ha; lia)) as NX.
      apply ge_o5.
      - clear - Ha PB HATL LO; lia.
      - intros Hw. apply NX. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw; lia.
      - intros Hw. apply NX. unfold GzCallP.gz_xsys. right. left. exact Hw. }
    apply (ge_m_oom QQ p (wz err) (wz 0) m6); [exact P0| exact PB64| exact MI6| exact CM6| exact CE6|].
    intros m7 MU7 WM7 MI7 CM7 CE7.

    pose proof (ge_munch_cat _ _ _ _ _ MU6 MU7) as MU57. cbn [app] in MU57.
    pose proof (wmono_trans psegsUS _ _ _ WM6 WM7) as WM57.
    pose proof (ge_munch_cat _ _ _ _ _ MU35 MU57) as MU37. cbn [app] in MU37.
    pose proof (wmono_trans psegsUS _ _ _ WM35 WM57) as WM37.
    pose proof (ge_munch_cat _ _ _ _ _ MU45 MU57) as MUb7. cbn [app] in MUb7.
    pose proof (wmono_trans psegsUS _ _ _ WM45 WM57) as WMb7.
    assert (FR7 : rw_cells psegsUS m7 (SPw + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (ge_rw_agree_munch _ m3 m7 _ _ FR3 MU37 WM37). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      znat_in3 Ha.
      apply ge_o37.
      - clear - Ha PB HATL LO; lia.
      - clear - Ha PB HATL LO; lia.
      - clear - Ha; lia.
      - unfold DUSImg.PAEF_BLOCK. clear - Ha AL HATL LO; lia.
      - clear - Ha HSEP1 HD; lia. }
    assert (ST7 : stk psegsUS m7 lo (SPw + -48)).
    { eapply stk_transport_disjoint; [| exact MU7| exact WM7|].
      - replace (SPw + -48) with (SPw - 48) by (clear; lia). exact ST6.
      - cbn [disjoint_from]. split; [clear - PB HATL LO; lia|]. split; [clear - PB HATL LO; lia| exact I]. }
    apply (ge_epi QQ SPw lo j ra s0 s1 s2 s3 m7); [exact MI7| exact ST7| clear - LO; lia| exact FR7|].
    intros ST8.

    assert (RH7 : RMalloc_iface.RHEAP s1' (lb_remove (blk_id k) (LB ++ LBL)) m7).
    { apply (GzCallConcU.gzc_rheap_hstoreU s1' _ m6 m7 RH6 WM7). intros x Hx Hn. apply MU7.
      apply ge_o6; intros Hw; apply Hn; exists kS; (split; [exact HkS'| clear - Hw HA1 HN1; lia]). }
    assert (AUX7 : RMallocTree.rauxv_ok m7 B).
    { apply (GzCallConcU.gzc_rauxv_hstoreU s1' _ m6 m7 B AUX6 RH6 WM7).
      intros x [(Hx & Hn)|Hx]; apply MU7; apply ge_o6.
      - intros Hw. apply Hn. exists kS. split; [exact HkS'| clear - Hw HA1 HN1; lia].
      - intros Hw. apply Hn. exists kS. split; [exact HkS'| clear - Hw HA1 HN1; lia].
      - clear - Hx HSPB PB HATL LO; lia.
      - clear - Hx HSPB PB HATL LO; lia. }
    assert (ER7 : rw_cells psegsUS m7 EA [C4 (wz 12)]).
    { apply (ge_rw_agree_munch _ m6 m7 _ _ ER6 MU7 WM7). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply ge_o6; intros Hw; apply (HPX a ltac:(clear - Hw; lia)); unfold GzCallP.gz_xsys; right; left; clear - Ha; lia. }
    assert (TK7 : rw_cells psegsUS m7 (DUSImg.PAEF_BLOCK + 4)
                    [C4 (wz (DState.d_sched32 d)); C4 (wz (DslBytes.m32 (DState.d_alloc_n d + 1)))]).
    { apply (ge_rw_agree_munch _ m6 m7 _ _ TK6 MU7 WM7). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply ge_o6; intros Hw; apply (HPX a ltac:(clear - Hw; lia));
        unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU; right; right; left; clear - Ha; lia. }
    assert (HSO : forall a, SchedRepSU.sched_fpSU a -> ~ (DUSImg.PAEF_BLOCK + 8 <= a < DUSImg.PAEF_BLOCK + 12) ->
                    outside [(SPw - 48 - 16, SPw - 48); (DUSImg.PAEF_BLOCK + 8, DUSImg.PAEF_BLOCK + 12); (EA, EA + 4);
                             (p + 128, p + 136);
                             (p + 120, p + 124)] a).
    { intros a Hs Ht. pose proof (GzCallConcU.gzc_sched_apart_tsysU a Hs) as NT. unfold GzCallP.gz_tsys in NT.
      pose proof (GzCallConcU.gzc_sched_belowU _ Hs) as SB.
      apply ge_o46.
      - clear - SB HATL LO; lia.
      - exact Ht.
      - intros Hw. apply NT. right. exact Hw.
      - intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. right. exact Hs.
      - intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. right. exact Hs. }
    assert (SC1' : rw_cells psegsUS m7 DUSImg.PAEF_BLOCK [C1 (Z_to_bv 8 1)]).
    { apply (ge_rw_agree_munch _ m5 m7 _ _ SC1 MU57 WM57). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply HSO; [unfold SchedRepSU.sched_fpSU; left; clear - Ha; lia| clear - Ha; lia]. }
    pose proof (ge_rw_agree_munch _ m5 m7 _ _ SC3 MU57 WM57
                  ltac:(intros a Ha; cbn [cells_size csize Nat.add] in Ha;
                        apply HSO; [unfold SchedRepSU.sched_fpSU; left; clear - Ha; lia| clear - Ha; lia])) as SC3'.
    pose proof (ge_rw_agree_munch _ m5 m7 _ _ SC4 MU57 WM57
                  ltac:(intros a Ha; cbn [cells_size csize] in Ha; znat_in3 Ha;
                        apply HSO; [unfold SchedRepSU.sched_fpSU; right; clear - Ha; lia|
                                    clear - Ha; unfold DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in *; lia])) as SC4'.
    assert (HM4 : gz_s32 Z_MEM_ERROR) by (unfold gz_s32; try unfold ZIface.Z_MEM_ERROR; lia).

    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR) as NDI2. rewrite map_app in NDI2.
    assert (NDL : List.NoDup (map blk_id LBL)) by exact (NoDup_app_remove_l _ _ NDI2).
    assert (NIB : ~ In (blk_id k) (map blk_id LB)).
    { intros Hin. assert (Hpl : In (blk_id k) (map blk_id LBL)) by (apply in_map; exact HkL).
      clear - NDI2 Hin Hpl. induction LB as [|k' LB IH]; [destruct Hin|]. cbn [map app] in NDI2, Hin.
      apply NoDup_cons_iff in NDI2. destruct NDI2 as [NI ND'].
      destruct Hin as [E|Hin]; [apply NI; rewrite E; apply in_or_app; right; exact Hpl| exact (IH ND' Hin)]. }
    assert (ELBL : LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove (blk_id k) LBL)
      by exact (ge_lrem_lb_remove b _ LBL k HL0 NDL Hk).
    assert (ELB : LB ++ LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove (blk_id k) (LB ++ LBL)).
    { rewrite ELBL. symmetry. exact (ge_lb_remove_app_l (blk_id k) LB LBL NIB). }

    apply evt_done. unfold QQ, GzOpenS.gz_error_postC. cbv beta.
    split.
    2: { cbn [snd]. intros x e Hx Hnx. rewrite ge_dB_blocks. rewrite (ge_lookup_remove b x _ HND).
         destruct (N.eqb_spec x b) as [Exb|Exb]; [subst x; exfalso; exact (Hnx HF)| exact Hx]. }
    unfold GzOpenS.gz_error_post. cbv beta iota.
    exists y0, y1, y2, (wz (-4)), y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m7,
      (LibBlkMap.lrem b (DState.d_blocks d) LBL).
    split; [rewrite Esp; reflexivity|].
    rewrite !ge_dB_blocks.
    split.
    {
      unfold GzOpenS.cpost, GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      rewrite !ge_dB_blocks, ge_dB_alloc.
      split; [| split; [exact (conj HFRM (HBRK' HBRK))|]].
      2: { pose proof (GzRunFacts.blocks_ids_remove _ _ b HIDS) as (HF' & HN'). split; [exact HN'|].
           unfold GzCallP.gz_ids_ok. split; [|exact HN'].
           rewrite DslBytes.m32_mod. try unfold DslBytes.two32. rewrite Z.mod_small by (clear - HAN0 HANT; lia).
           eapply Forall_impl; [|exact HF']. intros x Hx. cbv beta in *. clear - Hx. lia. }
      split; [exact MI7|]. split; [exact ST8|]. split; [exact AUX7|]. split; [rewrite ELB; exact RH7|].
      split; [exact (LibBlkMap.lbl_rel_rem b _ LBL HL0)|].
      split.
      { apply (USpPres.rpres_trans _ _ _ m m3b m7); [exact PR3b|].
        apply (GzCallConcU.gzc_rpres_xU (LB ++ LBL) lo SPw _ m3b m7 HATL HBLW WMb7).
        intros x Hlo HX. apply MUb7. apply ge_o46; intros Hw.
        - apply Hlo. clear - Hw LO; lia.
        - apply HX. cbv beta. right. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw; lia.
        - apply HX. cbv beta. right. unfold GzCallP.gz_xsys. right. left. exact Hw.
        - apply HX. cbv beta. left. unfold GzOpenS.gz_error_x. right. left. exact Hw.
        - apply HX. cbv beta. left. unfold GzOpenS.gz_error_x. left. exact Hw. }
      split.
      { rewrite ge_dB_sys.
        eapply SysCellsP.sys_cells_magree; [apply (DrvAgree.magree_of_munch _ _ _ _ MUb7 WMb7)| |].
        2: { eapply SysCellsP.sys_cells_magree; [exact MAG| | exact HSYS].
             intros a Ha. cbv beta. split.
             { right. left.
               split; [clear - Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; lia|].
               unfold RMalloc_iface.ralloc_static.
               try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
               try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
               clear - Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; lia. }
             split; [intros Hw; apply (HKX a Hw); unfold GzCallP.gz_xsys; left; exact Ha|].
             split; intros Hw; apply (HPX a ltac:(clear - Hw; lia)); unfold GzCallP.gz_xsys; left; exact Ha. }
        intros a Ha. apply ge_o46; intros Hw.
        - clear - Ha Hw HSEP2 HD; lia.
        - apply (GzCallConcU.gzc_sched_apart_tsysU a);
            [unfold SchedRepSU.sched_fpSU; left; clear - Hw; lia| unfold GzCallP.gz_tsys; left; exact Ha].
        - clear - Ha Hw HSEP3; lia.
        - apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. left. exact Ha.
        - apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. left. exact Ha. }
      split; [rewrite ge_dB_errno; exact ER7|].
      split.
      { unfold SchedRepSU.sched_repSU, VmRep.aef_cells.
        pose proof (ge_dB_sched d b (ZHooksD.blk_remove b (DState.d_blocks d))) as [ES EC]. rewrite ES, EC, ge_dB_alloc.
        split; [exact SC1'|]. split; [exact TK7|]. split; [exact SC3'|]. exists rest. split; [exact LR| exact SC4']. }
      intros k1 Hk1. destruct (bptr_eqb (blk_id k1) (blk_id k)) eqn:E.
      - apply ge_bptr_eqb_true in E. right.
        assert (Ek : k1 = k) by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL k1 k NDL Hk1 HkL); exact E).
        subst k1. intros a Ha. right. right. exists b. split; [exact HF|]. exists b, k.
        split; [left; reflexivity|]. split; [exact Hk| exact Ha].
      - left. rewrite ELBL. apply ge_In_lb_remove_keep; [exact Hk1|].
        intros E'. rewrite E' in E. assert (R : bptr_eqb (blk_id k) (blk_id k) = true) by (apply ge_bptr_eqb_true; reflexivity).
        congruence. }
    split.
    {
      unfold GzCallP.gz_bkeep. rewrite ge_dB_blocks.
      intros x e Hx. rewrite (ge_lookup_remove b x _ HND).
      destruct (N.eqb_spec x b) as [Exb|Exb]; [|left; exact Hx].
      subst x. rewrite Hlk in Hx. injection Hx as <-. right. intros k1 Hk1 E1 a Ha.
      assert (Ek : k1 = k) by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL k1 k NDL Hk1 HkL); exact E1).
      subst k1. right. right. exists b. split; [exact HF|]. exists b, k. split; [left; reflexivity|].
      split; [exact Hk| exact Ha]. }
    split.
    {
      unfold GzCallP.gz_lkeep. rewrite ge_dB_blocks.
      intros x e k1 Hx Hx' Hk1. rewrite (ge_lookup_remove b x _ HND) in Hx'.
      destruct (N.eqb_spec x b) as [Exb|Exb]; [discriminate|].
      assert (Hk1' : LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL) x
                     = Some k1) by (rewrite (LibBlkMap.bmap_rem b _ LBL x HND Exb HL0); exact Hk1).
      exact (LibBlkMap.bmap_In _ _ _ _ Hk1'). }
    split.
    {
      assert (HNO : ~ In b (gz_owned (gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g)))).
      { intros Ho. apply NoDup_ListNoDup in HNDB. unfold gz_owned, gz_blks in Ho, HNDB. rewrite Em in HNDB.
        cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm tl app] in Ho, HNDB.
        rewrite app_assoc in Ho, HNDB. exact (nodup_drop_mid _ _ _ _ _ HNDB Ho). }
      apply (GzStateRebuildCU.gzrepC_rebuild_drop m m7 (L0 d LBL)
               (LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL))
               p g (gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g)) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
               zr1 zr2 Hrep).
      - unfold GzStateRebuildP.gz_same_blocks. cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_path gz_in gz_out gz_strm gz_msg].
        repeat split; right; reflexivity.
      - intros b0 Hb0. apply LibBlkMap.bmap_rem; [exact HND| | exact HL0].
        destruct Hb0 as [->|Hb0]; [intros E; apply Hbs0; symmetry; exact E| intros E; subst b0; exact (HNO Hb0)].
      - destruct Hrest as (Hpb' & Hpc' & _ & Hbuf' & Hst').
        exact (conj Hpb' (conj Hpc' (conj eq_refl (conj Hbuf' Hst')))).
      - clear - HRG HM4. revert HRG HM4. unfold ge_pack, gz_ranges, gz_bytes_ok.
        cbn -[gz_u32 gz_s32 gz_s64 gz_posbound]. tauto.
      - exact (proj1 PK).
      - exact (proj1 (proj2 PK)).
      - exact (proj1 (proj2 (proj2 PK))).
      - exact L2.
      - exact (proj1 (proj2 (proj2 (proj2 PK)))).
      - exact (proj2 (proj2 (proj2 (proj2 PK)))).
      - intros a Ha Hw.
        assert (HIB : GzCallP.gz_in_blks (lb_remove (blk_id k) (LB ++ LBL)) a).
        { destruct Ha as [Ha|(b' & kb & Hb' & Hkb & Hr)].
          - exists kS. split; [exact HkS'| clear - Ha HA1 HN1; lia].
          - exists kb. split; [| exact Hr].
            assert (Hb'g : In b' (gz_blks g)).
            { pose proof (GzStateRebuildP.owned_same_blocks g (gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g))
                            ltac:(unfold GzStateRebuildP.gz_same_blocks; cbn; repeat split; right; reflexivity) b' Hb') as Hgo.
              change (gz_blks g) with (gz_self g :: gz_owned g). right. exact Hgo. }
            destruct (HIN b' Hb'g) as (k2 & Hk2 & Hk2L). rewrite Hkb in Hk2. injection Hk2 as <-.
            apply ge_In_lb_remove_keep; [apply in_or_app; right; exact Hk2L|].
            intros E. apply HNO. replace b with b'; [exact Hb'|].
            apply (HINJ b' b kb k Hb'g Hbg Hkb Hk E). }
        destruct HIB as (kc & Hkc & Hrc).
        destruct (ge_In_lb_remove_inv _ _ _ Hkc) as [Hkc' Hkcn].
        destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m kc HR Hkc') as (C0 & C1 & C2).
        assert (AR : 0 <= a < ATOP) by (clear - C0 C1 C2 Hrc; lia).
        assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - AR AH; lia).
        pose proof (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR (ex_intro _ kc (conj Hkc' Hrc))) as NXa.
        pose proof (GzCallConcU.gzc_rheap_disjU st (LB ++ LBL) m kc k HR Hkc' HkLB Hkcn) as DKc.
        transitivity (m3b (wa a)).
        { apply MUb7. rewrite EW. apply ge_o46; intros Hw'.
          + clear - Hw' AR HATL LO; lia.
          + apply NXa. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw'; lia.
          + apply NXa. unfold GzCallP.gz_xsys. right. left. exact Hw'.
          + apply Hw. unfold gz_state_w. clear - Hw'; lia.
          + apply Hw. unfold gz_state_w. clear - Hw'; lia. }
        refine (proj1 (MAG a ltac:(clear - AR AH; lia) _)).
        split; [right; right; exists kc; split; [exact Hkc'| exact Hrc]|].
        split; [intros Hk'; clear - Hk' Hrc DKc; lia|].
        split; intros Hw'; apply Hw; unfold gz_state_w; clear - Hw'; lia.
      - apply (gz_cells_errmsg_patch m3 m7 p g Z_MEM_ERROR pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2
                 Hc3 WM37).
        + intros a Ha. assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Ha P0 PB AH; lia).
          pose proof (HPX a ltac:(clear - Ha; lia)) as NXa.
          apply MU37. rewrite EW. apply ge_o37; intros Hw'.
          * clear - Ha Hw'; lia.
          * clear - Ha Hw'; lia.
          * clear - Ha Hw' PB HATL LO; lia.
          * apply NXa. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Hw'; lia.
          * apply NXa. unfold GzCallP.gz_xsys. right. left. exact Hw'.
        + exact CE7.
        + exact CM7. }

    assert (HNO : ~ In b (gz_owned (gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g)))).
    { intros Ho. pose proof HNDB as ND. apply NoDup_ListNoDup in ND. unfold gz_owned, gz_blks in Ho, ND. rewrite Em in ND.
      cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm tl app] in Ho, ND.
      rewrite app_assoc in Ho, ND. exact (nodup_drop_mid _ _ _ _ _ ND Ho). }
    assert (BS : forall b0, In b0 (gz_blks (gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g))) -> In b0 (gz_blks g) /\ b0 <> b).
    { intros b0 Hb0.
      change (gz_blks (gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g)))
        with (gz_self (gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g))
              :: gz_owned (gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g))) in Hb0.
      destruct Hb0 as [E|Ho].
      - cbn [gz_set_msg gz_set_err gz_self] in E. subst b0. split; [unfold gz_blks; left; reflexivity|].
        intros E. apply Hbs0. symmetry. exact E.
      - split; [|intros E; subst b0; exact (HNO Ho)].
        pose proof (GzStateRebuildP.owned_same_blocks g (gz_set_msg GzNoMsg (gz_set_err Z_MEM_ERROR g))
                      ltac:(unfold GzStateRebuildP.gz_same_blocks; cbn; repeat split; right; reflexivity) b0 Ho) as Hgo.
        change (gz_blks g) with (gz_self g :: gz_owned g). right. exact Hgo. }
    unfold gz_in_heap. split; [| split].
    - apply NoDup_ListNoDup. pose proof HNDB as ND. apply NoDup_ListNoDup in ND.
      unfold gz_blks in ND |- *. rewrite Em in ND.
      cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm app] in ND |- *.
      rewrite app_assoc in ND. rewrite app_assoc. exact (nodup_drop_mid2 _ _ _ _ _ ND).
    - intros b0 Hb0. destruct (BS b0 Hb0) as [Hg Hne''].
      destruct (HIN b0 Hg) as (k3 & Hk3 & Hk3L). exists k3.
      assert (EL : LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL) b0
                   = Some k3) by (rewrite LibBlkMap.bmap_rem; [exact Hk3| exact HND| exact Hne''| exact HL0]).
      split; [exact EL| exact (LibBlkMap.bmap_In _ _ _ _ EL)].
    - intros b1 b2 k1' k2' Hb1 Hb2 Hk1' Hk2' E.
      destruct (BS b1 Hb1) as [Hg1 Hne1]. destruct (BS b2 Hb2) as [Hg2 Hne2].
      rewrite (LibBlkMap.bmap_rem b _ LBL b1 HND Hne1 HL0) in Hk1'.
      rewrite (LibBlkMap.bmap_rem b _ LBL b2 HND Hne2 HL0) in Hk2'.
      exact (HINJ b1 b2 k1' k2' Hg1 Hg2 Hk1' Hk2' E).
  Qed.
End CaseOomB.
