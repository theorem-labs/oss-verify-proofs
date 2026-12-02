(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzRunFacts StrError GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzPutRunPf GzWritePf GzWriteRunPf LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzOpenS GzWriteDS GzWriteSc GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallConcP GzRepsC GzBmapLawsInstP GzReadFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzErrCallSegP G_fold2 G_fp_keep G_lkeep2 G_put_post.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzKeepSeqP GzRoLitP GzStrKeptRoP RoLitP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzwriteWalkSP.
Import ListNotations.
Open Scope Z_scope.

Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Notation wz z := (Z_to_bv 64 z).

Section GzwriteProofP.
  Context {rc : runConstT}.
  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZE : @GzOpenS.gz_error_spec_s_stmtD rc CC.gzc_psegs CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                     CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok str_out CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient
                     AddrPS.f_gz_error CC.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P.
  Hypothesis HWRITE : @GzWriteSc.gz_write_stmtPc rc CC.gzc_psegs CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                        CC.gzc_bmap CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0
                        CC.gzc_rclient GzRepsC.gz_defrepC GzRepsC.gz_infrepC.

  #[local] Notation WH := (GzWriteS.gz_whandle psegsS CC.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC).
  #[local] Notation AH := (GzWriteS.gz_ahandle psegsS CC.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC).
  #[local] Notation WP := (GzWriteS.gz_w_post psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
                            CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok).
  #[local] Notation CPRE := (@GzCallP.gz_call_pre rc psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                              CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0).

  

  Lemma call_write_c : forall (A2 : Type) (m2 : Z * gzst -> GH -> ZIface.SM ZHooksS.zgS A2)
      (n2 j2 : Z) (own2 : list N) (R2 : A2 -> list N -> Prop) (Q : A2 * DS -> PState -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf len : Z) (src : list Z) (lo B : Z),
    0 <= p < 2^64 -> 0 <= buf < 2^64 -> 0 < len < 2^31 -> 0 < buf -> buf + len < 2 ^ 63 ->
    WH m d LBL p g -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX -> GzWriteRun.gz_wokw g ->
    bytes_at psegsS m buf (zbytes src) -> len <= Z.of_nat (length src) -> Forall (fun b => 0 <= b < 256) src ->
    GzCallP.gz_str_kept CC.gzc_SYS_B CC.gzc_sched_fp CC.gzc_rclient LB sp tp buf (Z.of_nat (length src)) ->
    (forall x, buf <= x < buf + Z.of_nat (length src) -> ~ gzfp (CC.gzc_bmap (DState.d_blocks d) LBL) p g x) ->
    CPRE GzWriteDS.GZWRITE_DEPTH_P GzWriteDS.GZWRITE_TICKS_D m st d LB LBL ra sp tp fc lo B ->
    (forall r, 0 <= fst r <= len -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (m2 r) own2 R2) ->
    (forall r, GzRunFacts.gz_lfr ZHooksD.G0 (m2 r)) ->
    (forall (r : Z * gzst) (d1 : DS) (st1 : PState) (ms1 : machine_state),
       (exists kept, GzWriteRun.wrel g r kept) -> 0 <= fst r <= len -> GzPutRunPf.wpb g len r ->
       WP WH ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d (r, d1) st1 ms1 ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 8 ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 r) d1) st1 Q ms1) ->
    implM psegsS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g buf src len)
                      (fun a => m2 a hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrPS.f_gz_write) fc None m (seg_rom psegsS)).
  Proof using HWRITE.
    intros until B. intros PR BR LR BP BH HWH HPOS W HBA HLEN HBY HKEPT HFP Hpre RUN2 LFR2 K.
    assert (SW : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))).
    { destruct Hpre as ((_ & _ & _ & _ & _ & (HSC & _) & _) & _). exact (sys_cells_wf _ _ _ _ HSC). }
    assert (HAL : 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + GzWriteDS.GZWRITE_TICKS_D < 2^31).
    { destruct Hpre as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAL0 & HALT & _)). exact (conj HAL0 HALT). }
    change GzWriteDS.GZWRITE_TICKS_D with 24 in HAL.
    assert (ZL : len <= GzWrite_m.zlen src) by (unfold GzWrite_m.zlen; lia).
    destruct (GzPutRunPf.write_runL GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g buf src len W LR ZL HBY
                (ZHooksS.gs0 d) SW)
      as (r1 & gh1 & es1 & E1 & LOG1 & SCH1 & CFG1 & _ & TK1 & NT1 & _ & _ & SW1 & (WR1 & FR1 & PB1)).
    destruct gh1 as [tk1 sc1 cf1 sy1 er1 lg1]. cbn in SCH1, CFG1, SW1, TK1.
    subst sc1 cf1.
    destruct (RUN2 r1 FR1 (ZHooksS.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []) SW1)
      as (a2' & gh2 & es2 & E2 & LOG2 & SCH2 & CFG2 & _).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn in SCH2, CFG2.
    subst sc2 cf2.
    assert (TKB : DState.d_alloc_n d <= tk1 <= DState.d_alloc_n d + 8).
    { rewrite TK1. unfold GzRunFacts.gz_tick_end.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    refine (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsS _ _ ZHooksD.G0
              (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g buf src len) m2 d
              r1 tk1 sy1 er1 lg1 a2' tk2 sy2 er2 lg2 st _ Q _ E1 _ _ _).
    - intros l. exact (LFR2 r1 _ _ _ E2 l).
    - eapply HWRITE; [apply unsigned_lit; lia | apply unsigned_lit; lia | apply unsigned_lit; lia | lia
                     | intros _; exact (conj BP BH)
                     | exact HWH | exact HPOS
                     | exact HBA | exact HLEN | exact HBY | exact HKEPT | exact HFP | exact Hpre].
    - intros d1 st1 ms1 HP AN SC CF _ _.
      apply (K r1 d1 st1 ms1 (ex_intro _ _ WR1) FR1 PB1 HP); [rewrite AN; exact TKB | exact SC | exact CF].
  Qed.

   
  Lemma zliftS_bind_ret : forall (A : Type) (garb : Z -> Z -> Z) (mm : GH -> ZIface.SM ZHooksS.zgS A) (d : DS)
      (a : A) (gh : ZHooksS.zgS) (s : PState) (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    mm (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = Prog.MRet (a, gh) ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free garb (fun hk => ZIface.sbind (mm hk) (fun x => ZIface.sret x)) d)
      s Q ms ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free garb mm d) s Q ms.
  Proof.
    intros A garb mm d a gh s Q ms E H.
    apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS A garb mm d a gh s Q ms E)).
    apply (proj1 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS A garb
                    (fun hk => ZIface.sbind (mm hk) (fun x => ZIface.sret x)) d a gh s Q ms
                    ltac:(cbv beta; unfold ZIface.sbind, ZIface.sret; rewrite E; reflexivity))).
    exact H.
  Qed.

  

  Lemma gzw_nr : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf len : Z) (src : list Z) (lo B : Z),
    0 < p ->
    gz_mode g <> GZ_WRITE \/ (gz_err g <> 0 /\ gz_again g = 0) ->
    AH m d LBL p g ->
    CPRE GzWriteDS.GZWRITEF_DEPTH_P GzWriteDS.GZWRITEF_TICKS_D m st d LB LBL ra sp tp fc lo B ->
    implM psegsS (GzWriteS.gzwrite_z g buf src len d) st
      (WP AH ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzwrite) fc None m (seg_rom psegsS)).
  Proof.
    intros until B. intros P0 HG HAH PRE.
    unfold GzWriteS.gzwrite_z, GzWrite_m.gzwrite_m.
    replace (negb (gz_mode g =? GZ_WRITE) || negb (gz_err g =? ZIface.Z_OK) && (gz_again g =? 0)) with true.
    2: { symmetry. destruct HG as [HM | (HE & HA)].
         - apply orb_true_intro. left. apply negb_true_iff, Z.eqb_neq. exact HM.
         - apply orb_true_intro. right. apply andb_true_intro. split.
           + apply negb_true_iff, Z.eqb_neq. exact HE.
           + apply Z.eqb_eq. exact HA. }
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ d st _ _)).
    apply implM_ret.
    pose proof HAH as ((Hrep & _ & _) & HHEAP).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & HBI & Hc & _ & _ & _ & _ & HRG & _).
    pose proof PRE as ((HR & _ & _ & _ & _ & (_ & HSTK & _ & HMI & _) & _) & _).
     
    destruct HBI as (kS & LkS & AkS & SkS).
    destruct (CC.gzc_rheap_below st (LB ++ LBL) m kS HR
                (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ LkS)))) as (KB0 & KB1 & KB2).
    pose proof (@ATOP_hi rc) as AT1.
     
    pose proof (GzWalkKitP.gzk_cells_nth psegsS m p _ 4%nat Hc ltac:(cbn [gz_cells length]; lia)) as CMD.
    pose proof (GzWalkKitP.gzk_cells_nth psegsS m p _ 14%nat Hc ltac:(cbn [gz_cells length]; lia)) as CAG.
    pose proof (GzWalkKitP.gzk_cells_nth psegsS m p _ 23%nat Hc ltac:(cbn [gz_cells length]; lia)) as CER.
    cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in CMD, CAG, CER.
    change (Z.of_nat 24) with 24 in CMD. change (Z.of_nat 76) with 76 in CAG. change (Z.of_nat 120) with 120 in CER.
    pose proof HRG as HRG'. unfold gz_ranges, gz_s32, gz_u32, gz_s64 in HRG'.
    destruct HRG' as (_ & _ & RMD & _ & _ & _ & _ & _ & _ & RAG & _ & _ & _ & _ & _ & _ & _ & _ & RER & _).
     
    assert (POST : forall x13 x14 : word,
      WP AH ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d (0, g, d) st
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 x13 x14 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (ret_pc ra) fc None m (seg_rom psegsS))).
    { intros x13 x14. unfold GzWriteS.gz_w_post. cbv beta iota.
      exists t0, t1, t2, a1, a2, x13, x14, a5, a6, a7, t3, t4, t5, t6, F, fc, m, LBL.
      split; [reflexivity |].
      split.
      { eapply (GzDpostSeqP.gz_call_post_frame psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                  CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0
                  CC.gzc_rheap_frame CC.gzc_rheap_below CC.gzc_rpres_stk CC.gzc_rauxv_frame CC.gzc_sched_frame
                  CC.gzc_sched_below GzWriteDS.GZWRITEF_DEPTH_P GzWriteDS.GZWRITEF_TICKS_D m st d LB LBL ra sp tp fc
                  lo B (bv_unsigned sp) m).
        - exact PRE.
        - change GzWriteDS.GZWRITEF_DEPTH_P with 16736. lia.
        - exact (munch_refl _ m).
        - apply wmono_refl.
        - exact HMI.
        - exact HSTK. }
      split; [intros x e Hx; left; exact Hx |].
      split; [intros x e k _ _ Hk; exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact HAH]. }
    apply (gw_ptr _ p); [lia |].
    destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [HM | HM].
    - destruct HG as [HG | (HE & HA)]; [contradiction |].
      rewrite HM in CMD. rewrite HA in CAG. unfold GZ_WRITE in CMD.
      apply (gw_errE _ p (gz_err g)); [lia | lia | lia | exact HE | exact CMD | exact CER | exact CAG |].
      apply gw_ret0. apply (gw_out _ 0); [lia |]. apply evt_done. apply POST.
    - apply (gw_mode _ p (gz_mode g)); [lia | lia | lia | unfold GZ_WRITE in HM; exact HM | exact CMD |].
      apply gw_ret0. apply (gw_out _ 0); [lia |]. apply evt_done. apply POST.
  Qed.

   
  Lemma gzw_fp_below : forall (st : PState) (LB LBL : list block) (m : mem) (d : DS) (p : Z) (g : gzst) (a : Z),
    CC.gzc_RHEAP st (LB ++ LBL) m ->
    blk_is (CC.gzc_bmap (DState.d_blocks d) LBL) (gz_self g) p 248 ->
    gz_in_heap (CC.gzc_bmap (DState.d_blocks d) LBL) g LBL ->
    gzfp (CC.gzc_bmap (DState.d_blocks d) LBL) p g a -> 0 <= a < ATOP.
  Proof.
    intros st LB LBL m d p g a HR (kS & LkS & AkS & SkS) (_ & HIN & _) [Ha | (b & k & Ib & _ & Lk & Ka)].
    - destruct (CC.gzc_rheap_below st (LB ++ LBL) m kS HR
                  (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ LkS)))) as (B0 & B1 & B2). lia.
    - destruct (CC.gzc_rheap_below st (LB ++ LBL) m k HR
                  (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk)))) as (B0 & B1 & B2). lia.
  Qed.

   
  Lemma gzw_in_heap_app : forall L g LB LBL, gz_in_heap L g LBL -> gz_in_heap L g (LB ++ LBL).
  Proof.
    intros L g LB LBL (ND & IN & ID). split; [exact ND |]. split; [| exact ID].
    intros b Hb. destruct (IN b Hb) as (k & Lk & Ik). exists k. split; [exact Lk | apply in_or_app; right; exact Ik].
  Qed.

   
  Lemma gzw_errx_fp : forall (L : N -> option block) (p : Z) (g : gzst) (a : Z),
    gz_apart L g p -> blk_is L (gz_self g) p 248 -> GzOpenS.gz_error_x L p g a -> gzfp L p g a.
  Proof.
    intros L p g a HAP (kS & LkS & AkS & SkS) [Ha | [Ha | (b & FB & (b' & k & Ib & Lk & Ka))]]; [left; lia | left; lia |].
    destruct Ib as [<- | []].
    assert (OW : In b (gz_owned g)).
    { unfold gz_msg_freed in FB. unfold gz_owned, gz_blks. cbn [tl app].
      destruct (gz_msg g) as [| b0 s0]; [discriminate FB |].
      destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate FB |]. injection FB as <-.
      right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
    right. exists b, k. split; [| split; [| split]].
    - unfold gz_owned in OW. unfold gz_blks in *. cbn [tl app] in OW |- *. right. exact OW.
    - intros E. rewrite E in Lk, OW. rewrite LkS in Lk. injection Lk as <-.
      pose proof (HAP (gz_self g) kS OW LkS). lia.
    - exact Lk.
    - exact Ka.
  Qed.

   
  Lemma gzw_fp_in_blks : forall (L : N -> option block) (p : Z) (g : gzst) (LB LBL : list block) (a : Z),
    (forall b k, L b = Some k -> In k LBL) ->
    blk_is L (gz_self g) p 248 -> gzfp L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a.
  Proof.
    intros L p g LB LBL a LIN (kS & LkS & AkS & SkS) [Ha | (b & k & _ & _ & Lk & Ka)].
    - exists kS. split; [apply in_or_app; right; exact (LIN _ _ LkS) | lia].
    - exists k. split; [apply in_or_app; right; exact (LIN _ _ Lk) | lia].
  Qed.

   
  Lemma gzw_client_split : forall (st : PState) (LB LBL : list block) (m : mem) (sp a : Z),
    CC.gzc_RHEAP st (LB ++ LBL) m -> CC.gzc_rclient LB sp a -> sp <= a \/ a < ATOP.
  Proof.
    intros st LB LBL m sp a HR [H | [(H1 & _) | (k & Ik & Ka)]].
    - left. exact H.
    - right. pose proof (@ATOP_lo rc). lia.
    - right. destruct (CC.gzc_rheap_below st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_introl Ik))) as (_ & _ & K2). lia.
  Qed.

   
  Lemma gzw_bytes_keep : forall (m m' : mem) (A : Z) (bs : list byte),
    bytes_at psegsS m A bs -> DrvAgree.magree psegsS (fun a => A <= a < A + Z.of_nat (length bs)) m m' ->
    bytes_at psegsS m' A bs.
  Proof.
    intros m m' A bs HB MG. pose proof (bytes_at_bound _ _ _ _ HB) as BB.
    unfold bytes_at in HB |- *.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    repeat split; try assumption.
    intros i Hi. match goal with H : forall i, _ -> _ = _ |- _ => rewrite <- (H i Hi) end.
    unfold mrd. destruct (MG (A + Z.of_nat i)) as (E & _); [lia | lia |]. rewrite E. reflexivity.
  Qed.

   
  Definition gzw_rom_slack (b : Z) (n : nat) : list byte :=
    map (fun i => match seg_rom psegsS (Mem.wa (b + Z.of_nat i)) with Some y => y | None => Z_to_bv 8 0 end) (seq 0 n).

  Lemma gzw_rom_slack_length : forall b n, length (gzw_rom_slack b n) = n.
  Proof. intros b n. unfold gzw_rom_slack. rewrite length_map, length_seq. reflexivity. Qed.

  Lemma gzw_rom_slack_at : forall (m : mem) b n, Mem.mem_inv psegsS m -> 0 <= b -> b + Z.of_nat n <= 2^64 ->
    GzRoLitP.ro_bytesb psegsS b (gzw_rom_slack b n) = true -> Mem.bytes_at psegsS m b (gzw_rom_slack b n).
  Proof.
    intros m b n MI B0 BE C.
    apply (Mem.ro_bytes_at psegsS m b); [exact MI | exact B0 | rewrite gzw_rom_slack_length; exact BE |].
    exact (GzRoLitP.ro_bytesb_ok psegsS _ b C).
  Qed.

  Lemma gzw_wrlen_lit : forall m : mem, Mem.mem_inv psegsS m ->
    exists slack : list byte,
      let a := AddrPS.a_gzwrite_1 in let s := GzWrite_m.MSG_INTLEN in
      0 < a /\ a + Z.of_nat (length s) + 8 <= 2^47
      /\ Mem.bytes_at psegsS m a (zbytes (s ++ [0])) /\ Forall (fun c => 0 < c < 256) s /\ Z.of_nat (length s) <= 40
      /\ (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true)
      /\ Mem.bytes_at psegsS m (a + Z.of_nat (length s) + 1) slack
      /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack) <= 7.
  Proof.
    intros m MI.
    pose proof (RoLitP.gz_ro_lits_ok AddrPS.a_gzwrite_1 RoLitP.GzMsg.wr_len
                  ltac:(do 15 right; left; reflexivity)) as (RO & BY & BR).
    change GzWrite_m.MSG_INTLEN with RoLitP.GzMsg.wr_len.
    set (b := AddrPS.a_gzwrite_1 + Z.of_nat (length RoLitP.GzMsg.wr_len) + 1).
    exists (gzw_rom_slack b (Z.to_nat ((- b) mod 8))).
    cbv zeta. fold b.
    assert (LS : Z.of_nat (length RoLitP.GzMsg.wr_len) = 36) by reflexivity.
    split; [lia |]. split; [lia |].
    split; [exact (BY m MI) |]. split; [exact BR |]. split; [lia |]. split; [exact RO |].
    split.
    - apply gzw_rom_slack_at; [exact MI | unfold b; lia | unfold b; rewrite LS; apply Z.leb_le; vm_compute; reflexivity |].
      unfold b. vm_compute. reflexivity.
    - rewrite gzw_rom_slack_length. unfold b. rewrite LS. split; apply Z.leb_le; vm_compute; reflexivity.
  Qed.

   
  Lemma gzw_msg_some_ok : forall (m : mem) (a : Z) (s : list Z) (slack : list byte) (LBs : list block) (sp tp : word)
      (L : N -> option block) (p : Z) (g : gzst),
    0 < a -> a + Z.of_nat (length s) + 8 <= 2^47 ->
    Mem.bytes_at psegsS m a (zbytes (s ++ [0])) -> Forall (fun c => 0 < c < 256) s -> Z.of_nat (length s) <= 40 ->
    (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true) ->
    Mem.bytes_at psegsS m (a + Z.of_nat (length s) + 1) slack ->
    (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack) <= 7 ->
    str_out a (Z.of_nat (length s) + 1) ->
    (forall x, GzOpenS.gz_error_x L p g x -> Mem.ro_addr psegsS (Z_to_bv 64 x) = false) ->
    GzOpenS.cstr psegsS str_out m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
    /\ exists slack' : list byte, GzOpenS.msg_slack psegsS m a s slack'
         /\ GzOpenS.kept_ro psegsS CC.gzc_SYS_B CC.gzc_sched_fp CC.gzc_rclient LBs sp tp a
              (Z.of_nat (length s) + 1 + Z.of_nat (length slack'))
         /\ GzOpenS.msg_avoids_x L p g a (Z.of_nat (length s) + 1 + Z.of_nat (length slack'))
         /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack') <= 2^47.
  Proof.
    intros m a s slack LBs sp tp L p g A0 AE BY BR LEN RO SL SLB SO XNR.
    split. { unfold GzOpenS.cstr, GzCallP.cstr_at. split; [exact BY | split; [exact BR | exact SO]]. }
    split; [exact A0 |]. split; [exact LEN |].
    exists slack. split. { unfold GzOpenS.msg_slack. split; [exact SL | exact (proj1 SLB)]. }
    split. { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply RO. lia. }
    split; [| lia].
    unfold GzOpenS.msg_avoids_x. intros x Hx X. apply XNR in X. rewrite (RO x ltac:(lia)) in X. discriminate X.
  Qed.

   
  Lemma gzw_rheap_not_ro : forall (st : PState) (LBs : list block) (m : mem) (k : block) (x : Z),
    CC.gzc_RHEAP st LBs m -> In k LBs -> blk_addr k <= x < blk_addr k + blk_size k ->
    Mem.ro_addr psegsS (Z_to_bv 64 x) = false.
  Proof.
    intros st LBs m k x HR Hk Hx.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st LBs m k HR Hk) as (A0 & _ & N0 & AT & IM).
    pose proof (@ATOP_hi rc) as AH.
    rewrite DPSImg.p_ro_addr. rewrite Z_to_bv_small by (unfold bv_modulus; cbn; lia).
    destruct IM as [IM | IM].
    - destruct (Z.leb_spec AddrPS.img_lo x); [lia | reflexivity].
    - destruct (Z.leb_spec AddrPS.img_lo x); cbn [andb]; [| reflexivity].
      destruct (Z.ltb_spec x AddrPS.seg2_lo); [lia | reflexivity].
  Qed.

   
  Lemma gzw_errx_not_ro : forall (st : PState) (m : mem) (LB LBL : list block) (L : N -> option block) (p : Z) (g : gzst),
    Mem.mem_inv psegsS m -> gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g -> gz_in_heap L g LBL ->
    CC.gzc_RHEAP st (LB ++ LBL) m ->
    forall x, GzOpenS.gz_error_x L p g x -> Mem.ro_addr psegsS (Z_to_bv 64 x) = false.
  Proof.
    intros st m LB LBL L p g MI GR GH HR x X.
    unfold GzOpenS.gz_error_x in X.
    destruct X as [X | [X | (b & Hf & (b' & k & Hb' & Lb' & Hx))]].
    1, 2: destruct GR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                          & _ & RW & _);
          apply (GzRoLitP.rw_not_ro psegsS m p _ x MI RW);
          cbn [gz_cells cells_size csize c4 c8]; lia.
    destruct Hb' as [Eb | []]. subst b'.
    destruct GH as (_ & HIN & _).
    assert (IB : In b (gz_blks g)).
    { unfold gz_msg_freed in Hf. unfold gz_blks.
      destruct (gz_msg g) as [| b0 sm0]; [discriminate Hf |].
      destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate Hf |]. injection Hf as <-.
      rewrite !in_app_iff. right. right. right. left. left. reflexivity. }
    destruct (HIN b IB) as (k' & Lk' & Ik').
    rewrite Lb' in Lk'. injection Lk' as Ek. subst k'.
    exact (gzw_rheap_not_ro st (LB ++ LBL) m k x HR (in_or_app LB LBL k (or_intror Ik')) Hx).
  Qed.

   
  Definition gzw_k (buf len : Z) (src : list Z) (g1 : gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
    if 2147483648 <=? len
    then ZIface.sbind (GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
           (fun g0 => ZIface.sret (0, g0))
    else GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 buf src len.

   
  Lemma gzw_pass : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (buf len : Z) (src : list Z) (lo B : Z),
    0 < p -> bv_unsigned a1 = buf -> 0 <= len < 2 ^ 32 -> bv_unsigned a2 = GzWriteS.sext32u len ->
    gz_mode g = GZ_WRITE -> (gz_err g = 0 \/ gz_again g <> 0) ->
    AH m d LBL p g ->
    (0 < len < 2 ^ 31 ->
       0 < buf /\ buf + len < 2 ^ 63 /\ bytes_at psegsS m buf (zbytes src) /\ Z.of_nat (length src) = len
       /\ Forall (fun b => 0 <= b < 256) src
       /\ GzCallP.gz_str_kept CC.gzc_SYS_B CC.gzc_sched_fp CC.gzc_rclient LB sp tp buf len
       /\ (forall x, buf <= x < buf + len -> ~ gzfp (CC.gzc_bmap (DState.d_blocks d) LBL) p g x)) ->
    (0 < len < 2 ^ 31 -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX) ->
    CPRE GzWriteDS.GZWRITEF_DEPTH_P GzWriteDS.GZWRITEF_TICKS_D m st d LB LBL ra sp tp fc lo B ->
    implM psegsS (GzWriteS.gzwrite_z g buf src len d) st
      (WP AH ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gzwrite) fc None m (seg_rom psegsS)).
  Proof.
    intros until B. intros P0 Ha1 LR Ha2 HM HEA HAH HWIN HPOS PRE.
    unfold GzWriteS.gzwrite_z, GzWrite_m.gzwrite_m.
    replace (negb (gz_mode g =? GZ_WRITE) || negb (gz_err g =? ZIface.Z_OK) && (gz_again g =? 0)) with false.
    2: { symmetry. rewrite HM, Z.eqb_refl. cbn [negb orb]. destruct HEA as [HE | HA].
         - rewrite HE. reflexivity.
         - apply andb_false_intro2. apply Z.eqb_neq. exact HA. }
    change (fun hk : GH => if false then ZIface.sret (0, g) else
              ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None) (fun g1 => gzw_k buf len src g1 hk))
      with (fun hk : GH => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None) (fun g1 => gzw_k buf len src g1 hk)).
     
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    remember (bv_unsigned sp) as SP eqn:ESPu.
    assert (ESP : sp = wz SP) by (rewrite ESPu; symmetry; apply Z_to_bv_bv_unsigned).
    subst sp.
    pose proof PRE as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL
                        & HBRK) & (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    rewrite <- ESPu in HSTK, HLOD.
    change GzWriteDS.GZWRITEF_DEPTH_P with 16736 in HLOD.
    pose proof (@ATOP_lo rc) as ATL0.
    assert (SPL : ATOP + 16736 <= SP) by (clear - HLOD HATL; lia).
    assert (AT00 : 0 <= ATOP) by (clear - ATL0; lia).
    clear ATL0.
    pose proof HAH as ((Hrep & _ & HWR) & HHEAP).
    destruct (HWR HM) as (HHV & HWI). pose proof (proj1 HWI) as HWOK.
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & HBI & Hc & _ & _ & _ & _ & HRG & _ & _ & _ & HAP).
    pose proof HBI as (kS & LkS & AkS & SkS).
    destruct (CC.gzc_rheap_below st (LB ++ LBL) m kS HR
                (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ LkS)))) as (KB0 & KB1 & KB2).
    pose proof (@ATOP_hi rc) as AT1. pose proof (@ATOP_lo rc) as AT0.
    pose proof (GzWalkKitP.gzk_cells_nth psegsS m p _ 4%nat Hc ltac:(cbn [gz_cells length]; lia)) as CMD.
    pose proof (GzWalkKitP.gzk_cells_nth psegsS m p _ 14%nat Hc ltac:(cbn [gz_cells length]; lia)) as CAG.
    pose proof (GzWalkKitP.gzk_cells_nth psegsS m p _ 23%nat Hc ltac:(cbn [gz_cells length]; lia)) as CER.
    cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in CMD, CAG, CER.
    change (Z.of_nat 24) with 24 in CMD. change (Z.of_nat 76) with 76 in CAG. change (Z.of_nat 120) with 120 in CER.
    pose proof HRG as HRG'. unfold gz_ranges, gz_s32, gz_u32, gz_s64 in HRG'.
    destruct HRG' as (_ & _ & RMD & _ & _ & _ & _ & _ & _ & RAG & _ & _ & _ & _ & _ & _ & _ & _ & RER & _).
    rewrite HM in CMD. unfold GZ_WRITE in CMD.
    assert (PR : 0 < p /\ p + 248 <= ATOP) by (clear - P0 AkS SkS KB2; lia).
     
    eapply implM_evt; [| intros ms' Hms; exact Hms].
    apply (gw_ptr _ p); [clear - PR AT1; lia |].
    match goal with |- evt _ ?P _ =>
      assert (K24 : forall x13 : word,
        evt psegsS P
          (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 x13 (wz 31153) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 t3 t4 t5 t6)
              F (wz GW_24) fc None m (seg_rom psegsS)))
    end.
    2: { destruct (Z.eq_dec (gz_err g) 0) as [E0 | E0].
         - rewrite E0 in CER.
           apply (gw_pass0 _ p); [clear - PR; lia | clear - PR AT1; lia | exact CMD | exact CER | apply K24].
         - destruct HEA as [HE | HA]; [contradiction |].
           apply (gw_pass1 _ p (gz_err g) (gz_again g));
             [clear - PR; lia | clear - PR AT1; lia | clear - RER; lia | exact E0 | clear - RAG; lia | exact HA
             | exact CMD | exact CER | exact CAG | apply K24]. }
    intros x13.
    apply (gw_pro _ SP lo); [exact HMI | exact HSTK | lia |].
    intros m1 MU1 WM1 MI1 ST1 FR1.
    apply gw_clr. apply evt_done.
    eapply (@GzErrCallSegP.gz_error_call_segP rc CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
              CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_bmap CC.gzc_rclient str_out
              GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P
              CC.gzc_rheap_frame CC.gzc_rheap_below CC.gzc_rauxv_frame CC.gzc_sched_frame CC.gzc_sched_below
              CC.gzc_prelro_frame (@GzRpresLawsP.gz_tls_belowP rc) CC.gzc_rpres_client CC.gzc_rclient_above
              LibBlkMap.bmap_In GzBmapLawsInstP.bmap_lookup_inst GZE
              (Z * gzst) (gzw_k buf len src) ZIface.Z_OK None 8 8 (fun g1 => gz_blks g1) (fun _ _ _ => True)
              GzWriteDS.GZWRITEF_DEPTH_P GzWriteDS.GZWRITEF_TICKS_D 32 m m1 st d LB LBL ra).
    - exact PRE.
    - lia.
    - lia.
    - reflexivity.
    - change GzWriteDS.GZERROR_DEPTH_P with 8240. lia.
    - change GzWriteDS.GZERROR_DEPTH_P with 8240. change GzWriteDS.GZWRITEF_DEPTH_P with 16736. lia.
    - change GzOpenS.GZERROR_TICKS with 1. change GzWriteDS.GZWRITEF_TICKS_D with 32. lia.
    - rewrite unsigned_lit by (clear - SPR SPL AT00; lia). clear - SPR SPL AT00; lia.
    - unfold GW_50. vm_compute. reflexivity.
    - exact MU1.
    - exact WM1.
    - exact MI1.
    - exact ST1.
    - exact FR1.
    - reflexivity.
    - apply unsigned_lit. lia.
    - reflexivity.
    - unfold gz_s32, ZIface.Z_OK. lia.
    - reflexivity.
    - exact (proj2 (proj2 (proj2 HWOK))).
    - apply (GzStateP.gzrep_agree psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m1 _ _ p g
               GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame Hrep WM1 (fun _ _ => eq_refl)).
      intros a Ha. pose proof (gzw_fp_below st LB LBL m d p g a HR HBI HHEAP Ha) as FA.
      apply MU1. cbn [outside]. rewrite Mem.wa_unsigned by (clear - FA AT1; lia). split; [clear - FA SPL; lia | exact I].
    - exact (gzw_in_heap_app _ _ _ _ HHEAP).
    - exact (proj1 (proj2 HWOK)).
    - exact (sys_cells_wf _ _ _ _ HSYS).
    -  
      intros g1 kept (_ & alloc & Eg1).
      pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None alloc HWOK) as HWOK1. rewrite <- Eg1 in HWOK1.
      unfold gzw_k. destruct (2147483648 <=? len) eqn:L31.
      + eapply (GzRunFacts.gz_runL_weaken (1 + 0) (1 + 0) 8 8); [lia | lia | intros r k H; exact H |].
        eapply (GzRunFacts.gz_runL_bind 1 1 0 0); [lia | |].
        * apply (GzErrorRun.gz_error_runL ZHooksD.G0 g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) (gz_blks g1)
                   (proj1 (proj2 HWOK1)) (Permutation_refl _)).
          intros sm E b. injection E as <-.
          exact (GzErrCallSegP.gzerr_req_ok g1 GzWrite_m.MSG_INTLEN (proj2 (proj2 (proj2 HWOK1))) ltac:(cbn; lia) b).
        * intros g2 k _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
      + apply Z.leb_gt in L31.
        destruct (Z.eq_dec len 0) as [L0 | L0].
        * subst len. unfold GzWrite_m.gz_write_m. cbn [Z.eqb]. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
        * destruct (HWIN ltac:(lia)) as (_ & _ & _ & LS & BY & _).
          eapply (GzRunFacts.gz_runL_weaken 8 8 8 8); [lia | lia | intros r k H; exact I |].
          apply (GzPutRunPf.write_runL GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g1 buf src len HWOK1
                   ltac:(lia) ltac:(unfold GzWrite_m.zlen; lia)).
          unfold GzWrite_m.byte_list. exact BY.
    -  
      intros g1. unfold gzw_k. destruct (2147483648 <=? len).
      + apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
                 (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))).
        * apply GzWriteRunPf.lfr_error_h.
        * intros g2. apply GzRunFacts.gz_lfr_ret.
      + destruct (GzWriteRunPf.gz_write_lfr ZHooksD.G0 g1 0 buf src len) as (_ & _ & _ & H & _). exact H.
    -  
      intros g1 d1 st1 m2 LBL1 F1 fc1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
             (alloc & Eg1) FAG CP1 BK1 LK1 LKP1 REP1 IH1 FR2 SCH1 CFG1 ALC1 SYS1 ERR1 OLD1 FRESH1.
      pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None alloc HWOK) as HWOK1. rewrite <- Eg1 in HWOK1.
      assert (E50 : 0 <= GW_50 < 2^64) by (unfold GW_50; vm_compute; split; congruence).
      rewrite (MState.ret_pc_even GW_50 E50 ltac:(unfold GW_50; vm_compute; reflexivity)).
      assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite SYS1; exact (sys_cells_wf _ _ _ _ HSYS)).
      pose proof (bv_unsigned_in_range _ a1) as BUFR. rewrite Ha1 in BUFR. unfold bv_modulus in BUFR.
      assert (A1 : a1 = wz buf) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
      subst a1.
           
          pose proof CP1 as CP10.
          destruct CP1 as ((MI2 & STK2 & _ & HR2 & HLR2 & RP2 & _ & _ & _ & LK1C) & _ & HND2 & HIDS2).
          rewrite unsigned_lit in STK2 by (clear - SPR SPL AT00; lia).
          pose proof REP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HBI1 & _).
          assert (EG1 : gz_mode g1 = gz_mode g /\ gz_have g1 = gz_have g /\ gz_pos g1 = gz_pos g
                        /\ gz_skip g1 = gz_skip g /\ gz_size g1 = gz_size g /\ gz_in g1 = gz_in g
                        /\ gz_next_in g1 = gz_next_in g)
            by (rewrite Eg1; cbn; repeat split).
          destruct EG1 as (EM1 & EH1 & EP1 & ES1 & EZ1 & EI1 & EN1).
          assert (XINC : forall a, GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a ->
                           gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
            by (intros a; exact (gzw_errx_fp _ p g a HAP HBI)).
          assert (XB : forall a, gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a)
            by (intros a; exact (gzw_fp_in_blks _ p g LB LBL a (fun b k => LibBlkMap.bmap_In _ _ _ _) HBI)).
          assert (XT : forall i, 0 <= i < 8 -> ~ gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g (bv_unsigned tp - 48 + i)).
          { rewrite HTP. eapply GzDpostSeqP.gz_tls_off_X; [exact (@GzRpresLawsP.gz_rheap_tls_P rc) | exact HR | exact XB]. }
          assert (STF2 : stk psegsS m2 (SP + -32) SP).
          { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR2) as SF. cbn [cells_size csize] in SF.
            match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
           
          assert (F2 : GzCallP.gz_call_post psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
                         CC.gzc_sched_fp CC.gzc_rauxv_ok (wz SP) tp LB LBL (gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g)
                         lo m st1 d1 m2 LBL1 fc1 B
                       /\ CPRE (32 + GzWriteDS.GZWRITE_DEPTH_P) GzWriteDS.GZWRITE_TICKS_D m2 st1 d1 LB LBL1 ra (wz SP) tp fc1
                            lo B).
          { eapply (@G_fold2.fold2_mid rc psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
                      CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient
                      CC.gzc_rheap_hstore CC.gzc_rheap_below CC.gzc_rpres_x CC.gzc_rauxv_hstore CC.gzc_sched_frame
                      CC.gzc_sched_below CC.gzc_heap_apart_xsys CC.gzc_rpres_trans CC.gzc_rpres_weaken CC.gzc_prelro_rpres
                      CC.gzc_rpres_client CC.gzc_tls_client
                      GzWriteDS.GZWRITEF_DEPTH_P GzWriteDS.GZWRITEF_TICKS_D _ _ m st d LB LBL ra ra (wz SP) (wz (SP + -32))
                      tp fc lo B m1 m2 m2 _ (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) st1 d1 LBL1
                      fc1).
            - exact PRE.
            - rewrite !unsigned_lit by (clear - SPR SPL AT00; lia). change GzWriteDS.GZWRITEF_DEPTH_P with 16736.
              clear - SPR SPL AT00; lia.
            - intros x Hx _. apply MU1. cbn [outside]. rewrite !unsigned_lit in Hx by (clear - SPR SPL AT00; lia).
              split; [clear - Hx; lia | exact I].
            - exact WM1.
            - exact CP10.
            - intros x _ _. reflexivity.
            - apply wmono_refl.
            - exact MI2.
            - rewrite !unsigned_lit by (clear - SPR SPL AT00; lia). exact STF2.
            - exact XINC.
            - exact XB.
            - exact XT.
            - change GzWriteDS.GZWRITE_DEPTH_P with 16704. change GzWriteDS.GZWRITEF_DEPTH_P with 16736. lia.
            - exact HRA.
            - exact SCH1.
            - exact CFG1.
            - clear - ALC1; lia.
            - change GzWriteDS.GZWRITE_TICKS_D with 24. change GzOpenS.GZERROR_TICKS with 1 in ALC1.
              change GzWriteDS.GZWRITEF_TICKS_D with 32 in HANT. clear - ALC1 HANT; lia. }
          destruct F2 as (CPm & CPn).
           
          assert (KP : DrvAgree.magree psegsS (fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144) m m2).
          { intros a Ha Pa.
            assert (FA : 0 <= a < ATOP)
              by (apply (gzw_fp_below st LB LBL m d p g a HR HBI HHEAP); left; clear - Pa; lia).
            destruct (DrvAgree.magree_of_munch psegsS _ m m1 MU1 WM1 a Ha
                        ltac:(cbn [outside]; split; [clear - FA SPL; lia | exact I])) as (K1 & V1).
            destruct (CC.gzc_rpres_blk (LB ++ LBL) _ _ m1 m2 a RP2 Ha) as (K2 & V2).
            - exists kS. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ LkS) | clear - Pa AkS SkS; lia].
            - intros [Xa | Sa].
              + destruct Xa as [Xa | [Xa | (b & FB & (b' & k & Ib & Lk & Ka))]]; [lia | lia |].
                destruct Ib as [<- | []].
                assert (OWb : In b (gz_owned g)).
                { unfold gz_msg_freed in FB. unfold gz_owned, gz_blks. cbn [tl app].
                  destruct (gz_msg g) as [| b0 sm0]; [discriminate FB |].
                  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate FB |]. injection FB as <-.
                  right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
                pose proof (HAP b k OWb Lk) as HD. clear - HD Ka Pa. lia.
              + apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR); [| rewrite <- HTP; exact Sa].
                exists kS. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ LkS) | clear - Pa AkS SkS; lia].
            - split; [rewrite K2; exact K1 | intros V; exact (V2 (V1 V))]. }
          assert (HWI1 : GzCallP.gz_whinv psegsS m2 (LibBlkMap.bmap (DState.d_blocks d1) LBL1) p g1)
            by exact (G_put_post.whinv_keep GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m2 _ _ p g g1 HWI Hrep REP1 EI1 EN1 EZ1
                        HWOK1 KP).
          assert (WH1 : WH m2 d1 LBL1 p g1).
          { split; [rewrite EM1; exact HM |]. split; [exact REP1 |]. split; [rewrite EH1; exact HHV |].
            split; [exact HWI1 | exact IH1]. }
           
          assert (X2X : forall a, gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL1) p g1 a ->
                          gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a).
          { intros a Fa. pose proof IH1 as IH1'. rewrite Eg1 in Fa, IH1'.
            exact (G_fp_keep.gzfp_keep_err0 CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_bmap GzBmapLawsInstP.bmap_lookup_inst
                     (@GzBmapLawsInstP.rheap_nodup_P rc) d d1 LB LBL LBL1 st1 m2 p g alloc a HL HLR2 HR2 HHEAP IH1' LK1
                     LKP1 Fa). }
      unfold gzw_k. destruct (2147483648 <=? len) eqn:L31.
      +  
        apply Z.leb_le in L31.
        assert (A2 : a2 = wz (len + (2 ^ 64 - 2 ^ 32))).
        { rewrite <- (Z_to_bv_bv_unsigned a2), Ha2. unfold GzWriteS.sext32u.
          rewrite (proj2 (Z.ltb_ge len (2 ^ 31)) ltac:(lia)). reflexivity. }
        subst a2.
        eapply implM_evt; [| intros ms' Hms; exact Hms].
        apply (gw_lenneg _ (len + (2 ^ 64 - 2 ^ 32))); [clear - LR L31; lia |]. apply evt_done.
        pose proof REP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                            & _ & _ & _ & _ & HAP1).
         
        assert (CPe : CPRE GzWriteDS.GZERROR_DEPTH_P GzOpenS.GZERROR_TICKS m2 st1 d1 LB LBL1 (wz GW_88)
                        (wz (SP + -32)) tp fc1 lo B).
        { eapply (GzDpostSeqP.gz_call_pre_push psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                    CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rheap_frame CC.gzc_rauxv_frame
                    CC.gzc_sched_frame CC.gzc_sched_below CC.gzc_prelro_frame (@GzRpresLawsP.gz_tls_belowP rc)
                    (32 + GzWriteDS.GZWRITE_DEPTH_P) GzWriteDS.GZWRITE_TICKS_D GzWriteDS.GZERROR_DEPTH_P
                    GzOpenS.GZERROR_TICKS m2 m2 st1 d1 LB LBL1 ra (wz GW_88) (wz SP) tp fc1 (SP + -32) lo B CPn).
          all: rewrite ?unsigned_lit by (clear - SPR SPL AT00; lia).
          all: change GzWriteDS.GZWRITE_DEPTH_P with 16704; change GzWriteDS.GZERROR_DEPTH_P with 8240.
          - clear; lia.
          - clear - SPR SPL AT00; lia.
          - clear - SPR SPL AT00; lia.
          - clear - SPR SPL AT00 HLOD; lia.
          - replace (SP - (SP + -32)) with 32 by (clear; lia). reflexivity.
          - change GzOpenS.GZERROR_TICKS with 1. change GzWriteDS.GZWRITE_TICKS_D with 24. clear; lia.
          - unfold GW_88. vm_compute. reflexivity.
          - exact (munch_refl _ m2).
          - apply wmono_refl.
          - exact MI2.
          - exact STK2. }
         
        eapply (G_lkeep2.lkeep_wrap _ _ 1 1 (gz_blks g1) (fun _ _ => True) d1 st1 _ _).
        { eapply (GzRunFacts.gz_runL_weaken (1 + 0) (1 + 0) 1 1); [lia | lia | intros r k H; exact H |].
          eapply (GzRunFacts.gz_runL_bind 1 1 0 0); [lia | |].
          - apply (GzErrorRun.gz_error_runL ZHooksD.G0 g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) (gz_blks g1)
                     (proj1 (proj2 HWOK1)) (Permutation_refl _)).
            intros sm E b. injection E as <-.
            exact (GzErrCallSegP.gzerr_req_ok g1 GzWrite_m.MSG_INTLEN (proj2 (proj2 (proj2 HWOK1))) ltac:(cbn; lia) b).
          - intros g2 k _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]. }
        { exact SW1. }
        { exact (proj1 IH1). }
        { intros b Ib. destruct (proj1 (proj2 IH1) b Ib) as (k & Lk & _).
          exact (GzKeepSeqP.lookup_some_in_k _ b _ (GzBmapLawsInstP.bmap_lookup_inst _ _ b k HLR2 Lk)). }
        { exact HND2. }
        { exact (proj1 HIDS2). }
        { clear - ALC1 HAN0; lia. }
        { change GzOpenS.GZERROR_TICKS with 1 in ALC1. change GzWriteDS.GZWRITEF_TICKS_D with 32 in HANT.
          clear - ALC1 HANT; lia. }
         
        eapply (@GzErrCallSegP.gz_error_call_segP_next rc CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
                  CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_bmap CC.gzc_rclient str_out
                  GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P
                  CC.gzc_rpres_client CC.gzc_rclient_above LibBlkMap.bmap_In GzBmapLawsInstP.bmap_lookup_inst GZE
                  (Z * gzst) (fun g0 _ => ZIface.sret (0, g0)) GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) 0 0
                  (fun g0 => gz_blks g0) (fun _ _ _ => True) 32 m2 st1 d1 LB LBL1).
        { exact CPe. }
        { rewrite unsigned_lit by (clear - SPR SPL AT00; lia). replace (SP + -32) with (SP - 32) by (clear; lia).
          reflexivity. }
        { exact FR2. }
        { reflexivity. }
        { intros a Ha. split.
          - intros Xa. pose proof (gzw_errx_fp _ p g1 a HAP1 HBI1 Xa) as Fa.
            pose proof (gzw_fp_below st1 LB LBL1 m2 d1 p g1 a HR2 HBI1 IH1 Fa) as FB. clear - FB Ha SPL. lia.
          - eapply (@GzWalkKitP.gzk_frame_not_xsys rc psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_lbl_rel
                      CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_sched_below
                      GzWriteDS.GZWRITEF_DEPTH_P GzWriteDS.GZWRITEF_TICKS_D 32);
              [change GzWriteDS.GZWRITEF_DEPTH_P with 16736; clear; lia | exact PRE
              | rewrite unsigned_lit by (clear - SPR SPL AT00; lia); clear - Ha; lia]. }
        { apply unsigned_lit. clear - PR AT1; lia. }
        { reflexivity. }
        { unfold gz_s32, GzWrite_m.ZW_DATA_ERROR. clear; lia. }
        { rewrite unsigned_lit by (vm_compute; split; congruence).
          destruct (gzw_wrlen_lit m2 MI2) as (slack & A0 & AE & BY & BR & LEN & RO & SL & SLB).
          apply (gzw_msg_some_ok m2 AddrPS.a_gzwrite_1 GzWrite_m.MSG_INTLEN slack (LB ++ LBL1) (wz (SP + -32)) tp
                   (LibBlkMap.bmap (DState.d_blocks d1) LBL1) p g1 A0 AE BY BR LEN RO SL SLB).
          - apply GZ_STR_OUT_RO; [clear; lia |]. intros x Hx. apply RO. clear - Hx; lia.
          - exact (gzw_errx_not_ro st1 m2 LB LBL1 _ p g1 MI2 REP1 IH1 HR2). }
        { exact (proj2 (proj2 (proj2 HWOK1))). }
        { exact REP1. }
        { exact (gzw_in_heap_app _ _ _ _ IH1). }
        { exact (proj1 (proj2 HWOK1)). }
        { exact SW1. }
        { intros g2 kept _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]. }
        { intros g2. apply GzRunFacts.gz_lfr_ret. }
         
        intros g2 d2 st2 m3 LBL2 F3 fc3 u0 u1 u2 ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6
               (alloc2 & Eg2) _ CP3 BK3 LK3 _ REP3 IH3 FR3 _ _ _ _ _ _ _.
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ d2 st2 _ _)).
        apply implM_ret.
        assert (E88 : 0 <= GW_88 < 2^64) by (unfold GW_88; vm_compute; split; congruence).
        rewrite (MState.ret_pc_even GW_88 E88 ltac:(unfold GW_88; vm_compute; reflexivity)).
        pose proof CP3 as CP30.
        destruct CP3 as ((MI3 & STK3 & _ & HR3 & HLR3 & RP3 & _ & _ & _ & LK3C) & _ & HND3 & HIDS3).
        rewrite unsigned_lit in STK3 by (clear - SPR SPL AT00; lia).
        assert (STF3 : stk psegsS m3 (SP + -32) SP).
        { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR3) as SF. cbn [cells_size csize] in SF.
          match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
        assert (XE2 : forall a, GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d1) LBL1) p g1 a ->
                        gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a)
          by (intros a Xa; exact (X2X a (gzw_errx_fp _ p g1 a HAP1 HBI1 Xa))).
        apply gw_ret0f.
        apply (gw_epi _ SP lo 0 ra s0 s1 s2 m3);
          [clear; lia | exact MI3 | exact STK3 | clear - HLOD SPL HATL; lia | exact FR3 |].
        intros ST4. apply evt_done. cbv beta. intros OLD13.
        unfold GzWriteS.gz_w_post. cbv beta iota.
        do 14 eexists. exists F3, fc3, m3, LBL2.
        split; [reflexivity |].
        split.
        { eapply (@G_fold2.fold2_end rc psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
                    CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0
                    CC.gzc_rheap_hstore CC.gzc_rheap_below CC.gzc_rpres_x CC.gzc_rauxv_hstore CC.gzc_sched_frame
                    CC.gzc_sched_below CC.gzc_heap_apart_xsys CC.gzc_rpres_trans CC.gzc_rpres_weaken CC.gzc_rpres_list
                    (32 + GzWriteDS.GZWRITE_DEPTH_P) GzWriteDS.GZWRITE_TICKS_D m m2 st1 d1 LB LBL LBL1 ra (wz SP)
                    (wz (SP + -32)) tp fc1 lo B _ _ m3 m3 st2 d2 LBL2 fc3 CPm CPn).
          - rewrite !unsigned_lit by (clear - SPR SPL AT00; lia). change GzWriteDS.GZWRITE_DEPTH_P with 16704.
            clear - SPR SPL AT00; lia.
          - exact CP30.
          - intros x _ _. reflexivity.
          - apply wmono_refl.
          - exact MI3.
          - rewrite !unsigned_lit by (clear - SPR SPL AT00; lia). exact STF3.
          - exact XE2. }
        split.
        { intros x e Hx. destruct (BK1 x e Hx) as [Hx1 | ALL1].
          - destruct (BK3 x e Hx1) as [Hx2 | ALL3]; [left; exact Hx2 |].
            right. intros k Ik Ek a Ha. destruct (LK1C k Ik) as [Ik1 | ALLX].
            + exact (XE2 a (ALL3 k Ik1 Ek a Ha)).
            + exact (XINC a (ALLX a Ha)).
          - right. intros k Ik Ek a Ha. exact (XINC a (ALL1 k Ik Ek a Ha)). }
        split.
        { exact (G_lkeep2.lkeep_comp CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_bmap CC.gzc_bmap_keep
                   (@GzBmapLawsInstP.rheap_nodup_P rc) d d1 d2 LBL LBL1 LBL2 LB st1 m2 HL HLR2 HR2 LK1 LK3 OLD13
                   (proj1 HIDS) ltac:(clear - ALC1; lia)). }
         
        assert (EG2 : gz_mode g2 = gz_mode g1 /\ gz_have g2 = gz_have g1 /\ gz_size g2 = gz_size g1
                      /\ gz_in g2 = gz_in g1 /\ gz_next_in g2 = gz_next_in g1)
          by (rewrite Eg2; destruct alloc2; cbn; repeat split).
        destruct EG2 as (EM2 & EH2 & EZ2 & EI2 & EN2).
        pose proof (GzErrorRun.gz_error_m_wokw g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) alloc2 HWOK1)
          as HWOK2. rewrite <- Eg2 in HWOK2.
        pose proof REP1 as (pa1 & ma1 & ia1 & oa1 & nx1 & st01 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & pd11 & pd21
                            & zr11 & zr21 & (kS1 & LkS1 & AkS1 & SkS1) & _).
        assert (KP2 : DrvAgree.magree psegsS (fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144) m2 m3).
        { intros a Ha Pa.
          destruct (CC.gzc_rpres_blk (LB ++ LBL1) _ _ m2 m3 a RP3 Ha) as (K2 & V2).
          - exists kS1. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ LkS1) | clear - Pa AkS1 SkS1; lia].
          - intros [Xa | Sa].
            + destruct Xa as [Xa | [Xa | (b & FB & (b' & k & Ib & Lk & Ka))]]; [clear - Xa Pa; lia | clear - Xa Pa; lia |].
              destruct Ib as [<- | []].
              assert (OWb : In b (gz_owned g1)).
              { unfold gz_msg_freed in FB. unfold gz_owned, gz_blks. cbn [tl app].
                destruct (gz_msg g1) as [| b0 sm0]; [discriminate FB |].
                destruct (gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate FB |]. injection FB as <-.
                right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
              pose proof (HAP1 b k OWb Lk) as HD. clear - HD Ka Pa AkS1. lia.
            + apply (CC.gzc_heap_apart_xsys st1 (LB ++ LBL1) m2 a HR2); [| rewrite <- HTP; exact Sa].
              exists kS1. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ LkS1) | clear - Pa AkS1 SkS1; lia].
          - split; [exact K2 | exact V2]. }
        assert (HWI2 : GzCallP.gz_whinv psegsS m3 (LibBlkMap.bmap (DState.d_blocks d2) LBL2) p g2)
          by exact (G_put_post.whinv_keep GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2 m3 _ _ p g1 g2 HWI1 REP1 REP3 EI2 EN2
                      EZ2 HWOK2 KP2).
        split; [| exact IH3]. split; [exact REP3 |]. split.
        { intros HRd. rewrite EM2, EM1, HM in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd. }
        { intros _. split; [rewrite EH2, EH1; exact HHV | exact HWI2]. }
      +  
        apply Z.leb_gt in L31.
        assert (A2 : a2 = wz len).
        { rewrite <- (Z_to_bv_bv_unsigned a2), Ha2. unfold GzWriteS.sext32u.
          rewrite (proj2 (Z.ltb_lt len (2 ^ 31)) ltac:(lia)). reflexivity. }
        subst a2.
        eapply implM_evt; [| intros ms' Hms; exact Hms].
        apply (gw_len _ len); [lia |]. apply evt_done.

           
          assert (CPw : CPRE GzWriteDS.GZWRITE_DEPTH_P GzWriteDS.GZWRITE_TICKS_D m2 st1 d1 LB LBL1 (wz GW_64)
                          (wz (SP + -32)) tp fc1 lo B).
          { eapply (GzDpostSeqP.gz_call_pre_push psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                      CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rheap_frame CC.gzc_rauxv_frame
                      CC.gzc_sched_frame CC.gzc_sched_below CC.gzc_prelro_frame (@GzRpresLawsP.gz_tls_belowP rc)
                      (32 + GzWriteDS.GZWRITE_DEPTH_P) GzWriteDS.GZWRITE_TICKS_D GzWriteDS.GZWRITE_DEPTH_P
                      GzWriteDS.GZWRITE_TICKS_D m2 m2 st1 d1 LB LBL1 ra (wz GW_64) (wz SP) tp fc1 (SP + -32) lo B CPn).
            all: rewrite ?unsigned_lit by (clear - SPR SPL AT00; lia).
            all: change GzWriteDS.GZWRITE_DEPTH_P with 16704.
            - lia.
            - lia.
            - lia.
            - lia.
            - replace (SP - (SP + -32)) with 32 by lia. reflexivity.
            - lia.
            - unfold GW_64. vm_compute. reflexivity.
            - exact (munch_refl _ m2).
            - apply wmono_refl.
            - exact MI2.
            - exact STK2. }

           
          assert (KW : forall (r : Z * gzst) (d2 : DS) (st2 : PState) (ms1 : machine_state),
                    0 <= fst r <= len ->
                    WP WH (wz GW_64) (wz (SP + -32)) gp tp (wz p) (wz buf) (wz len) s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B
                       p m2 g1 d1 (r, d2) st2 ms1 ->
                    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun _ : GH => ZIface.sret r) d2) st2
                      (fun (r' : (Z * gzst) * DS) (s' : PState) (ms' : machine_state) =>
                         GzKeepSeqP.gz_oldkeep d1 (snd r') ->
                         WP AH ra (wz SP) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d r' s' ms') ms1).
          { intros r d2 st2 ms1 RR HP.
            apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ d2 st2 _ _)).
            apply implM_ret.
            destruct r as [r0 g2]. cbn [fst] in RR.
            unfold GzWriteS.gz_w_post in HP. cbv beta iota in HP.
            destruct HP as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 & LBL3
                            & EMS & CP3 & BK3 & LK3 & WH3).
            subst ms1.
            assert (E64 : 0 <= GW_64 < 2^64) by (unfold GW_64; vm_compute; split; congruence).
            rewrite (MState.ret_pc_even GW_64 E64 ltac:(unfold GW_64; vm_compute; reflexivity)).
            pose proof CP3 as CP30.
            destruct CP3 as ((MI3 & STK3 & _ & HR3 & HLR3 & RP3 & _ & _ & _ & LK3C) & _ & HND3 & HIDS3).
            rewrite unsigned_lit in STK3 by (clear - SPR SPL AT00; lia).
            assert (FR3 : rw_cells psegsS m3 (SP + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
            { eapply (GzWalkKitP.gzk_keep_frame psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                        CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_rclient CC.gzc_rpres_client
                        CC.gzc_rclient_above);
                [exact CP30 | rewrite unsigned_lit by (clear - SPR SPL AT00; lia); reflexivity | | exact FR2].
              intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 32) with 32 in Ha. split.
              - intros Fa. pose proof (gzw_fp_below st1 LB LBL1 m2 d1 p g1 a HR2 HBI1 IH1 Fa) as FB.
                clear - FB Ha SPL. lia.
              - eapply (@GzWalkKitP.gzk_frame_not_xsys rc psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_lbl_rel
                          CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_sched_below
                          GzWriteDS.GZWRITEF_DEPTH_P GzWriteDS.GZWRITEF_TICKS_D 32);
                  [change GzWriteDS.GZWRITEF_DEPTH_P with 16736; clear; lia | exact PRE
                  | rewrite unsigned_lit by (clear - SPR SPL AT00; lia); clear - Ha; lia]. }
            assert (STF3 : stk psegsS m3 (SP + -32) SP).
            { pose proof (Frame.stk_of_rw_cells _ _ _ _ FR3) as SF. cbn [cells_size csize] in SF.
              match type of SF with stk _ _ _ ?h => replace h with SP in SF by (cbn; lia) end. exact SF. }
            apply gw_aw.
            apply (gw_epi _ SP lo r0 ra s0 s1 s2 m3);
              [clear - RR L31; lia | exact MI3 | exact STK3 | clear - HLOD SPL HATL; lia | exact FR3 |].
            intros ST4. apply evt_done. cbv beta. intros OLD13.
            unfold GzWriteS.gz_w_post. cbv beta iota.
            do 14 eexists. exists F3, fc3, m3, LBL3.
            split; [reflexivity |].
            split.
            { eapply (@G_fold2.fold2_end rc psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
                        CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0
                        CC.gzc_rheap_hstore CC.gzc_rheap_below CC.gzc_rpres_x CC.gzc_rauxv_hstore CC.gzc_sched_frame
                        CC.gzc_sched_below CC.gzc_heap_apart_xsys CC.gzc_rpres_trans CC.gzc_rpres_weaken CC.gzc_rpres_list
                        (32 + GzWriteDS.GZWRITE_DEPTH_P) GzWriteDS.GZWRITE_TICKS_D m m2 st1 d1 LB LBL LBL1 ra (wz SP)
                        (wz (SP + -32)) tp fc1 lo B _ _ m3 m3 st2 d2 LBL3 fc3 CPm CPn).
              - rewrite !unsigned_lit by (clear - SPR SPL AT00; lia). change GzWriteDS.GZWRITE_DEPTH_P with 16704.
                clear - SPR SPL AT00; lia.
              - exact CP30.
              - intros x _ _. reflexivity.
              - apply wmono_refl.
              - exact MI3.
              - rewrite !unsigned_lit by (clear - SPR SPL AT00; lia). exact STF3.
              - exact X2X. }
            split.
            { intros x e Hx. destruct (BK1 x e Hx) as [Hx1 | ALL1].
              - destruct (BK3 x e Hx1) as [Hx2 | ALL3]; [left; exact Hx2 |].
                right. intros k Ik Ek a Ha. destruct (LK1C k Ik) as [Ik1 | ALLX].
                + exact (X2X a (ALL3 k Ik1 Ek a Ha)).
                + exact (XINC a (ALLX a Ha)).
              - right. intros k Ik Ek a Ha. exact (XINC a (ALL1 k Ik Ek a Ha)). }
            split.
            { exact (G_lkeep2.lkeep_comp CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_bmap CC.gzc_bmap_keep
                       (@GzBmapLawsInstP.rheap_nodup_P rc) d d1 d2 LBL LBL1 LBL3 LB st1 m2 HL HLR2 HR2 LK1 LK3 OLD13
                       (proj1 HIDS) ltac:(lia)). }
            destruct WH3 as (HM3 & REP3 & HH3 & HWI3 & HHEAP3).
            split; [| exact HHEAP3]. split; [exact REP3 |]. split.
            { intros HRd. rewrite HM3 in HRd. unfold GZ_WRITE, GZ_READ in HRd. discriminate HRd. }
            { intros _. exact (conj HH3 HWI3). } }
          destruct (Z.eq_dec len 0) as [L0 | L0].
          {  
            subst len.
            assert (RUN0 : (fun hk : GH => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 buf src 0)
                             (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1) = Prog.MRet ((0, g1), ZHooksS.gs0 d1))
              by reflexivity.
            apply (zliftS_bind_ret _ ZHooksD.G0 _ d1 (0, g1) (ZHooksS.gs0 d1) st1 _ _ RUN0).
            eapply (G_lkeep2.lkeep_wrap _ _ 0 0 (gz_blks g1) (fun _ _ => True) d1 st1 _ _).
            { eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0) 0 0); [lia | lia | intros r k H; exact H |].
              eapply (GzRunFacts.gz_runL_bind 0 0 0 0) with (R1 := fun _ _ => True);
                [lia | apply GzRunFacts.gz_runL_ret; [lia | lia | exact I] |].
              intros r k _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]. }
            { exact SW1. }
            { exact (proj1 IH1). }
            { intros b Ib. destruct (proj1 (proj2 IH1) b Ib) as (k & Lk & _).
              exact (GzKeepSeqP.lookup_some_in_k _ b _ (GzBmapLawsInstP.bmap_lookup_inst _ _ b k HLR2 Lk)). }
            { exact HND2. }
            { exact (proj1 HIDS2). }
            { lia. }
            { change GzOpenS.GZERROR_TICKS with 1 in ALC1. change GzWriteDS.GZWRITEF_TICKS_D with 32 in HANT. lia. }
            refine (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsS _ _ ZHooksD.G0
                      (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 buf src 0)
                      (fun a _ => ZIface.sret a) d1 (0, g1) (DState.d_alloc_n d1) (DslZlibS.zt_sys (DState.d_t d1))
                      (DslZlibS.zt_errno (DState.d_t d1)) [] (0, g1) (DState.d_alloc_n d1)
                      (DslZlibS.zt_sys (DState.d_t d1)) (DslZlibS.zt_errno (DState.d_t d1)) [] st1
                      (WP WH (wz GW_64) (wz (SP + -32)) gp tp (wz p) (wz buf) (wz 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1
                         lo B p m2 g1 d1) _ _ RUN0 (fun l => eq_refl) _ _).
            - change (fun hk : GH => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 buf src 0)
                with (fun hk : GH => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 buf [] 0).
              eapply HWRITE.
              + apply unsigned_lit. lia.
              + apply unsigned_lit. lia.
              + reflexivity.
              + lia.
              + intros H; lia.
              + exact WH1.
              + rewrite EP1, ES1, EH1.
                pose proof HRG as HRG2. unfold gz_ranges in HRG2.
                destruct HRG2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HPB).
                destruct HPB as (_ & HPB). lia.
              + unfold bytes_at. cbn. split; [lia | split; [lia | intros i Hi; lia]].
              + cbn. lia.
              + constructor.
              + intros x Hx. cbn in Hx. lia.
              + intros x Hx. cbn in Hx. lia.
              + exact CPw.
            - intros d1' s1' ms1 HQ1 _ _ _ _ _. exact (KW (0, g1) d1' s1' ms1 ltac:(cbn; lia) HQ1). }
          destruct (HWIN ltac:(lia)) as (BP & BH & HBA & LS & BY & HSK & HNF).
          destruct (GzPutRunPf.write_runL GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g1 buf src len HWOK1
                      ltac:(lia) ltac:(unfold GzWrite_m.zlen; lia) BY (ZHooksS.gs0 d1) SW1)
            as (r1 & gh1 & es1 & E1 & _).
          apply (zliftS_bind_ret _ ZHooksD.G0 _ d1 r1 gh1 st1 _ _ E1).
           
          assert (LZ : Z.of_nat (length (zbytes src)) = len) by (unfold zbytes; rewrite length_map; exact LS).
          assert (BYT2 : bytes_at psegsS m2 buf (zbytes src)).
          { apply (gzw_bytes_keep m m2 buf _ HBA). intros a Ha Pa. rewrite LZ in Pa.
            destruct (HSK a Pa) as (RC & NXS). rewrite unsigned_lit in RC by (clear - SPR SPL AT00; lia).
            pose proof (gzw_client_split st LB LBL m SP a HR RC) as CS.
            destruct (DrvAgree.magree_of_munch psegsS _ m m1 MU1 WM1 a Ha
                        ltac:(cbn [outside]; split; [clear - CS SPL; lia | exact I])) as (K1 & V1).
            destruct (CC.gzc_rpres_client (LB ++ LBL) _ _ m1 m2 a RP2 Ha) as (K2 & V2).
            - rewrite unsigned_lit by (clear - SPR SPL AT00; lia).
              apply (CC.gzc_rclient_mono LB (LB ++ LBL) SP (SP + -32) a RC); [lia |].
              intros (k & Ik & Rk). exists k. split; [apply in_or_app; left; exact Ik | exact Rk].
            - intros [Xa | Sa]; [exact (HNF a Pa (XINC a Xa)) | exact (NXS Sa)].
            - split; [rewrite K2; exact K1 | intros V; exact (V2 (V1 V))]. }
          assert (KEPT2 : GzCallP.gz_str_kept CC.gzc_SYS_B CC.gzc_sched_fp CC.gzc_rclient LB (wz (SP + -32)) tp buf
                            (Z.of_nat (length src))).
          { intros x Hx. rewrite LS in Hx. destruct (HSK x Hx) as (RC & NX). split; [| exact NX].
            rewrite unsigned_lit in RC |- * by (clear - SPR SPL AT00; lia).
            apply (CC.gzc_rclient_mono LB LB SP (SP + -32) x RC); [lia | intros H; exact H]. }
          assert (NF2 : forall x, buf <= x < buf + Z.of_nat (length src) ->
                          ~ gzfp (LibBlkMap.bmap (DState.d_blocks d1) LBL1) p g1 x).
          { intros x Hx Fx. rewrite LS in Hx. exact (HNF x Hx (X2X x Fx)). }
           
          eapply (G_lkeep2.lkeep_wrap _ _ 8 8 (gz_blks g1) (fun _ _ => True) d1 st1 _ _).
          { eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
            eapply (GzRunFacts.gz_runL_bind 8 8 0 0);
              [lia | exact (GzPutRunPf.write_runL GzWritePf.gz_write_run_pb GzWriteRunPf.gz_write_lfr g1 buf src len
                              HWOK1 ltac:(lia) ltac:(unfold GzWrite_m.zlen; lia) BY) |].
            intros r k _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]. }
          { exact SW1. }
          { exact (proj1 IH1). }
          { intros b Ib. destruct (proj1 (proj2 IH1) b Ib) as (k & Lk & _).
            exact (GzKeepSeqP.lookup_some_in_k _ b _ (GzBmapLawsInstP.bmap_lookup_inst _ _ b k HLR2 Lk)). }
          { exact HND2. }
          { exact (proj1 HIDS2). }
          { lia. }
          { change GzOpenS.GZERROR_TICKS with 1 in ALC1. change GzWriteDS.GZWRITEF_TICKS_D with 32 in HANT. lia. }
          eapply (call_write_c (Z * gzst) (fun a _ => ZIface.sret a) 0 0 [] (fun _ _ => True)).
          { lia. }
          { lia. }
          { lia. }
          { exact BP. }
          { exact BH. }
          { exact WH1. }
          { rewrite EP1, ES1, EH1. exact (HPOS ltac:(lia)). }
          { exact HWOK1. }
          { exact BYT2. }
          { lia. }
          { exact BY. }
          { exact KEPT2. }
          { exact NF2. }
          { exact CPw. }
          { intros r _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]. }
          { intros r. apply GzRunFacts.gz_lfr_ret. }
           
          intros r d2 st2 ms1 _ RR _ HP AN SC CF. exact (KW r d2 st2 ms1 RR HP).
  Qed.

   
  Theorem gzwrite_proofP :
    @GzWriteSc.gzwrite_stmtPc rc CC.gzc_psegs CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
      CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.
  Proof using GZE GZ_STR_OUT_RO HWRITE rc str_out.
    unfold GzWriteSc.gzwrite_stmtPc.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           p g buf len src lo B Ha0 P0 Ha1 LR Ha2 HAH HWIN HPOS PRE.
    assert (A0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [HM | HM].
    - destruct (Z.eq_dec (gz_err g) 0) as [HE | HE].
      + exact (gzw_pass ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                 m st d LB LBL p g buf len src lo B P0 Ha1 LR Ha2 HM (or_introl HE) HAH (HWIN HM) (HPOS HM) PRE).
      + destruct (Z.eq_dec (gz_again g) 0) as [HA | HA].
        * exact (gzw_nr ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                   m st d LB LBL p g buf len src lo B P0 (or_intror (conj HE HA)) HAH PRE).
        * exact (gzw_pass ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                   m st d LB LBL p g buf len src lo B P0 Ha1 LR Ha2 HM (or_intror HA) HAH (HWIN HM) (HPOS HM) PRE).
    - exact (gzw_nr ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
               m st d LB LBL p g buf len src lo B P0 (or_introl HM) HAH PRE).
  Qed.
End GzwriteProofP.
