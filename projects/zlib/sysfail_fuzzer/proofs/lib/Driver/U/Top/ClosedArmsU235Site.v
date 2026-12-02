(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU SchedRepSU GzRheapGapU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZLiftFacts ZLiftSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require KillFrameS GzCloseRunNoWf GzBoundS GzOpenM GzDopenM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzRunNoWf GzOpenRunNoWf GzDopenRun LibBlkMap GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCallP GzStateP GzLocaleP ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzCallConcU kill_stmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzDopenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU GzDopenSU GzOpenWrapSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepPendGzSU LibRepPendGzFrameSU gzdopen_siteOSU gzopen_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import hput_siteSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenSB GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import gzopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require ClosedArmsU235Wrap.
Section GzopenSiteOSUPf.
  Context {rc : runConstT}.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
   
  Variable GZCLOSE_STACK_SU : Z.
  Variable GZOPEN_STACK_SU : Z.
   
  Hypothesis GZOPEN_STACK_NN : 0 <= GZOPEN_STACK_SU.

   
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm pv a
                 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L (def_blks ds) a ->
                 m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm pv a
                 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L (inf_blks st) a ->
                 m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> DslZlibS.zt_win t' = DslZlibS.zt_win t ->
      DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> trep m t' LA HA.
  Hypothesis tfp_t : forall t t' LA HA a, DslZlibS.zt_win t' = DslZlibS.zt_win t -> DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t ->
      tfp t' LA HA a -> tfp t LA HA a.
  Hypothesis AM_KILL_DEFSU : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.kill_stmtSUx srep_def srep_inf trep tfp SU_DEFLATE_END
        (ZArmsD.zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFSU : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.kill_stmtSUx srep_def srep_inf trep tfp SU_INFLATE_END
        (ZArmsD.zkillD_infP z st) pv F i d.
  Hypothesis AM_KILL_GZSU : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtSU.kill_stmtPSU (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepPat srep_def srep_inf trep tfp LA HA)
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP SU_GZCLOSE GZCLOSE_STACK_SU
                      kill_frame_gz (ZArmsD.zkillD_gzP g) pv F i d.
  Hypothesis GZ_RUN_NOWF : GzCloseRunNoWf.gzclose_run_nowf_stmt.

   
  Hypothesis GZOPEN_U : forall (F : actxSU) (LA : list block),
      @ClosedArmsU235Wrap.gzopen_spec_sU_stmt rc GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
        GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
        (GzCallConcU.gzc_str_outU F LA) GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
        GzCallConcU.gzc_bmapU GRC.gz_defrepC GRC.gz_infrepC GZOPEN_STACK_SU.

  #[local] Abbreviation LRPX := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepPx srep_def srep_inf trep tfp).

   
  Lemma word_apartG : forall (st' : PState) (m m' : mem) (d : DS) (ps : list Z) (LB LA NL LBL : list block) HA (k : block),
    LRPX m d ps LA LBL HA -> RHEAP st' (LB ++ LA ++ NL ++ LBL) m' -> In k NL ->
    forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> blk_addr k.
  Proof.
    intros st' m m' d ps LB LA NL LBL HA k LX HP Ik j Hj HN E.
    pose proof (RIPG.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    pose proof (RIPG.RHEAP_block_range_proof _ _ _ k HP
                  ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Ik)) as (K1 & K2 & K3 & K4 & K5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_slot_rep LX j Hj) as SLj.
    destruct (h_p (nth j (d_h d) h_empty)) as [o|] eqn:EJ; [| exact (HN eq_refl)].
    destruct o as [bs|bs|z ds|z st|g|fd].
    1-4: destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.slot_rep_blk _ _ _ _ _ _ _ _ SLj
                     ltac:(rewrite EJ; discriminate) ltac:(intros ? C; rewrite EJ in C; discriminate C)
                     ltac:(intros ? C; rewrite EJ in C; discriminate C)) as (x & n & Hx & Epj & Rn & Hn & _);
         pose proof (lib_arena_inG _ _ Hx) as HxL;
         assert (NE : blk_id x <> blk_id k)
           by (rewrite app_assoc in NDH;
               exact (GzArmCallSUf.nodup_app_ids (LB ++ LA) (NL ++ LBL) x k NDH
                        ltac:(apply in_or_app; right; exact HxL) ltac:(apply in_or_app; left; exact Ik)));
         destruct (GzRheapGapU.GZ_RHEAP_GAP_U st' _ m' x k HP
                     ltac:(apply in_or_app; right; apply in_or_app; left; exact HxL)
                     ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Ik) NE); lia.
    -  
      destruct SLj as (_ & _ & R). rewrite EJ in R. destruct R as [GI _].
      destruct GI as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & Hs & _) & _).
      destruct Hs as (kj & Hkj & Ekj & Rkj).
      pose proof (LibBlkMap.bmap_In _ _ _ _ Hkj) as Ikj.
      assert (NE : blk_id kj <> blk_id k).
      { intros Eid. rewrite app_assoc in NDH. rewrite map_app in NDH. pose proof (NoDup_app_remove_l _ _ NDH) as ND2.
        exact (GzArmCallSUf.nodup_app_ids NL LBL k kj ND2 Ik Ikj (eq_sym Eid)). }
      destruct (GzRheapGapU.GZ_RHEAP_GAP_U st' _ m' kj k HP
                  ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact Ikj)
                  ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Ik) NE); lia.
    -  
      destruct SLj as (_ & _ & R). rewrite EJ in R. destruct R as (Epv & _ & Fb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.rheap_floor _ _ _ k HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Ik)) as FL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD in Fb. lia.
  Qed.

   
  Lemma laws_gzG : forall (g : GSG.gzst) pv nb n, 0 < pv < 2^64 -> gzdopen_siteOSU.gz_slot_n_ok g n ->
    pend_lawsSU ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP
      GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP srep_def srep_inf trep tfp)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP GZCLOSE_STACK_SU
      (LibRepPendGzSU.librepPendGz srep_def srep_inf trep tfp g pv nb) K_GZ (ZO_gz g) pv n.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp tfp_t AM_KILL_DEFSU AM_KILL_INFSU
              AM_KILL_GZSU GZ_RUN_NOWF.
    intros g pv nb n PVR SN.
    exact (LibRepPendGzSU.pend_laws_gzSU srep_def srep_inf trep tfp GZCLOSE_STACK_SU srep_def_frame srep_inf_frame srep_def_map
             srep_inf_map trep_frame trep_fp tfp_t AM_KILL_DEFSU AM_KILL_INFSU AM_KILL_GZSU GZ_RUN_NOWF g pv nb n PVR SN).
  Qed.

   
  Theorem gzopen_siteOSU_proof :
    gzopen_siteOSU.gzopen_siteOSU_stmt ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP
      GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP srep_def srep_inf trep tfp)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP GZCLOSE_STACK_SU GZOPEN_STACK_SU.
  Proof using GZOPEN_STACK_NN srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp trep_t tfp_t
              AM_KILL_DEFSU AM_KILL_INFSU AM_KILL_GZSU GZ_RUN_NOWF GZOPEN_U.
    unfold gzopen_siteOSU.gzopen_siteOSU_stmt.
    intros F d st m c path pa mode ma sp frame ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 FR fc AOK MI DI FRM FRB SP16 SPHI SPLO AN0 ANR PC PB PH MB MODE MALO MAHI RA FC A0 A1 LOC.
    destruct (proj1 (MemInvSUc_NL _ _ F d st m c) MI) as (LA & LBL & MN & [HA LX]). clear MI.
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (SP0 : 0 <= sp) by (destruct FRM as [_ (W0 & _)]; exact W0).
    assert (SPL : ac_lo F <= sp) by lia.
    assert (SPG : sp <= GzArmCallSU.gzarm_spU F) by (unfold GzArmCallSU.gzarm_spU; exact SPHI).
    assert (SPB : sp < 2^64) by (unfold SU_DS_FRAME, SU_TR_FRAME in *; lia).
    assert (MAB : 0 < ma < 2^64) by (unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia).
    pose proof (di_ids _ DI) as IDS0.
     
    destruct PH as (pb & n & ar & EAR & EPA & PN).
    pose proof MN as (_ & _ & _ & CH & SC & HP0 & _).
    assert (HB : exists hb LAr, LA = hb :: LAr /\ blk_addr hb = mv_arena c /\ blk_size hb = n /\ 16 <= n <= 16 + 65536).
    { rewrite EAR in CH. destruct LA as [|[[b0 A] sz] LAr]; cbn in CH; [destruct CH|].
      destruct CH as (_ & Esz & EA & _ & SZR & _). exists (b0, A, sz), LAr. cbn. split; [reflexivity| lia]. }
    destruct HB as (hb & LAr & ELA & HBA & HBS & HBN).
    assert (L4 : (4 <= length LA)%nat).
    { destruct SC as (_ & _ & _ & _ & LA0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & ELA0 & _).
      rewrite ELA0, length_app. cbn. lia. }
    assert (IHB : In hb (ac_lb F ++ LA)) by (rewrite ELA; apply in_or_app; right; left; reflexivity).
    pose proof (RIPG.RHEAP_block_range_proof _ _ _ hb HP0
                  ltac:(rewrite app_assoc; apply in_or_app; left; exact IHB)) as RGB.
    assert (PLEN : Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX) by (unfold GzPathS.GZ_PATH_MAX; lia).
    assert (PAB : 0 < pa < 2^64) by (destruct RGB as (R1 & _ & _ & R4 & _); lia).
    assert (PIN : forall x, pa <= x < pa + Z.of_nat (length path) + 1 -> blk_addr hb <= x < blk_addr hb + blk_size hb)
      by (intros x Hx; lia).
    destruct (path_cstr_keptG F LA LBL m sp pa path hb L4 IHB RGB ltac:(lia) PC PB ltac:(lia) ltac:(lia))
      as [PCSTR PKEPT].
     
    destruct (gzopen_runKG ZHooksD.G0 path mode PLEN (ZHooksS.gs0 d))
      as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & HR).
    cbn [ZHooksS.gs_log ZHooksS.gs0] in L. rewrite app_nil_r in L.
    cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV, T.
    unfold GzOpenRunNoWf.GZOPEN_TICKS in K.
     
    destruct (mode_cstr_keptG F (hb :: LA) LBL m sp ma mode AOK ltac:(unfold SU_DS_FRAME in *; lia) MB MODE MALO MAHI)
      as [CSTR _].
    destruct (mode_cstr_keptG F LA LBL m sp ma mode AOK ltac:(unfold SU_DS_FRAME in *; lia) MB MODE MALO MAHI)
      as [_ KEPT].
    assert (PRE : GzCallP.gz_call_pre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                    GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                    GzCallConcU.gzc_prelro0U GZOPEN_STACK_SU GzOpenS.GZOPEN_TICKS m st d (ac_lb F ++ LA) LBL ra
                    (Z_to_bv 64 sp) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F)).
    { exact (pre_anyG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP srep_def srep_inf trep tfp)
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP F d st m c LA LBL sp GZOPEN_STACK_SU
               GzOpenS.GZOPEN_TICKS ra fc AOK MN (ex_intro _ HA LX)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_blks_ok srep_def srep_inf trep tfp) DI ANR SP0 SPLO SPG SP16
               ltac:(unfold GzOpenS.GZOPEN_TICKS, ARM_TICKS_MAX; lia) RA FC LOC). }
     
    pose proof (GZOPEN_U F (hb :: LA) ra (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3
                  a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st d (ac_lb F ++ LA) LBL path mode
                  (ac_lo F) (ac_ab F)) as HC.
    rewrite A0, A1, (unsigned_lit pa), (unsigned_lit ma) in HC by lia.
    assert (PSLACK : GzOpenSB.path_slackB DUSImg.psegsUS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU
                       ((ac_lb F ++ LA) ++ LBL) (Z_to_bv 64 sp) (Z_to_bv 64 RATP) pa path).
    { exists hb. split; [apply in_or_app; left; exact IHB|].
      split; [lia|]. split; [lia|].
      unfold GzOpenS.kept_ro. apply GzStrKeptRoP.gz_str_kept_ro_of_kept. exact PKEPT. }
    specialize (HC PCSTR ltac:(lia) PKEPT PSLACK PLEN CSTR ltac:(lia) KEPT PRE).
     
    pose proof (ZliftSExitP.implMD_tallP psegsUS _
                  (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode)) d st _ _ _ HC
                  (ZliftSExitP.zliftS_exit _ ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode) d a gh' st E)) as HX.
    rewrite A0, A1. eapply implM_mono; [exact HX|].
    intros [r d'] st' ms' [HQ (Ea & (ps & Lps & Ed) & Eso)]. cbn [fst snd] in Ea, Ed, Eso. subst r.
    rewrite L, rev_involutive in Ed. rewrite L, ZliftSExitP.nZA_rev in Lps.
    destruct (zapplyS_fieldsG es ps gh' d) as (DB & DH & DA & DT & ZE). rewrite <- Ed in DB, DH, DA, DT, ZE.
    assert (TA : d_alloc_n d' = d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite DA, T. unfold GzRunFacts.gz_tick_end.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; [exact AN0|].
      unfold GzOpenS.GZOPEN_TICKS in ANR. lia. }
     
    destruct (rapply_grantsG (d_blocks d) (d_alloc_n d) es (d_alloc_n d) [] [] [] ps EV
                (fun x Hx => proj1 (Forall_forall _ _) (proj1 IDS0) x Hx) (fun b Hb => False_ind _ Hb) (fun b Hb => Hb)
                (Permutation_refl _) (NoDup_nil _) ltac:(lia)
                ltac:(unfold GzOpenS.GZOPEN_TICKS in ANR; lia) Lps) as (nb & ER & PK & NDK & FK).
    cbn [app] in ER. rewrite ER in DB.
     
    unfold GzOpenSU.gz_open_postU in HQ.
     
    first
      [ destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & LBL' & p'
                        & FR' & fc' & EMS & CP & BK & LK & RR)
      | (destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & LBL' & p'
                         & EMS & CP & BK & LK & RR);
         pose (FR' := FR); pose (fc' := fc)) ].
     
    try (destruct RR as [RR FPK]).
    unfold GzOpenS.cpost in CP.
    pose proof CP as ((_ & _ & _ & HP' & LBR' & _) & _).
    destruct (post_anyG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.librepP srep_def srep_inf trep tfp)
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP F d d' st st' m m' c LA LBL LBL'
                (fun _ => False) sp fc' AOK (conj SPL SPG) MN CP (fun a Xa => False_ind _ Xa) ZE
                ltac:(rewrite TA; unfold GzOpenS.GZOPEN_TICKS in ANR; lia) Eso)
      as (MN' & PR & MAG & FC' & ND' & IDS' & AGL & MAGB).
    rewrite <- app_assoc in HP'.
    pose proof (RIPG.RHEAP_blocks_nodup_proof _ _ _ HP') as NDH.
    assert (NDL' : List.NoDup (map blk_id LBL'))
      by (rewrite !map_app in NDH; exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDH))).
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_lbl_rel LX) as LR0.
    assert (KEEP : forall k, In k LBL -> In k LBL').
    { intros k Hk. destruct (bmap_of_inG (d_blocks d) LBL k LR0 (proj2 IDS0) Hk) as (x & e & Lx & Bx).
      apply (LK x e k Lx); [| exact Bx].
      rewrite DB, blk_lookup_app_notinG; [exact Lx|].
      intros Hx. pose proof (FK x Hx) as F1. pose proof (lookup_some_inG _ _ _ Lx) as Ix.
      apply in_map_iff in Ix. destruct Ix as (y & Ey & Iy). pose proof (proj1 (Forall_forall _ _) (proj1 IDS0) y Iy) as F2.
      subst x. cbv beta in F2. lia. }
    rewrite DB in LBR'.
    destruct (lbl_keep_splitG nb (d_blocks d) LBL LBL' LR0 LBR' NDL' KEEP) as (NL & ELBL' & LRN).
     
    assert (AGF : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lib_fp tfp d (pws c) LA LBL HA a -> m' (wa a) = m (wa a)).
    { intros q Hq. apply (AGL q); [| exact (fun H => H)].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lib_fp_sub srep_def srep_inf trep tfp trep_fp m d (pws c) LA LBL HA q LX Hq). }
    assert (FRM' : rw_cells psegsUS m' sp frame).
    { eapply rw_cells_magree; [exact MAG| exact FRM|]. intros q Hq. lia. }
    assert (PATH' : rw_cells psegsUS m' pa [CB (length path + 1) (map (Z_to_bv 8) (path ++ [0]))]).
    { eapply rw_cells_magree; [exact MAGB| exact PC|]. intros q Hq. exists hb. split; [exact IHB|].
      apply PIN. cbn in Hq. lia. }
    unfold gzopen_siteOSU.gzopen_postSU. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', p'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact ZE|].
    split; [rewrite TA; unfold GzOpenS.GZOPEN_TICKS; lia|].
    split; [exact ND'|]. split; [exact IDS'|]. split; [exact PR|]. split; [exact FRM'|]. split; [exact PATH'|].
    destruct a as [g|].
    -  
      destruct HR as (KE & OKg).
      destruct RR as (GZR & GIH & GPO & (P0 & P8)).
      destruct (opened_freshG g (gzopen_shapeG _ _ path mode _ g gh' E)) as (LOWU & SUM0 & HAVE0 & SIZE0 & STRM0).
      rewrite KE in PK.
      pose proof GZR as (pa0 & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                         (k & Hk & Ek & Rk) & _).
      pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as IkL'.
      assert (IkH : In k (ac_lb F ++ LA ++ LBL')) by (apply in_or_app; right; apply in_or_app; right; exact IkL').
      pose proof (RIPG.RHEAP_block_range_proof _ _ _ k HP' IkH) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PVR : 0 < p' < 2^64) by lia.
      assert (IkN : In k NL).
      { rewrite DB, ELBL' in Hk. apply (bmap_app_inG nb (d_blocks d) NL LBL (GSG.gz_self g) k LRN); [| exact Hk].
        eapply Permutation_in; [apply Permutation_sym; exact PK|]. unfold GSG.gz_blks. left. reflexivity. }
      split; [exact PVR|]. split; [exact P8|]. split; [exact LOWU|]. split; [exact SUM0|].
      exists (LibRepPendGzSU.librepPendGz srep_def srep_inf trep tfp g p' nb).
      split; [intros n0 SN; exact (laws_gzG g p' nb n0 PVR SN)|]. split.
      + exact (LibRepPendGzFrameSU.pendgz_frame_SU srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame
                 trep_fp g p' nb).
      + apply (proj2 (MemInvSUc_NL _ _ F d' st' m' c)). exists LA, LBL'. split; [exact MN'|].
        rewrite ELBL'.
        apply (LibRepPendGzSU.pend_intro_gzSU srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_t tfp_t
                 m m' d d' (pws c) LA LBL HA g p' nb NL LX AGF LRN).
        * intros b x Hb Hx Ex. pose proof (FK b Hb) as F1. pose proof (proj1 (Forall_forall _ _) (proj1 IDS0) x Hx) as F2.
          cbv beta in F2. rewrite Ex in F2. lia.
        * exact PK.
        * exact PVR.
        * rewrite <- DB, <- ELBL'. split; [exact GZR|]. split.
          -- intros MR. destruct OKg as ([[_ RH]|[MW _]] & _ & _).
             ++ 

                unfold GRC.gz_rhinvC. split; [exact RH|].
                destruct (gzopen_shapeG _ _ path mode _ g gh' E) as (sfQ & pbQ & ptQ & gmQ & fdQ & stQ & EgQ).
                rewrite EgQ in MR |- *. unfold GSG.gz_opened in MR |- *. cbv zeta in MR |- *.
                destruct (GSG.gm_mode gmQ =? GSG.GZ_READ) eqn:RDQ;
                  [| exfalso; try rewrite RDQ in MR; cbn in MR;
                     first [ (unfold GSG.GZ_READ, GSG.GZ_WRITE in MR; lia) | lia | discriminate MR ] ].
                cbn. repeat match goal with |- _ /\ _ => split end.
                all: first [ (intros ? ? Es; cbn in Es; discriminate Es) | (intros; reflexivity) | (intros; split; reflexivity)
                           | (intros; left; reflexivity) | exact I
                           | (split; [intros ? ? Es; cbn in Es; discriminate Es | exact I]) ].
             ++ exfalso. rewrite MR in MW. unfold GSG.GZ_READ, GSG.GZ_WRITE in MW. lia.
          -- intros MW. split; [exact HAVE0|]. unfold GRC.gz_whinvC, GzCallP.gz_whinv. split.
             ++ destruct OKg as ([[MR _]|[_ WOK]] & _ & _); [| exact WOK].
                exfalso. rewrite MW in MR. unfold GSG.GZ_READ, GSG.GZ_WRITE in MR. lia.
             ++ intros NZ. exfalso. exact (NZ SIZE0).
        * rewrite <- DB, <- ELBL'. intros a [Ha|(b & kb & Ib & Nb & Hkb & Rb)] Hs.
          -- exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.rheap_not_statics _ _ _ k a HP' IkH ltac:(lia) Hs).
          -- pose proof (LibBlkMap.bmap_In _ _ _ _ Hkb) as Ikb.
             exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.rheap_not_statics _ _ _ kb a HP'
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact Ikb) Rb Hs).
        * apply (LibRepPendGzSU.pend_tfp_apart_gzSU srep_def srep_inf trep tfp trep_fp m d (pws c) LA LBL HA p' LX).
          intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm in Ha.
          assert (Ra : blk_addr k <= a < blk_addr k + blk_size k).
          { split; [lia|]. assert (Z.of_N SIZEOF_z_stream <= 248) by (vm_compute; discriminate). lia. }
          split.
          -- intros Hih. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ihdr_range in Hih.
             exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.rheap_not_statics _ _ _ k a HP' IkH Ra ltac:(lia)).
          -- intros (b' & Ib' & Rb').
             pose proof (lib_arena_inG _ _ Ib') as IbL.
             assert (NE : blk_id b' <> blk_id k).
             { rewrite app_assoc in NDH.
               exact (GzArmCallSUf.nodup_app_ids (ac_lb F ++ LA) LBL' b' k NDH
                        ltac:(apply in_or_app; right; exact IbL) IkL'). }
             destruct (RIPG.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP'
                         ltac:(apply in_or_app; right; apply in_or_app; left; exact IbL) IkH NE); lia.
        * rewrite <- Ek. rewrite ELBL' in HP'.
          exact (word_apartG st' m m' d (pws c) (ac_lb F) LA NL LBL HA k LX HP' IkN).
        * exact DH.
        * exact DB.
        * exists (ZHooksS.gs_sys gh'), (ZHooksS.gs_errno gh').
           
          first [ exact DT
                | (split; [exact DT|];
                   pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_ztinv srep_def srep_inf trep tfp m d (pws c)
                                 LA LBL HA LX) as ZIs;
                   destruct ZIs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZRs);
                   exact (GzWrErrno.gzopen_m_errno ZHooksD.G0 path mode (ZHooksS.gs0 d) _ gh' ZRs E)) ].
    -  
      cbn in HR. rewrite HR in PK. apply Permutation_sym, Permutation_nil in PK.
      destruct nb as [|? ?]; [| discriminate PK]. cbn [app] in DB.
      apply LibBlkMap.lbl_rel_nil_inv in LRN. subst NL. cbn [app] in ELBL'. subst LBL'.
      split; [exact RR|].
      apply (proj2 (MemInvSUc_NL _ _ F d' st' m' c)). exists LA, LBL. split; [exact MN'|].
      exists HA.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lrx_frame_fine srep_def srep_inf trep srep_def_frame
                    srep_inf_frame tfp trep_frame m m' d (pws c) LA LBL HA LX AGF) as LXm.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lux_ztinv srep_def srep_inf trep tfp m d (pws c) LA LBL HA LX)
        as ZI0.
      assert (ZI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d').
      { refine (ztinv_sys_errnoG d d' _ _ ZI0 DH DT _).
         
        pose proof ZI0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR0).
        exact (GzWrErrno.gzopen_m_errno ZHooksD.G0 path mode (ZHooksS.gs0 d) _ gh' ZR0 E). }
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lrx_t srep_def srep_inf trep tfp trep_t tfp_t m' d d' (pws c) LA
               LBL HA LXm DH DB); try exact ZI; rewrite DT; destruct (d_t d); reflexivity.
  Qed.
End GzopenSiteOSUPf.
