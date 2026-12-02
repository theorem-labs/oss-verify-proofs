(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD BudLift BlkLift BlkDef BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_hnO PA_model PA_minv U_u8 U_u32 H_u16 H_bounded P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require want_def_site_stmtOSU hset_siteA_r2 deflateParams_siteOSU deflatePending_siteOSU
                                                            note_siteGSU report_siteGPSU note_msg_siteOSU minvc_reframe_hSU HdNewTU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepCurDef_r2 LibRepDef2_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmBudKSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A04.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A04_walk SU_A04_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma pws_vnoteU4 : forall fold l v n e, pws (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_vnote.vnote_vmc_f fold l v n e) = pws v.
Proof. intros fold l v n e. unfold pws, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_vnote.vnote_vmc_f. destruct v; reflexivity. Qed.

Lemma implMD_ret_bindU4 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k a d) st Q ms -> implM psegsUS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.

Section Arm4SU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
   
  Variable srep_def  : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep      : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp       : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
   
  Variable PS4       : DS -> Prop.
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
   
  Hypothesis LibRepCur_def_cells_r2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.LibRepCur_def_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_def_frame_r2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.LibRepCur_def_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_def_rdi_r2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.LibRepCur_def_rdi_r2_stmt librep hp.
  Hypothesis LR_DEF_HN_SET : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepDef2_r2.LR_DEF_HN_SET_stmt librep.
  Hypothesis LR_DEF_MSG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepDef2_r2.LR_DEF_MSG_stmt librep.
  Hypothesis LR_WORDS_APART : LibRepDef_r2.LR_WORDS_APART_stmt librep.
   
  Hypothesis LR_SLOT_DEFHDR_ZS : HdNewTU.LR_SLOT_DEFHDR_ZS_lawSU librep srep_def trep tfp.
  Hypothesis TREP_FP : HdNewTU.TREP_FP_T trep tfp.
  Hypothesis TREP_FRAME : HdNewTU.TREP_FRAME_T trep tfp.
  Hypothesis ZD2 : ZdStmt2DU.zd_lib2DU srep_def trep.
  Hypothesis SREP_RDI : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
  Hypothesis SREP_R4 : forall m L HA pv z ds, srep_def m L HA pv z ds ->
    ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64 /\ -2^31 <= zs_data_type z < 2^31.
  Hypothesis TREP_EXTRA : forall m t LA HA g, trep m t LA HA ->
    Forall (fun b => 0 <= b < 256) (match GzHeader.gzh_extra (hd_lookup (DslZlibS.zt_heads t) g) with Some l => l | None => [] end).
   
  Hypothesis Z4S : zstepS 4%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_params_r2 raw_malloc raw_free ps_so set_so_ps.
  Hypothesis MPS4 : forall F d s m, MemInvSU librep hp F d s m -> PS4 d.
  Hypothesis BK4S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS4 4%N.
  Hypothesis BKK4S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS4 4%N.
   
  Hypothesis KILL_SU : kill_stmtSU.KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT_SU : hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis TW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.towrite_stmt.
   
  Hypothesis WD : want_def_site_stmtOSU.want_def_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis HSET : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.hset_siteA_r2.hset_siteA_r2_stmt hp.
  Hypothesis DPAR : deflateParams_siteOSU.deflateParams_siteOSU_stmt.
  Hypothesis DPEND : deflatePending_siteOSU.deflatePending_siteOSU_stmt librep hp.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis REPORT : report_siteGPSU.report_siteGPSU_stmt.
  Hypothesis NMSG : note_msg_siteOSU.note_msg_siteOSU_stmt.
  Hypothesis RFH : minvc_reframe_hSU.minvc_reframe_hSU_stmt librep hp.

   
  Lemma SU_A04_of_core :
    ArmBudKSU.arm_stmtSUxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 4%N ->
    SU_A04.SU_A04_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using PS4 MPS4 BK4S BKK4S.
    intros CORE. unfold SU_A04.SU_A04_stmt.
    exact (ArmBudKSU.arm_stmtSUxB_ofK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp PS4 4%N
             MPS4 CORE BK4S BKK4S).
  Qed.

   
  Lemma exit4U : forall F (d d' : DS) (m m' : mem) (sv : list word) (gp tp : word) (st' : PState) (rcv : Z)
      (l0 l1 l2 : list byte) (jp hw jb : word)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
    frm0 fc' -> 0 <= rcv <= 2 -> MemInvSU librep hp F d' st' m' ->
    rw_cells psegsUS m' (ac_sp F - 352) [CB 80 l0] -> rw_cells psegsUS m' (ac_sp F - 352 + 80) [C4 jp] ->
    rw_cells psegsUS m' (ac_sp F - 352 + 84) [CB 44 l1] -> rw_cells psegsUS m' (ac_sp F - 352 + 128) [C8 hw] ->
    rw_cells psegsUS m' (ac_sp F - 352 + 136) [CB 108 l2] -> rw_cells psegsUS m' (ac_sp F - 352 + 244) [C4 jb] ->
    rw_cells psegsUS m' (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv) ->
    presSU F (winArmSU F) m m' -> arm_frame d d' ->
    arm_postSU librep hp F 4%N d m sv gp tp (rcv, d') st'
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - 352)) gp tp t0 t1 t2 s0 (Z_to_bv 64 rcv) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6) FR' (Z_to_bv 64 SU_DEPI) fc' None m' (seg_rom psegsUS)).
  Proof using.
    intros until fc'. intros FC RR MS L0 P80 L1 HN L2 P244 SV PR AF.
    destruct (locals_close4U m' (ac_sp F - 352) l0 jp l1 hw l2 jb L0 P80 L1 HN L2 P244) as (loc' & LOC).
    unfold arm_postSU. cbv beta iota.
    exists ra, t0, t1, t2, s0, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, FR', fc', m', loc'.
    split; [reflexivity|]. split; [exact FC|]. split; [exact RR|]. split; [exact MS|].
    split; [exact SV|]. split; [exact LOC|]. split; [exact PR| exact AF].
  Qed.

   
  Lemma lib_not_clientU4 : forall F st (LA LBL : list block) (m : mem) b, RHEAP st (ac_lb F ++ LA ++ LBL) m -> In b LA ->
    forall a, blk_addr b <= a < blk_addr b + blk_size b -> ~ in_block (ac_lb F) a.
  Proof using.
    intros F st LA LBL m b HP Hb a Ha (b' & Hb' & Hr).
    assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (Hb'L : In b' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb').
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (NE : blk_id b' <> blk_id b).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.nodup_map_split blk_id (ac_lb F) (LA ++ LBL) b' b ND Hb' ltac:(apply in_or_app; left; exact Hb)). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb'L INb NE) as DJ. clear - DJ Ha Hr. lia.
  Qed.

   
  Lemma presSU_libblkU4 : forall F st (LA LBL : list block) (m m' : mem) (W : Z -> Prop) (b : block) (IV : list (Z * Z)),
    suactx_ok F -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> In b LA ->
    Forall (fun iv : Z * Z => blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) IV ->
    munch IV m m' -> wmono psegsUS m m' -> presSU F W m m'.
  Proof using.
    intros F st LA LBL m m' W b IV AOK HP Hb FI MU WM a Ha HC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_SU, SU_DS_FRAME in ALS.
    assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (R1 & R2 & R3 & R4 & R5).
    assert (NB : ~ (blk_addr b <= a < blk_addr b + blk_size b)).
    { intros Hin. unfold pclientSU in HC. destruct HC as [[HS _]|[HC|[HC _]]].
      - unfold SU_DS_FRAME in HS. clear - HS Hin R4 ALO ALS. lia.
      - exact (lib_not_clientU4 F st LA LBL m b HP Hb a Hin HC).
      - unfold PRELRO_LO, GLOBALS_TOP in HC. cbn in HC, R5. clear - HC Hin R5. lia. }
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    clear - FI NB. induction FI as [|[l h] IV' X FI' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in X.
    split; [intros R; apply NB; lia| exact IH].
  Qed.

   
  Lemma strm_blkU4 : forall F (D : DS) st (m : mem) c (slot : N) (z : zstrm) (ds : deflate_state),
    suactx_ok F -> MemInvSUc librep hp F D st m c -> (slot < 16)%N -> h_p (nthN slot (d_h D) h_empty) = Some (ZO_def z ds) ->
    exists LA LBL b, RHEAP st (ac_lb F ++ LA ++ LBL) m /\ In b LA /\ nthN slot (pws c) 0 = blk_addr b + 16
      /\ nthN slot (pws c) 0 + 112 <= blk_addr b + blk_size b /\ blk_addr b + blk_size b <= ATOP /\ 0 < blk_addr b
      /\ blk_addr b mod 16 = 0 /\ (blk_addr b + blk_size b <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr b).
  Proof using LR_ZSTRM.
    intros F D st m c slot z ds AOK MC SLT HPS.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & _).
    destruct (LR_ZSTRM m D (pws c) LA LBL slot _ LR SLT HPS ltac:(left; exists z, ds; reflexivity)) as (p & A & t & IN & E16 & E112).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.In_lib_arena in IN.
    assert (INb : In (p, A, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (R1 & R2 & R3 & R4 & R5).
    exists LA, LBL, (p, A, t). cbn [blk_addr blk_size fst snd] in *.
    split; [exact HP|]. split; [exact IN|]. split; [exact E16|]. split; [exact E112|]. split; [exact R4|].
    split; [exact R1|]. split; [exact R2| exact R5].
  Qed.

   
   
   
  Lemma msg_tail4U : forall F (d : DS) (m : mem) (sv : list word) (st : PState) (k : Z) (D : DS) (mN : mem) (c : vmc)
      (slot : N) (z : zstrm) (ds' : deflate_state) (hn' pv rcz : Z)
      (l0 l1 l2 : list byte) (jp hw jb : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> arm_room d -> length sv = 13%nat -> mf k d D -> 0 <= k -> 239 * (k + 1) <= ARM_OUT_MAX ->
    MemInvSUc librep hp F D st mN c -> (slot < 16)%N ->
    nthN slot (d_h D) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hn' |} -> nthN slot (pws c) 0 = pv ->
    -2^31 <= rcz < 2^31 ->
    rw_cells psegsUS mN (ac_sp F - 352) [CB 80 l0] -> rw_cells psegsUS mN (ac_sp F - 352 + 80) [C4 jp] ->
    rw_cells psegsUS mN (ac_sp F - 352 + 84) [CB 44 l1] -> rw_cells psegsUS mN (ac_sp F - 352 + 128) [C8 hw] ->
    rw_cells psegsUS mN (ac_sp F - 352 + 136) [CB 108 l2] -> rw_cells psegsUS mN (ac_sp F - 352 + 244) [C4 jb] ->
    rw_cells psegsUS mN (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv) ->
    presSU F (winArmSU F) m mN -> frm0 fc ->
    implM psegsUS (bindD (ZArmsGen.note_msg ps_so set_so_ps z) (fun _ => ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcz)) D) st
      (arm_postSU librep hp F 4%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
               (Z_to_bv 64 rcz) y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 pv) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          FR (Z_to_bv 64 SU4_MSG) fc None mN (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_ZSTRM LibRepCur_def_cells_r2 LibRepCur_def_frame_r2 LR_DEF_MSG TW NMSG.
    intros until fc. intros AOK ROOM LSV MFD K0 KB MC SLT NTH PWS RCR L0 P80 L1 HN L2 P244 SV PR FC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *.
    assert (ND : (SU_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (PCD : d_pc D <= d_fe D) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MFD).
    assert (OBD : d_out_bytes D + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as OBm. clear - OBm RM3 KB K0. lia. }
    assert (HPS : h_p (nthN slot (d_h D) h_empty) = Some (ZO_def z ds')) by (rewrite NTH; reflexivity).
    destruct (LibRepCur_def_cells_r2 F D st mN c slot z ds' AOK MC SLT HPS) as (PVP & PVT & _).
    rewrite PWS in PVP, PVT.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTR] | _ => idtac end.
    destruct (LR_DEF_MSG mN D (pws c) LA LBL slot z ds' hn' LR SLT NTH) as (ma & ZM & MSG & PV8). rewrite PWS in MSG, PV8.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su4_s11. apply evt_done.
    eapply implMD_bind.
    { eapply (NMSG librep hp LR_FRAME LR_VM TW F (ac_sp F - 352) D st mN c z pv ma []);
        [ exact AOK | exact MC | apply rw_cells_nil4U; lia | unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia | exact SPD16
        | unfold SU_DS_FRAME; lia | lia | exact ZM | exact MSG | exact PV8 | lia | lia | exact OBD | exact FC ]. }
    cbv beta. intros [] dN stN msN PON.
    destruct PON as (o0 & o1 & o2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & o3 & o4 & o5 & o6 & FRN & fcN & mM & -> & FCN & EdN & MCN
                     & FRMN & PRN & MUN & WMN).
    cbn [snd] in EdN, MCN. subst dN.
    set (lN := note_msg_siteOSU.nm_linePSU z) in *.
    set (DN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true lN D) in *.
    set (cN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_vnote.vnote_vmc_f true lN c (zlength lN)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_vnote.vnote_emitted c (zlength lN))) in *.
    assert (LLN : zlength lN <= 239) by (subst lN; apply nm_line4U_len).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_same true lN D) as (VA & VH & VT & VB & VP & VC & VS & VN & VPC & VFE & VL).
    assert (PWSN : nthN slot (pws cN) 0 = pv) by (subst cN; rewrite pws_vnoteU4; exact PWS).
    assert (HPSN : h_p (nthN slot (d_h DN) h_empty) = Some (ZO_def z ds')) by (subst DN; rewrite VH; exact HPS).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true lN D LLN PCD) as MFN.
    pose proof (mf_trans _ _ _ _ _ MFD MFN K0 ltac:(lia)) as MF1.
    rewrite (ret_pc_even SU4_RET_MSG) by (unfold SU4_RET_MSG; cbn; lia).
    apply implMD_ret.
     
    destruct (LibRepCur_def_cells_r2 F DN stN mM cN slot z ds' AOK MCN SLT HPSN) as (_ & _ & ni & ai & no & ao & CUR).
    rewrite PWSN in CUR. destruct CUR as (CNI & CAI & CNO & CAO).
    destruct (strm_blkU4 F DN stN mM cN slot z ds' AOK MCN SLT HPSN) as (LAz & LBLz & bz & HPz & INz & E16 & E112 & EZT & BZ0 & BZ16 & BZI).
    rewrite PWSN in E16, E112.
    pose proof MCN as (LAN & LBLN & _ & _ & _ & _ & _ & HPN & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMIN & _).
    eapply (su4_s12 _ pv rcz no ao mM); [lia| lia| rewrite E16; clear - BZ16; Z.div_mod_to_equations; lia| exact RCR| exact MEMIN| exact CNO| exact CAO|].
    intros mF MUF WMF MIF C24 C32.
    rewrite rc_okZ_eq4U.
     
    assert (MCF : MemInvSUc librep hp F DN stN mF cN).
    { eapply (LibRepCur_def_frame_r2 F DN stN mM mF cN slot z ds' ni ai (Z_to_bv 64 0) (Z_to_bv 64 0) AOK MCN SLT HPSN);
        [| exact WMF| exact MIF|].
      - rewrite PWSN. intros x Ox. apply MUF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.cur_ivlsR in Ox. cbn [outside] in Ox |- *.
        destruct Ox as (O1 & O2 & _). repeat split; try exact I; lia.
      - rewrite PWSN. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR.
        split; [eapply rw_cells_transport; [exact CNI| exact MUF| exact WMF| cbn; repeat split; try exact I; lia]|].
        split; [eapply rw_cells_transport; [exact CAI| exact MUF| exact WMF| cbn; repeat split; try exact I; lia]|].
        split; [exact C24| exact C32]. }
     
    assert (KEEPN : forall A cs, rw_cells psegsUS mN A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                      rw_cells psegsUS mF A cs).
    { intros A cs H HA HB.
      assert (HM : rw_cells psegsUS mM A cs).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO; [exact H| exact PRN| unfold SU_DS_FRAME; lia| lia|].
        intros a Ha X. unfold winVSU in X. lia. }
      eapply rw_cells_transport; [exact HM| exact MUF| exact WMF| cbn; repeat split; try exact I; lia]. }
    pose proof (KEEPN _ _ L0 ltac:(lia) ltac:(cbn; lia)) as L0F. pose proof (KEEPN _ _ P80 ltac:(lia) ltac:(cbn; lia)) as P80F.
    pose proof (KEEPN _ _ L1 ltac:(lia) ltac:(cbn; lia)) as L1F. pose proof (KEEPN _ _ HN ltac:(lia) ltac:(cbn; lia)) as HNF.
    pose proof (KEEPN _ _ L2 ltac:(lia) ltac:(cbn; lia)) as L2F. pose proof (KEEPN _ _ P244 ltac:(lia) ltac:(cbn; lia)) as P244F.
    pose proof (KEEPN _ _ SV ltac:(unfold SU_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF; lia)) as SVF.
    clear KEEPN.
    assert (PRF : presSU F (winArmSU F) m mF).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply SU_A15_lib.presSU_mono; [| exact PRN]; intros a X; left; exact X|].
      eapply (presSU_libblkU4 F stN LAz LBLz mM mF (winArmSU F) bz [(pv + 24, pv + 32); (pv + 32, pv + 36)]);
        [exact AOK| exact HPz| exact INz| | exact MUF| exact WMF].
      repeat constructor; cbn [fst snd]; lia. }
    apply evt_done.
    eapply exit4U; [exact FCN| destruct (rcz =? 0); lia| exists cN; exact MCF| exact L0F| exact P80F| exact L1F| exact HNF| exact L2F
      | exact P244F| exact SVF| exact PRF|].
    eapply mf_arm_frame; [exact MF1| unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear - KB; lia].
  Qed.

   
   
   
  Lemma note_tail4U : forall F (d : DS) (m : mem) (sv : list word) (st : PState) (k : Z) (D : DS) (mP : mem) (c : vmc)
      (slot : N) (z : zstrm) (ds' : deflate_state) (hn' pv sout oc ao A2 lvl stg rcz pend bits : Z) (outl : list Z)
      (l0 l1 l2 : list byte) (hw : word)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> arm_room d -> length sv = 13%nat -> mf k d D -> 0 <= k -> 239 * (k + 3) <= ARM_OUT_MAX ->
    MemInvSUc librep hp F D st mP c -> (slot < 16)%N ->
    nthN slot (d_h D) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hn' |} -> nthN slot (pws c) 0 = pv ->
    -1 <= lvl <= 9 -> 0 <= stg <= 4 -> -2^31 <= rcz < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
    0 <= oc <= 16384 -> zlength outl <= oc -> ao = oc - zlength outl -> Forall (fun b => 0 <= b < 256) outl ->
    sout = A2 + 16 -> 0 < A2 -> A2 + 16400 <= ATOP -> (A2 + 16400 <= AddrUS.img_lo \/ AddrUS.img_hi <= A2) ->
    bytes_at psegsUS mP sout (to_bytes outl) ->
    rw_cells psegsUS mP (pv + 32) [C4 (Z_to_bv 64 ao)] -> rw_cells psegsUS mP SU4_SCOUT [C8 (Z_to_bv 64 sout)] ->
    rw_cells psegsUS mP (ac_sp F - 352) [CB 80 l0] -> rw_cells psegsUS mP (ac_sp F - 352 + 80) [C4 (Z_to_bv 64 pend)] ->
    rw_cells psegsUS mP (ac_sp F - 352 + 84) [CB 44 l1] -> rw_cells psegsUS mP (ac_sp F - 352 + 128) [C8 hw] ->
    rw_cells psegsUS mP (ac_sp F - 352 + 136) [CB 108 l2] -> rw_cells psegsUS mP (ac_sp F - 352 + 244) [C4 (Z_to_bv 64 bits)] ->
    rw_cells psegsUS mP (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv) ->
    presSU F (winArmSU F) m mP -> frm0 fc ->
    implM psegsUS (bindD (znote ps_so set_so_ps (dparams_line4U lvl stg rcz pend bits))
                   (fun _ => bindD (match outl with [] => ret tt | o :: os => zreport ps_so set_so_ps (s"  out") rcz (o :: os) end)
                   (fun _ => bindD (ZArmsGen.note_msg ps_so set_so_ps z)
                   (fun _ => ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcz)))) D) st
      (arm_postSU librep hp F 4%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
               (Z_to_bv 64 rcz) y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 pv) (Z_to_bv 64 oc) (Z_to_bv 64 stg) (Z_to_bv 64 lvl)
               (Z_to_bv 64 (SU4_SCOUT - 1832)) (Z_to_bv 64 oc) y24 y25 y26 y27 y28 y29 y30 y31)
          FR (Z_to_bv 64 SU4_RET_PEND) fc None mP (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_ZSTRM LibRepCur_def_cells_r2 LibRepCur_def_frame_r2 LR_DEF_MSG TW NOTE REPORT NMSG.
    intros until fc. intros AOK ROOM LSV MFD K0 KB MC SLT NTH PWS LVR STR RCR PDR PBR OCR OLEN EAO OUTB ESO A2P A2T A2I OUT
           CAO CSO L0 P80 L1 HN L2 P244 SV PR FC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in *.
    assert (ND : (SU_VNOTE_DEPTH <=? 16384) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (PCD : d_pc D <= d_fe D) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MFD).
    assert (OBD : d_out_bytes D + 239 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFD) as OBm. clear - OBm RM3 KB K0. lia. }
    assert (HPS : h_p (nthN slot (d_h D) h_empty) = Some (ZO_def z ds')) by (rewrite NTH; reflexivity).
    destruct (strm_blkU4 F D st mP c slot z ds' AOK MC SLT HPS) as (LAz & LBLz & bz & HPz & INz & E16 & E112 & EZT & BZ0 & BZ16 & BZI).
    rewrite PWS in E16, E112.
    assert (SCA : AddrUS.img_lo <= AddrUS.d_sc_out /\ AddrUS.d_sc_out + 8 <= AddrUS.img_hi) by (cbn; lia).
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su4_s9 _ (ac_sp F - 352) pend bits); [lia| lia| clear - A16; Z.div_mod_to_equations; lia| | exact PDR| exact PBR| exact P80| exact P244|].
    { pose proof MC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _). exact MEMI. }
    apply evt_done.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F - 352) D st mP c ZF_def_params_lvl _
                [PA_i lvl; PA_i stg; PA_i rcz; PA_u pend; PA_i bits] SU4_FMT [] []).
      - exact AOK.
      - exact MC.
      - apply rw_cells_nil4U; lia.
      - unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold SU_DS_FRAME; lia.
      - lia.
      - change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nil4U; lia.
      - vm_compute; reflexivity.
      - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static app].
        split; [apply SU_A15_lib.arg_i_ofSU; lia|].
        split; [apply SU_A15_lib.arg_i_ofSU; lia|].
        split; [apply SU_A15_lib.arg_i_ofSU; exact RCR|].
        split; [split; [exact PDR| rewrite sx32_lit32U4; apply Z.mod_small; lia]|].
        split; [apply SU_A15_lib.arg_i_ofSU; exact PBR| exact I].
      - apply zline_dparams4U; lia.
      - vm_compute; reflexivity.
      - exact (dparams_line4U_len lvl stg rcz pend bits).
      - exact (dparams_line4U_bytes lvl stg rcz pend bits).
      - match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold SU_V_OFF; lia.
      - exact OBD.
      - exact FC. }
    cbv beta. intros [] d3 st3 ms3 PO3.
    destruct PO3 as (o0 & o1 & o2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & o3 & o4 & o5 & o6 & FR3 & fc3 & m3 & -> & FC3 & Ed3 & MC3
                     & FRM3 & PR3 & MU3 & WM3).
    cbn [snd] in Ed3, MC3. subst d3.
    set (l1n := dparams_line4U lvl stg rcz pend bits) in *.
    set (D3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1n D) in *.
    set (c3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_vnote.vnote_vmc_f true l1n c (zlength l1n)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_vnote.vnote_emitted c (zlength l1n))) in *.
    pose proof (dparams_line4U_len lvl stg rcz pend bits) as LL1. fold l1n in LL1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_same true l1n D) as (_ & VH3 & _).
    assert (PWS3 : nthN slot (pws c3) 0 = pv) by (subst c3; rewrite pws_vnoteU4; exact PWS).
    assert (NTH3 : nthN slot (d_h D3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hn' |}) by (subst D3; rewrite VH3; exact NTH).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true l1n D ltac:(lia) PCD) as MFN3.
    pose proof (mf_trans _ _ _ _ _ MFD MFN3 K0 ltac:(lia)) as MF3.
    rewrite (ret_pc_even SU4_RET_NOTE) by (unfold SU4_RET_NOTE; cbn; lia).
     
    assert (KEEP3 : forall A cs, rw_cells psegsUS mP A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                      rw_cells psegsUS m3 A cs).
    { intros A cs H HA HB. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR3| unfold SU_DS_FRAME; lia| lia|].
      intros a Ha X. unfold winVSU in X. lia. }
    pose proof (KEEP3 _ _ L0 ltac:(lia) ltac:(cbn; lia)) as L03. pose proof (KEEP3 _ _ P80 ltac:(lia) ltac:(cbn; lia)) as P803.
    pose proof (KEEP3 _ _ L1 ltac:(lia) ltac:(cbn; lia)) as L13. pose proof (KEEP3 _ _ HN ltac:(lia) ltac:(cbn; lia)) as HN3.
    pose proof (KEEP3 _ _ L2 ltac:(lia) ltac:(cbn; lia)) as L23. pose proof (KEEP3 _ _ P244 ltac:(lia) ltac:(cbn; lia)) as P2443.
    pose proof (KEEP3 _ _ SV ltac:(unfold SU_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF; lia)) as SV3.
    clear KEEP3.
    assert (CAO3 : rw_cells psegsUS m3 (pv + 32) [C4 (Z_to_bv 64 ao)]).
    { eapply rw_cells_transport; [exact CAO| exact MU3| exact WM3|].
      unfold note_siteGSU.noteW_GSU; cbn; repeat split; try exact I; lia. }
    assert (CSO3 : rw_cells psegsUS m3 SU4_SCOUT [C8 (Z_to_bv 64 sout)]).
    { eapply rw_cells_transport; [exact CSO| exact MU3| exact WM3|].
      unfold note_siteGSU.noteW_GSU, SU4_SCOUT; cbn; repeat split; try exact I; lia. }
    assert (OUT3 : bytes_at psegsUS m3 sout (to_bytes outl)).
    { eapply bytes_at_transport; [exact OUT| exact MU3|].
      unfold note_siteGSU.noteW_GSU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. unfold zlength in OLEN.
      cbn; repeat split; try exact I; lia. }
    pose proof MC3 as (LA3 & LBL3 & _ & _ & _ & _ & _ & HP3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI3 & _).
    assert (PR03 : presSU F (winArmSU F) m m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR| eapply SU_A15_lib.presSU_mono; [| exact PR3]; intros a X; left; exact X]. }
    assert (OLN : 0 <= zlength outl) by (unfold zlength; lia).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su4_s10 _ pv ao oc sout m3);
      [ lia | lia | rewrite E16; clear - BZ16; Z.div_mod_to_equations; lia | lia | exact OCR | exact MEMI3 | lia | exact CAO3 | exact CSO3
      | intros GE | intros LT ].
    -  
      destruct outl as [|ob obs]; [| exfalso; unfold zlength in *; cbn [length] in *; lia].
      apply evt_done. cbn iota. apply implMD_ret_bindU4.
      eapply (msg_tail4U F d m sv st3 (k + 1) D3 m3 c3 slot z ds' hn' pv rcz l0 l1 l2 _ hw _);
        [ exact AOK | exact ROOM | exact LSV | exact MF3 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact MC3 | exact SLT | exact NTH3 | exact PWS3 | exact RCR
        | exact L03 | exact P803 | exact L13 | exact HN3 | exact L23 | exact P2443 | exact SV3 | exact PR03 | exact FC3 ].
    -  
      destruct outl as [|ob obs]; [exfalso; unfold zlength in *; cbn [length] in *; lia|].
      replace (oc - ao) with (zlength (ob :: obs)) by lia.
      apply evt_done. cbn iota.
      assert (OB3 : d_out_bytes D3 + 239 < 2^63).
      { subst D3. pose proof (mf_out_bytes _ _ _ MF3) as OBm. clear - OBm RM3 KB K0. lia. }
      assert (PC3 : d_pc D3 <= d_fe D3) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF3).
      eapply implMD_bind.
      { eapply (REPORT librep hp LR_FRAME LR_VM TW F (ac_sp F - 352) D3 st3 m3 c3 (s"  out") (ob :: obs) SU4_RFMT sout rcz []);
          [ exact AOK | exact MC3 | apply rw_cells_nil4U; lia | unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia | exact SPD16
          | unfold SU_DS_FRAME; lia | lia | vm_compute; reflexivity | cbn; lia | exact RCR | exact OUTB | exact OUT3 | lia
          | unfold zlength in *; lia | exact OB3 | exact FC3 ]. }
      cbv beta. intros [] d4 st4 ms4 PO4.
      destruct PO4 as (q0 & q1 & q2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & q3 & q4 & q5 & q6 & FR4 & fc4 & m4 & -> & FC4 & Ed4 & MC4
                       & FRM4 & PR4 & MU4 & WM4).
      cbn [snd] in Ed4, MC4. subst d4.
      set (l2n := firstn 239 (report_line (s"  out") rcz (ob :: obs))) in *.
      set (D4 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l2n D3) in *.
      set (c4 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_vnote.vnote_vmc_f true l2n c3 (zlength l2n)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_vnote.vnote_emitted c3 (zlength l2n))) in *.
      assert (LL2 : zlength l2n <= 239) by (subst l2n; unfold zlength; rewrite length_firstn; lia).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_same true l2n D3) as (_ & VH4 & _).
      assert (PWS4 : nthN slot (pws c4) 0 = pv) by (subst c4; rewrite pws_vnoteU4; exact PWS3).
      assert (NTH4 : nthN slot (d_h D4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hn' |}) by (subst D4; rewrite VH4; exact NTH3).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true l2n D3 LL2 PC3) as MFN4.
      pose proof (mf_trans _ _ _ _ _ MF3 MFN4 ltac:(lia) ltac:(lia)) as MF4.
      rewrite (ret_pc_even SU4_MSG) by (unfold SU4_MSG; cbn; lia).
      assert (KEEP4 : forall A cs, rw_cells psegsUS m3 A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                        rw_cells psegsUS m4 A cs).
      { intros A cs H HA HB. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR4| unfold SU_DS_FRAME; lia| lia|].
        intros a Ha X. unfold winVSU in X. lia. }
      pose proof (KEEP4 _ _ L03 ltac:(lia) ltac:(cbn; lia)) as L04. pose proof (KEEP4 _ _ P803 ltac:(lia) ltac:(cbn; lia)) as P804.
      pose proof (KEEP4 _ _ L13 ltac:(lia) ltac:(cbn; lia)) as L14. pose proof (KEEP4 _ _ HN3 ltac:(lia) ltac:(cbn; lia)) as HN4.
      pose proof (KEEP4 _ _ L23 ltac:(lia) ltac:(cbn; lia)) as L24. pose proof (KEEP4 _ _ P2443 ltac:(lia) ltac:(cbn; lia)) as P2444.
      pose proof (KEEP4 _ _ SV3 ltac:(unfold SU_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF; lia)) as SV4.
      clear KEEP4.
      assert (PR04 : presSU F (winArmSU F) m m4).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR03| eapply SU_A15_lib.presSU_mono; [| exact PR4]; intros a X; left; exact X]. }
      eapply (msg_tail4U F d m sv st4 (k + 1 + 1) D4 m4 c4 slot z ds' hn' pv rcz l0 l1 l2 _ hw _);
        [ exact AOK | exact ROOM | exact LSV | exact MF4 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact MC4 | exact SLT | exact NTH4 | exact PWS4 | exact RCR
        | exact L04 | exact P804 | exact L14 | exact HN4 | exact L24 | exact P2444 | exact SV4 | exact PR04 | exact FC4 ].
  Qed.

   
   
   
  Lemma par_tail4U : forall F (d : DS) (m : mem) (sv : list word) (st : PState) (k : Z) (dB : DS) (mB : mem) (c : vmc)
      (slot : N) (z : zstrm) (ds : deflate_state) (hn' pv sout A2 oc lvl stg : Z) (jao : word)
      (l0 l1 l2 : list byte) (hw : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> arm_room d -> length sv = 13%nat -> mf k d dB -> 0 <= k -> 239 * (k + 3) <= ARM_OUT_MAX ->
    MemInvSUc librep hp F dB st mB c -> dinv dB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk dB -> (slot < 16)%N ->
    nthN slot (d_h dB) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn' |} -> Z.land hn' DEF_USED <> 0 ->
    nthN slot (pws c) 0 = pv ->
    0 <= oc <= 16384 -> -1 <= lvl <= 9 -> 0 <= stg <= 4 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_d2 ds lvl stg = false ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_flush ds lvl stg = false
     \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t dB)) (ds_gzhead ds)) ds 0 oc Z_BLOCK = false) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_c1 ds lvl stg = false ->
    sout = A2 + 16 -> 0 < A2 -> A2 + 16400 <= ATOP -> (A2 + 16400 <= AddrUS.img_lo \/ AddrUS.img_hi <= A2) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR mB pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 sout) jao ->
    rw_cells psegsUS mB (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
    rw_cells psegsUS mB (ac_sp F - 352) [CB 80 l0] -> rw_cells psegsUS mB (ac_sp F - 352 + 80) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsUS mB (ac_sp F - 352 + 84) [CB 44 l1] -> rw_cells psegsUS mB (ac_sp F - 352 + 128) [C8 hw] ->
    rw_cells psegsUS mB (ac_sp F - 352 + 136) [CB 108 l2] -> rw_cells psegsUS mB (ac_sp F - 352 + 244) [C4 (Z_to_bv 64 0)] ->
    rw_cells psegsUS mB (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv) ->
    presSU F (winArmSU F) m mB -> frm0 fc ->
    implM psegsUS
      ((let '(ds', zr) := DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t dB)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl stg in
        let '(_, pending, bits) := DeflateApi2.deflatePending14_m ds' in
        bindD (ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') hn')
          (fun _ => bindD (znote ps_so set_so_ps (dparams_line4U lvl stg (zr_rc zr) pending bits))
          (fun _ => bindD (match zr_output zr with [] => ret tt | out => zreport ps_so set_so_ps (s"  out") (zr_rc zr) out end)
          (fun _ => bindD (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr))
          (fun _ => ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ (zr_rc zr))))))) dB) st
      (arm_postSU librep hp F 4%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F - 352)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (ac_sp F + SU_V_OFF))
               (Z_to_bv 64 2) (Z_to_bv 64 oc) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 pv) y19 (Z_to_bv 64 stg) (Z_to_bv 64 lvl)
               (Z_to_bv 64 (SU4_SCOUT - 1832)) y23 y24 y25 y26 y27 y28 y29 y30 y31)
          FR (Z_to_bv 64 SU4_RET_B) fc None mB (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_ZSTRM LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LibRepCur_def_cells_r2 LibRepCur_def_frame_r2 LR_DEF_MSG
              LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME ZD2 SREP_RDI SREP_R4 TREP_EXTRA TW DPAR DPEND NOTE REPORT NMSG.
    intros until fc. intros AOK ROOM LSV MFD K0 KB MC DI BLK SLT NTH HNU PWS OCR LVR STR GD2 GFB GC1 ESO A2P A2T A2I CUR SCB
           L0 P80 L1 HN L2 P244 SV PR FC.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    unfold ARM_OUT_MAX, ARM_NOTES_MAX in KB.
    assert (SPD16 : (ac_sp F - 352) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (ESC : SU4_SCOUT = PDSL_STATICS + 16) by (unfold SU4_SCOUT, PDSL_STATICS; reflexivity).
    assert (SCA : AddrUS.img_lo <= AddrUS.d_sc_out /\ AddrUS.d_sc_out + 8 <= AddrUS.img_hi) by (cbn; lia).
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    assert (HPS : h_p (nthN slot (d_h dB) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
    assert (HL : length (d_h dB) = 16%nat) by exact (vw_h_len _ (di_wf _ DI)).
    destruct (strm_blkU4 F dB st mB c slot z ds AOK MC SLT HPS) as (LAz & LBLz & bz & HPz & INz & E16 & E112 & EZT & BZ0 & BZ16 & BZI).
    rewrite PWS in E16, E112.
    pose proof MC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    destruct CUR as (CNI & CAI & CNO & CAO).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su4_s7 _ pv oc jao mB); [lia| lia| rewrite E16; clear - BZ16; Z.div_mod_to_equations; lia| exact OCR| exact MEMI| exact CAO|].
    intros m7 MU7 WM7 MI7 C327.
    assert (T7 : forall A cs, rw_cells psegsUS mB A cs -> (A + Z.of_nat (cells_size cs) <= pv + 32 \/ pv + 36 <= A) -> rw_cells psegsUS m7 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU7| exact WM7| cbn; split; [lia| exact I]]. }
    assert (MC7 : MemInvSUc librep hp F dB st m7 c).
    { eapply (LibRepCur_def_frame_r2 F dB st mB m7 c slot z ds (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 oc) AOK MC SLT HPS);
        [| exact WM7| exact MI7|].
      - rewrite PWS. intros x Ox. apply MU7. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.cur_ivlsR in Ox. cbn [outside] in Ox |- *.
        destruct Ox as (O1 & O2 & _). repeat split; try exact I; lia.
      - rewrite PWS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR.
        split; [apply T7; [exact CNI| cbn; lia]|]. split; [apply T7; [exact CAI| cbn; lia]|].
        split; [apply T7; [exact CNO| cbn; lia]| exact C327]. }
    pose proof (T7 _ _ L0 ltac:(cbn; lia)) as L07. pose proof (T7 _ _ P80 ltac:(cbn; lia)) as P807.
    pose proof (T7 _ _ L1 ltac:(cbn; lia)) as L17. pose proof (T7 _ _ HN ltac:(cbn; lia)) as HN7.
    pose proof (T7 _ _ L2 ltac:(cbn; lia)) as L27. pose proof (T7 _ _ P244 ltac:(cbn; lia)) as P2447.
    pose proof (T7 _ _ SV ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF; lia)) as SV7.
    pose proof (T7 _ _ SCB ltac:(unfold PDSL_STATICS; cbn in SCA |- *; lia)) as SC7.
    clear T7.
    assert (PR7 : presSU F (winArmSU F) m m7).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR|].
      eapply (presSU_libblkU4 F st LAz LBLz mB m7 (winArmSU F) bz [(pv + 32, pv + 36)]); [exact AOK| exact HPz| exact INz| | exact MU7| exact WM7].
      repeat constructor; cbn [fst snd]; lia. }
    destruct (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t dB)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl stg) as [ds' zr] eqn:EP.
    destruct (DeflateApi2.deflatePending14_m ds') as [[prc pend] pbits] eqn:EPD.
    cbv beta iota.
    rewrite <- PWS.
    eapply evt_cut.
    { eapply (DPAR librep hp srep_def trep tfp LR_FRAME LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM
                ZD2 SREP_RDI SREP_R4 TREP_EXTRA F dB st m7 c slot z ds hn' lvl stg oc sout (ac_sp F - 352) []).
      - exact AOK.
      - exact MC7.
      - exact DI.
      - exact BLK.
      - apply rw_cells_nil4U; lia.
      - unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - exact SPD16.
      - unfold SU_DS_FRAME; lia.
      - unfold deflateParams_siteOSU.DEFLATEPARAMS_DEPTH_SU; lia.
      - exact SLT.
      - exact NTH.
      - exact HNU.
      - exact SC7.
      - rewrite PWS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR in *.
        split; [eapply rw_cells_transport; [exact CNI| exact MU7| exact WM7| cbn; split; [lia| exact I]]|].
        split; [eapply rw_cells_transport; [exact CAI| exact MU7| exact WM7| cbn; split; [lia| exact I]]|].
        split; [eapply rw_cells_transport; [exact CNO| exact MU7| exact WM7| cbn; split; [lia| exact I]]| exact C327].
      - lia.
      - exact OCR.
      - lia.
      - lia.
      - exact GD2.
      - exact GFB.
      - exact GC1.
      - unfold SU4_RET_PAR. vm_compute. reflexivity.
      - exact FC. }
    intros ms8 PO8. unfold deflateParams_siteOSU.dpar_postSU in PO8. rewrite EP in PO8.
    destruct PO8 as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc8 & m8 & -> & FC8 & RCR & MC8 & DI8
                     & CUR8 & OLEN & OUTB & OUT8 & SC8 & PR78 & FRM8).
    rewrite (ret_pc_even SU4_RET_PAR) by (unfold SU4_RET_PAR; cbn; lia).
    rewrite PWS in CUR8 |- *.
    set (dK := LibRepDef_r2.def_slot_set dB slot (zr_strm zr) ds' hn') in *.
    assert (NTHK : nthN slot (d_h dK) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hn' |})
      by (subst dK; apply def_slot_set_nthU4; rewrite HL; lia).
    assert (KEEP8 : forall A cs, rw_cells psegsUS m7 A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF ->
                      rw_cells psegsUS m8 A cs).
    { intros A cs H HA HB. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR78| unfold SU_DS_FRAME; lia| lia|].
      intros a Ha X. unfold winVSU in X. lia. }
    pose proof (KEEP8 _ _ L07 ltac:(lia) ltac:(cbn; lia)) as L08. pose proof (KEEP8 _ _ P807 ltac:(lia) ltac:(cbn; lia)) as P808.
    pose proof (KEEP8 _ _ L17 ltac:(lia) ltac:(cbn; lia)) as L18. pose proof (KEEP8 _ _ HN7 ltac:(lia) ltac:(cbn; lia)) as HN8.
    pose proof (KEEP8 _ _ L27 ltac:(lia) ltac:(cbn; lia)) as L28. pose proof (KEEP8 _ _ P2447 ltac:(lia) ltac:(cbn; lia)) as P2448.
    pose proof (KEEP8 _ _ SV7 ltac:(unfold SU_DS_SAVES_OFF; lia) ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF; lia)) as SV8.
    clear KEEP8.
    assert (PR8 : presSU F (winArmSU F) m m8).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR7| eapply SU_A15_lib.presSU_mono; [| exact PR78]; intros a X; left; exact X]. }
     
    eapply su4_s8.
    rewrite <- PWS.
    eapply evt_cut.
    { eapply (DPEND F (ac_sp F - 352) dK st m8 c [] slot (zr_strm zr) ds' hn' (Z_to_bv 64 0) (Z_to_bv 64 0)).
      - exact AOK.
      - exact MC8.
      - apply rw_cells_nil4U; lia.
      - cbn; unfold deflatePending_siteOSU.DPD_PEND_OFF_SU; lia.
      - unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
      - unfold deflatePending_siteOSU.DPD_BITS_OFF_SU; lia.
      - exact SPD16.
      - unfold SU_DS_FRAME; lia.
      - unfold deflatePending_siteOSU.DPD_DEPTH_SU; lia.
      - exact SLT.
      - exact NTHK.
      - unfold deflatePending_siteOSU.DPD_PEND_OFF_SU; exact P808.
      - unfold deflatePending_siteOSU.DPD_BITS_OFF_SU; exact P2448.
      - unfold SU4_RET_PEND. vm_compute. reflexivity.
      - exact FC8. }
    intros ms9 PO9. unfold deflatePending_siteOSU.dpd_postOSU in PO9. rewrite EPD in PO9.
    destruct PO9 as (e0 & e1 & e2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & e3 & e4 & e5 & e6 & fc9 & m9 & -> & FC9 & RCR9 & PDR & PBR
                     & MC9 & PC9 & BC9 & PR89 & MU9 & WM9 & FRM9).
    rewrite (ret_pc_even SU4_RET_PEND) by (unfold SU4_RET_PEND; cbn; lia).
    rewrite PWS.
    unfold deflatePending_siteOSU.DPD_PEND_OFF_SU, deflatePending_siteOSU.DPD_BITS_OFF_SU in PC9, BC9, PR89, MU9.
    assert (PC9' : rw_cells psegsUS m9 (ac_sp F - 352 + 80) [C4 (Z_to_bv 64 pend)]).
    { revert PC9. destruct (prc =? Z_STREAM_ERROR) eqn:EQ; intros PC9; [| exact PC9].
      apply Z.eqb_eq in EQ. destruct (pend_err14U4 ds' prc pend pbits EPD EQ) as [E1 _]. rewrite E1. exact PC9. }
    assert (BC9' : rw_cells psegsUS m9 (ac_sp F - 352 + 244) [C4 (Z_to_bv 64 pbits)]).
    { revert BC9. destruct (prc =? Z_STREAM_ERROR) eqn:EQ; intros BC9; [| exact BC9].
      apply Z.eqb_eq in EQ. destruct (pend_err14U4 ds' prc pend pbits EPD EQ) as [_ E2]. rewrite E2. exact BC9. }
    clear PC9 BC9.
    assert (T9 : forall A cs, rw_cells psegsUS m8 A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F - 352 + 80 \/
                   (ac_sp F - 352 + 84 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F - 352 + 244) \/ ac_sp F - 352 + 248 <= A) ->
                   ac_sp F - 352 <= A \/ A + Z.of_nat (cells_size cs) <= ac_lo F -> rw_cells psegsUS m9 A cs).
    { intros A cs H HD HA. eapply rw_cells_transport; [exact H| exact MU9| exact WM9| cbn; split; [lia| split; [lia| split; [lia| exact I]]]]. }
    pose proof (T9 _ _ L08 ltac:(cbn; lia) ltac:(lia)) as L09. pose proof (T9 _ _ L18 ltac:(cbn; lia) ltac:(lia)) as L19.
    pose proof (T9 _ _ HN8 ltac:(cbn; lia) ltac:(lia)) as HN9. pose proof (T9 _ _ L28 ltac:(cbn; lia) ltac:(lia)) as L29.
    pose proof (T9 _ _ SV8 ltac:(unfold SU_DS_SAVES_OFF; lia) ltac:(unfold SU_DS_SAVES_OFF; lia)) as SV9.
    destruct CUR8 as (_ & _ & _ & CAO8).
    pose proof (T9 _ _ CAO8 ltac:(cbn; lia) ltac:(cbn; lia)) as CAO9.
    rewrite <- ESC in SC8.
    pose proof (T9 _ _ SC8 ltac:(unfold SU4_SCOUT; cbn in SCA |- *; lia) ltac:(unfold SU4_SCOUT; cbn in SCA |- *; lia)) as SC9.
    clear T9.
    assert (OUT9 : bytes_at psegsUS m9 sout (to_bytes (zr_output zr))).
    { eapply bytes_at_transport; [exact OUT8| exact MU9|]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. unfold zlength in OLEN.
      cbn; repeat split; try exact I; lia. }
    assert (PR9 : presSU F (winArmSU F) m m9).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR8| eapply SU_A15_lib.presSU_mono; [| exact PR89]].
      intros a Ha. right. unfold winDSU, SU_DS_FRAME, SU_DS_SAVES_OFF in *. lia. }
     
    apply evt_done.
    unfold ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbn beta.
    change (sd_h dB (set_nthN slot (d_h dB) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hn' |})) with dK.
    pose proof (mf_trans _ _ _ _ _ MFD (hstore_mf0U4 _ _ _ (set_nthN slot (d_h dB) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hn' |}) MFD) K0 ltac:(lia)) as MFK.
    eapply (note_tail4U F d m sv st (k + 0) dK m9 c slot (zr_strm zr) ds' hn' pv sout oc (oc - zlength (zr_output zr)) A2 lvl stg
              (zr_rc zr) pend pbits (zr_output zr) l0 l1 l2 hw);
      [ exact AOK | exact ROOM | exact LSV | exact MFK | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact MC9 | exact SLT | exact NTHK
      | exact PWS | exact LVR | exact STR | exact RCR | exact PDR | exact PBR | exact OCR | exact OLEN | reflexivity | exact OUTB
      | exact ESO | exact A2P | exact A2T | exact A2I | exact OUT9 | exact CAO9 | exact SC9 | exact L09 | exact PC9' | exact L19
      | exact HN9 | exact L29 | exact BC9' | exact SV9 | exact PR9 | exact FC9 ].
  Qed.

   
   
   
  Theorem dparams_SU : ArmBudKSU.arm_stmtSUxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 4%N.
  Proof using LR_FRAME LR_VM LR_HP_NZ LR_FA_READY LR_HP_SOME LR_KINDS LR_ZSTRM LR_BLKS LR_ZTINV LibRepCur_def_cells_r2
              LibRepCur_def_frame_r2 LibRepCur_def_rdi_r2 LR_DEF_HN_SET LR_DEF_MSG LR_WORDS_APART LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME
              ZD2 SREP_RDI SREP_R4 TREP_EXTRA Z4S KILL_SU HPUT_SU GZS_LE TW WD HSET DPAR DPEND NOTE REPORT NMSG RFH.
    unfold ArmBudKSU.arm_stmtSUxK.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM _ GZR XK BLK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (WDD : want_def_site_stmtOSU.WD_DEPTH_SU GZCLOSE_STACK_SU <= 20608).
    { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
      unfold want_def_site_stmtOSU.WD_DEPTH_SU, want_def_site_stmtOSU.WD_FRAME_SU, hput_siteSU.HPUT_DEPTH_SU, kill_stmtSU.KILL_STACK_SU.
      lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
        assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
      apply Z.leb_le in CV. lia. }
    unfold ARM_STACK_SU, SU_TR_FRAME, SU_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 4%N d) with (zstepS 4%N d).
    rewrite Z4S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_params_r2.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps)
      with want_def_site_stmtOSU.want_def_mPSU.
    rewrite <- su4_entry_arm. unfold wz in *.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.SU_V_OFF_val as EVO.
    assert (SPD16 : al16U4 (ac_sp F - 352)) by (unfold al16U4; rewrite Zminus_mod, A16; reflexivity).
    assert (SPD8 : al8U4 (ac_sp F - 352)) by (unfold al8U4; clear - A16; Z.div_mod_to_equations; lia).
    assert (HN8 : al8U4 (ac_sp F - 352 + 128)) by (unfold al8U4; clear - A16; Z.div_mod_to_equations; lia).
    assert (V8 : al8U4 (ac_sp F + SU_V_OFF)) by (unfold al8U4, SU_V_OFF; clear - A16; Z.div_mod_to_equations; lia).
    assert (SCA : AddrUS.img_lo <= AddrUS.d_sc_out /\ AddrUS.d_sc_out + 8 <= AddrUS.img_hi) by (cbn; lia).
    assert (IMGT : AddrUS.img_hi <= ATOP) by (clear - AL; cbn; lia).
    assert (ESC : SU4_SCOUT = PDSL_STATICS + 16) by (unfold SU4_SCOUT, PDSL_STATICS; reflexivity).
    clear A16.
    pose proof MC as (LA & LBL & V0 & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTR] | _ => idtac end.
     
    pose proof (rw_cells_split_CB psegsUS m (ac_sp F - 352) [] 248 loc [] [80; 4; 44; 8; 108; 4]%nat LOC eq_refl) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 80 ?a :: CB 4 ?b :: CB 44 ?c :: CB 8 ?e :: CB 108 ?f :: CB 4 ?g :: _) =>
      set (l0 := a) in LS; set (lp := b) in LS; set (l1 := c) in LS; set (lh := e) in LS; set (l2 := f) in LS; set (lb := g) in LS end.
    pose proof (rw_cells_cb_wordsSU m (ac_sp F - 352) [CB 80 l0; CB 4 lp; CB 44 l1] 1 lh [CB 108 l2; CB 4 lb] LS) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w128 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 80 l0] _) LW) as [LC0 LW1]. cbn [cells_size csize Nat.add] in LW1.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 4 lp] _) LW1) as [P80 LW2]. cbn [cells_size csize Nat.add] in P80, LW2.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 44 l1] _) LW2) as [LC1 LW3]. cbn [cells_size csize Nat.add] in LC1, LW3.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [C8 (Z_to_bv 64 w128)] _) LW3) as [N0 LW4]. cbn [cells_size csize Nat.add] in N0, LW4.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 108 l2] _) LW4) as [LC2 P244]. cbn [cells_size csize Nat.add] in LC2, P244.
    change (Z.of_nat 80) with 80 in P80, LC1, N0, LC2, P244.
    change (Z.of_nat 4) with 4 in LC1, N0, LC2, P244.
    change (Z.of_nat 44) with 44 in N0, LC2, P244.
    change (Z.of_nat 8) with 8 in LC2, P244.
    change (Z.of_nat 108) with 108 in P244.
    replace (ac_sp F - 352 + 80 + 4) with (ac_sp F - 352 + 84) in LC1 by lia.
    replace (ac_sp F - 352 + 80 + 4 + 44) with (ac_sp F - 352 + 128) in N0 by lia.
    replace (ac_sp F - 352 + 80 + 4 + 44 + 8) with (ac_sp F - 352 + 136) in LC2 by lia.
    replace (ac_sp F - 352 + 80 + 4 + 44 + 8 + 108) with (ac_sp F - 352 + 244) in P244 by lia.
    apply cb4_c4U4 in P80. apply cb4_c4U4 in P244.
    clear LS LW LW1 LW2 LW3 LW4.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su4_s0 _ (ac_sp F - 352) (Z_to_bv 64 w128) m FR fc); [lia| lia| exact SPD8| exact MEMI| exact N0|].
    intros m1 MU1 WM1 MI1 N1. apply evt_done.
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply (SU_A15_lib.stk_store_cellSU m m1 (ac_lo F) (ac_sp F) (ac_sp F - 352 + 128) [C8 (Z_to_bv 64 0)]
                [(ac_sp F - 352 + 128, ac_sp F - 352 + 136)]);
        [exact ST| lia| cbn; lia| exact MU1| exact WM1| cbn; split; [lia| exact I]| cbn; split; [lia| exact I]| exact N1]. }
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V0| exact MU1| exact WM1| rewrite vcells_size; cbn; split; [lia| exact I]]. }
    destruct (SU_A15_lib.s15_minv_storeSU librep hp LR_FRAME LR_VM F d d st m m1 c c (ac_sp F - 352 + 128) (ac_sp F - 352 + 136)
                AOK MC MU1 WM1 MI1 ST1 ltac:(unfold SU_DS_FRAME; lia) ltac:(lia) V1 REL WF eq_refl eq_refl
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as [MC1 PR01].
    assert (T1 : forall A cs, rw_cells psegsUS m A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F - 352 + 128 \/ ac_sp F - 352 + 136 <= A) ->
                   rw_cells psegsUS m1 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    pose proof (T1 _ _ LC0 ltac:(cbn; lia)) as LC01. pose proof (T1 _ _ P80 ltac:(cbn; lia)) as P801.
    pose proof (T1 _ _ LC1 ltac:(cbn; lia)) as LC11. pose proof (T1 _ _ LC2 ltac:(cbn; lia)) as LC21.
    pose proof (T1 _ _ P244 ltac:(cbn; lia)) as P2441.
    pose proof (T1 _ _ SV ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF; lia)) as SV1.
    clear T1.
     
    eapply implMD_bind.
    { eapply (BudLift.implM_tall_and psegsUS _ _ _
                (fun p : (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh * DS) * PState =>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk (snd (fst p))
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.WK (fst (fst p)))).
      - eapply (WD KILL_SU HPUT_SU LR_HP_NZ LR_FA_READY F (ac_sp F - 352) [] d st m1 c (ac_sp F - 352 + 128)).
        + exact AOK.
        + exact MC1.
        + apply rw_cells_nil4U; lia.
        + unfold SU_DS_FRAME; cbn [cells_size Z.of_nat]; lia.
        + exact SPD16.
        + unfold SU_DS_FRAME; lia.
        + lia.
        + exact DI.
        + lia.
        + unfold want_def_site_stmtOSU.ZD_TICKS_SU; lia.
        + lia.
        + right. unfold SU_DS_FRAME, SU_DS_SAVES_OFF. cbn [cells_size Z.of_nat].
          split; [lia|]. split; [lia|]. split; [lia|]. split; [exact HN8|]. eexists; exact N1.
        + exact FRM.
        + exact (LocalePresSU.LOCALE_OK_presSU F _ m m1 PR01 (proj2 (proj2 XK))).
        + unfold GzCloseM.GZCLOSE_TICKS_S; clear - RM2; lia.
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.dT_want_def_blk raw_malloc raw_free ps_so set_so_ps
                 d st BLK). }
    cbv beta. intros w d2 st2 ms2 [PO2 [BLK2 WK2]]. cbn [fst snd] in BLK2, WK2.
    destruct PO2 as (q0 & q1 & q2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv
                     & -> & FRM2 & MC2 & FC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even SU4_RET_WD) by (unfold SU4_RET_WD; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (KEEP2 : forall A cs, rw_cells psegsUS m1 A cs -> ac_sp F - 352 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ want_def_site_stmtOSU.hnWinOSU F (ac_sp F - 352 + 128) a) ->
                      rw_cells psegsUS m2 A cs).
    { intros A cs H HA HB HW. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.rw_cells_presSU_keepO; [exact H| exact PR2| unfold SU_DS_FRAME; lia| exact HB| exact HW]. }
    assert (LC02 : rw_cells psegsUS m2 (ac_sp F - 352) [CB 80 l0]).
    { apply KEEP2; [exact LC01| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (P802 : rw_cells psegsUS m2 (ac_sp F - 352 + 80) [C4 (Z_to_bv 64 (bytes_le_to_Z lp))]).
    { apply KEEP2; [exact P801| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (LC12 : rw_cells psegsUS m2 (ac_sp F - 352 + 84) [CB 44 l1]).
    { apply KEEP2; [exact LC11| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (LC22 : rw_cells psegsUS m2 (ac_sp F - 352 + 136) [CB 108 l2]).
    { apply KEEP2; [exact LC21| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (P2442 : rw_cells psegsUS m2 (ac_sp F - 352 + 244) [C4 (Z_to_bv 64 (bytes_le_to_Z lb))]).
    { apply KEEP2; [exact P2441| lia| cbn; lia|]. intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU in X; lia. }
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - 352 + SU_DS_SAVES_OFF) (map C8 sv)).
    { apply KEEP2; [exact SV1| unfold SU_DS_SAVES_OFF; lia| rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF; lia|].
      intros a Ha [X|[_ X]]; rewrite cells_size_map_C8_4U, LSV in Ha; unfold SU_DS_SAVES_OFF in Ha; unfold winVSU in X; lia. }
    assert (PR02 : presSU F (SU_A15_lib.W15SU F) m m2).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans.
      - eapply SU_A15_lib.presSU_mono; [| exact PR01]. intros a Ha. right. unfold SU_DS_FRAME. cbv beta in Ha. lia.
      - eapply SU_A15_lib.presSU_mono; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold SU_DS_FRAME; lia]. }
    clear LC01 P801 LC11 LC21 P2441 SV1 KEEP2.
     
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 11) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.choiceD 11));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_choice_run|].
    cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice 5) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.choiceD 5));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_choice_run|].
    cbv beta.
    rewrite (choice_eqU4 11 d2) by discriminate. cbn [fst snd].
    rewrite (choice_eqU4 5 (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d2))) by discriminate. cbn [fst snd].
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    lazymatch type of GZB2 with _ /\ _ => destruct GZB2 as [GZB2 ASTR2] | _ => idtac end.
    pose proof (SU_A15_lib.u8_pre_ofSU hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (FP1 & FP2 & _).
    pose proof (mf_prog _ _ _ MF2) as EP2. rewrite EP2 in PRE2.
    set (P := to_bytes (d_prog d)) in *.
    assert (PB2 : u8ro psegsUS m2 (mv_prog c2) P) by (rewrite FP1; unfold u8ro; subst P; rewrite <- EP2; exact PAY2).
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su4_s1.
    eapply evt_cut; [eapply (U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) c2 P m2); [exact V2| exact PB2| exact MEMI2| exact PRE2]|].
    cbv beta. intros ms3 (y11 & y12 & y13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite (ret_pc_even SU4_RET_U8A) by (unfold SU4_RET_U8A; cbn; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UB3 & REL3 & WF3 & K3).
    rewrite EP2 in UB3. fold P in UB3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d2) as PS3.
    pose proof (SU_A15_lib.u8D_stepsSU d2) as EST3.
    assert (PC2 : d_pc d2 <= d_fe d2) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS3 PC2) as MF3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    pose proof K3 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    set (d3 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d2)) in *.
    set (c3 := set_pc c2 (U_u8.u8_pc c2)) in *.
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; split; [unfold SU_V_OFF; lia| exact I]]. }
    destruct (SU_A15_lib.s15_minv_storeSU librep hp LR_FRAME LR_VM F d2 d3 st2 m2 m3 c2 c3
                (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24) AOK MC2 MU3 WM3 MI3 ST3
                ltac:(unfold SU_DS_FRAME, SU_V_OFF; lia) ltac:(lia) V3 REL3 WF3 eq_refl eq_refl
                E3A E3H E3T E3B E3P E3C E3S E3N EST3) as [MC3 PR23].
     
    eapply su4_s2.
    pose proof MC3 as (LA3 & LBL3 & V3' & REL3' & WF3' & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3' & AUX3 & GZB3).
    lazymatch type of GZB3 with _ /\ _ => destruct GZB3 as [GZB3 ASTR3] | _ => idtac end.
    pose proof (U_u8.u8_pre_next _ _ _ PRE2) as PRE3. fold c3 in PRE3.
    eapply evt_cut; [eapply (U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) c3 P m3); [exact V3| exact PB3| exact MI3| exact PRE3]|].
    cbv beta. intros ms4 (z11 & z12 & z13 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4).
    rewrite (ret_pc_even SU4_RET_U8B) by (unfold SU4_RET_U8B; cbn; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (UB4 & REL4 & WF4 & K4).
    assert (EP3 : d_prog d3 = d_prog d) by (rewrite E3P; exact EP2).
    rewrite EP3 in UB4. fold P in UB4.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d3) as PST4.
    pose proof (SU_A15_lib.u8D_stepsSU d3) as EST4.
    assert (PC3 : d_pc d3 <= d_fe d3) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF3).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PST4 PC3) as MF4.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PST4 PC3 DI3) as DI4.
    pose proof K4 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    set (d4 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d3)) in *.
    set (c4 := set_pc c3 (U_u8.u8_pc c3)) in *.
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; split; [unfold SU_V_OFF; lia| exact I]]. }
    destruct (SU_A15_lib.s15_minv_storeSU librep hp LR_FRAME LR_VM F d3 d4 st2 m3 m4 c3 c4
                (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24) AOK MC3 MU4 WM4 MI4 ST4
                ltac:(unfold SU_DS_FRAME, SU_V_OFF; lia) ltac:(lia) V4 REL4 WF4 eq_refl eq_refl
                E4A E4H E4T E4B E4P E4C E4S E4N EST4) as [MC4 PR34].
    pose proof (mf_trans _ _ _ _ _ MF2 MF3 ltac:(gzt; lia) ltac:(lia)) as MF03.
    pose proof (mf_trans _ _ _ _ _ MF03 MF4 ltac:(gzt; lia) ltac:(lia)) as MF04.
    assert (T4 : forall A cs, rw_cells psegsUS m2 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF + 16 ->
                   rw_cells psegsUS m4 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [eapply rw_cells_transport; [exact H| exact MU3| exact WM3| cbn; split; [lia| exact I]]
        | exact MU4| exact WM4| cbn; split; [lia| exact I]]. }
    pose proof (T4 _ _ LC02 ltac:(cbn; unfold SU_V_OFF; lia)) as LC04. pose proof (T4 _ _ P802 ltac:(cbn; unfold SU_V_OFF; lia)) as P804.
    pose proof (T4 _ _ LC12 ltac:(cbn; unfold SU_V_OFF; lia)) as LC14. pose proof (T4 _ _ N2 ltac:(cbn; unfold SU_V_OFF; lia)) as N4.
    pose proof (T4 _ _ LC22 ltac:(cbn; unfold SU_V_OFF; lia)) as LC24. pose proof (T4 _ _ P2442 ltac:(cbn; unfold SU_V_OFF; lia)) as P2444.
    pose proof (T4 _ _ SV2 ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF, SU_V_OFF; lia)) as SV4.
    clear T4.
    assert (PR04 : presSU F (winArmSU F) m m4).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply SU_A15_lib.presSU_mono; [exact (SU_A15_lib.W15SU_arm F)| exact PR02]|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply SU_A15_lib.presSU_mono; [| exact PR23]| eapply SU_A15_lib.presSU_mono; [| exact PR34]];
        intros a Ha; left; unfold winVSU, SU_V_OFF in *; lia. }
    clear PR02 PR23 PR34.
    pose proof (U_u8.u8_val_range c2 P) as B0R. pose proof (U_u8.u8_val_range c3 P) as B1R.
    rewrite UB3, UB4.
    rewrite (lvl11U4 _ B0R), (strat5U4 _ B1R).
    pose proof MC4 as (LA4 & LBL4 & V4' & REL4' & WF4' & CH4 & SCR4 & HP4 & CB4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                       & ERR4 & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4' & AUX4 & GZB4).
    lazymatch type of GZB4 with _ /\ _ => destruct GZB4 as [GZB4 ASTR4] | _ => idtac end.
     
    eapply (su4_s3 _ (ac_sp F - 352) pv _ _ m4); [lia| lia| exact SPD8| exact MI4| exact PVR| exact P804| exact P2444|].
    intros m5 MU5 WM5 MI5 P805 P2445.
    assert (T5 : forall A cs, rw_cells psegsUS m4 A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F - 352 + 80 \/
                   (ac_sp F - 352 + 84 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F - 352 + 244) \/ ac_sp F - 352 + 248 <= A
                   \/ A + Z.of_nat (cells_size cs) <= ac_lo F) ->
                   rw_cells psegsUS m5 A cs).
    { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]. }
    pose proof (T5 _ _ LC04 ltac:(cbn; lia)) as LC05. pose proof (T5 _ _ LC14 ltac:(cbn; lia)) as LC15.
    pose proof (T5 _ _ N4 ltac:(cbn; lia)) as N5. pose proof (T5 _ _ LC24 ltac:(cbn; lia)) as LC25.
    pose proof (T5 _ _ SV4 ltac:(unfold SU_DS_SAVES_OFF; lia)) as SV5.
    assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { destruct (locals_close4U m5 (ac_sp F - 352) l0 _ l1 _ l2 _ LC05 P805 LC15 N5 LC25 P2445) as (loc5 & LOC5).
      destruct (stk_split psegsUS m4 (ac_lo F) (ac_sp F - 352) (ac_sp F) ST4 ltac:(lia)) as [XSA XSB].
      destruct (stk_split psegsUS m4 (ac_sp F - 352) (ac_sp F - 352 + 248) (ac_sp F) XSB ltac:(lia)) as [_ XSC].
      eapply stk_merge; [eapply stk_transport_disjoint; [exact XSA| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]| |lia].
      eapply stk_merge; [apply stk_of_rw_cells; exact LOC5| eapply stk_transport_disjoint; [exact XSC| exact MU5| exact WM5| cbn; split; [lia| split; [lia| exact I]]]| cbn; lia]. }
    assert (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c4).
    { unfold VAT in *. eapply rw_cells_transport; [exact V4| exact MU5| exact WM5| rewrite vcells_size; cbn; split; [unfold SU_V_OFF; lia| split; [unfold SU_V_OFF; lia| exact I]]]. }
    assert (MC5 : MemInvSUc librep hp F d4 st2 m5 c4).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d4 st2 m4 m5
                [(ac_sp F - 352 + 80, ac_sp F - 352 + 84); (ac_sp F - 352 + 244, ac_sp F - 352 + 248)] c4 c4);
        try eassumption; try reflexivity.
      all: try apply Z.le_refl.    
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn; unfold SU_V_OFF in *; lia. }
    assert (PR05 : presSU F (winArmSU F) m m5).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR04|].
      eapply (presSU_store2bU4 F st2 (LA4 ++ LBL4) m4 m5 (winArmSU F) (ac_sp F - 352 + 80) (ac_sp F - 352 + 84)
                (ac_sp F - 352 + 244) (ac_sp F - 352 + 248));
        [exact HP4| exact AOK| unfold SU_DS_FRAME; lia| unfold SU_DS_FRAME; lia| exact MU5| exact WM5| |];
        intros a Ha; right; unfold winDSU, SU_DS_FRAME, SU_DS_SAVES_OFF; lia. }
    split.
    -  
      intros PZ.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done.
      unfold DslPrimD.tget. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn beta iota zeta.
      apply implMD_ret. apply evt_done.
      eapply exit4U; [exact FRM2| unfold DSL_SKIP; lia| exists c4; exact MC5| exact LC05| exact P805| exact LC15| exact N5| exact LC25
        | exact P2445| exact SV5| exact PR05|].
      eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia].
    -  
      intros PNZ.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbv beta iota in W'E. unfold wz in W'E. subst w'.
      pose proof WK2 as DBK. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.WK] in DBK.
      apply evt_done.
      unfold DslPrimD.tget. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta iota zeta.
       
      destruct SCR4 as (ZI4 & ZO4 & ZD4 & ZW4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
      rewrite ZO4. cbn [negb]. cbv beta iota zeta.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC) as [_ SCC2']. cbn [cells_size csize Nat.add] in SCC2'.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC2') as [SO16 _]. cbn [cells_size csize Nat.add] in SO16.
      change (Z.of_nat 8) with 8 in SO16. replace (PDSL_STATICS + 8 + 8) with (PDSL_STATICS + 16) in SO16 by lia. clear SCC2'.
      assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA4 ++ LBL4)).
      { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 IN2) as (Y1 & Y2 & Y3 & Y4 & Y5).
      cbn [blk_addr blk_size fst snd] in Y1, Y2, Y3, Y4, Y5.
      rewrite <- ESC in SO16.
      pose proof (T5 _ _ SO16 ltac:(unfold SU4_SCOUT; cbn in SCA |- *; lia)) as SO5.
      clear T5.
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su4_s4 _ (A2 + 16) m5); [exact MI5| lia| exact SO5| intros X; exfalso; lia|].
      intros _.
       
      assert (HNR' : 0 <= hnv < 2^64) by exact HNR.
      eapply (su4_s5 _ (ac_sp F - 352) hnv m5); [lia| lia| exact SPD8| exact MI5| exact HNR'| exact N5|].
      set (e4 := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |}).
      assert (PWS4 : nthN slot (pws c4) 0 = pv) by (rewrite PWSL; reflexivity).
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (subst d4 d3; rewrite E4H, E3H; exact NTH).
      assert (N4R : 0 <= Z.lor hnv DEF_USED < 2^64) by (apply lor_u64U4; [exact HNR| unfold DEF_USED; lia]).
      pose proof (SU_A15_lib.u8_pre_ofSU hp F d4 st2 m4 c4 LA4 LBL4 AOK V4' REL4' WF4' CH4 HP4 IB14 IB24 IB34) as (WFC4 & _ & _ & _).
      assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d4) h_empty) = h_kind e4 -> nthN j (pws c4) 0 <> pv).
      { intros j Hj Kj. rewrite <- PWS4. eapply (LR_WORDS_APART m4 d4 (pws c4) LA4 LBL4 j slot LR4);
          [lia| exact SLT| lia| | | intros (_ & fd & Efd); rewrite NTH4 in Efd; discriminate Efd].
        - assert (INj : In (nthN j (d_h d4) h_empty) (d_h d4)).
          { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF4'). lia. }
          pose proof (proj1 (LR_KINDS m4 d4 (pws c4) LA4 LBL4 LR4) _ INj) as ((KDj & _) & _).
          destruct (KDj Kj) as (zj & dsj & Ej). rewrite Ej. discriminate.
        - rewrite NTH4. discriminate. }
      eapply evt_cut.
      { eapply (HSET (ac_pay F) (ac_cfg F) d4 c4 slot e4 (ac_sp F + SU_V_OFF) pv (Z.lor hnv DEF_USED) m5 FR2 fc2);
          [ exact V5| exact REL4'| exact WF4'| exact WFC4| exact V8| lia| unfold VSIZE; lia| exact MI5| exact SLT| exact PWS4
          | rewrite NTH4; reflexivity| exact FIRST| reflexivity| apply LR_HP_SOME; lia| lia| exact N4R| unfold e4; cbn; unfold K_DEF; lia]. }
      intros ms6 PO6.
      destruct PO6 as (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m6 & -> & MU6 & WM6 & MEMI6 & V6 & REL6 & WFC6 & PWS6).
      set (c6 := VmCells.set_h c4 (set_nth (N.to_nat slot) (mv_h c4) (h_kind e4, pv, Z.lor hnv DEF_USED))) in *.
      rewrite (ret_pc_even SU4_RET_HSET) by (unfold SU4_RET_HSET; cbn; lia).
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) e4)) in *.
      assert (HL4 : length (d_h d4) = 16%nat) by exact (vw_h_len _ (di_wf _ DI4)).
      pose proof MC5 as (LA5 & LBL5 & V5x & REL5 & WF5 & CH5 & SCR5 & HP5 & CB5 & LR5 & AEF5 & SO5x & PAY5 & CFG5 & IB15 & IB25 & IB35
                         & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5x & AUX5 & GZB5).
      lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTR5] | _ => idtac end.
      assert (LR5' : librep m5 d5 (pws c6) LA5 LBL5).
      { rewrite PWS6. exact (LR_DEF_HN_SET m5 d4 (pws c4) LA5 LBL5 slot z ds hnv st2 (ac_lb F) LR5 HP5 (proj2 (di_ids _ DI4)) SLT NTH4). }
      assert (DI5 : dinv d5) by (unfold d5, e4; apply SU_A15_lib.hstore_dinvSU; [exact DI4| reflexivity| unfold K_DEF; lia| exact N4R]).
      assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F))
        by (eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6| cbn; split; [unfold SU_V_OFF; lia| exact I]]).
      assert (GZB6 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d5) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d5) g).
      { unfold d5. rewrite d_h_sd_hU4. intros i g Hi Hg.
        change (d_steps (sd_h d4 (set_nthN slot (d_h d4) e4))) with (d_steps d4).
        rewrite nthN_nth, set_nthN_set_nth in Hg.
        destruct (Nat.eq_dec (N.to_nat i) (N.to_nat slot)) as [EQ|NE].
        - rewrite EQ in Hg. rewrite nth_set_nth_same in Hg by (rewrite HL4; lia). unfold e4 in Hg. cbn in Hg. discriminate.
        - rewrite nth_set_nth_other in Hg by exact NE. rewrite <- nthN_nth in Hg. exact (GZB5 i g Hi Hg). }
      assert (MC6 : MemInvSUc librep hp F d5 st2 m6 c6).
      { eapply (RFH LR_FRAME LR_VM F d4 d5 st2 m5 m6 [(ac_sp F + SU_V_OFF + 192, ac_sp F + SU_V_OFF + 576)] c4 c6 LA5 LBL5);
          try first [exact V5x| exact REL5| exact WF5| exact CH5| exact SCR5| exact HP5| exact CB5| exact LR5'| exact AEF5| exact SO5x
                    | exact PAY5| exact CFG5| exact IB15| exact IB25| exact IB35| exact ERR5| exact UP5| exact UR5| exact SYS5| exact SB5
                    | exact AUX5| exact GZB6| exact (conj GZB6 ASTR5)| exact AOK| exact MU6| exact WM6| exact MEMI6| exact ST6| exact V6| exact REL6
                    | exact (di_wf _ DI5)| reflexivity].
        all: try (repeat constructor; cbn; unfold SU_V_OFF; lia). }
      assert (T6 : forall A cs, rw_cells psegsUS m5 A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF + 192 \/ ac_sp F + SU_V_OFF + 576 <= A) ->
                     rw_cells psegsUS m6 A cs).
      { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU6| exact WM6| cbn; split; [lia| exact I]]. }
      pose proof (T6 _ _ LC05 ltac:(cbn; unfold SU_V_OFF; lia)) as LC06. pose proof (T6 _ _ P805 ltac:(cbn; unfold SU_V_OFF; lia)) as P806.
      pose proof (T6 _ _ LC15 ltac:(cbn; unfold SU_V_OFF; lia)) as LC16. pose proof (T6 _ _ N5 ltac:(cbn; unfold SU_V_OFF; lia)) as N6.
      pose proof (T6 _ _ LC25 ltac:(cbn; unfold SU_V_OFF; lia)) as LC26. pose proof (T6 _ _ P2445 ltac:(cbn; unfold SU_V_OFF; lia)) as P2446.
      pose proof (T6 _ _ SV5 ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF, SU_V_OFF; lia)) as SV6.
      pose proof (T6 _ _ SO5 ltac:(unfold SU4_SCOUT; cbn in SCA |- *; lia)) as SO6.
      clear T6.
      assert (PR06 : presSU F (winArmSU F) m m6).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR05|].
        eapply SU_A15_lib.presSU_mono; [| eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_hnO.presSU_storeO F st2 (LA5 ++ LBL5) m5 m6 (winVSU F) (ac_sp F + SU_V_OFF + 192) (ac_sp F + SU_V_OFF + 576));
          [exact HP5| exact AOK| unfold SU_DS_FRAME, SU_V_OFF; lia| exact MU6| exact WM6| intros a Ha; unfold winVSU; lia]].
        intros a X; left; exact X. }
       
      apply evt_done.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbn beta.
      change (sd_h d4 (set_nthN slot (d_h d4) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |})) with d5.
      pose proof (mf_trans _ _ _ _ _ MF04 (hstore_mf0U4 _ _ _ (set_nthN slot (d_h d4) e4) MF04) ltac:(gzt; lia) ltac:(lia)) as MF05.
      assert (BLK4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d4).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh; [exact BLK2| subst d4 d3; rewrite E4H, E3H; reflexivity]. }
      assert (BLK5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d5).
      { unfold d5. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkWantS.dblk_set; [exact BLK4|].
        unfold e4. cbn. intros z0 ds0 E0. injection E0 as _ <-. exact DBK. }
      assert (NTH5 : nthN slot (d_h d5) h_empty = e4) by (unfold d5; rewrite d_h_sd_hU4; apply nthN_set_nthN_sameU4; rewrite HL4; lia).
      assert (HPS5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_def z ds)) by (rewrite NTH5; reflexivity).
      assert (PWS6' : nthN slot (pws c6) 0 = pv) by (rewrite PWS6; exact PWS4).
       
      destruct (LibRepCur_def_cells_r2 F d5 st2 m6 c6 slot z ds AOK MC6 SLT HPS5) as (_ & _ & ni & ai & no & ao & CUR6).
      rewrite PWS6' in CUR6. destruct CUR6 as (CNI & CAI & CNO & CAO). rewrite Z.add_0_r in CNI.
      destruct (strm_blkU4 F d5 st2 m6 c6 slot z ds AOK MC6 SLT HPS5) as (LAz & LBLz & bz & HPz & INz & E16 & E112 & EZT & BZ0 & BZ16 & BZI).
      rewrite PWS6' in E16, E112.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su4_s6 _ pv (U_u8.u8_val c2 P) (U_u8.u8_val c3 P) (A2 + 16) ni ai no m6);
        [ lia | lia | rewrite E16; clear - BZ16; Z.div_mod_to_equations; lia | exact B0R | exact B1R | lia | exact MEMI6 | exact CNI
        | exact CAI | exact CNO | exact SO6 | unfold SU4_SCOUT; cbn in SCA |- *; lia | ].
      intros m7 MU7 WM7 MI7 D0 D8 D24 SO7.
      assert (T7 : forall A cs, rw_cells psegsUS m6 A cs -> (A + Z.of_nat (cells_size cs) <= pv \/ pv + 32 <= A) -> rw_cells psegsUS m7 A cs).
      { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU7| exact WM7| cbn; repeat split; try exact I; lia]. }
      assert (MC7 : MemInvSUc librep hp F d5 st2 m7 c6).
      { eapply (LibRepCur_def_frame_r2 F d5 st2 m6 m7 c6 slot z ds (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (A2 + 16)) ao AOK MC6 SLT HPS5);
          [| exact WM7| exact MI7|].
        - rewrite PWS6'. intros x Ox. apply MU7. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.cur_ivlsR in Ox. cbn [outside] in Ox |- *.
          destruct Ox as (O1 & O2 & _). repeat split; try exact I; lia.
        - rewrite PWS6'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR. rewrite Z.add_0_r.
          split; [exact D0|]. split; [exact D8|]. split; [exact D24|]. apply T7; [exact CAO| cbn; lia]. }
      pose proof (T7 _ _ LC06 ltac:(cbn; lia)) as LC07. pose proof (T7 _ _ P806 ltac:(cbn; lia)) as P807.
      pose proof (T7 _ _ LC16 ltac:(cbn; lia)) as LC17. pose proof (T7 _ _ N6 ltac:(cbn; lia)) as N7.
      pose proof (T7 _ _ LC26 ltac:(cbn; lia)) as LC27. pose proof (T7 _ _ P2446 ltac:(cbn; lia)) as P2447.
      pose proof (T7 _ _ SV6 ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF; lia)) as SV7.
      pose proof (T7 _ _ CAO ltac:(cbn; lia)) as CAO7.
      clear T7.
      assert (PR07 : presSU F (winArmSU F) m m7).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR06|].
        eapply (presSU_libblkU4 F st2 LAz LBLz m6 m7 (winArmSU F) bz [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)]);
          [exact AOK| exact HPz| exact INz| | exact MU7| exact WM7].
        repeat constructor; cbn [fst snd]; lia. }
       
      apply evt_done.
      eapply (SU_A15_lib.implMD_run_bindSU _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD _));
        [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_bounded_run|].
      cbv beta.
      rewrite bounded_val4U by (vm_compute; discriminate). cbn [fst snd].
      pose proof MC7 as (LA7 & LBL7 & V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & CB7 & LR7 & AEF7 & SO7x & PAY7 & CFG7 & IB17 & IB27 & IB37
                         & ERR7 & UP7 & UR7 & SYS7 & SB7 & MEMI7 & ST7 & AUX7 & GZB7).
      lazymatch type of GZB7 with _ /\ _ => destruct GZB7 as [GZB7 ASTR7] | _ => idtac end.
      pose proof (SU_A15_lib.u8_pre_ofSU hp F d5 st2 m7 c6 LA7 LBL7 AOK V7 REL7 WF7 CH7 HP7 IB17 IB27 IB37) as (WFC7 & PRE7 & PPOS7 & PTOP7).
      pose proof REL7 as (G1 & G2 & _).
      assert (EP5 : d_prog d5 = d_prog d) by (unfold d5; cbn; subst d4 d3; rewrite E4P, E3P; exact EP2).
      rewrite EP5 in PRE7, PTOP7. fold P in PRE7.
      assert (PB7 : u8ro psegsUS m7 (mv_prog c6) P) by (rewrite G1; unfold u8ro; subst P; rewrite <- EP5; exact PAY7).
      destruct (stk_split psegsUS m7 (ac_lo F) (ac_sp F - 352) (ac_sp F) ST7 ltac:(lia)) as [STL7 STU7].
      assert (PLEN7 : mv_prog c6 + mv_prog_len c6 <= ac_lo F).
      { rewrite G1, G2. unfold zlength in *. rewrite EP5 in *. rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. lia. }
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply evt_cut.
      { eapply (U_u16_SU_proof.U_dsl_bounded_SU_proof (ac_sp F - 352) (ac_sp F + SU_V_OFF) c6 P 16384 (ac_lo F) m7);
          [exact V7| exact PB7| exact MEMI7| exact PRE7| lia| exact STL7| lia| lia| exact PLEN7]. }
      cbv beta. intros ms8 (u1 & u11 & u12 & u13 & u14 & u15 & m8 & -> & MU8 & WM8 & MI8 & V8x & PB8 & STL8).
      rewrite (ret_pc_even SU4_RET_B) by (unfold SU4_RET_B; cbn; lia).
      unfold H_bounded.bounded_val. rewrite (cap_clamp4U 16384) by lia.
      pose proof (u16_simU4 hp (ac_pay F) (ac_cfg F) d5 c6 REL7 WF7) as (EV & RELB & WFB & KB & PSB).
      rewrite EP5 in EV, RELB. fold P in EV, RELB.
      pose proof PRE7 as (_ & _ & _ & _ & _ & PCFE7 & _).
      pose proof (H_u16.u16_bounds (mv_frame_end c6) P (mv_pc c6) PCFE7) as [UVB _]. fold (H_u16.u16_val c6 P) in UVB.
      set (oc := H_u16.u16_val c6 P mod (16384 + 1)) in *.
      assert (EOC : Z.of_N ((Z.to_N (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D d5)) mod (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_OUT + 1))%N) = oc).
      { rewrite EV. subst oc. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
      rewrite EOC.
      assert (OCR : 0 <= oc <= 16384) by (subst oc; pose proof (Z.mod_pos_bound (H_u16.u16_val c6 P) (16384 + 1) ltac:(lia)); lia).
      set (dB := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D d5)) in *.
      set (cB := set_pc c6 (H_u16.u16_pc c6 P)) in *.
      assert (PC5 : d_pc d5 <= d_fe d5) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF05).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PSB PC5) as MFB.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PSB PC5 DI5) as DIB.
      pose proof KB as (EBP & EBC & EBF & EBH & EBT & EBA & EBB & EBS & EBN & EBOB & EBOW & EBDG & EBTE).
      assert (ESTB : d_steps dB = d_steps d5) by (destruct PSB as (pb & rb & EPR & _ & _); subst dB; rewrite EPR; clear; destruct d5; reflexivity).
      assert (ST8 : stk psegsUS m8 (ac_lo F) (ac_sp F)).
      { eapply stk_merge; [exact STL8| eapply stk_transport_disjoint; [exact STU7| exact MU8| exact WM8|]| lia].
        cbn. split; [unfold SU_V_OFF; lia| split; [lia| exact I]]. }
      assert (MCB : MemInvSUc librep hp F dB st2 m8 cB).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d5 dB st2 m7 m8
                  [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - 352 - 32, ac_sp F - 352)] c6 cB);
          try eassumption; try reflexivity.
        all: try (rewrite ESTB; apply Z.le_refl).    
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn; unfold SU_V_OFF in *; lia. }
      assert (T8 : forall A cs, rw_cells psegsUS m7 A cs -> ((ac_sp F - 352 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF + 16)
                     \/ A + Z.of_nat (cells_size cs) <= ac_sp F - 352 - 32) -> rw_cells psegsUS m8 A cs).
      { intros A cs H HD. eapply rw_cells_transport; [exact H| exact MU8| exact WM8|].
        cbn. clear - HD. unfold SU_V_OFF in *. repeat split; try exact I; lia. }
      assert (PVLO : pv + 40 <= ac_sp F - 352 - 32) by (clear - E112 EZT ALO ARS; lia).
      assert (SCLO : SU4_SCOUT + 8 <= ac_sp F - 352 - 32) by (unfold SU4_SCOUT; clear - SCA IMGT ALO ARS; cbn in SCA |- *; lia).
      pose proof (T8 _ _ LC07 ltac:(cbn; unfold SU_V_OFF; lia)) as LC08. pose proof (T8 _ _ P807 ltac:(cbn; unfold SU_V_OFF; lia)) as P808.
      pose proof (T8 _ _ LC17 ltac:(cbn; unfold SU_V_OFF; lia)) as LC18. pose proof (T8 _ _ N7 ltac:(cbn; unfold SU_V_OFF; lia)) as N8.
      pose proof (T8 _ _ LC27 ltac:(cbn; unfold SU_V_OFF; lia)) as LC28. pose proof (T8 _ _ P2447 ltac:(cbn; unfold SU_V_OFF; lia)) as P2448.
      pose proof (T8 _ _ SV7 ltac:(rewrite cells_size_map_C8_4U, LSV; unfold SU_DS_SAVES_OFF, SU_V_OFF; lia)) as SV8.
      pose proof (T8 _ _ D0 ltac:(right; cbn; clear - PVLO; lia)) as D08. pose proof (T8 _ _ D8 ltac:(right; cbn; clear - PVLO; lia)) as D88.
      pose proof (T8 _ _ D24 ltac:(right; cbn; clear - PVLO; lia)) as D248. pose proof (T8 _ _ CAO7 ltac:(right; cbn; clear - PVLO; lia)) as CAO8.
      pose proof (T8 _ _ SO7 ltac:(right; cbn; clear - SCLO; lia)) as SO8.
      clear T8.
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR07|].
        eapply (presSU_store2U4 F st2 (LA7 ++ LBL7) m7 m8 (winArmSU F) (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24)
                  (ac_sp F - 352 - 32) (ac_sp F - 352));
          [exact HP7| exact AOK| unfold SU_DS_FRAME, SU_V_OFF; clear; lia| clear - ALO ARS; lia| unfold SU_DS_FRAME; clear; lia
          | exact MU8| exact WM8|].
        intros a Ha. left. unfold winVSU, SU_V_OFF in *. clear - Ha. lia. }
      assert (MFBk : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0) d dB) by (eapply mf_trans; [exact MF05| exact MFB| gzt; lia| lia]).
      assert (BLKB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk dB)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh; [exact BLK5| exact EBH]).
      assert (NTHB : nthN slot (d_h dB) h_empty = e4) by (rewrite EBH; exact NTH5).
      assert (HPSB : h_p (nthN slot (d_h dB) h_empty) = Some (ZO_def z ds)) by (rewrite NTHB; reflexivity).
      assert (PWSB : nthN slot (pws cB) 0 = pv) by exact PWS6'.
       
      pose proof (LibRepCur_def_rdi_r2 F dB st2 m8 cB slot z ds AOK MCB SLT HPSB) as RDI.
      apply evt_done.
      cbv zeta.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_get. unfold DslPrimD.tget.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
      eapply (par_tail4U F d m sv st2 (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0) dB m8 cB slot z ds (Z.lor hnv DEF_USED) pv (A2 + 16) A2 oc
                (U_u8.u8_val c2 P mod 11 - 1) (U_u8.u8_val c3 P mod 5) ao l0 l1 l2 (Z_to_bv 64 hnv));
        [ exact AOK | exact ROOM | exact LSV | exact MFBk | gzt; lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; gzt; lia | exact MCB | exact DIB
        | exact BLKB | exact SLT | exact NTHB | rewrite land_lor_selfU4; unfold DEF_USED; lia | exact PWSB | exact OCR
        | pose proof (Z.mod_pos_bound (U_u8.u8_val c2 P) 11 ltac:(lia)); lia
        | pose proof (Z.mod_pos_bound (U_u8.u8_val c3 P) 5 ltac:(lia)); lia
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.blk_d2_false ds _ _ DBK)
        | right; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdNoGuardU.rdi_deflate_bad_false _ ds z _ _ _ RDI)
        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.blk_c1_false ds _ _ DBK)
        | reflexivity | lia | lia | exact Y5
        | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurDef_r2.zs_curwR; rewrite Z.add_0_r; split; [exact D08|]; split; [exact D88|]; split; [exact D248| exact CAO8]
        | rewrite <- ESC; exact SO8 | exact LC08 | exact P808 | exact LC18 | exact N8 | exact LC28 | exact P2448 | exact SV8
        | exact PR08 | exact FRM2 ].
  Qed.

   
  Theorem SU_A04_proof : SU_A04.SU_A04_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using PS4 MPS4 BK4S BKK4S LR_FRAME LR_VM LR_HP_NZ LR_FA_READY LR_HP_SOME LR_KINDS LR_ZSTRM LR_BLKS LR_ZTINV LibRepCur_def_cells_r2
              LibRepCur_def_frame_r2 LibRepCur_def_rdi_r2 LR_DEF_HN_SET LR_DEF_MSG LR_WORDS_APART LR_SLOT_DEFHDR_ZS TREP_FP TREP_FRAME
              ZD2 SREP_RDI SREP_R4 TREP_EXTRA Z4S KILL_SU HPUT_SU GZS_LE TW WD HSET DPAR DPEND NOTE REPORT NMSG RFH.
    exact (SU_A04_of_core dparams_SU).
  Qed.
End Arm4SU.
