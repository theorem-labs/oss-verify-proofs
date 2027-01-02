(* AU RE-FIT r1 (           's subagent,                  ; the paths-only port          is in                                       ):
   THE SPINE on the AU image (ASan+UBSan, r2): SpineStmtA.dtarget_run_stmtA from the AU glue SpineGlueA.target_run_glueA
   (re-fit r1, b62a78ae), each fragment hypothesis FT .. FX supplied by the AU SPINE ROW PROOF of its row
   (D17b/DUAU/Tr2/Seg/AU_Sxx_proof, each over AU_Sxx_stmt = ASpFrags.frag_*_stmtA):
     FT  AU_S01_T_proof.AU_S01_T_proof          FRR AU_S02_R_proof.AU_S02_R_proof
     FL0x / FL0  AU_S03_L_proof.AU_S03_L_L0x_proof / AU_S03_L_L0_proof
     FFL AU_S04_FL_proof.frag_FL_proofAU        FJ  AU_S05_J_proof.AU_S05_J_proof
     FVOP AU_S06_VOP_proof.frag_VOP_proofAU     FU0 AU_S07_U0_proof.AU_S07_U0_proof
     FTDh .. FTD2t  AU_S08_TD_proof.AU_S08_TD_segment (8 conjuncts)
     FE0a / FE0  AU_S09_E_proof.AU_S09_E_proof  FS0 / FRE  AU_S10_SRE_proof.AU_S10_SRE_proof
     FX  AU_S11_X_proof.AU_S11_X_proof
   The 11-15 frame modules A_fr_loop / A_fr_FLW / A_fr_TD / A_tr_TD / A_fr_X / A_fr_U0 / A_fr_V2A are gone; the 11-15
   ArmBudA2 is the AU D17b/DUAU/Tr2/ArmBudA (arm_stmtAxB_of0, bud_keepA, blk_keepA).
   SECTION HYPOTHESES = the UNION of the row proofs' Section hypotheses, ONCE each, ONE name per fact (rows that use it),
   named as                        's open obligations name them where the statement is one of those; a row hypothesis
   that a PLACED proof states closed is discharged by that proof (r2, below: DISCHARGED):
     AMA    ASpMach.arm_machA (the 11-15 arm machine, unchanged structure). Its fields stand for the rows' librep / hp
            laws and the arms: lr_frameA = LR_FRAME (S03 S04 S05 S06 S07 S08), lr_vmA = LR_VM (same rows), lr_clearA =
            LR_CLEAR (S08), lr_kindsA = LR_KINDS (S08), lr_hp_noneA = LR_HP_NONE (S02 S08, glue), am_kill_defA /
            am_kill_infA = AM_KILL_DEF / AM_KILL_INF (S08), lr_emptyA = LR_EMPTY (S09, glue), lr_staticsA = LR_STATICS
            (S09), lr_fa_readyA = LR_FA_READY (S09), lr_beginA = LR_BEGIN (glue), aci_gotstdA / aci_stdcA = ACI_GOTSTD /
            ACI_STDC (S02 S09), am_stepA / am_step2A / am_step22A = the arms A00 .. A27 but 27 (S04, through armsAx).
     MUT    ArmStmtA.mutate_stmtA (arm 27 in arm_stmtA form; S04 through armsAx).
     BKM / BKKM  ArmBudA.bud_keepA / blk_keepA (fun _ => True) 27 (arm 27's model keeps budget and dblk; S04 through armsAx).
     EKP    ASpFrags.ekit_presA (S04 S06, glue).
     LAWS   Sites/AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA, ONE record (S01 S02 S03 S04 S06 S07 as LAWS; its fields stand
            for S05 S08 S09 S10 S11's single hypotheses: al_gs_frame = GS_FRAME (S05 S08 S09 S10 S11), al_aci_file /
            al_aci_buf = ACI_FILE / ACI_BUF (S05 S08 S09 S10), al_aci_dslc / al_aci_errno / al_aci_auxv = ACI_DSLC /
            ACI_ERRNO / ACI_AUXV (S09), al_gs_spine = GS_SPINE (S09), al_stack_free = SFREE (S11), al_fake_flag = FFL
            (S11); al_aci_ssp / al_aci_bufh / al_aci_rseg feed A_ksiteA.penvA_m_zkeepA, which DISCHARGES S09's PENV_ZK as
            AU_S02_R_proof does).
     SMALLOC  D6A/FrameOccA.stack_malloc_occ6a AHEAPa 5 (S01).
     TRAMPX                                                      (S01; no placed proof).
     MSETF  D6A/CalleeF6a.asan_memset_run6aF (S02 S08).
     HCHK / HSNAP  AVStmts.V_check_stmtA sub (1 <= sub <= 7) / V_snap_stmtA (S06: the AU_V rows' statements).
     SNPN / FWR  D6A/CalleeSnp6a.snprintf_run6a / CalleeFw6a.fwrite_run6a psa_so set_so_psa (S10; FWR also VNOTE's proof).
     FREL / RTMS / HSM0 / HSM3 / VSN  D6A/FrameA.fake_release_a AHEAPa / (forall L RNG st LB m, AHEAPa L RNG st LB m ->
            Callee6a.rt_real_memset m) / stack_malloc_occ6a AHEAPa 0 / stack_malloc_occ6a AHEAPa 3 / CalleeSnp6a.vsnprintf_run6a
            (the callee contracts of the placed                           , which discharges S06 S07's VNOTE).
   DISCHARGED by placed proofs (no Section hypothesis): MSET (S02 [memsetA_spec_r2] S09 S10) by                            ;
     TRAMPN (S01) by                                      ; ZALLOC (S02 [dsl_zalloc_specA_r2]) by
     Sites/dsl_zalloc_specA_r2_proof AI RESV; FHDR (S03 S07 [A_frame_hdrF_spec_r2]) by Sites/A_frame_hdrF_spec_r2_proof over
     Sites/dsl_fetch_specA_r2_proof; U8 / AEFC (S06 [dsl_u8_specA_r2 /                    ]) by Sites/dsl_u8_specA_r2_proof /
                              ; VNOTE (S06 S07 [vnote_siteA_r2]) by Sites/vnote_siteA_r2_proof (over LR_FRAME LR_VM LAWS
     ACI_GOTSTD ACI_STDC GS_SHO FREL RTMS HSM0 HSM3 VSN FWR); GS_SHO (S10, VNOTE's proof) by D6A/GlobRelroHeapA.stdout_sho_heapA
     AI; PENV_ZK (S09) by Sp/A_ksiteA.penvA_m_zkeepA over LAWS' ACI_SSP / ACI_BUFH / ACI_RSEG.
   Overlap kept as the library states it: AMA also carries gs_frameA, aci_fileA, aci_bufA, aci_dslcA, aci_errnoA,
   aci_auxvA, gs_spineA, the same Props as LAWS's fields; this text takes those facts from LAWS only.
   PROVISIONAL while AU_S02_R_proof (ec13298f), AU_S05_J_proof (9211e258), AU_S08_TD_proof (7ef0a0f3) are byte copies of
   the published texts in            's sgtree (not yet in      ). *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ).
   The 11-15 head comments (b6 both twin of              ;            r3;        ;       ) are in the attic copy. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_allocinj_extend_null_spec_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_allocinj_extend_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require memsetA_spec_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_zalloc_specA_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_frame_hdrF_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require vnote_siteA_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_allocinj_count_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require memsetA_spec_r2_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_allocinj_extend_null_spec_r2_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_zalloc_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_fetch_specA_r2_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_frame_hdrF_spec_r2_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_allocinj_count_spec_r2_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require vnote_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AVStmts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpMach. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import SpineGlueA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S01_T_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S02_R_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S03_L_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S04_FL_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S05_J_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S06_VOP_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S07_U0_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S08_TD_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S09_E_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S10_SRE_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S11_X_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation MDA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

Section SpineA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MDA unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MDA unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  Variable exit_kitA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.

  (** the arm machine and arm 27 (the 11-15 structure) *)
  Hypothesis AMA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.arm_machA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.
  Hypothesis MUT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mutate_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA.
  Hypothesis EKP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.ekit_presA AI glob_shzA exit_kitA.
  (** C (       ): arm 27's model keeps the budget (U's BKM) and dblk (      's BKKM); AU: ArmBudA's names *)
  Hypothesis BKM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 27%N.
  Hypothesis BKKM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 27%N.
  (** the ASan layer's laws, ONE record (           's AsanLawsA_r2) *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the runtime contracts and the AU site the row proofs take (the placed site proofs discharge the rest) *)
  Hypothesis SMALLOC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 5.
  Hypothesis TRAMPX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_spec_r2.A_aef_extend_spec_r2_stmt.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the callee contracts of Sites/vnote_siteA_r2_proof (dsl_vnote's fake frame, release, memset, vsnprintf) *)
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  (** the AU_V rows (AVStmts): the seven check arms and the     , as AU_S06_VOP_proof takes them *)
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA sub.
  Hypothesis HSNAP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AVStmts.V_snap_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.
  (** the summary's callees (AU_S10_SRE_proof; FWR also vnote_siteA_r2_proof's) *)
  Hypothesis SNPN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.snprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFw6a.fwrite_run6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.

  (** the 28 arms as FL calls them (AU_S04_FL_proof's A00 .. A27): arm_machA's am_stepA / am_step2A / am_step22A and
      mutate lifted by ArmBudA.arm_stmtAxB_of0 over BKM / BKKM *)
  Lemma armsAx : forall k, (k < 28)%N ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k.
  Proof.
    intros k Hk.
    destruct AMA as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AMS AMS2 AMS22 _ _ _ _ _ _ _ _].
    destruct (N.eq_dec k 27%N) as [->|N27].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BKM| exact BKKM| exact MUT].
    - destruct (N.eq_dec k 2%N) as [->|N2]; [exact AMS2|].
      destruct (N.eq_dec k 22%N) as [->|N22]; [exact AMS22|].
      exact (AMS k Hk N27 N2 N22).
  Qed.

  Theorem spineA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.dtarget_run_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    pose proof AMA as AM.
    destruct AM as [LRF LRFS LRVM LRAR LRCL LRBG LREM LRST LRFA LRBY LRKI LRHN LRHS LRHZ LRZS GSF ACIF ACIB ACID ACIE ACIG ACIS ACIA GSS
                    AMS AMS2 AMS22 AMKD AMKI ASD ASI ASR ASZ ASRF ASN].
    (* LAWS' fields: the one source of the ASan-layer facts the rows take one by one *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_FRAME.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) as ACI_ERRNO.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS) as ACI_AUXV.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_spine _ _ LAWS) as GS_SPINE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_stack_free _ _ LAWS) as SFREE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_fake_flag _ _ LAWS) as FFL.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS) as ACI_SSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS) as ACI_BUFH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS) as ACI_RSEG.
    (* the row hypotheses that placed proofs state closed *)
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2_proof.memsetA_spec_r2_proof rc) as MSET.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_null_spec_r2_proof.A_aef_extend_null_spec_r2_proof as TRAMPN.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_zalloc_specA_r2_proof.dsl_zalloc_specA_r2_proof rc AI RESV) as ZALLOC.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_frame_hdrF_spec_r2_proof.A_frame_hdrF_spec_r2_proof rc
                  (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_fetch_specA_r2_proof.dsl_fetch_specA_r2_proof rc)) as FHDR.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof rc) as U8.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_count_spec_r2_proof.A_aef_count_spec_r2_proof as AEFC.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroHeapA.stdout_sho_heapA rc AI) as GS_SHO.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.vnote_siteA_r2_proof.vnote_siteA_r2_proof rc librep hp AI glob_shzA
                  LRF LRVM LAWS ACIG ACIS GS_SHO FREL RTMS HSM0 HSM3 VSN FWR) as VNOTE.
    (* the rows with more than one statement *)
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S08_TD_proof.AU_S08_TD_segment rc zkill_def zkill_inf librep hp AI glob_shzA
                  MSETF LRF LRVM GS_FRAME ACI_FILE ACI_BUF LRCL LRKI LRHN AMKD AMKI)
      as (TDh & TDoh & TD1 & TDit & TDot & TD2h & TD2 & TD2t).
    (* S09's PENV_ZK: the placed A_ksiteA.penvA_m_zkeepA over LAWS' client ranges (as AU_S02_R_proof discharges it) *)
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S09_E_proof.AU_S09_E_proof rc librep hp AI glob_shzA
                  MSET GS_FRAME GS_SPINE LREM LRST LRFA ACI_DSLC ACI_ERRNO ACIG ACIS ACI_AUXV ACI_FILE ACI_BUF
                  ltac:(intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA; eassumption))
      as (E0a & E0).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S10_SRE_proof.AU_S10_SRE_proof rc RESV zstepD zkill_def zkill_inf zser_def zser_inf
                  hp AI glob_shzA MSET SNPN FWR GS_FRAME ACI_FILE ACI_BUF GS_SHO)
      as (S0 & RE).
    exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SpineGlueA.target_run_glueA rc RESV zstepD zkill_def zkill_inf zser_def zser_inf
             librep hp AI glob_shzA exit_kitA EKP
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S01_T_proof.AU_S01_T_proof rc RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA
         SMALLOC TRAMPN TRAMPX LAWS)
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S02_R_proof.AU_S02_R_proof rc RESV zstepD zkill_def zkill_inf zser_def zser_inf hp AI glob_shzA
         MSET MSETF ZALLOC LAWS ACIG ACIS LRHN)
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S03_L_proof.AU_S03_L_L0x_proof rc librep hp AI glob_shzA)
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S03_L_proof.AU_S03_L_L0_proof rc librep hp AI glob_shzA LRF LRVM LAWS FHDR)
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S04_FL_proof.frag_FL_proofAU rc RESV zstepD zkill_def zkill_inf zser_def zser_inf
         librep hp AI glob_shzA LRF LRVM LAWS exit_kitA EKP
         (armsAx 0%N ltac:(lia)) (armsAx 1%N ltac:(lia)) (armsAx 2%N ltac:(lia)) (armsAx 3%N ltac:(lia))
         (armsAx 4%N ltac:(lia)) (armsAx 5%N ltac:(lia)) (armsAx 6%N ltac:(lia)) (armsAx 7%N ltac:(lia))
         (armsAx 8%N ltac:(lia)) (armsAx 9%N ltac:(lia)) (armsAx 10%N ltac:(lia)) (armsAx 11%N ltac:(lia))
         (armsAx 12%N ltac:(lia)) (armsAx 13%N ltac:(lia)) (armsAx 14%N ltac:(lia)) (armsAx 15%N ltac:(lia))
         (armsAx 16%N ltac:(lia)) (armsAx 17%N ltac:(lia)) (armsAx 18%N ltac:(lia)) (armsAx 19%N ltac:(lia))
         (armsAx 20%N ltac:(lia)) (armsAx 21%N ltac:(lia)) (armsAx 22%N ltac:(lia)) (armsAx 23%N ltac:(lia))
         (armsAx 24%N ltac:(lia)) (armsAx 25%N ltac:(lia)) (armsAx 26%N ltac:(lia)) (armsAx 27%N ltac:(lia)))
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S05_J_proof.AU_S05_J_proof rc librep hp AI glob_shzA LRF LRVM GS_FRAME ACI_FILE ACI_BUF)
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S06_VOP_proof.frag_VOP_proofAU rc RESV zstepD zkill_def zkill_inf zser_def zser_inf
         librep hp AI glob_shzA exit_kitA LRF LRVM LAWS VNOTE U8 AEFC EKP HCHK HSNAP)
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S07_U0_proof.AU_S07_U0_proof rc RESV zstepD zkill_def zkill_inf zser_def zser_inf
         librep hp AI glob_shzA LRF LRVM LAWS FHDR VNOTE)
      TDh TDoh TD1 TDit TDot TD2h TD2 TD2t
      E0a E0 S0 RE
      (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S11_X_proof.AU_S11_X_proof rc AI glob_shzA SFREE FFL GS_FRAME)
      LRBG LREM LRHN).
  Qed.
End SpineA.
