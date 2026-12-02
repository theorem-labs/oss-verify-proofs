(*           (               )            (                                     ; the     's        order,           's
   brief       ;                "      " I2; api r2         , ASan pin         , lps         ): D17b/DUA/Tr2/Sp/ASpSegI.v =
   SpineA's 21 FRAGMENT hypotheses (placed             l.87-101) at THE instance: RESV (a Variable), ZSA = z_stepD_all
   (amallocD RESV) afreeD psa_so set_so_psa, ZKDA / ZKIA = zkillD_def / zkillD_inf (amallocD RESV) afreeD, ZArmsModel.ZSD /
   ZSI, ASpMachI.AI_I, GlobShzTopA.glob_shzTopA, ASpMachI3.EKA, LIBA = LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA
   ZtRepA.trepA ZtRepA.tfpA, LibRepA.hpA: the objects of the frozen                      (474c95db). One lemma <F>_I per
   fragment <F>, typed WORD FOR WORD as SpineA's hypothesis <F> at the instance (I3, Sp/AsanTopI.j1_spine, passes them).
   A placed row gives the proof: eapply of its proof, its Section premises closed at the instance by [closeS]
   (ASpMachI3.discI, then placed instance lemmas by name). A fragment whose row is not placed is a Section hypothesis
   FS_<F> of that same type (<F>_I := FS_<F>). No proof is left unfinished.
   EDITION 2 (     placed A_S01_T         , A_S05_J         , A_S07_U0         , A_S11_X         , A_V4_SUB14          and
   ASpMachI3 17c5cb0f): ed.1's FS_FT FS_FJ FS_FU0 FS_FX and ST_V4_SUB14_2 / _5 are now lemmas by those proofs; FVOP_I's
   HCHK comes from the seven placed sub-proofs by the sub case split.
   EDITION 3 (      placed                            and this text's ed.2         ;                  ): ed.2's last two
   stubs FS_FE0a / FS_FE0 are now lemmas by A_S09_E_proof's frag_E0a_proofA / frag_E0_proofA, their Section premises
   closed by [closeS] (unchanged) and, for FE0's PENV_ZK, the placed                      Statements of all 30 lemmas
   unchanged; FE0a_I / FE0_I drop their stub argument; the other 28 proofs are ed.2's, byte for byte.
   STUBS: 0
   STUB LIST: none
   INPUTS (I3 supplies from I1): PS_S04_FL_A00 .. PS_S04_FL_A27 (A_S04_FL_proof's hypotheses A00 .. A27 at the instance,
     word for word: ArmBudAS.arm_stmtAxTSB .. LIBA LibRepA.hpA AI GSZ EKA k%N)
   Placed rows used:                   (FRR),                   (FL0x, FL0),                    (FFL),                    
   (FVOP, with Seg/A_V1_HEAD_proof's V_snap_proof for HSNAP and the sub-checks 1 Pf/A_V2_SUB0_proof, 3 / 4
   Seg/A_V3_SUB23_proof, 6 Pf/A_V5_SUB5_proof, 7 Seg/A_V6_SUB6_proof), Pf/A_S08_TD_proof (the eight TD fragments),
   Seg/A_S10_SRE_proof (FS0, FRE); ed.2: Seg/A_S01_T_proof (FT), Seg/A_S05_J_proof (FJ), Seg/A_S07_U0_proof (FU0),
   Pf/A_S11_X_proof (FX), Pf/A_V4_SUB14_proof (VOP subs 2 / 5); ed.3: Seg/A_S09_E_proof (FE0a, FE0). Every input is
   placed (                   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpMachI3.   (* discI, EKA, SD_I .. SN_I, KD_I / KI_I *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_S01_T A_S02_R A_S03_L A_S04_FL A_S05_J
  A_S06_VOP A_S07_U0 A_S08_TD A_S09_E A_S10_SRE A_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S02_R_proof A_S03_L_proof A_S04_FL_proof A_S06_VOP_proof
  A_S10_SRE_proof A_V_stmts A_V1_HEAD_proof A_V3_SUB23_proof A_V6_SUB6_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_S08_TD_proof A_V2_SUB0_proof A_V5_SUB5_proof.
                                                    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S01_T_proof A_S05_J_proof A_S07_U0_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_S11_X_proof A_V4_SUB14_proof.
                                                    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S09_E_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require PenvZkI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeR6a AsanCalleeF6a CalleeSnp6aP AsanFwrite6a
  GlobRelroHeapA RtMemsetArtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation LIBA := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
#[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.

(** the instance's closer: a Section hypothesis first (the stubs and inputs), then ASpMachI3.discI (the laws bundle, the
    frame / VM laws by ASpMachI.lawsI, GS_FRAME, the aci rows, EKP ...), then the placed lemmas discI does not name *)
Local Ltac closeS :=
  first [ assumption
        | discI
        | exact ASpMachI.lawsI
        | exact GlobShzTopA.gs_spineTopA
        | exact SD_I | exact SI_I | exact SR_I | exact SZ_I | exact SN_I
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memset_run6aF_ok
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6aP.snprintf_run6a_proof
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6aP.vsnprintf_run6a_proof
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanFwrite6a.fwrite_run6a_ok _ _)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroHeapA.stdout_sho_heapA _)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtMemsetArtA.rtms_heapA _)
        | exact (KD_I _) | exact (KI_I _) ].

Section ASpSegI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).

  (** ** INPUTS (I3 supplies them from I1's armk_I): A_S04_FL_proof's A00 .. A27 at the instance *)
  Hypotheses
    (PS_S04_FL_A00 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 0%N)
    (PS_S04_FL_A01 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 1%N)
    (PS_S04_FL_A02 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 2%N)
    (PS_S04_FL_A03 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 3%N)
    (PS_S04_FL_A04 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 4%N)
    (PS_S04_FL_A05 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 5%N)
    (PS_S04_FL_A06 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 6%N)
    (PS_S04_FL_A07 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 7%N)
    (PS_S04_FL_A08 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 8%N)
    (PS_S04_FL_A09 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 9%N)
    (PS_S04_FL_A10 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 10%N)
    (PS_S04_FL_A11 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 11%N)
    (PS_S04_FL_A12 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 12%N)
    (PS_S04_FL_A13 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 13%N)
    (PS_S04_FL_A14 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 14%N)
    (PS_S04_FL_A15 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 15%N)
    (PS_S04_FL_A16 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 16%N)
    (PS_S04_FL_A17 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 17%N)
    (PS_S04_FL_A18 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 18%N)
    (PS_S04_FL_A19 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 19%N)
    (PS_S04_FL_A20 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 20%N)
    (PS_S04_FL_A21 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 21%N)
    (PS_S04_FL_A22 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 22%N)
    (PS_S04_FL_A23 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 23%N)
    (PS_S04_FL_A24 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 24%N)
    (PS_S04_FL_A25 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 25%N)
    (PS_S04_FL_A26 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 26%N)
    (PS_S04_FL_A27 : ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 27%N).

  (** ** VOP's sub-checks and      at the instance (A_S06_VOP_proof's HCHK / HSNAP) *)
  Lemma VSNAP_I : A_V_stmts.V_snap_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA.
  Proof. eapply A_V1_HEAD_proof.V_snap_proof. 1-8: closeS. all: closeS. Qed.   (*      two sentences (one was 2.0 s u) *)
  Lemma VCHK1_I : A_V_stmts.V_check_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 1.
  Proof. eapply A_V2_SUB0_proof.A_V2_SUB0_proof. 1-8: closeS. all: closeS. Qed.
  Lemma VCHK2_I : A_V_stmts.V_check_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 2.
  Proof. eapply A_V4_SUB14_proof.A_V4_SUB14_count. all: closeS. Qed.
  Lemma VCHK5_I : A_V_stmts.V_check_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 5.
  Proof. eapply A_V4_SUB14_proof.A_V4_SUB14_slot. all: closeS. Qed.
  Lemma VCHK3_I : A_V_stmts.V_check_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 3.
  Proof. eapply A_V3_SUB23_proof.A_V_last_proof. all: closeS. Qed.
  Lemma VCHK4_I : A_V_stmts.V_check_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 4.
  Proof. eapply A_V3_SUB23_proof.A_V_live_proof. all: closeS. Qed.
  Lemma VCHK6_I : A_V_stmts.V_check_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 6.
  Proof. eapply A_V5_SUB5_proof.A_V5_SUB5_obj_proof. all: closeS. Qed.
  Lemma VCHK7_I : A_V_stmts.V_check_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA 7.
  Proof. eapply A_V6_SUB6_proof.A_V_alloc_proof. all: closeS. Qed.
  Lemma VCHK_I : forall sub, 1 <= sub <= 7 ->
    A_V_stmts.V_check_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA sub.
  Proof.
    intros sub R. assert (E : sub = 1 \/ sub = 2 \/ sub = 3 \/ sub = 4 \/ sub = 5 \/ sub = 6 \/ sub = 7) by lia.
    destruct E as [->|[->|[->|[->|[->|[->| ->]]]]]].
    - exact VCHK1_I. - exact VCHK2_I. - exact VCHK3_I. - exact VCHK4_I. - exact VCHK5_I. - exact VCHK6_I.
    - exact VCHK7_I.
  Qed.

  (** ** the 21 fragments, in SpineA's order (l.87-101) *)
  Lemma FT_I : frag_T_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ.
  Proof. eapply A_S01_T_proof.frag_T_proofA. all: closeS. Qed.
  Lemma FRR_I : frag_R_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LibRepA.hpA AI GSZ.
  Proof. eapply A_S02_R_proof.A_S02_R_proof. all: closeS. Qed.
  Lemma FL0x_I : frag_L0x_stmtA LIBA LibRepA.hpA AI GSZ.
  Proof. eapply A_S03_L_proof.frag_L0x_proofA. all: closeS. Qed.
  Lemma FL0_I : frag_L0_stmtA LIBA LibRepA.hpA AI GSZ.
  Proof. eapply A_S03_L_proof.frag_L0_proofA. all: closeS. Qed.
  Lemma FFL_I : frag_FL_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA.
  Proof. eapply A_S04_FL_proof.frag_FL_proofA. all: closeS. Qed.
  Lemma FJ_I : frag_J_stmtA LIBA LibRepA.hpA AI GSZ.
  Proof. eapply A_S05_J_proof.frag_J_proofA. all: closeS. Qed.
  Lemma FVOP_I : frag_VOP_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ EKA.
  Proof. eapply A_S06_VOP_proof.frag_VOP_proofA. all: first [exact VCHK_I | exact VSNAP_I | closeS]. Qed.
  Lemma FU0_I : frag_U0_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LIBA LibRepA.hpA AI GSZ.
  Proof. eapply A_S07_U0_proof.frag_U0_proofA. all: closeS. Qed.
  Lemma FTDh_I : frag_TD_head_stmtA.
  Proof. exact A_S08_TD_proof.A_tr_TD_head. Qed.
  Lemma FTDoh_I : frag_TD_ohead_stmtA.
  Proof. exact A_S08_TD_proof.A_tr_TD_ohead. Qed.
  Lemma FTD1_I : frag_TD1_body_stmtA ZKDA ZKIA LIBA LibRepA.hpA AI GSZ.
  Proof. eapply A_S08_TD_proof.frag_TD1_body_proofA. all: closeS. Qed.
  Lemma FTDit_I : frag_TD_itail_stmtA.
  Proof. exact A_S08_TD_proof.A_tr_TD_itail. Qed.
  Lemma FTDot_I : frag_TD_otail_stmtA.
  Proof. exact A_S08_TD_proof.A_tr_TD_otail. Qed.
  Lemma FTD2h_I : frag_TD2_head_stmtA.
  Proof. exact A_S08_TD_proof.A_tr_TD2_head. Qed.
  Lemma FTD2_I : frag_TD2_body_stmtA ZKDA ZKIA LIBA LibRepA.hpA AI GSZ.
  Proof. eapply A_S08_TD_proof.frag_TD2_body_proofA. all: closeS. Qed.
  Lemma FTD2t_I : frag_TD2_tail_stmtA.
  Proof. exact A_S08_TD_proof.A_tr_TD2_tail. Qed.
  Lemma FE0a_I : frag_E0a_stmtA LIBA LibRepA.hpA AI GSZ.
  Proof. eapply A_S09_E_proof.frag_E0a_proofA. all: closeS. Qed.
  (* PENV_ZK (A_S09_E_proof's Section premise) by the placed PenvZkI.penv_zkI, SpineA's PENV_ZK at AI_I; closeS unchanged *)
  Lemma FE0_I : frag_E0_stmtA LibRepA.hpA AI GSZ.
  Proof.
    eapply A_S09_E_proof.frag_E0_proofA.
    all: first [ closeS | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.PenvZkI.penv_zkI ].
  Qed.
  Lemma FS0_I : frag_S0_stmtA RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI LibRepA.hpA AI GSZ.
  Proof. eapply A_S10_SRE_proof.frag_S0_proofA. all: closeS. Qed.
  Lemma FRE_I : frag_RE_stmtA LibRepA.hpA AI GSZ.
  Proof. eapply A_S10_SRE_proof.frag_RE_proofA. all: closeS. Qed.
  Lemma FX_I : frag_X_stmtA AI GSZ.
  Proof. eapply A_S11_X_proof.frag_X_proofA. all: closeS. Qed.
End ASpSegI.
