(*                      (claim                          , re-taken by      from          ;                C1; api r2
           , ASan pin         , lps         ): D17b/DUA/Tr2/Sp/SpineA.v = the r2 port of         D17b/DUA/Sp/SpineA.v
   (replay 0; seat P's edition r2 over       's s5-r0, 11-15 names kept).
   WHAT CHANGES ON r2 (                "C1 builds against the fixed           *.v statements as Section Hypotheses"):
   11-15's SpineA plugged the FRAGMENT PROOFS (DUA/Sp/A_fr_* / A_tr_TD, 11-15 image-bound texts, never imported on r2)
   into SpineGlueA.target_run_glueA. On r2 those proofs are the A_S01_T .. A_S11_X rows, not yet published, so here the
   fragments are their FIXED STATEMENTS (D17b/DUA/Tr2/Seg/A_S*.v, frag_*_stmtA, the same names) taken as Section
   hypotheses, and the fragment proofs' own premises (stack_malloc / memset / snprintf / fwrite / frame-release callees,
   PENV_ZK, GS_SHO, RTMS) leave with them: they are the rows' premises now.
   - the arm machine record arm_machA is BUILT here (lemma AMA) by ASpMachOf.arm_machA_ofL from the arm rows and the
     LAWS it takes (LibRepA.lib_lawsA, img_factsA, the two destructor and five serializer statements, lr_ser_nowin13A),
     so composition discharges only rows' theorems plus laws (                 ); 11-15 took AMA as a hypothesis;
   - RA-1 (                 , edition 2 of the arm statements): librep / hp are not Section Variables; everything is
     stated at the composition's instance LIBA := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA
     ZtRepA.tfpA and LibRepA.hpA (fragments, laws, the arm machine, the glue call); the conclusion names neither;
   - the arms: A00 .. A27 : A_Akk_stmt (D17b/DUA/Tr2/Seg/A_A*.v ED.2, all `arm_stmtAxTSB .. LIBA LibRepA.hpA .. k%N`), gathered by [armsA] into
     11-15's armsAx form (what A_S04_FL's proof takes; 11-15 built it from AMA's 27 arms and MUT);
   - SpineGlueA takes penvA_rng_of_fpA from the r2 ASpKitB (           ), as 11-15 did.
   When a row's proof lands, its hypothesis here is discharged by it (11-15's plugA), the statement unchanged. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpMach ASpMachOf SpineGlueA.
(* RA-1 edition 2: the composition's library-representation instance (as the edition-2 A_A*.v statements) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_S01_T A_S02_R A_S03_L A_S04_FL A_S05_J
  A_S06_VOP A_S07_U0 A_S08_TD A_S09_E A_S10_SRE A_S11_X.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_A00 A_A01 A_A02 A_A03 A_A04 A_A05 A_A06 A_A07 A_A08
  A_A09 A_A10 A_A11 A_A12 A_A13 A_A14 A_A15 A_A16 A_A17 A_A18 A_A19 A_A20 A_A21 A_A22 A_A23 A_A24 A_A25 A_A26 A_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA2 ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDA := (MD PStateA aptrA DslZlib.zt DslZlib.zobj).
(** RA-1: librep := the composition's instance, hp := LibRepA.hpA (the edition-2 A_A*.v spelling) *)
Local Notation LIBA := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

Section SpineA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : zstrm -> deflate_state -> MDA unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDA unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  (** the LAWS arm_machA_ofL takes (                   no separate AMA hypothesis; SpineA BUILDS it, so composition
      discharges only rows' theorems plus laws) *)
  Hypothesis LL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.lib_lawsA LIBA LibRepA.hpA.
  Hypothesis IFA : img_factsA AI glob_shzA.
  Hypothesis KD : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
    kill_stmtA LIBA LibRepA.hpA AI glob_shzA ASpMach.A_DEFLATE_END_M (zkill_def z ds) pv F i d.
  Hypothesis KI : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_inf z st) ->
    kill_stmtA LIBA LibRepA.hpA AI glob_shzA ASpMach.A_INFLATE_END_M (zkill_inf z st) pv F i d.
  Hypothesis SD : ser_stmtA LIBA LibRepA.hpA AI glob_shzA DslZlib.K_DEF (ASpMach.ser_def_streamfA zser_def).
  Hypothesis SI : ser_stmtA LIBA LibRepA.hpA AI glob_shzA DslZlib.K_INF (ASpMach.ser_inf_streamfA zser_inf).
  Hypothesis SR : ser_stmtA LIBA LibRepA.hpA AI glob_shzA DslZlib.K_RAW ASpMach.ser_bytes_streamfA.
  Hypothesis SZ : ser_stmtA LIBA LibRepA.hpA AI glob_shzA DslZlib.K_ZBUF ASpMach.ser_bytes_streamfA.
  Hypothesis SN : ser_none_stmtA LIBA LibRepA.hpA AI glob_shzA.
  Hypothesis NW : forall m d ps LA LBL i z ds, LIBA m d ps LA LBL ->
    h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.dslp_win13 ds = false.
  Hypothesis EKP : ekit_presA AI glob_shzA exit_kitA.

  (** ** the spine rows A_S01_T .. A_S11_X: their fixed statements (D17b/DUA/Tr2/Seg) *)
  Hypotheses (FT : frag_T_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA)
             (FRR : frag_R_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LibRepA.hpA AI glob_shzA)
             (FL0x : frag_L0x_stmtA LIBA LibRepA.hpA AI glob_shzA)
             (FL0 : frag_L0_stmtA LIBA LibRepA.hpA AI glob_shzA)
             (FFL : frag_FL_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA LibRepA.hpA AI glob_shzA exit_kitA)
             (FJ : frag_J_stmtA LIBA LibRepA.hpA AI glob_shzA)
             (FVOP : frag_VOP_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA LibRepA.hpA AI glob_shzA exit_kitA)
             (FU0 : frag_U0_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA LibRepA.hpA AI glob_shzA)
             (FTDh : frag_TD_head_stmtA) (FTDoh : frag_TD_ohead_stmtA)
             (FTD1 : frag_TD1_body_stmtA zkill_def zkill_inf LIBA LibRepA.hpA AI glob_shzA)
             (FTDit : frag_TD_itail_stmtA) (FTDot : frag_TD_otail_stmtA) (FTD2h : frag_TD2_head_stmtA)
             (FTD2 : frag_TD2_body_stmtA zkill_def zkill_inf LIBA LibRepA.hpA AI glob_shzA) (FTD2t : frag_TD2_tail_stmtA)
             (FE0a : frag_E0a_stmtA LIBA LibRepA.hpA AI glob_shzA) (FE0 : frag_E0_stmtA LibRepA.hpA AI glob_shzA)
             (FS0 : frag_S0_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LibRepA.hpA AI glob_shzA)
             (FRE : frag_RE_stmtA LibRepA.hpA AI glob_shzA) (FX : frag_X_stmtA AI glob_shzA).

  (** ** the arm rows A_A00 .. A_A27: their fixed statements *)
  Hypotheses (A00 : A_A00_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A01 : A_A01_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A02 : A_A02_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A03 : A_A03_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A04 : A_A04_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A05 : A_A05_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A06 : A_A06_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A07 : A_A07_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A08 : A_A08_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A09 : A_A09_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A10 : A_A10_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A11 : A_A11_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A12 : A_A12_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A13 : A_A13_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A14 : A_A14_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A15 : A_A15_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A16 : A_A16_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A17 : A_A17_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A18 : A_A18_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A19 : A_A19_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A20 : A_A20_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A21 : A_A21_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A22 : A_A22_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A23 : A_A23_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A24 : A_A24_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A25 : A_A25_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A26 : A_A26_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA)
             (A27 : A_A27_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA).

  (** the 28 arms as FL's proof takes them, in ONE form (11-15 armsAx; r2: from the arm rows' statements) *)
  Lemma armsA : forall k, (k < 28)%N ->
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA LibRepA.hpA AI glob_shzA exit_kitA k.
  Proof.
    intros k Hk.
    destruct (N.eq_dec k 0) as [->|N0]; [exact A00|]. destruct (N.eq_dec k 1) as [->|N1]; [exact A01|].
    destruct (N.eq_dec k 2) as [->|N2]; [exact A02|]. destruct (N.eq_dec k 3) as [->|N3]; [exact A03|].
    destruct (N.eq_dec k 4) as [->|N4]; [exact A04|]. destruct (N.eq_dec k 5) as [->|N5]; [exact A05|].
    destruct (N.eq_dec k 6) as [->|N6]; [exact A06|]. destruct (N.eq_dec k 7) as [->|N7]; [exact A07|].
    destruct (N.eq_dec k 8) as [->|N8]; [exact A08|]. destruct (N.eq_dec k 9) as [->|N9]; [exact A09|].
    destruct (N.eq_dec k 10) as [->|N10]; [exact A10|]. destruct (N.eq_dec k 11) as [->|N11]; [exact A11|].
    destruct (N.eq_dec k 12) as [->|N12]; [exact A12|]. destruct (N.eq_dec k 13) as [->|N13]; [exact A13|].
    destruct (N.eq_dec k 14) as [->|N14]; [exact A14|]. destruct (N.eq_dec k 15) as [->|N15]; [exact A15|].
    destruct (N.eq_dec k 16) as [->|N16]; [exact A16|]. destruct (N.eq_dec k 17) as [->|N17]; [exact A17|].
    destruct (N.eq_dec k 18) as [->|N18]; [exact A18|]. destruct (N.eq_dec k 19) as [->|N19]; [exact A19|].
    destruct (N.eq_dec k 20) as [->|N20]; [exact A20|]. destruct (N.eq_dec k 21) as [->|N21]; [exact A21|].
    destruct (N.eq_dec k 22) as [->|N22]; [exact A22|]. destruct (N.eq_dec k 23) as [->|N23]; [exact A23|].
    destruct (N.eq_dec k 24) as [->|N24]; [exact A24|]. destruct (N.eq_dec k 25) as [->|N25]; [exact A25|].
    destruct (N.eq_dec k 26) as [->|N26]; [exact A26|]. destruct (N.eq_dec k 27) as [->|N27]; [exact A27|].
    exfalso. lia.
  Qed.

  (** the arm machine record, BUILT from the arm rows and the laws (ASpMachOf.arm_machA_ofL) *)
  Lemma AMA : arm_machA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA LibRepA.hpA AI glob_shzA exit_kitA.
  Proof.
    exact (arm_machA_ofL RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA LibRepA.hpA AI glob_shzA exit_kitA LL IFA
             (fun k Hk _ => armsA k Hk) KD KI SD SI SR SZ SN NW).
  Qed.

  (** THE SPINE: the glue over the rows' statements and arm_machA's three library laws *)
  Theorem spineA : dtarget_run_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    destruct AMA.
    eapply (target_run_glueA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIBA LibRepA.hpA AI glob_shzA exit_kitA EKP);
      eassumption.
  Qed.
End SpineA.
