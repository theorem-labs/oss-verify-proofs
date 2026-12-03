(*                          (                       ; agreed with                  /        /       ): THE DU K_DEF GLUE,
   ser_def_U : SerKindsU.ser_def_U_stmt (the UBSan arm_machP field am_ser_def at DU librepP / hpP), from          's walk
   spec U_serdefW.kd_spec (D17b/DU/Tr2/Sp/U_serdefW.v 2a8af47986d537baea1b5f440c73eda2), applied once. Tree path
   D17b/DU/Tr2/Sp/U_serdef.v.
   Route:          's plain K_INF glue P_serinf.v (        ) step for step, for K_DEF: open MemInvPc, the slot's stream
   (du/deflateTune_siteO_r2_proof.def_slot_lowO: srep_def, the stream's intervals below ATOP, its arena block), zsrep
   (SREP_DEF_ZS), the no-patch-13 window (srep_def_rdi + ZdNoGuardU.rdi_win13_false), the header table (trep, trep_fp) and its
   NUL fact (ztinv's DEF_GZHEAD_NUL), the walk, then the memory facts across its munch (rpres_of_munch, RHEAP_frame_proof,
   rauxv_ok_frame, RERRNO by transport) and the close SerFrameU.minvc_close_serU / presP_ser_closeU. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader InflateState DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZApiMisc DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslState DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU ZdNoGuardU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres H_serbytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require SerKindsU SerFrameU U_serrawT PA_fr_lib.   (* full names *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require U_serdefW.   (*          's walk: kd_spec, full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require deflateTune_siteO_r2_proof.   (* def_slot_lowO, full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section SerDefU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  Theorem ser_def_U_ok : SerKindsU.ser_def_U_body srep_def srep_inf trep tfp.
  Proof.
    intros SL SZS SRDI ZD ZD2.
    destruct SL as (SDF & SIF & SDM & SIM & TF & TFP).
    (* the relation's statics frame law (SerFrameU's LR_FRAME_S) from LibRepP.lr_frame_s_ok *)
    assert (LRFS : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> LIB m' d ps LA LBL).
    { intros m m' d ps LA LBL LR FR AB. eapply lr_frame_s_ok; [exact SDF| exact SIF| exact TF| exact TFP| exact LR| exact FR| exact AB]. }
    intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    assert (OD : exists z ds, o = ZO_def z ds /\ stream = ZSerPub.ser_def_pub n z ds (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)))
      by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; eauto).
    destruct OD as (z & ds & -> & ->).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BANDA & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
    set (e := nthN i (d_h d) h_empty) in *.
    assert (INE : In e (d_h d)) by (unfold e; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF); lia).
    assert (NR : 0 <= n < 2^64)
      by (pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & X); rewrite NTH in X; exact X).
    pose proof LR as (HA & LRX).
    pose proof LRX as ((_ & _) & (TR & _) & _ & _ & _ & _ & _ & _ & _ & ZTI & _).
    set (pv := nthN i (pws c) 0) in *.
    assert (PWSL : nthN i (pws c) 0 = pv) by reflexivity.
    (* the slot's stream: its rep, its intervals below ATOP, its arena block, apart from the image *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateTune_siteO_r2_proof.def_slot_lowO
                srep_def srep_inf trep tfp F d s m c LA LBL HA i z ds n pv HP LRX Hi NTH PWSL)
      as (SREP & SIV & (sblk & INsblk & EPV & SBSZ) & PVI).
    set (L := bmap (d_blocks d) LBL) in *.
    set (LB := ac_lb F ++ LA ++ LBL) in *.
    assert (INsblkL : In sblk LB)
      by (unfold LB; apply in_or_app; right; apply in_or_app; left;
          apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (B1 & B2 & B3 & B4 & B5).
    (* the stream's footprint: below lo, apart from the image *)
    assert (FPLO : forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < ac_lo F /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a)).
    { intros a [Ha|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      - unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. lia.
      - assert (IN0 : In blk0 LB) by (unfold LB; apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
    assert (SAP : stk_apart L pv ds (ac_lo F) (Z_to_bv 64 (ac_sp F + -48))).
    { unfold stk_apart. eapply Forall_impl; [| exact SIV]. intros [l h] (H1 & H2). cbn [fst snd] in *. right. lia. }
    (* the z_stream cells; the window premise; the header table *)
    destruct (SZS m L HA pv z ds SREP) as (S & ZS).
    assert (WIN : ds_strstart ds + ds_lookahead ds <= ds_high_water ds).
    { pose proof (ZdNoGuardU.rdi_win13_false ds z (SRDI _ _ _ _ _ _ SREP)) as W13. unfold dslp_win13 in W13.
      apply Z.ltb_ge in W13. lia. }
    assert (TFPLO : forall a, tfp (d_t d) LA HA a -> 0 <= a < ac_lo F).
    { intros a Ha. destruct (TFP _ _ _ _ _ TR Ha) as [IR|(b & Hb & Hr)].
      - unfold ihdr_range, PDSL_STATICS in IR. lia.
      - assert (INb : In b LB)
          by (unfold LB; apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_fr_lib.In_lib_arena; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INb) as (Q1 & _ & _ & Q4 & _). lia. }
    assert (GZN : ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)
                                        /\ (forall l, gzh_comment (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)).
    { intros NZ. destruct ZTI as (_ & _ & GZ & _). destruct (GZ e z ds INE ltac:(rewrite NTH; reflexivity)) as [G0|(_ & HN)];
        [contradiction| exact HN]. }
    assert (S0' : scells m (ac_sp F + P_S_OFF) []) by (apply U_serrawT.scells_nil; exact S0).
    unfold wz in *.
    eapply evt_mono.
    { eapply (U_serdefW.kd_spec srep_def trep tfp SDF TF (zd_pending _ _ ZD) (zd_bound _ _ ZD) (zd2_getdict _ _ ZD2)
                (ac_sp F) (ac_lo F) (ac_sp F + P_S_OFF) pv n S L HA LA (d_t d) d z ds [] m FR fc);
        [ exact MEMI | exact ST | exact CE | lia | exact A16 | lia | exact RAE | exact FRM
        | unfold P_S_OFF; clear - A16; Z.div_mod_to_equations; lia | unfold P_S_OFF; lia | unfold P_S_OFF; lia | exact S0'
        | exact SREP | exact ZS | lia | exact FPLO | exact SAP | exact WIN | exact TR | exact TFPLO | exact GZN | lia ]. }
    intros ms' PO.
    destruct PO as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fc' & m' & -> & FRM'
                    & MI' & ST' & SC' & MU & WM).
    (* the memory facts across the walk's footprint *)
    set (W := [(ac_lo F, ac_sp F); (ac_sp F + P_S_OFF, ac_sp F + P_S_OFF + 20); (AddrU.d_ser_win, AddrU.d_ser_win + 32768)]) in *.
    assert (PR : rpres LB (ac_sp F) (SerFrameU.serXU (ac_lo F) (ac_sp F)) m m').
    { eapply (rpres_of_munch s LB (ac_sp F) (ac_lo F) _ W m m' HP MU WM); [| exact CE| lia].
      subst W. unfold SerFrameU.serXU.
      apply Forall_cons; [left; intros a Ha; cbn [fst snd] in Ha; lia|].
      apply Forall_cons; [left; intros a Ha; cbn [fst snd] in Ha; lia|].
      apply Forall_cons; [left; intros a Ha; cbn [fst snd] in Ha; lia|].
      apply Forall_nil. }
    assert (HP' : RHEAP s LB m').
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof s LB m m' W HP MU WM).
      subst W. unfold rclient_write_ok.
      apply Forall_cons; [left; cbn [fst snd]; lia|].
      apply Forall_cons; [left; cbn [fst snd]; unfold P_S_OFF; lia|].
      apply Forall_cons; [right; left; cbn [fst snd]; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; lia|].
      apply Forall_nil. }
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. subst W. unfold RERRNO, P_S_OFF. cbn. lia. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply (rauxv_ok_frame m m' (ac_ab F) W AUX MU WM). subst W. unfold RAUXV_CELL, P_S_OFF.
      apply Forall_cons; [cbn [fst snd]; lia|].
      apply Forall_cons; [cbn [fst snd]; lia|].
      apply Forall_cons; [cbn [fst snd]; lia|].
      apply Forall_nil. }
    unfold ser_postP. exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc', m'.
    split; [reflexivity|]. split; [exact FRM'|].
    split.
    { exists c. eapply (SerFrameU.minvc_close_serU LIB hpP LRFS F d s m m' c LA LBL errv errv);
        [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
        | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AOK| exact PR| exact MI'| exact ST'| exact HP'| exact ERR'| exact AUX'
        | exact BANDA]. }
    split; [unfold PS_cellsN, wz; cbv zeta; cbn [app] in SC'; exact SC'|].
    exact (SerFrameU.presP_ser_closeU F s LA LBL m m' HP AOK PR).
  Qed.
End SerDefU.

(** THE FIELD am_ser_def, at the header's type (D17b/DU/Tr2/Sp/SerKindsU.v 1377896f) *)
Theorem ser_def_U {rc : runConstT} : SerKindsU.ser_def_U_stmt.
Proof. intros srep_def srep_inf trep tfp. exact (ser_def_U_ok srep_def srep_inf trep tfp). Qed.
