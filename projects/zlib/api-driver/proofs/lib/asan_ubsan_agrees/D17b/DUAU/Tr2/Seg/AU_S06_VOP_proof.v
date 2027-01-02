(*                          (api r2          ASAN+UBSAN, pin                     , lps         ): ROW AU_S06_VOP (    ), the
   proof of AU_S06_VOP_stmt = ASpFrags.frag_VOP_stmtA (D17b/DUAU/Tr2/Seg/AU_S06_VOP.v,             's fixed statement for
              ; this file never edits it), entry target_run+0x640 (A_TR_VOP), exit the join target_run+0x3648 (A_TR_JOIN).
   Route: as my ASan row A_S06_VOP (D17b/DUA/Tr2/Seg/A_S06_VOP_proof.v, the 11-15 frag_VOP_proofA), over the AU split of
   D17b/DUAU/Tr2/AVStmts.v: the      is the row AU_V1_HEAD (HSNAP = V_snap_stmtA) and the seven check arms are the rows
   AU_V2 .. AU_V6 (HCHK = V_check_stmtA sub, 1 <= sub <= 7), Section hypotheses here. AU differences from the ASan code:
   the fetch calls dsl_u8 out of line (the placed AU site dsl_u8_specA_r2, through AU_V3_SUB23_proof.u8_callA), the
   allocs line calls tramp_alloc_count (the placed AU site                    ), the two formats .str.3 / .str.4 are the
   slot words ta_fmt3 (s1 + 384) / ta_fmt4 (s1 + 248), the unknown sub's line returns to the fail tail directly.
   Proved here: closeV1AU (the invariant after a write to V only, over ASpClose.frag_closeA, as AVfr_lib.T_failA closes),
   V_shortAU (the empty frame), V_headAU (the fetch and dispatch), V_allocsAU (sub 8), V_snapAU (sub 0: HSNAP), V_chkAU
   (sub 1..7: n_chk++ and the VM sub-op table, then HCHK), V_unknownAU (sub >= 9), V_checksAU, frag_VOP_proofAU.
   IMPORTED, never restated (   ): AVfr_lib v4 (               sp_vnoteA, T_noteA, vpost_earlierA, the AU bind helpers),
   AU_V3_SUB23_proof (          et al.: u8_callA, rw_cells_mid, al_top_geA, udecZ_length), my walks AU_S06_VOP_wH
   (        ), ASpFrags.ekit_MemInvA. Image-free local copies (   ): implMDA_modify_bindAU (AU_S07_U0_proof l.82),
   implMDA_post_evtAU (A_newstreamFW l.67).
   Section hypotheses: AVfr_lib's (LR_FRAME, LR_VM, LAWS, vnote_siteA_r2), the placed AU sites dsl_u8_specA_r2 and
                      , EKP (ASpFrags.ekit_presA, as AU_S04_FL_proof), HCHK, HSNAP. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require ArmKitM2A.   (* FIRST: as AU_V3_SUB23_proof (by its full name only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslPrimD DslRunD DslRunDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA ArmStmtA ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AVStmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_S06_VOP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 vnote_siteA_r2 AsanLawsA_r2 dsl_u8_specA_r2 A_allocinj_count_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_S06_VOP_wH AU_V3_SUB23_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVfr_lib.   (* LAST: the shared VM-frame pieces *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation MDA B := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj B).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module PF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_fmts.
Module PLN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module IA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.
Module WH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_S06_VOP_wH.
Module V3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V3_SUB23_proof.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AVfr_lib.
Module ZA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.
Module LW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.

(* ------------------------------------------------------------------ *)
(** ** image-free helpers over the AU ImplA (RULING     local copies) *)
(* ------------------------------------------------------------------ *)
Section PureAU.
  Context {rc : runConstT}.
  (** a modify step, then the rest (AU_S07_U0_proof l.82 implMDA_modify_bindU0, same proof) *)
  Lemma implMDA_modify_bindAU : forall {B} RNG (f : DS -> DS) (k : unit -> MDA B) (d : DS) s Q ms,
    IA.implMDA RNG (k tt (f d)) s Q ms ->
    IA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) k d) s Q ms.
  Proof.
    intros B RNG f k d s Q ms H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD.
    eapply (IK.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply IK.implMDA_ret. apply ExecF.evtF_done. auto.
    - intros p s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.
  (** silent machine steps after a callee's implMDA ends (A_newstreamFW l.67 implMDA_post_evtNS, same proof) *)
  Lemma implMDA_post_evtAU : forall {A} RNG (c : Monad.M PStateA A) s
      (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
    IA.implMDA RNG c s Q' ms ->
    (forall a s' RNG' ms', Q' a s' RNG' ms' -> ExecF.evtF psegs RNG' (Q a s' RNG') ms') ->
    IA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q Q' ms H HQ. unfold IA.implMDA in *.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.SysStepF.implF_epost_evtF; [exact H|].
    intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
  Qed.
End PureAU.

(** an empty stacked-word list at [ac_sp F] (AU_V3_SUB23_proof's bys0, AVfr_lib.T_shortA's proof) *)
Local Ltac bys0 ALS ALO AAB AB47 :=
  cbn [u64s]; split; [clear - ALS ALO; pose proof (@ATOP_lo _); unfold ARM_STACK_A in *; lia|];
  split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]; intros i Hi; cbn in Hi; clear - Hi; lia.

Section FrVopAU.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MDA Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> MDA unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> MDA unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  #[local] Abbreviation VPOST := (AVStmts.vpostA librep hp AI glob_shzA).
  (* AVfr_lib's Section hypotheses, word for word *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : LW.asan_lawsA_r2 AI glob_shzA.
  Hypothesis vnote_siteA_r2 :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.vnote_siteA_r2.vnote_siteA_r2_stmt librep hp AI glob_shzA.
  (* the placed AU sites of the two out-of-line callees, named as the sites say *)
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.
  Hypothesis A_aef_count_spec_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_count_spec_r2.A_aef_count_spec_r2_stmt.
  (* the statement's exit kit and how it crosses a piece (as AU_S04_FL_proof's EKP) *)
  Hypothesis EKP : ASpFrags.ekit_presA AI glob_shzA exit_kitA.
  (* the AU_V rows (AVStmts): the seven check arms and the      *)
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 ->
    AVStmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA sub.
  Hypothesis HSNAP : AVStmts.V_snap_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.

  Local Notation GS_FRAME := (LW.al_gs_frame AI glob_shzA LAWS).
  Local Notation ACI_FILE := (LW.al_aci_file AI glob_shzA LAWS).
  Local Notation ACI_BUF := (LW.al_aci_buf AI glob_shzA LAWS).
  Local Notation KOKV := (fun ok : bool => if ok then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret tt else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail).
  Local Notation sp_vnoteAU := (AF.sp_vnoteA librep hp AI glob_shzA vnote_siteA_r2).
  Local Notation T_noteAU := (AF.T_noteA librep hp AI glob_shzA LR_FRAME LR_VM LAWS vnote_siteA_r2).
  Local Notation vpost_earlierAU := (AF.vpost_earlierA librep hp AI glob_shzA).
  Local Notation u8_callAU := (V3.u8_callA librep hp AI glob_shzA LR_FRAME LR_VM LAWS dsl_u8_specA_r2).

  (** the D-state after the fetch / after n_chk++: the run constants and the D-invariant carry over *)
  Lemma dconst_fetchAU : forall K (d : DS) p, dconstA K d -> dconstA K (sd_pc d p).
  Proof. intros K d p DC. unfold dconstA in *. dvcbnA. exact DC. Qed.
  Lemma dconst_chkAU : forall K (d : DS) n, dconstA K d -> dconstA K (sd_n_chk d n).
  Proof. intros K d n DC. unfold dconstA in *. dvcbnA. exact DC. Qed.
  Lemma dinv_fetchAU : forall (d : DS), dinv d -> d_pc d < d_fe d -> dinv (sd_pc d (d_pc d + 1)).
  Proof.
    intros d DI LT. destruct DI as [DW DL DA DH DB DIDS].
    pose proof (vw_cur _ DW) as CUR.
    constructor; dvcbnA; try assumption.
    destruct DW; constructor; dvcbnA; try assumption; lia.
  Qed.
  Lemma dinv_chkAU : forall (d : DS), dinv d -> d_n_chk d + 1 < 2^63 -> dinv (sd_n_chk d (d_n_chk d + 1)).
  Proof.
    intros d DI LT. destruct DI as [DW DL DA DH DB DIDS].
    pose proof (vw_n_chk _ DW) as RCHK.
    constructor; dvcbnA; try assumption.
    destruct DW; constructor; dvcbnA; try assumption; lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** closeV1AU: the invariant after a step that wrote only [V + lo, V + hi) (ASpClose.frag_closeA, as AVfr_lib.T_failA) *)
  (* ------------------------------------------------------------------ *)
  Lemma closeV1AU : forall F K SPE RNG (d d' : DS) st m m' s sv (c c' : vmc) LA LBL errv lo hi,
    spctx_okA F K SPE -> MemInvAo librep hp AI glob_shzA F RNG d st m c LA LBL errv -> sprivA F SPE s sv m ->
    munch [(V_A F + lo, V_A F + hi)] m m' -> wmono psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
    0 <= lo -> lo <= hi -> hi <= 648 ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINV F RNG d' st m' /\ sprivA F SPE s sv m' /\ PRES F SPE m m'.
  Proof.
    intros F K SPE RNG d d' st m m' s sv c c' LA LBL errv lo hi SP MO SPR MU WM MI' L0 LH H6 V' REL' WF'
      EAR EHV EA EH ET EB EP EC ES EN.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & _).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    assert (ST1 : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      clear - VF L0 LH H6. unfold V_A, A_V_OFF in *. lia. }
    eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d' st m m' s sv
              c c' LA LBL errv _ (ac_sp F) SP MO SPR MU WM MI' ST1);
      [ constructor; [left; cbn; clear - VF L0 LH H6; unfold A_V_SIZE; lia| constructor]
      | clear - ALS; unfold ARM_STACK_A in *; lia | clear - ES1; lia | exact V' | exact REL' | exact WF'
      | exact EAR | exact EHV | exact EA | exact EH | exact ET | exact EB | exact EP | exact EC | exact ES | exact EN ].
  Qed.

  (** a slot word of the run's frame record: the formats .str.3 (s1 + 384) and .str.4 (s1 + 248) *)
  Lemma fmt3_cellAU : forall F K SPE s sv (m : mem), sprivA F SPE s sv m -> slots_invA F K s ->
    rw_cells psegs m (ac_s1 F + 384) [C8 (wz AddrAU.d_dsl____str__3)].
  Proof.
    intros F K SPE s sv m SPR SINV.
    pose proof SINV as (CTX & _).
    assert (EF : ta_fmt3 s = AddrAU.d_dsl____str__3)
      by (clear - CTX; unfold slots_ctxA in CTX; cbv zeta in CTX;
          repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    destruct SPR as (SC & _). destruct SC as (_ & _ & _ & R4).
    pose proof (V3.rw_cells_mid psegs m (ac_s1 F + A_SLOT_RUN4) (wcells [ta_dlen223 s; ta_line s]) (wcells [ta_fmt3 s])
                  (wcells [ta_shoff s; ta_varena s; ta_scw s; ta_scd s; ta_sco s; ta_rep s; ta_sci s; ta_vp80 s; ta_vh s;
                           ta_fnvp s; ta_fnvb s]) 16 eq_refl R4) as R.
    replace (ac_s1 F + A_SLOT_RUN4 + 16) with (ac_s1 F + 384) in R by (unfold A_SLOT_RUN4; lia).
    rewrite EF in R. exact R.
  Qed.
  Lemma fmt4_cellAU : forall F K SPE s sv (m : mem), sprivA F SPE s sv m -> slots_invA F K s ->
    rw_cells psegs m (ac_s1 F + 248) [C8 (wz AddrAU.d_dsl____str__4)].
  Proof.
    intros F K SPE s sv m SPR SINV.
    pose proof SINV as (CTX & _).
    assert (EF : ta_fmt4 s = AddrAU.d_dsl____str__4)
      by (clear - CTX; unfold slots_ctxA in CTX; cbv zeta in CTX;
          repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption).
    destruct SPR as (SC & _). destruct SC as (_ & _ & R3 & _).
    pose proof (V3.rw_cells_mid psegs m (ac_s1 F + A_SLOT_RUN3) (wcells [ta_any_failed s]) (wcells [ta_fmt4 s])
                  (wcells [ta_vpc s; ta_step_max s; ta_terse s; ta_repeats s; ta_cfg s; ta_pay s; ta_pay_len s; ta_rng s;
                           ta_rep_last s; ta_cfg_len s; ta_ihdr s; ta_vp104 s; ta_vp88 s]) 8 eq_refl R3) as R.
    replace (ac_s1 F + A_SLOT_RUN3 + 8) with (ac_s1 F + 248) in R by (unfold A_SLOT_RUN3; lia).
    rewrite EF in R. exact R.
  Qed.

  (** the frame's slot words lie in the run's stack footprint *)
  Lemma s1_rngAU : forall F K SPE RNG k, spctx_okA F K SPE -> fpA F RNG -> 0 <= k -> k + 8 <= 480 ->
    ExecF.rng RNG (ac_s1 F + k) 8 /\ 0 <= ac_s1 F /\ ac_s1 F + 480 <= 2^64.
  Proof.
    intros F K SPE RNG k SP FP K0 K8.
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof FP as (FP1 & _).
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof (V3.al_top_geA (ac_L F)) as ATG.
    pose proof (@ATOP_lo rc) as AL.
    unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS.
    split; [eapply ExecF.rng_sub'; [exact FP1| clear - ES1 ESP TS LOS SP0 ATG K0 K8; lia]|].
    split; clear - ES1 ESP TS LOS SP0 ATG ALO ALS AL AB47 AAB; unfold ARM_STACK_A in *; lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_shortAU: the empty frame: "n_chk++; n_fail++; failed = 1; vnote(expect short sub=- FAIL)" *)
  (* ------------------------------------------------------------------ *)
  Lemma V_shortAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s ->
    vroomA d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> d_fe d = d_pc d ->
    IA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG s sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV ROOM FRM EQ.
    pose proof (fmt3_cellAU F K SPE s sv m SPR SINV) as SF3.
    destruct (s1_rngAU F K SPE RNG 384 SP FP ltac:(lia) ltac:(lia)) as (RS3 & S10 & S1H).
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    (* the model: the empty frame *)
    unfold dsl_vopD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail. apply AF.implMDA_pure_bindAU. cbv beta. cbn [fst snd].
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with true by (symmetry; apply N.eqb_eq; rewrite EQ, Z.sub_diag; reflexivity).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_fail.
    apply implMDA_modify_bindAU. cbv beta. apply implMDA_modify_bindAU. cbv beta.
    set (d2 := sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + 1)) (d_n_fail (sd_n_chk d (d_n_chk d + 1)) + 1)) true).
    (* the machine *)
    apply ZA.implMDA_prefix.
    rewrite (WH.lregsA_aur F SPE). change (wz A_TR_VOP) with (wz WH.AU_TR_V0).
    eapply (WH.AU_tr_VE RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F)
              AddrAU.d_dsl____str__3 c m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | exact S10 | clear - S1H; lia
      | left; clear - VF ES1 ESP TS LOS; unfold V_A, A_V_OFF, VSIZE, TR_STACK_A, A_TR_FRAME, ARM_STACK_A in *; lia
      | rewrite E3, E5; exact EQ
      | rewrite E18; clear - RM1; lia
      | rewrite E19; clear - RM2; lia
      | exact V | exact WFC | exact MEMI | exact SF3 | exact FP6 | exact RS3
      | ].
    intros m1 V1 MU1 WM1 MI1 SF31. apply ExecF.evtF_done.
    (* the invariant over V's counters *)
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (WH.vchkfail_vmc c)).
    { clear - REL. subst d2. unfold WH.vchkfail_vmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_S06_VOP_wH.fail_vmc,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_S06_VOP_wH.chk_vmc. vm_rel_fromA REL. }
    assert (WF2 : vm_wf d2).
    { assert (C1 : 0 <= d_n_chk d + 1 < 2^63) by (clear - RCHK RM1; lia).
      assert (C2 : 0 <= d_n_fail d + 1 < 2^63) by (clear - RFAIL RM2; lia).
      clear - WF C1 C2. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MINV F RNG d2 st m1 /\ sprivA F SPE s sv m1 /\ PRES F SPE m m1).
    { eapply (closeV1AU F K SPE RNG d d2 st m m1 s sv c (WH.vchkfail_vmc c) LA LBL errv 120 140 SP MO SPR MU1 WM1 MI1);
        [ lia | lia | lia | exact V1 | exact REL2 | exact WF2
        | reflexivity | reflexivity
        | subst d2; dvcbnA; reflexivity.. ]. }
    destruct CL as ((c2 & MC2) & SPR1 & PR1).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbnA; clear - RM3; lia).
    (* the note at sp *)
    unfold WH.aur.
    eapply implMDA_post_evtAU.
    { eapply (sp_vnoteAU F K SPE RNG d2 st m1 s sv c2 PF.FMT_expect_short _ [] AddrAU.d_dsl____str__3 (ac_sp F) []).
      - exact SP.
      - exact FP.
      - exact MC2.
      - exact SPR1.
      - clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia.
      - unfold zlength; cbn [length]; lia.
      - clear - A32; Z.div_mod_to_equations; lia.
      - bys0 ALS ALO AAB AB47.
      - vm_compute. reflexivity.
      - exact I.
      - apply PLN.line_expect_short.
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii]. lia.
      - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
      - exact OB2.
      - exact FRM. }
    cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                          & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3.
    replace (ret_pc (Z_to_bv 64 WH.AU_TR_VEJ)) with (Z_to_bv 64 WH.AU_TR_VEJ)
      by (symmetry; apply ret_pc_even; clear; unfold WH.AU_TR_VEJ; cbn; lia).
    apply (WH.AU_tr_VEj RNG3 _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) m3 FR3 fc3
             (wz WH.AU_TR_VEJ) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 (wz 16) x22 x25 t3 t4 t5 t6).
    split; [exact LE3|].
    exists (wz WH.AU_TR_VEJ), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x18, x19, (wz 16), x22, x25, t3, t4, t5, t6, FR3, fc3, m3, s.
    split; [first [reflexivity| rewrite (WH.lregsA_aur F SPE); reflexivity]|].
    split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact SINV|].
    split; [eapply presFA_trans; [exact PR1| exact PR3]|]. split; [intros af H; exact H| reflexivity].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_headAU: a non-empty frame's head: s4 := 16, dsl_u8 (the AU site, u8_callA), the dispatch on sub *)
  (* ------------------------------------------------------------------ *)
  Lemma V_headAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE s sv m -> dconstA K d -> d_fe d <> d_pc d ->
    let sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) in
    ExecF.evtF psegs RNG
      (fun ms' => exists (m' : mem) (y1 y13 y14 y15 : word),
           ms' = MS (lregsA F SPE y1 x5 x6 x7 (wz sub) (wz 8) (wz sub) y13 y14 y15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31)
                    FR (wz (if sub =? 8 then WH.AU_TR_VALLOC else if sub =? 0 then WH.AU_TR_VSNAP else WH.AU_TR_VCHK)) fc None m'
                    (seg_rom psegs)
           /\ MINV F RNG (sd_pc d (d_pc d + 1)) st m' /\ sprivA F SPE s sv m' /\ PRES F SPE m m' /\ 0 <= sub < 256)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC NE sub.
    pose proof MI as MI0.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & _).
    pose proof (vw_cur _ WF) as CUR.
    assert (LT : d_pc d < d_fe d) by (clear - CUR NE; lia).
    pose proof (znth_range (d_prog d) (d_pc d) ltac:(rewrite DP; exact FB1)) as SR. fold sub in SR.
    (* the head walk to the call *)
    rewrite (WH.lregsA_aur F SPE). change (wz A_TR_VOP) with (wz WH.AU_TR_V0).
    eapply (WH.AU_tr_VH RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) c m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | rewrite E3, E5; exact NE
      | exact V | exact WFC | exact FP6 | ].
    (* the call dsl_u8 (the AU site), back at + 0x748 *)
    rewrite <- (WH.lregsA_aur F SPE).
    eapply (u8_callAU F K SPE RNG d st m s sv WH.AU_TR_VDR sub _ x5 x6 x7 (wz (mv_frame_end c)) x12 x13 x14 x15 x16 x17 x18 x19
              (wz 16) x22 x25 x28 x29 x30 x31 FR fc SP FP MI0 SPR LT eq_refl);
      [ unfold WH.AU_TR_VDR; cbn; lia | unfold WH.AU_TR_VDR; cbn; lia | ].
    intros m1 y1 y11 y12 y13 y14 y15 MI1 SPR1 PR1.
    rewrite (WH.lregsA_aur F SPE).
    apply (WH.AU_tr_VD RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) sub m1 FR fc
             y1 x5 x6 x7 y11 y12 y13 y14 y15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31 SR).
    apply ExecF.evtF_done.
    exists m1, y1, y13, y14, y15.
    split; [rewrite (WH.lregsA_aur F SPE); reflexivity|].
    split; [exact MI1|]. split; [exact SPR1|]. split; [exact PR1| exact SR].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_allocsAU: sub = 8: "vnote(allocs n=%u, tramp_alloc_count() - alloc_base)" *)
  (* ------------------------------------------------------------------ *)
  Lemma V_allocsAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s -> dconstA K d ->
    vroomA d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> d_fe d <> d_pc d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) = DSL_VOP_ALLOCS ->
    IA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG s sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC ROOM FRM NE S8.
    pose proof MI as (c0 & MC0).
    assert (CUR0 : d_pc d <= d_fe d).
    { apply (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c0)) in MC0.
      destruct MC0 as (LA0 & LBL0 & errv0 & MO0). destruct MO0 as (_ & _ & WF0' & _). exact (proj1 (proj2 (vw_cur _ WF0'))). }
    (* the model: the head, sub = 8 *)
    unfold dsl_vopD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail. apply AF.implMDA_pure_bindAU. cbv beta. cbn [fst snd].
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; clear - NE CUR0; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8. apply AF.implMDA_pure_bindAU. cbv beta.
    replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; clear - NE CUR0; lia). cbn [fst snd].
    rewrite S8. unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS. cbn [Z.eqb Pos.eqb]. cbv iota.
    apply ZA.implMDA_getD.
    set (d1 := sd_pc d (d_pc d + 1)).
    (* the machine: the head *)
    apply ZA.implMDA_prefix.
    eapply ExecF.evtF_cut; [exact (V_headAU F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                     x28 x29 x30 x31 FR fc SP FP MI SPR DC NE)|].
    cbv zeta. rewrite S8. unfold DSL_VOP_ALLOCS. cbn [Z.eqb Pos.eqb]. cbv iota.
    intros ms1 (m1 & y1 & y13 & y14 & y15 & -> & MI1 & SPR1 & PR1 & _).
    (* the allocs walk, at d1 *)
    pose proof (fmt4_cellAU F K SPE s sv m1 SPR1 SINV) as SF4.
    destruct (s1_rngAU F K SPE RNG 248 SP FP ltac:(lia) ltac:(lia)) as (RS4 & S10 & S1H).
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI1.
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG d1 st m1 c)
      by (apply (proj2 (MemInvAc_iff librep hp AI glob_shzA F RNG d1 st m1 c)); exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E21 & _).
    pose proof (vw_alloc_n _ WF) as RAN. pose proof (vw_alloc_base _ WF) as RAB. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    pose proof AEF as (_ & AEF2 & _).
    rewrite (WH.lregsA_aur F SPE).
    apply (WH.AU_tr_VA0 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) m1 FR fc).
    (* tramp_alloc_count (the AU site): a0 := the count *)
    unfold WH.aur.
    eapply ExecF.evtF_cut; [eapply A_aef_count_spec_r2; [exact AEF2| exact RAN| exact FP3]|].
    cbv beta. intros ms2 ->.
    replace (ret_pc (Z_to_bv 64 WH.AU_TR_VA1)) with (Z_to_bv 64 WH.AU_TR_VA1)
      by (symmetry; apply ret_pc_even; clear; unfold WH.AU_TR_VA1; cbn; lia).
    eapply (WH.AU_tr_VA1 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F)
              AddrAU.d_dsl____str__4 (d_alloc_n d1) c m1 FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | exact S10 | clear - S1H; lia
      | exact RAN | exact V | exact WFC | exact MEMI | exact SF4 | exact FP6 | exact RS4 | ].
    intros y12 Y12. apply ExecF.evtF_done. unfold WH.aur.
    rewrite E21 in Y12.
    assert (ATR : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.alloc_this_repeat d1 < 2^32
                  /\ bv_unsigned y12 mod 2^32 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.alloc_this_repeat d1).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.alloc_this_repeat, m32, ones32. rewrite Y12. change 4294967295 with (Z.ones 32).
      rewrite Z.land_ones by lia. split; [apply Z.mod_pos_bound; lia| reflexivity]. }
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (clear - RM3; subst d1; dvcbnA; lia).
    pose proof (V3.udecZ_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.alloc_this_repeat d1)) as LN1.
    eapply implMDA_post_evtAU.
    { eapply (sp_vnoteAU F K SPE RNG d1 st m1 s sv c PF.FMT_allocs _
                [PL.PA_u (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.alloc_this_repeat d1)]
                AddrAU.d_dsl____str__4 (ac_sp F) []).
      - exact SP.
      - exact FP.
      - exact MC1.
      - exact SPR1.
      - clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia.
      - unfold zlength; cbn [length]; lia.
      - clear - A32; Z.div_mod_to_equations; lia.
      - bys0 ALS ALO AAB AB47.
      - vm_compute. reflexivity.
      - cbn [NS.args_staticA NS.arg_staticA app]. split; [exact ATR| exact I].
      - apply PLN.line_allocs. exact (proj1 ATR).
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii]. clear - LN1. lia.
      - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
      - exact OB1.
      - exact FRM. }
    cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                          & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3.
    replace (ret_pc (Z_to_bv 64 WH.AU_TR_VAJ)) with (Z_to_bv 64 WH.AU_TR_VAJ)
      by (symmetry; apply ret_pc_even; clear; unfold WH.AU_TR_VAJ; cbn; lia).
    apply (WH.AU_tr_VAj RNG3 _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) m3 FR3 fc3
             (wz WH.AU_TR_VAJ) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 (wz 16) x22 x25 t3 t4 t5 t6).
    split; [exact LE3|].
    exists (wz WH.AU_TR_VAJ), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x18, x19, (wz 16), x22, x25, t3, t4, t5, t6, FR3, fc3, m3, s.
    split; [first [reflexivity| rewrite (WH.lregsA_aur F SPE); reflexivity]|].
    split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact SINV|].
    split; [eapply presFA_trans; [exact PR1| exact PR3]|]. split; [intros af H; exact H| reflexivity].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_snapAU: sub = 0: the head, then the      (the row AU_V1_HEAD, HSNAP; a0 = 0) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_snapAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s -> dconstA K d ->
    dinv d -> vroomA d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> exit_kitA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 1 ->
    d_fe d <> d_pc d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) = DSL_VOP_SNAP ->
    IA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG s sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EKm SM2 SM1 NE S0.
    pose proof MI as (c0 & MC0).
    assert (CUR0 : d_pc d <= d_fe d).
    { apply (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c0)) in MC0.
      destruct MC0 as (LA0 & LBL0 & errv0 & MO0). destruct MO0 as (_ & _ & WF0' & _). exact (proj1 (proj2 (vw_cur _ WF0'))). }
    (* the model: the head, sub = 0 *)
    unfold dsl_vopD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail. apply AF.implMDA_pure_bindAU. cbv beta. cbn [fst snd].
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; clear - NE CUR0; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8. apply AF.implMDA_pure_bindAU. cbv beta.
    replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; clear - NE CUR0; lia). cbn [fst snd].
    rewrite S0. unfold DSL_VOP_SNAP. cbn [Z.eqb]. cbv iota.
    (* the machine: the head *)
    apply ZA.implMDA_prefix.
    eapply ExecF.evtF_cut; [exact (V_headAU F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                     x28 x29 x30 x31 FR fc SP FP MI SPR DC NE)|].
    cbv zeta. rewrite S0. unfold DSL_VOP_SNAP. cbn [Z.eqb Pos.eqb]. cbv iota.
    intros ms1 (m1 & y1 & y13 & y14 & y15 & -> & MI1 & SPR1 & PR1 & _). apply ExecF.evtF_done. cbv beta.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    assert (LT : d_pc d < d_fe d) by (clear - NE CUR0; lia).
    pose proof HSNAP as HS. unfold AVStmts.V_snap_stmtA in HS.
    change (wz WH.AU_TR_VSNAP) with (wz AVStmts.A_V_SNAP).
    eapply IK.implMDA_mono.
    { eapply HS;
        [ exact SP | exact FP | exact MI1 | exact SPR1 | exact SINV
        | exact (dconst_fetchAU K d _ DC)
        | exact (dinv_fetchAU d DI LT)
        | unfold AVStmts.aroomA; dvcbnA; clear - RM1 RM2 RM3; lia
        | exact FRM
        | eapply ASpFrags.ekit_MemInvA; [exact EKP| exact PR1| exact MI1| exact EKm]
        | exact SM2 | exact SM1 ]. }
    intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR1| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_chkAU: a check sub 1..7 from + 0x874: n_chk++, the table, the arm (HCHK; s4 = 16) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_chkAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs) (sub : Z)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s -> dconstA K d ->
    dinv d -> vroomA d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> exit_kitA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 1 ->
    1 <= d_pc d -> 1 <= sub <= 7 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d - 1) = sub ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter
         (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (vop_checkD psa_so set_so_psa TGT sub) KOKV) d) st
      (VPOST F K SPE RNG s sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz sub) x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz 16) x22 x25 x28 x29 x30 x31)
          FR (wz WH.AU_TR_VCHK) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv sub x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EKm SM2 SM1 PC1 SB SUBE.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_chk _ WF) as RCHK.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    (* the model: n_chk++ *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter. apply implMDA_modify_bindAU. cbv beta.
    set (d2 := sd_n_chk d (d_n_chk d + 1)).
    (* the machine: the checks' entry and the table *)
    apply ZA.implMDA_prefix.
    rewrite (WH.lregsA_aur F SPE).
    eapply (WH.AU_tr_VC RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) sub c m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | clear - SB; lia
      | rewrite E18; clear - RM1; lia
      | exact V | exact WFC | exact MEMI | exact FP6 | exact FP3 | | ].
    { intros m1 H8. exfalso. clear - SB H8. lia. }
    intros m1 y10 y11 _ V1 MU1 WM1 MI1.
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (WH.vchk_vmc c)).
    { clear - REL. subst d2. unfold WH.vchk_vmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_S06_VOP_wH.chk_vmc. vm_rel_fromA REL. }
    assert (C1 : d_n_chk d + 1 < 2^63) by (clear - RM1; lia).
    assert (WF2 : vm_wf d2).
    { assert (C1' : 0 <= d_n_chk d + 1 < 2^63) by (clear - RCHK RM1; lia).
      clear - WF C1'. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MINV F RNG d2 st m1 /\ sprivA F SPE s sv m1 /\ PRES F SPE m m1).
    { eapply (closeV1AU F K SPE RNG d d2 st m m1 s sv c (WH.vchk_vmc c) LA LBL errv 120 128 SP MO SPR MU1 WM1 MI1);
        [ lia | lia | lia | exact V1 | exact REL2 | exact WF2
        | reflexivity | reflexivity
        | subst d2; dvcbnA; reflexivity.. ]. }
    destruct CL as (MI2 & SPR1 & PR1).
    apply ExecF.evtF_done. cbv beta.
    rewrite <- (WH.lregsA_aur F SPE).
    change (wz (WH.vop_targetAU sub)) with (wz (AVStmts.A_V_ENTRY sub)).
    pose proof (HCHK sub SB) as HC. unfold AVStmts.V_check_stmtA in HC.
    eapply IK.implMDA_mono.
    { eapply (HC F K SPE RNG d2 st m1 s sv x1 x5 x6 x7 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x25 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MI2 | exact SPR1 | exact SINV
        | exact (dconst_chkAU K d _ DC)
        | exact (dinv_chkAU d DI C1)
        | unfold AVStmts.aroomA; subst d2; dvcbnA; clear - RM1 RM2 RM3; lia
        | exact FRM
        | eapply ASpFrags.ekit_MemInvA; [exact EKP| exact PR1| exact MI2| exact EKm]
        | exact SM2 | exact SM1
        | subst d2; dvcbnA; exact PC1
        | subst d2; dvcbnA; exact SUBE ]. }
    intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR1| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_unknownAU: sub >= 9 from + 0x874: n_chk++, the unknown FAIL line (ra = the fail tail), chk_fail *)
  (* ------------------------------------------------------------------ *)
  Lemma V_unknownAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs) (sub : Z)
      (x1 x5 x6 x7 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s -> vroomA d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> 9 <= sub < 256 ->
    IA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter
         (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (vop_checkD psa_so set_so_psa TGT sub) KOKV) d) st
      (VPOST F K SPE RNG s sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz sub) x11 (wz sub) x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
          FR (wz WH.AU_TR_VCHK) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv sub x1 x5 x6 x7 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV ROOM FRM SB.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    (* the model: n_chk++, then vop_checkD's last branch *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.chk_enter. apply implMDA_modify_bindAU. cbv beta.
    set (d2 := sd_n_chk d (d_n_chk d + 1)).
    unfold vop_checkD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail. apply AF.implMDA_bind_assocV.
    apply AF.implMDA_pure_bindAU. cbv beta zeta. cbn [fst snd].
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC.
    do 7 (rewrite (proj2 (Z.eqb_neq sub _)) by lia). cbv iota.
    (* the machine: the checks' entry, the unknown sub's walk *)
    apply ZA.implMDA_prefix.
    rewrite (WH.lregsA_aur F SPE).
    eapply (WH.AU_tr_VC RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) sub c m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | clear - SB; lia
      | rewrite E18; clear - RM1; lia
      | exact V | exact WFC | exact MEMI | exact FP6 | exact FP3 | | ].
    2:{ intros m1 y10 y11 Hs. exfalso. clear - SB Hs. lia. }
    intros m1 _ V1 MU1 WM1 MI1.
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (WH.vchk_vmc c)).
    { clear - REL. subst d2. unfold WH.vchk_vmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Pf.U_S06_VOP_wH.chk_vmc. vm_rel_fromA REL. }
    assert (WF2 : vm_wf d2).
    { assert (C1 : 0 <= d_n_chk d + 1 < 2^63) by (clear - RCHK RM1; lia).
      clear - WF C1. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MINV F RNG d2 st m1 /\ sprivA F SPE s sv m1 /\ PRES F SPE m m1).
    { eapply (closeV1AU F K SPE RNG d d2 st m m1 s sv c (WH.vchk_vmc c) LA LBL errv 120 128 SP MO SPR MU1 WM1 MI1);
        [ lia | lia | lia | exact V1 | exact REL2 | exact WF2
        | reflexivity | reflexivity
        | subst d2; dvcbnA; reflexivity.. ]. }
    destruct CL as ((c2 & MC2) & SPR1 & PR1).
    (* the format .str.31 is built by auipc (no frame word); the note returns to the fail tail *)
    apply (WH.AU_tr_VU RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (ac_fr F + 160) (shadow_of (ac_fr F)) (V_A F) m1 FR fc
             x1 x5 x6 x7 (wz (sub - 1)) (wz 6) (wz sub) x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    apply ExecF.evtF_done. unfold WH.aur.
    change (Z_to_bv 64 WH.AU_TR_VF) with (Z_to_bv 64 AVStmts.A_V_TFAIL).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbnA; clear - RM3; lia).
    assert (NF2 : d_n_fail d2 + 1 < 2^63) by (subst d2; dvcbnA; clear - RM2; lia).
    pose proof (V3.udecZ_length sub) as LN1.
    eapply IK.implMDA_mono.
    { eapply (T_noteAU F K SPE RNG d2 st m1 s sv c2 PF.FMT_expect_unknown _ [PL.PA_u sub] AddrAU.d___str__31 (ac_sp F)
                AVStmts.A_V_TFAIL [] false
                x5 x6 x7 (wz sub) x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MC2 | exact SPR1 | exact SINV | exact FRM
        | clear; unfold ARM_STACK_A, NS.NOTE_STACK_A; lia
        | unfold zlength; cbn [length]; lia
        | clear - A32; Z.div_mod_to_equations; lia
        | bys0 ALS ALO AAB AB47
        | vm_compute; reflexivity
        | cbn [NS.args_staticA NS.arg_staticA app]; rewrite unsigned_lit by (clear - SB; lia);
          split; [split; [clear - SB; lia| apply Z.mod_small; clear - SB; lia]| exact I]
        | apply PLN.line_expect_unknown; clear - SB; lia
        | vm_compute; reflexivity
        | unfold zlength; rewrite !length_app; cbn [length DslBytes.s String.length Ascii.N_of_ascii]; clear - LN1; lia
        | repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil]
        | exact OB2 | exact NF2
        | apply ret_pc_even; clear; unfold AVStmts.A_V_TFAIL; cbn; lia
        | ].
      intros RNG' m' FR' fc' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Q' FP' SPR' HQ.
      apply ExecF.evtF_done.
      exact (HQ (wz AVStmts.A_V_TFAIL) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x22 x25 t3 t4 t5 t6). }
    intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR1| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_checksAU: a non-empty frame, sub not 0 / 8: the head, then the dispatcher (1..7, HCHK) or the unknown sub *)
  (* ------------------------------------------------------------------ *)
  Lemma V_checksAU : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (s : trslotsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivA F SPE s sv m -> slots_invA F K s -> dconstA K d ->
    dinv d -> vroomA d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> exit_kitA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 1 ->
    d_fe d <> d_pc d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) <> DSL_VOP_SNAP ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) <> DSL_VOP_ALLOCS ->
    IA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG s sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EKm SM2 SM1 NE S0 S8.
    pose proof MI as (c0 & MC0).
    assert (CUR0 : 0 <= d_pc d <= d_fe d).
    { apply (proj1 (MemInvAc_iff librep hp AI glob_shzA F RNG d st m c0)) in MC0.
      destruct MC0 as (LA0 & LBL0 & errv0 & MO0). destruct MO0 as (_ & _ & WF0' & _). pose proof (vw_cur _ WF0'). lia. }
    unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS in S0, S8.
    (* the model: the head, sub not 0 / 8 *)
    unfold dsl_vopD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.fr_avail. apply AF.implMDA_pure_bindAU. cbv beta. cbn [fst snd].
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; clear - NE CUR0; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8. apply AF.implMDA_pure_bindAU. cbv beta.
    replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; clear - NE CUR0; lia). cbn [fst snd].
    set (sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) in *.
    unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS.
    replace (sub =? 0) with false by (symmetry; apply Z.eqb_neq; exact S0).
    replace (sub =? 8) with false by (symmetry; apply Z.eqb_neq; exact S8). cbv iota.
    (* the machine: the head *)
    apply ZA.implMDA_prefix.
    eapply ExecF.evtF_cut; [exact (V_headAU F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25
                                     x28 x29 x30 x31 FR fc SP FP MI SPR DC NE)|].
    cbv zeta. fold sub.
    replace (sub =? 8) with false by (symmetry; apply Z.eqb_neq; exact S8).
    replace (sub =? 0) with false by (symmetry; apply Z.eqb_neq; exact S0). cbv iota.
    intros ms1 (m1 & y1 & y13 & y14 & y15 & -> & MI1 & SPR1 & PR1 & SR). apply ExecF.evtF_done. cbv beta.
    assert (LT : d_pc d < d_fe d) by (clear - NE CUR0; lia).
    assert (ROOM' : vroomA (sd_pc d (d_pc d + 1)))
      by (unfold vroomA in *; cbn [d_n_chk d_n_fail d_out_bytes d_budget d_steps sd_pc]; exact ROOM).
    destruct (Z.le_gt_cases sub 7) as [L7|G7].
    - (* a check arm *)
      assert (SB : 1 <= sub <= 7) by (clear - SR S0 L7; lia).
      assert (EK1 : exit_kitA m1) by (eapply ASpFrags.ekit_MemInvA; [exact EKP| exact PR1| exact MI1| exact EKm]).
      eapply IK.implMDA_mono.
      { exact (V_chkAU F K SPE RNG (sd_pc d (d_pc d + 1)) st m1 s sv sub y1 x5 x6 x7 (wz 8) (wz sub) y13 y14 y15 x16 x17 x18 x19
                 x22 x25 x28 x29 x30 x31 FR fc
                 SP FP MI1 SPR1 SINV (dconst_fetchAU K d _ DC) (dinv_fetchAU d DI LT) ROOM' FRM EK1 SM2 SM1
                 ltac:(cbn [d_pc sd_pc]; clear - CUR0; lia) SB
                 ltac:(cbn [d_pc d_prog sd_pc]; replace (d_pc d + 1 - 1) with (d_pc d) by lia; reflexivity)). }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR1| exact PO].
    - (* an unknown sub *)
      assert (S9 : 9 <= sub < 256) by (clear - SR S8 G7; lia).
      eapply IK.implMDA_mono.
      { exact (V_unknownAU F K SPE RNG (sd_pc d (d_pc d + 1)) st m1 s sv sub y1 x5 x6 x7 (wz 8) y13 y14 y15 x16 x17 x18 x19
                 (wz 16) x22 x25 x28 x29 x30 x31 FR fc SP FP MI1 SPR1 SINV ROOM' FRM S9). }
      intros r s' RNG' ms' PO. eapply vpost_earlierAU; [exact PR1| exact PO].
  Qed.

  (* ================================================================== *)
  (** ** frag_VOP_proofAU: the whole VM frame, at the AU statement word for word *)
  (* ================================================================== *)
  Lemma frag_VOP_proofAU :
    AU_S06_VOP.AU_S06_VOP_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.
  Proof.
    unfold AU_S06_VOP.AU_S06_VOP_stmt, ASpFrags.frag_VOP_stmtA.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EKm SM2 SM1.
    change (IA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG s sv m)
              (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31) FR
                  (wz A_TR_VOP) fc None m (seg_rom psegs))).
    destruct (Z.eq_dec (d_fe d) (d_pc d)) as [EQ|NE].
    { exact (V_shortAU F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
               SP FP MI SPR SINV ROOM FRM EQ). }
    destruct (Z.eq_dec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) DSL_VOP_ALLOCS) as [S8|S8].
    { exact (V_allocsAU F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
               SP FP MI SPR SINV DC ROOM FRM NE S8). }
    destruct (Z.eq_dec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) DSL_VOP_SNAP) as [S0|S0].
    { exact (V_snapAU F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
               SP FP MI SPR SINV DC DI ROOM FRM EKm SM2 SM1 NE S0). }
    exact (V_checksAU F K SPE RNG d st m s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
             SP FP MI SPR SINV DC DI ROOM FRM EKm SM2 SM1 NE S0 S8).
  Qed.
End FrVopAU.
