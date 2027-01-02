(*                          (api r2          ASAN, pin             api-driver.asan, lps         ): ROW A_S06_VOP (   ),
   the proof of frag_VOP_stmtA (D17b/DUA/Tr2/Seg/A_S06_VOP.v,           's fixed statement; this file never edits it).
   Route: the 11-15 ASan frag_VOP_proofA (        D17b/DUA/Sp/A_fr_V2A.v l.1643;           's relabel e12 bases, replay
   free), with the r2 split of D17b/DUA/Tr2/Seg/A_V_stmts.v: the      is the row A_V1_HEAD (HSNAP = V_snap_stmtA) and
   the seven check arms are the rows A_V2 .. A_V6 (HCHK = V_check_stmtA sub, 1 <= sub <= 7), Section hypotheses here.
   What this file proves itself (ports of the 11-15 pieces, each marked with its 11-15 file and line):
   - V_shortA (A_fr_V0A l.256): the empty frame, "expect short sub=- FAIL";
   - V_headA (A_fr_V0A l.356): the fetch of a non-empty frame and the dispatch on sub;
   - V_allocsA (A_fr_V0A l.717): sub = 8, the allocs line (A_S06_VOP_wA.A_tr_VA);
   - V_snapA: sub = 0, the head then HSNAP (11-15 A_fr_V2A l.1489 proved the      itself);
   - V_chkA (A_fr_V1A l.315): sub 1..7, n_chk++ and the VM sub-op table, then HCHK;
   - V_checksA (A_fr_V1A l.1538): the head, then V_chkA or the unknown sub (A_Vfr_lib.V_unknownA);
   - frag_VOP_proofA (A_fr_V2A l.1643).
   IMPORTED, never restated (   ): A_Vfr_lib (               33721701: closeV1, vpost_earlierA, V_unknownA), A_spvnA
   (                        sp_vnoteA), A_Vchk_lib (               the image-free helpers), the walks A_S06_VOP_wH
   (76c0b13d) and A_S06_VOP_wA (e9bb6088), A_SegBase.ekit_MemInvA.
   r2 differences from the 11-15 text: the walks' shadow-frame argument is the fake frame base ac_fr F (A_tr_J.lregs0);
   the short format word is the frame cell 432 (aflo_cells index 54; 11-15: 416, index 52); s5 = 1 in the VM frame's
   register file (11-15: 0x4010); the allocs format is AddrA.d_dsl____str__4 by name.
   Section hypotheses: A_Vfr_lib's (the frame laws, the heap / runtime laws, the note site's callee contracts), EKP (the r2
   A_SegBase.ekit_presA, as A_S04_FL_proof), HCHK, HSNAP. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Strings.String Strings.Ascii.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit FrameA FrameOccA Callee6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmReadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF ASpClose.   (* afrag_openA, frag_closeA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_nsiteS A_spvnA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* spctx_okA, sprivXA, jregsA, ekit_MemInvA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_V_stmts A_S06_VOP.   (* the rows' statements; the statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.   (* lregs0, lregs0j *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH A_S06_VOP_wA.   (* the walks *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Pf Require U_S06_VOP_wH.   (* fail_vmc / chk_vmc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (* fpAk, fptr *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_Vfr_lib.   (* closeV1, vpost_earlierA, V_unknownA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_Vchk_lib.   (* LAST: the image-free helpers *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.

Section FrVopA.
  Context {rc : runConstT}.
  (* ---- the Section's variables and hypotheses: A_Vfr_lib's (11-15 A_fr_V0A l.135-177) ---- *)
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0].
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI.
  (* ---- the statement's exit kit and how it crosses a piece (A_SegBase.ekit_presA, as A_S04_FL_proof's EKP) ---- *)
  Variable exit_kitA : mem -> Prop.
  Hypothesis EKP : ekit_presA AI glob_shzA exit_kitA.
  (* ---- the A_V rows (A_V_stmts): the seven check arms and the      ---- *)
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 ->
    A_V_stmts.V_check_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA sub.
  Hypothesis HSNAP : A_V_stmts.V_snap_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.

  Local Notation VPOST := (A_V_stmts.vpostA librep hp AI glob_shzA).
  Local Notation KOKV := (fun ok : bool => if ok then DslPrimD.ret tt else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail).
  Local Notation closeV1V := (A_Vfr_lib.closeV1 librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF).
  Local Notation vpost_earlierV := (A_Vfr_lib.vpost_earlierA librep hp AI glob_shzA).
  Local Notation V_unknownV := (A_Vfr_lib.V_unknownA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA
                                  LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF GS_SHO
                                  FREL RTMS HSM0 HSM VSN FWR FFLAG).
  Local Notation sp_vnoteV := (A_spvnA.sp_vnoteA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD
                                 ACI_STDC ACI_AUXV ACI_FILE ACI_BUF GS_SHO FREL RTMS HSM0 HSM VSN FWR FFLAG).

  (** the D-state after the fetch: the run constants and the D-invariant carry over (pc + 1 <= frame_end) *)
  Lemma dconst_fetchA : forall K (d : DS) p, dconstA K d -> dconstA K (sd_pc d p).
  Proof. intros K d p DC. unfold dconstA in *. dvcbnA. exact DC. Qed.
  Lemma dconst_chkA : forall K (d : DS) n, dconstA K d -> dconstA K (sd_n_chk d n).
  Proof. intros K d n DC. unfold dconstA in *. dvcbnA. exact DC. Qed.
  Lemma dinv_fetchA : forall (d : DS), dinv d -> d_pc d < d_fe d -> dinv (sd_pc d (d_pc d + 1)).
  Proof.
    intros d DI LT. destruct DI as [DW DL DA DH DB DIDS].
    pose proof (vw_cur _ DW) as CUR.
    constructor; dvcbnA; try assumption.
    destruct DW; constructor; dvcbnA; try assumption; lia.
  Qed.
  Lemma dinv_chkA : forall (d : DS), dinv d -> d_n_chk d + 1 < 2^63 -> dinv (sd_n_chk d (d_n_chk d + 1)).
  Proof.
    intros d DI LT. destruct DI as [DW DL DA DH DB DIDS].
    pose proof (vw_n_chk _ DW) as RCHK.
    constructor; dvcbnA; try assumption.
    destruct DW; constructor; dvcbnA; try assumption; lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_shortA (11-15 A_fr_V0A l.256): the empty frame: "n_chk++; n_fail++; failed = 1; vnote(expect short sub=- FAIL)" *)
  (* ------------------------------------------------------------------ *)
  Lemma V_shortA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T ->
    vroomA d -> frm0 fc -> d_fe d = d_pc d ->
    ImplA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV ROOM FRM EQ.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    (* the frame word 432 (.str.3), cut out of the contract's frame cells (aflo_cells index 54) *)
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & _ & AF0 & _ & _).
    pose proof (aframe_loA _ _ _ _ _ _ _ _ _ AF0) as FL0. unfold aflo_cells in FL0.
    pose proof (rw_cells_takeV m _ _ 1 (rw_cells_skipV m _ _ 54 FL0)) as SF3.
    cbn [map firstn skipn cells_size csize Nat.add] in SF3.
    lazymatch type of SF3 with rw_cells _ _ ?a _ => replace a with (ac_s1 F + 432) in SF3 by (clear; cbn; lia) end.
    clear FL0 AF0.
    (* the model: the empty frame *)
    unfold dsl_vopD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_pure_bindV. cbv beta. cbn [fst snd].
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with true by (symmetry; apply N.eqb_eq; rewrite EQ, Z.sub_diag; reflexivity).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_enter, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_fail.
    apply implMDA_modify_bindU0. cbv beta. apply implMDA_modify_bindU0. cbv beta.
    set (d2 := sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + 1)) (d_n_fail (sd_n_chk d (d_n_chk d + 1)) + 1)) true).
    (* the machine *)
    apply A_zallocA.implMDA_prefix.
    change (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_VOP) with (Z_to_bv 64 A_TR_V0).
    eapply (A_tr_VE RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) AddrA.d_dsl____str__3 c m FR fc);
      [ exact VIM
      | clear - VF ALS ESP'; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | clear - S1H; lia
      | rewrite E3, E5; exact EQ
      | rewrite E18; clear - RM1; lia
      | rewrite E19; clear - RM2; lia
      | exact V | exact WFC | exact MEMI | exact SF3 | exact FP6
      | eapply ExecF.rng_sub'; [exact RS1| clear; lia]
      | ].
    intros m1 y13 y14 V1 MU1 WM1 MI1 SF31. apply ExecF.evtF_done.
    (* the invariant over V's counters *)
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (vchkfail_vmc c)).
    { clear - REL. subst d2. unfold vchkfail_vmc, U_S06_VOP_wH.fail_vmc, U_S06_VOP_wH.chk_vmc. vm_rel_fromA REL. }
    assert (WF2 : vm_wf d2).
    { assert (C1 : 0 <= d_n_chk d + 1 < 2^63) by (clear - RCHK RM1; lia).
      assert (C2 : 0 <= d_n_fail d + 1 < 2^63) by (clear - RFAIL RM2; lia).
      clear - WF C1 C2. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MINV F RNG d2 st m1 /\ sprivXA F SPE T sv m1 /\ PRES F SPE m m1).
    { eapply (closeV1V F K SPE RNG d d2 st m m1 T sv c (vchkfail_vmc c) LA LBL errv 120 140 SP MO SPR MU1 WM1 MI1);
        [ lia | lia | lia | exact V1 | exact REL2 | exact WF2
        | reflexivity | reflexivity
        | subst d2; dvcbnA; reflexivity.. ]. }
    destruct CL as ((c2 & MC2) & SPR1 & PR1).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2; dvcbnA; clear - RM3; lia).
    destruct (note_s1_premsA F K SPE m1 SP) as (NS1 & NS2 & NS3 & NS4).
    (* the note *)
    unfold lregs0.
    eapply implMDA_post_evtV.
    { eapply (sp_vnoteV F K SPE RNG d2 st m1 T sv c2
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_expect_short _ []
                AddrA.d_dsl____str__3 (ac_s1 F) []).
      - exact SP.
      - exact FP.
      - exact MC2.
      - exact SPR1.
      - exact NS1.
      - exact NS2.
      - exact NS3.
      - exact NS4.
      - vm_compute. reflexivity.
      - exact I.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_expect_short.
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii]. lia.
      - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
      - exact OB2.
      - exact FRM. }
    cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                          & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3.
    replace (ret_pc (Z_to_bv 64 A_TR_VEJ)) with (Z_to_bv 64 A_TR_VEJ)
      by (symmetry; apply ret_pc_even; clear; unfold A_TR_VEJ; lia).
    apply (A_tr_VEj RNG3 _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m3 FR3 fc3
             (wz A_TR_VEJ) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 (wz 1) t3 t4 t5 t6).
    split; [exact LE3|].
    exists (wz A_TR_VEJ), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x18, x19, x20, (wz 1), t3, t4, t5, t6, FR3, fc3, m3, T.
    split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact SINV|].
    split; [eapply presFA_trans; [exact PR1| exact PR3]|]. split; [intros af H; exact H| reflexivity].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_headA (11-15 A_fr_V0A l.356): a non-empty frame's head: pc := pc + 1, sub := prog[pc], the dispatch *)
  (* ------------------------------------------------------------------ *)
  Lemma V_headA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> dconstA K d -> d_fe d <> d_pc d ->
    let sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) in
    ExecF.evtF psegs RNG
      (fun ms' => exists m' : mem,
           ms' = MS (lregsA F SPE x1 x5 x6 x7 (wz 8) (wz (ac_pay F)) (wz sub) (wz (d_fe d)) (wz (d_pc d)) (wz (d_pc d + 1))
                            x16 x17 x18 x19 x20 x28 x29 x30 x31)
                    FR (wz (if sub =? 8 then A_TR_VALLOC else if sub =? 0 then A_TR_VSNAP else A_TR_VCHK)) fc None m'
                    (seg_rom psegs)
           /\ MINV F RNG (sd_pc d (d_pc d + 1)) st m' /\ sprivXA F SPE T sv m' /\ PRES F SPE m m' /\ 0 <= sub < 256)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC NE sub.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
    (* the input buffer's block *)
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) (ac_buf F) HbL) as VBUF.
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & A16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj A16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & A16 & BRNG & BSRNG & ASH).
    rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, BUF2, BUF3, IB2, IB3, E2.
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (SZP : shz0 psegs m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. clear - ASH ABK A16 BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP PLEN BSZ BM8 CUR NE AL AH.
      eapply (shz0_of_ablock_full psegs m Ab nb); [exact ASH| lia| lia| Z.div_mod_to_equations; lia| exact BM8| lia| lia| lia]. }
    assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
      clear - ABK A16 BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP PLEN BSZ BM8 CUR NE.
      rewrite nshz_val by lia. rewrite shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SUBE : zbyte_at (to_bytes (d_prog d)) (mv_pc c) = sub)
      by (rewrite E3; apply zbyte_at_to_bytesA; [rewrite DP; exact FB1| lia]).
    pose proof (znth_range (d_prog d) (d_pc d) ltac:(rewrite DP; exact FB1)) as SR. fold sub in SR.
    (* the walk *)
    change (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_VOP) with (Z_to_bv 64 A_TR_V0).
    eapply (A_tr_VH RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c (to_bytes (d_prog d)) m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | rewrite E3, E5; clear - CUR NE; lia
      | exact V | exact WFC | exact MEMI | exact PB
      | unfold to_bytes; rewrite length_map; rewrite E2; reflexivity
      | rewrite E5, E2; clear - CUR; lia
      | rewrite E1; clear - ABK BUF1 BUF2 IB1 IB2; lia
      | rewrite E1, E2; clear - BUF1 BUF2 BUF3 IB1 IB2 IB3 ATP ABK AL AH; lia
      | rewrite E1, E2; clear - VBUF BUF1 BUF2 BUF3 IB1 IB2 IB3; unfold VSIZE, A_V_SIZE in *; lia
      | exact SZP | exact RV | exact FP6
      | rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| clear - BUF1 BUF2 BUF3 IB1 IB2 IB3 PLEN; lia]
      | exact BSR | ].
    cbv zeta. rewrite SUBE. intros m1 V1 MU1 WM1 MI1. apply ExecF.evtF_done.
    exists m1. rewrite E1, E3, E5.
    split; [reflexivity|].
    assert (CL : MINV F RNG (sd_pc d (d_pc d + 1)) st m1 /\ sprivXA F SPE T sv m1 /\ PRES F SPE m m1).
    { eapply (closeV1V F K SPE RNG d _ st m m1 T sv c (set_pc c (mv_pc c + 1)) LA LBL errv 16 24 SP MO SPR MU1 WM1 MI1);
        [ lia | lia | lia | exact V1
        | clear - REL; rewrite (proj1 (proj2 (proj2 REL))); vm_rel_fromA REL
        | clear - WF NE; destruct WF; constructor; dvcbnA; try assumption; lia
        | reflexivity.. ]. }
    destruct CL as (CL1 & CL2 & CL3).
    split; [exact CL1|]. split; [exact CL2|]. split; [exact CL3| exact SR].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_allocsA (11-15 A_fr_V0A l.717): sub = 8: "vnote(allocs n=%u,                () - alloc_base)" *)
  (* ------------------------------------------------------------------ *)
  Lemma V_allocsA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> dconstA K d ->
    vroomA d -> frm0 fc -> d_fe d <> d_pc d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) = DSL_VOP_ALLOCS ->
    ImplA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC ROOM FRM NE S8.
    pose proof MI as (c0 & MC0).
    assert (CUR0 : d_pc d <= d_fe d).
    { destruct MC0 as (LA0 & LBL0 & errv0 & MO0). destruct MO0 as (_ & _ & WF0' & _). exact (proj1 (proj2 (vw_cur _ WF0'))). }
    (* the model: the head, sub = 8 *)
    unfold dsl_vopD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_pure_bindV. cbv beta. cbn [fst snd].
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; clear - NE CUR0; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_u8. apply implMDA_pure_bindV. cbv beta.
    replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; clear - NE CUR0; lia). cbn [fst snd].
    rewrite S8. unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS. cbn [Z.eqb Pos.eqb]. cbv iota.
    apply A_zallocA.implMDA_getD.
    set (d1 := sd_pc d (d_pc d + 1)).
    (* the machine: the head *)
    apply A_zallocA.implMDA_prefix.
    eapply ExecF.evtF_cut; [exact (V_headA F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
                                     SP FP MI SPR DC NE)|].
    cbv zeta. rewrite S8. unfold DSL_VOP_ALLOCS. cbn [Z.eqb Pos.eqb]. cbv iota.
    intros ms1 (m1 & -> & MI1 & SPR1 & PR1 & _).
    (* the allocs walk, at d1 *)
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI1.
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG d1 st m1 c) by (apply MemInvAc_iff; exists LA, LBL, errv; exact MO).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E21 & _).
    pose proof (vw_alloc_n _ WF) as RAN. pose proof (vw_alloc_base _ WF) as RAB. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    pose proof AEF as (_ & AEF2 & _).
    change (lregsA F SPE x1 x5 x6 x7 (wz 8) (wz (ac_pay F)) (wz 8) (wz (d_fe d)) (wz (d_pc d)) (wz (d_pc d + 1))
                   x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 (wz 8) (wz (ac_pay F)) (wz 8) (wz (d_fe d)) (wz (d_pc d)) (wz (d_pc d + 1))
              x16 x17 x18 x19 x20 x28 x29 x30 x31).
    (* the format .str.4 is built by auipc (no frame word) *)
    eapply (A_tr_VA RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (d_alloc_n d1)
              c (wz (d_sched32 d1)) m1 FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | exact RAN | exact V | exact WFC
      | exact AEF2 | exact MEMI | exact FP6
      | exact FP3 | ].
    intros y12 Y12. apply ExecF.evtF_done. unfold lregs0.
    rewrite E21 in Y12.
    assert (ATR : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.alloc_this_repeat d1 < 2^32
                  /\ bv_unsigned y12 mod 2^32 = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.alloc_this_repeat d1).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.alloc_this_repeat, m32, ones32. rewrite Y12. change 4294967295 with (Z.ones 32).
      rewrite Z.land_ones by lia. split; [apply Z.mod_pos_bound; lia| reflexivity]. }
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (clear - RM3; subst d1; dvcbnA; lia).
    pose proof (udecZ_lenU0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.alloc_this_repeat d1)) as LN1.
    destruct (note_s1_premsA F K SPE m1 SP) as (NS1 & NS2 & NS3 & NS4).
    eapply implMDA_post_evtV.
    { eapply (sp_vnoteV F K SPE RNG d1 st m1 T sv c
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_fmts.FMT_allocs _
                [PL.PA_u (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.alloc_this_repeat d1)]
                AddrA.d_dsl____str__4 (ac_s1 F) []).
      - exact SP.
      - exact FP.
      - exact MC1.
      - exact SPR1.
      - exact NS1.
      - exact NS2.
      - exact NS3.
      - exact NS4.
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA app]. split; [exact ATR| exact I].
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.line_allocs. exact (proj1 ATR).
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii]. clear - LN1. lia.
      - repeat first [apply bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
      - exact OB1.
      - exact FRM. }
    cbv beta. intros [[] d3] st3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                          & FR3 & fc3 & m3 & EMS & FRM3 & ED3 & MI3 & SPR3 & PR3).
    subst ms3.
    replace (ret_pc (Z_to_bv 64 A_TR_VAJ)) with (Z_to_bv 64 A_TR_VAJ)
      by (symmetry; apply ret_pc_even; clear; unfold A_TR_VAJ; lia).
    apply (A_tr_VAj RNG3 _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) m3 FR3 fc3
             (wz A_TR_VAJ) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 (wz 1) t3 t4 t5 t6).
    split; [exact LE3|].
    exists (wz A_TR_VAJ), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x18, x19, x20, (wz 1), t3, t4, t5, t6, FR3, fc3, m3, T.
    split; [reflexivity|]. split; [exact FRM3|]. split; [exact MI3|]. split; [exact SPR3|]. split; [exact SINV|].
    split; [eapply presFA_trans; [exact PR1| exact PR3]|]. split; [intros af H; exact H| reflexivity].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_snapA: sub = 0: the head, then the      (the row A_V1_HEAD, HSNAP) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_snapA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> dconstA K d ->
    dinv d -> vroomA d -> frm0 fc -> exit_kitA m ->
    d_fe d <> d_pc d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) = DSL_VOP_SNAP ->
    ImplA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EKm NE S0.
    pose proof MI as (c0 & MC0).
    assert (CUR0 : d_pc d <= d_fe d).
    { destruct MC0 as (LA0 & LBL0 & errv0 & MO0). destruct MO0 as (_ & _ & WF0' & _). exact (proj1 (proj2 (vw_cur _ WF0'))). }
    (* the model: the head, sub = 0 *)
    unfold dsl_vopD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_pure_bindV. cbv beta. cbn [fst snd].
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; clear - NE CUR0; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_u8. apply implMDA_pure_bindV. cbv beta.
    replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; clear - NE CUR0; lia). cbn [fst snd].
    rewrite S0. unfold DSL_VOP_SNAP. cbn [Z.eqb]. cbv iota.
    (* the machine: the head *)
    apply A_zallocA.implMDA_prefix.
    eapply ExecF.evtF_cut; [exact (V_headA F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
                                     SP FP MI SPR DC NE)|].
    cbv zeta. rewrite S0. unfold DSL_VOP_SNAP. cbn [Z.eqb Pos.eqb]. cbv iota.
    intros ms1 (m1 & -> & MI1 & SPR1 & PR1 & _). apply ExecF.evtF_done. cbv beta.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    assert (LT : d_pc d < d_fe d) by (clear - NE CUR0; lia).
    pose proof HSNAP as HS. unfold A_V_stmts.V_snap_stmtA in HS.
    eapply ImplAKit.implMDA_mono.
    { eapply HS;
        [ exact SP | exact FP | exact MI1 | exact SPR1 | exact SINV
        | exact (dconst_fetchA K d _ DC)
        | exact (dinv_fetchA d DI LT)
        | unfold A_V_stmts.aroomA; dvcbnA; clear - RM1 RM2 RM3; lia
        | exact FRM
        | eapply ekit_MemInvA; [exact EKP| exact PR1| exact MI1| exact EKm] ]. }
    intros r s' RNG' ms' PO. eapply vpost_earlierV; [exact PR1| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_chkA (11-15 A_fr_V1A l.315): a check sub 1..7 from + 0xa94: n_chk++, the table, the arm (HCHK) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_chkA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs) (sub : Z)
      (x1 x5 x6 x7 x10 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> dconstA K d ->
    dinv d -> vroomA d -> frm0 fc -> exit_kitA m ->
    1 <= d_pc d -> 1 <= sub <= 7 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d - 1) = sub ->
    ImplA.implMDA RNG
      (bindD OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_enter (fun _ => bindD (vop_checkD psa_so set_so_psa TGT sub) KOKV) d) st
      (VPOST F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) (wz sub) (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                  x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_VCHK) fc None m (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv sub x1 x5 x6 x7 x10 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EKm PC1 SB SUBE.
    afrag_openA librep hp AI glob_shzA F SPE SP FP MI.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_chk _ WF) as RCHK.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    (* the model: n_chk++ *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslRunD.chk_enter. apply implMDA_modify_bindU0. cbv beta.
    set (d2 := sd_n_chk d (d_n_chk d + 1)).
    (* the machine: the checks' entry and the table *)
    apply A_zallocA.implMDA_prefix.
    change (lregsA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) (wz sub) (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                   x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 (wz (ac_pay F)) (wz sub) (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
              x16 x17 x18 x19 x20 x28 x29 x30 x31).
    eapply (A_tr_VC RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) sub c m FR fc);
      [ exact VIM
      | clear - VF ALS AAB AB47; unfold V_A, A_V_OFF, VSIZE, ARM_STACK_A in *; lia
      | clear - SB; lia
      | rewrite E18; clear - RM1; lia
      | exact V | exact WFC | exact MEMI | exact FP6 | exact FP3 | | ].
    { intros m1 H8. exfalso. clear - SB H8. lia. }
    intros m1 y10 y12 y16 _ V1 MU1 WM1 MI1.
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (vchk_vmc c)).
    { clear - REL. subst d2. unfold vchk_vmc, U_S06_VOP_wH.chk_vmc. vm_rel_fromA REL. }
    assert (C1 : d_n_chk d + 1 < 2^63) by (clear - RM1; lia).
    assert (WF2 : vm_wf d2).
    { assert (C1' : 0 <= d_n_chk d + 1 < 2^63) by (clear - RCHK RM1; lia).
      clear - WF C1'. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (CL : MINV F RNG d2 st m1 /\ sprivXA F SPE T sv m1 /\ PRES F SPE m m1).
    { eapply (closeV1V F K SPE RNG d d2 st m m1 T sv c (vchk_vmc c) LA LBL errv 120 128 SP MO SPR MU1 WM1 MI1);
        [ lia | lia | lia | exact V1 | exact REL2 | exact WF2
        | reflexivity | reflexivity
        | subst d2; dvcbnA; reflexivity.. ]. }
    destruct CL as (MI2 & SPR1 & PR1).
    apply ExecF.evtF_done. cbv beta.
    pose proof (HCHK sub SB) as HC. unfold A_V_stmts.V_check_stmtA in HC.
    eapply ImplAKit.implMDA_mono.
    { eapply (HC F K SPE RNG d2 st m1 T sv x1 x5 x6 x7 y10 (wz (ac_pay F)) y12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                y16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc);
        [ exact SP | exact FP | exact MI2 | exact SPR1 | exact SINV
        | exact (dconst_chkA K d _ DC)
        | exact (dinv_chkA d DI C1)
        | unfold A_V_stmts.aroomA; subst d2; dvcbnA; clear - RM1 RM2 RM3; lia
        | exact FRM
        | eapply ekit_MemInvA; [exact EKP| exact PR1| exact MI2| exact EKm]
        | subst d2; dvcbnA; exact PC1
        | subst d2; dvcbnA; exact SUBE
        | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    intros r s' RNG' ms' PO. eapply vpost_earlierV; [exact PR1| exact PO].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** V_checksA (11-15 A_fr_V1A l.1538): a non-empty frame, sub not 0 / 8: the head, then the dispatcher (1..7, HCHK)
      or the unknown sub (>= 9, A_Vfr_lib.V_unknownA) *)
  (* ------------------------------------------------------------------ *)
  Lemma V_checksA : forall (F : actxA) (K : spconst) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (T : atrsA) (sv : svregs)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T -> dconstA K d ->
    dinv d -> vroomA d -> frm0 fc -> exit_kitA m -> d_fe d <> d_pc d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) <> DSL_VOP_SNAP ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d) <> DSL_VOP_ALLOCS ->
    ImplA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG T sv m)
      (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_VOP) fc None m
          (seg_rom psegs)).
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EKm NE S0 S8.
    pose proof MI as (c0 & MC0).
    assert (CUR0 : 0 <= d_pc d <= d_fe d).
    { destruct MC0 as (LA0 & LBL0 & errv0 & MO0). destruct MO0 as (_ & _ & WF0' & _). pose proof (vw_cur _ WF0'). lia. }
    unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS in S0, S8.
    (* the model: the head, sub not 0 / 8 *)
    unfold dsl_vopD, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.fr_avail. apply implMDA_pure_bindV. cbv beta. cbn [fst snd].
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; clear - NE CUR0; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_u8. apply implMDA_pure_bindV. cbv beta.
    replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; clear - NE CUR0; lia). cbn [fst snd].
    set (sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) in *.
    unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS.
    replace (sub =? 0) with false by (symmetry; apply Z.eqb_neq; exact S0).
    replace (sub =? 8) with false by (symmetry; apply Z.eqb_neq; exact S8). cbv iota.
    (* the machine: the head *)
    apply A_zallocA.implMDA_prefix.
    eapply ExecF.evtF_cut; [exact (V_headA F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
                                     SP FP MI SPR DC NE)|].
    cbv zeta. fold sub.
    replace (sub =? 8) with false by (symmetry; apply Z.eqb_neq; exact S8).
    replace (sub =? 0) with false by (symmetry; apply Z.eqb_neq; exact S0). cbv iota.
    intros ms1 (m1 & -> & MI1 & SPR1 & PR1 & SR). apply ExecF.evtF_done. cbv beta.
    assert (LT : d_pc d < d_fe d) by (clear - NE CUR0; lia).
    assert (ROOM' : vroomA (sd_pc d (d_pc d + 1)))
      by (unfold vroomA in *; cbn [d_n_chk d_n_fail d_out_bytes d_budget d_steps sd_pc]; exact ROOM).
    assert (EK1 : exit_kitA m1) by (eapply ekit_MemInvA; [exact EKP| exact PR1| exact MI1| exact EKm]).
    destruct (Z.le_gt_cases sub 7) as [L7|G7].
    - (* a check arm *)
      assert (SB : 1 <= sub <= 7) by (clear - SR S0 L7; lia).
      replace (wz (d_pc d)) with (wz (d_pc (sd_pc d (d_pc d + 1)) - 1)) by (cbn [d_pc sd_pc]; f_equal; lia).
      eapply ImplAKit.implMDA_mono.
      { exact (V_chkA F K SPE RNG (sd_pc d (d_pc d + 1)) st m1 T sv sub x1 x5 x6 x7 (wz 8) x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
                 SP FP MI1 SPR1 SINV (dconst_fetchA K d _ DC) (dinv_fetchA d DI LT) ROOM' FRM EK1
                 ltac:(cbn [d_pc sd_pc]; clear - CUR0; lia) SB
                 ltac:(cbn [d_pc d_prog sd_pc]; replace (d_pc d + 1 - 1) with (d_pc d) by lia; reflexivity)). }
      intros r s' RNG' ms' PO. eapply vpost_earlierV; [exact PR1| exact PO].
    - (* an unknown sub *)
      assert (S9 : 9 <= sub < 256) by (clear - SR S8 G7; lia).
      eapply ImplAKit.implMDA_mono.
      { exact (V_unknownV F K SPE RNG (sd_pc d (d_pc d + 1)) st m1 T sv sub x1 x5 x6 x7 (wz 8) (wz (ac_pay F)) (wz (d_fe d))
                 (wz (d_pc d)) (wz (d_pc d + 1)) x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc SP FP MI1 SPR1 SINV ROOM' FRM S9). }
      intros r s' RNG' ms' PO. eapply vpost_earlierV; [exact PR1| exact PO].
  Qed.

  (* ================================================================== *)
  (** ** frag_VOP_proofA (11-15 A_fr_V2A l.1643): the whole VM frame, at the r2 statement word for word *)
  (* ================================================================== *)
  Lemma frag_VOP_proofA :
    A_S06_VOP.frag_VOP_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA.
  Proof.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM EKm.
    change (ImplA.implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F K SPE RNG T sv m)
              (MS (lregsA F SPE x1 x5 x6 x7 (wz 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31) FR (wz A_TR_VOP) fc
                  None m (seg_rom psegs))).
    destruct (Z.eq_dec (d_fe d) (d_pc d)) as [EQ|NE].
    { exact (V_shortA F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
               SP FP MI SPR SINV ROOM FRM EQ). }
    destruct (Z.eq_dec (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) DSL_VOP_ALLOCS) as [S8|S8].
    { exact (V_allocsA F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
               SP FP MI SPR SINV DC ROOM FRM NE S8). }
    destruct (Z.eq_dec (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.znth (d_prog d) (d_pc d)) DSL_VOP_SNAP) as [S0|S0].
    { exact (V_snapA F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
               SP FP MI SPR SINV DC DI ROOM FRM EKm NE S0). }
    exact (V_checksA F K SPE RNG d st m T sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
             SP FP MI SPR SINV DC DI ROOM FRM EKm NE S0 S8).
  Qed.
End FrVopA.
