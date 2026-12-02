(*                      EDITION r2-e2 =          RE-POINTED (   , one home): keep_def12A is no longer defined here; it is D17b/DUA/Tr2/Sp/A12_keepA.keep_def12A (                      , the same text word for word), the keep predicate that the ASan deflateCopy pieces and this row's DCOPY hypothesis share. Nothing else changes. *)
(*                      (row A_A12,                     ; api r2         , ASan pin         , lps         ): THE r2
   PROOF of                 EDITION 2 (        , RA-1), module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A12_proof.
   Base:           's relabel e12 of the 11-15         D17b/DUA/Sp/A12_topA.v (replay-free). r2 changes, each marked `r2`:
   - the walk is my D17b/DUA/Tr2/Pf/A_A12_head (          the 11-15 A12_segA names at the r2 instructions);
   - RA-1: the instance (srep_defA := ZdRepA.srep_defA, srep_infA := ZiRepA.srep_infA, trepA / tfpA := ZtRepA's, hp :=
     LibRepA.hpA), no longer Section Variables; RA-2: the laws are the two bundles RL : LibRepA.rep_lawsA and LAWS :
     AsanLawsA_r2.asan_lawsA_r2 (ed.3 c67d821d), every 11-15 law name re-derived inside the proof (PI from
     A_hputLP.PEND_INTRO_A_ok, LVM from LibRepAP.lrx_vmA);
   - the arm's register binders end at s5 (r2 arm_regsA); arm_clampQA has no s10 argument (A_tr_closeA b7f01311);
   - the frame slot holding V + 176 is 496 (word 62; 11-15: 472 = word 59); the live-cap constant is ASpFrame.A_ZCAP_80;
   - the row theorem A_A12_proof by ArmBudAS.arm_stmtAxTSB_of0 with BK12 / BKK12 (    pattern).
   Symbol plus offset only. *)
(*        (G2 piece 4): THE PILOT TOP: arm 12 [def_copy] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run).
   SPECULATIVE: it stands on texts that are not frozen (A_zinlA, A_copyTA, A_copyZA: mine; the closes:       's).
   EDITION pf-r4 = pf-r3          MINUS ITS LAST LOCAL COPY: the two read-form lemmas of the frame record are GONE;
         's ASpKitS r2 42e5a84e holds them (`uchain_frame_mrdA`, `trrec_keep_mrdA`) and the top cites the second.
   Where the lines below still say "trrec_keep_mrdA12 below", read "ASpKitS.trrec_keep_mrdA". The statement is pf-r3's.
   EDITION pf-r3 = pf-r2          MINUS THE LOCAL COPIES the board's        rulings name: `mf_of_mfA12` and
   `mf_zgrantA12` are gone (      's ATopKitA r1           `mf_of_mfA`, `mf_zgrantA`); the clamp entry is entered by
         's `arm_clampQ_introA` over `A_copyTA.endR_of_mfA` (A_copyTA pf-r3). The statement is pf-r2's.
   EDITION pf-r2 = pf-r1          RE-POINTED (the board,                  ): THE STATEMENT IS       's
   `ArmStmtAS.arm_stmtAxTS .. 12` (Orig/DslSpec/ArmStmtAS r0         ;                at           ): the contract's
   `arm_stmtAxT 12` plus the last premise `ac_sp F <= bv_unsigned s0`. NO local statement and NO Section hypothesis
   for the bound. The walk's post is `A_tr_closeA.arm_clampQA` (r2         ), closed by `arm_clampQ_closeA`;
   `ASpKitS.afk_keepVA` (r1 9303dbfb) is cited.
   ONE MISFIT MET IN THE RE-POINT (sent to        and the lead): `ASpKitS.trrec_keepA` asks the two memories to agree
   BYTE FOR BYTE (`m' (wa a) = m (wa a)`) from s0 - 16; when ac_sp F = s0 the record's two words are the last 16
   bytes of target_run's own frame, and a site gives that frame back as CELLS (the same reads), not byte for byte.
   The unwinder's chain reads by bytes_at, so the READ form holds: `trrec_keep_mrdA12` below, marked TO BE REPLACED.
   THE PATH (the patched DUA/Sp/A_defcopyA.defcopy_A,        , restated for the inlined arm):
     the split of arm_actA (      's implMDA_bindDA) with the walk's post arm_clampQA;
     dcA_s0 (the out slot := 0), the invariant closed again over that stack window (A_minvA.minvc_close_armA);
     want_def (A_wdsiteS, WSITE) at sp = s1 with the frame split at the out slot;
     dcA_s1: NULL -> the clamp entry with s6 = 2 (SKIP);
     the inlined dsl_zalloc(112): A_copyZA.copyz_siteA over the arm's four pieces: refused -> the clamp entry with
       s6 = 2; granted -> A_zinlA.zinl_siteA, the invariant opened at the grown arena list;
     deflateCopy, the note, dsl_hput, the clamp entry: A_copyTA.copy_tail_genA over the arm's three pieces;
     then       's close A_tr_closeA.arm_clampQ_closeA.
   Section hypotheses: the sites not yet proved in the Orig world (WSITE, DCOPY, HPUT, the notes), the laws, the
   memset contract: as the patched top's, minus dsl_step's entry / exit laws (HSM, FREL, RTMS, AFLAG).
   No Admitted, no axiom, no Parameter. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 DeflateHpk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem SysStep Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA A_zallocA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA PenvKeepA A_nsiteS A_hputLS A_pendCloseA A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A_ksiteS A_ksiteA LibRepAP ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpPres AFpZoneA A_tr_tailA A_tr_closeA ASpKitS ATopKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zinlA A_copyTA A_copyZA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A12_keepA.   (* r2      keep_def12A's one home *)
(* r2: the walk is          's D17b/DUA/Tr2/Pf/A_A12_head (the 11-15 A12_segA names at the r2 instructions) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A12_head.
(* r2 (RA-1 / RA-2): the instance's representations, PI from A_hputLP, the allocator / globals laws' site *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hputLP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudAS ArmBudA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A12.   (* the row statement, EDITION 2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.   (*       's: arm_stmtAxTS *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.

(** the copy keeps the stream's header key (the patched top's keep_defA / mk_zt_defA) *)
(* r2      keep_def12A (the copy keeps the stream's header key) is A12_keepA.keep_def12A, Required above: its one home. *)
Lemma mk_zt_def12A : forall t z s s' n, zt_slot_okA t (A_hsiteS.hput_eA K_DEF (ZO_def z s) n) -> keep_def12A s s' ->
  zt_slot_okA t (A_hsiteS.hput_eA (kind_ofA (Some (ZO_def z s'))) (ZO_def z s') n).
Proof.
  intros t z s s' n H (E1 & E2 & E3 & E4). unfold zt_slot_okA, A_hsiteS.hput_eA in *. cbn [h_p h_n] in *.
  destruct H as (H & D). split; [rewrite E1; exact H|].
  apply (A_deffU.dho_hpk t n s s'); [unfold DeflateHpk.hpk; rewrite E1, E2, E3, E4; reflexivity| exact D].
Qed.

(** the same cells at the same address in two memories read the same bytes *)
Lemma rw_cells_same_mrdA : forall {rc : runConstT} (m m' : mem) (A : Z) (cs : list cell),
  rw_cells psegs m A cs -> rw_cells psegs m' A cs ->
  forall a, A <= a < A + Z.of_nat (cells_size cs) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd psegs m' (Mem.wa a) = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd psegs m (Mem.wa a).
Proof.
  intros rc m m' A cs H H' a Ha.
  pose proof H as [[Hwf _] _].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.cells_bytes_length cs Hwf) as CL.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at in H.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at in H'.
  destruct H as (_ & _ & B). destruct H' as (_ & _ & B').
  assert (I : (Z.to_nat (a - A) < length (cells_bytes cs))%nat) by lia.
  pose proof (B _ I) as E. pose proof (B' _ I) as E'.
  replace (A + Z.of_nat (Z.to_nat (a - A))) with a in E, E' by lia. congruence.
Qed.


Section DefCopy12A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  (* r2, RA-1 (                 ): the arm is proved at THE INSTANCE the composition uses (        ASpMachI4): the
     representations are the zstmts' definitions and hp is LibRepA.hpA (no longer Section Variables) *)
  #[local] Abbreviation srep_defA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA.
  #[local] Abbreviation trepA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepA.trepA.
  #[local] Abbreviation tfpA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepA.tfpA.
  #[local] Abbreviation hp := LibRepA.hpA.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** the arm-family equation (U's Z12), at the ASan allocator and stdout *)
  Hypothesis Z12 : zstepD 12%N = ZArmsGen.op_def_copy (amallocD RESV) afreeD psa_so set_so_psa.
  (** r2, RA-2 (                 ; the same Section form for every arm top): the laws as TWO published bundles. Inside
      the proof each 11-15 law name is re-derived under its old name: TFP TAR SDF SIF TRF from RL's conjuncts, LR_FRAMEc /
      LR_VM from LibRepA.LIB_LAWS_A RL (ll_frameA / ll_vmA), PI from A_hputLP.PEND_INTRO_A_ok, LVM from LibRepAP.lrx_vmA,
      GS_ACI and every ACI_x from LAWS's fields (al_gs_frame, al_aci_x) *)
  Hypothesis RL : LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the hook's client range (A_copyTA's premise; not a law of LibRepA or AsanLawsA_r2: kept as the kit states it) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the inlined dsl_zalloc's memset *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the sites: want_def, the stream hput, the notes *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis HPUT : A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA ZKD ZKI.
  Hypothesis NSITE_P : forall o pv n nb,
    A_nsiteS.note_siteA_stmt (A_hputLS.librepPendA srep_defA srep_infA trepA tfpA o pv n nb) hp AI glob_shzA.
  Hypothesis NSITE_H : forall HA, A_nsiteS.note_siteA_stmt (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA.
  (** deflateCopy's whole call in A_copyCS's shape: its ticks, stack and unwinder traces *)
  Variables (tkD STKD : Z) (TRSD : list (list Z)).
  Hypothesis DCOPY : A_copyCS.copy_call_stmtA AI RESV srep_defA def_blksA keep_def12A
    (fun hk st => Api14.deflateCopy14_m hk st) tkD AddrA.f_deflateCopy STKD TRSD.
  Hypothesis TKD : 0 <= tkD <= 32.
  Hypothesis STKD_OK : 0 < STKD /\ STKD + A_TRF_SIZE <= ARM_STACK_A - 4096.
  Hypothesis TRSD_IN : incl TRSD ATRACES_A.

  (** THE STATEMENT:       's ArmStmtAS.arm_stmtAxTS at k = 12 (the contract's arm_stmtAxT 12 plus the last premise
      `ac_sp F <= bv_unsigned s0`) *)
  Theorem defcopy12_A :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB hp AI glob_shzA exit_kitA 12%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS.
    (* r2: the arm's register binders stop at s5 (arm_regsA fixes s6 .. s11 from the frame; 11-15 also bound s6 s10) *)
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM XK SMF2 TR S0B.
    (* ---- RA-2: the 11-15 law names, re-derived from the two bundles (no Section hypothesis) ---- *)
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TAR & TCE & TBE & TTT).
    pose proof (LibRepAP.LIB_LAWS_A_ok srep_defA srep_infA trepA tfpA RL) as LL.
    pose proof (LibRepA.ll_frameA LIB hp LL) as LR_FRAMEc.
    pose proof (LibRepA.ll_vmA LIB hp LL) as LR_VM.
    pose proof (A_hputLP.PEND_INTRO_A_ok srep_defA srep_infA trepA tfpA RL) as PI.
    (* LVM in the 11-15 / A_copyTA form (HA first, with the arena premise) from LibRepAP.lrx_vmA (m first, none) *)
    assert (LVM : forall HA m0 (d0 d0' : DS) ps0 LA0 LBL0,
              librepAx srep_defA srep_infA trepA tfpA m0 d0 ps0 LA0 LBL0 HA ->
              d_h d0' = d_h d0 -> d_t d0' = d_t d0 -> d_blocks d0' = d_blocks d0 -> d_arena d0' = d_arena d0 ->
              librepAx srep_defA srep_infA trepA tfpA m0 d0' ps0 LA0 LBL0 HA)
      by (intros HA m0 d0 d0' ps0 LA0 LBL0 H0 Eh0 Et0 Eb0 _;
          exact (LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m0 d0 d0' ps0 LA0 LBL0 HA H0 Eh0 Et0 Eb0)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_ACI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) as ACI_ERRNO.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_gotstd _ _ LAWS) as ACI_GOTSTD.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_stdc _ _ LAWS) as ACI_STDC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS) as ACI_AUXV.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS) as ACI_SSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS) as ACI_BUFH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS) as ACI_RSEG.
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 12%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         eapply (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF);
           [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ]. }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof STKD_OK as (STKD0 & STKD1). unfold A_TRF_SIZE in STKD1.
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 12%N d) with (zstepD 12%N d).
    rewrite Z12. unfold ZArmsGen.op_def_copy.
    (* ---- target_run's frame, split at the out slot ---- *)
    unfold aframeA, aframe_cells in AF.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FLO : Z.of_nat (cells_size flo) = 568) by (subst flo; rewrite aflo_cells_size; reflexivity).
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FHI : Z.of_nat (cells_size fhi) = 128).
    { pose proof (FSZw hv) as E. rewrite cells_size_app in E. cbn [cells_size csize] in E. lia. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F) flo (C8 hv :: fhi)) AF)
      as [FLO1 FR568].
    rewrite FLO in FR568.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F + 568) [C8 hv] fhi)
                  FR568) as [S568 FHI1].
    change (Z.of_nat (cells_size [C8 hv])) with 8 in FHI1.
    replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) in FHI1 by lia.
    (* ==== dcA_s0: the out slot := 0 ; want_def(V, &out) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 12%N) with A_A12_head.A_DC12_ENTRY.
    eapply (A_A12_head.dcA_s0 FR fc (ac_s1 F) (V_A F) _ RNG m hv);
      [ exact S568 | exact MI | lia | lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia] | ].
    intros m2 C568' MI2 MU2 WM2.
    (* ---- the invariant after the store (A_minvA.minvc_close_armA, a stack-window footprint) ---- *)
    set (W0 := [(ac_s1 F + 568, ac_s1 F + 576)]) in MU2.
    assert (WA0 : warmA F W0 []).
    { subst W0. apply warmA_cons_stk; [unfold ARM_STACK_A in *; lia| lia|]. apply warmA_nil. }
    assert (DW0 : forall A0 n0, A0 + n0 <= ac_s1 F + 568 \/ ac_s1 F + 576 <= A0 -> disjoint_from W0 A0 n0).
    { intros A0 n0 H. subst W0. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (FRC2 : rw_cells psegs m2 (ac_s1 F) (flo ++ C8 (wz 0) :: fhi)).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (ac_s1 F) flo
                      (C8 (wz 0) :: fhi))). split.
      - eapply rw_cells_transport; [exact FLO1| exact MU2| exact WM2|]. apply DW0. rewrite FLO. left; lia.
      - rewrite FLO. apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2
                                     (ac_s1 F + 568) [C8 (wz 0)] fhi)). split; [exact C568'|].
        change (Z.of_nat (cells_size [C8 (wz 0)])) with 8. replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) by lia.
        eapply rw_cells_transport; [exact FHI1| exact MU2| exact WM2|]. apply DW0. right; lia. }
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(unfold ARM_STACK_A in *; lia)) as [STLm _].
    assert (ST2lo : stk psegs m2 (ac_lo F) (ac_s1 F)).
    { eapply stk_transport_disjoint; [exact STLm| exact MU2| exact WM2|]. apply DW0. left. lia. }
    assert (ST2F : stk psegs m2 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m2 (ac_lo F) (ac_s1 F) _ ST2lo FRC2 ltac:(unfold ARM_STACK_A in *; lia)) as X0.
      rewrite (FSZw (wz 0)) in X0. replace (ac_s1 F + 704) with (ac_sp F) in X0 by lia. exact X0. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF))
      as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    assert (V2 : VAT psegs m2 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU2| exact WM2|]. rewrite vcells_size. apply DW0. left.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *. lia. }
    assert (SO2 : stdout_file m2 (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W0 m m2); [exact SO| exact MU2| exact WM2| |]; apply DW0; left;
        unfold ARM_STACK_A in *; lia. }
    assert (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in *.
      eapply bytes_at_transport; [exact SZ0| exact MU2|]. rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
      apply DW0. left. rewrite shadow_of_div. unfold ARM_STACK_A, SHB in *. clear - AL AH ALO ALS AAB AB47 ESPn.
      Z.div_mod_to_equations; lia. }
    assert (SCR2 : scratch_okA m2 d LA).
    { eapply (A_hsiteA.scratch_okA_munchA W0 m m2 d d LA); [exact SCR| reflexivity| exact MU2| exact WM2| | | | |].
      1-4: apply DW0; left; unfold ARM_STACK_A in *; lia.
      intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
        as (_ & _ & BT). apply DW0. left. unfold ARM_STACK_A in *. lia. }
    assert (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d s m2 c).
    { apply (A_minvA.minvc_close_armA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
               F RNG d d s s m m2 W0 [] c c LA LBL errv MO0 AOKs MU2 WM2 WA0);
        [ intros iv [] | exact MI2 | exact ST2F | exact SO2 | reflexivity | exact SZ2 | exact SCR2 | exact V2 | exact REL
        | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity ]. }
    assert (P02 : presFA AI F (winVA F) m m2)
      by exact (A_minvA.presF_armA AI F RNG s LA LBL m m2 W0 [] HP AOKs MU2 WM2 WA0 (fun iv H => match H with end)).
    assert (AK2 : afkA F m2) by exact (ASpKitS.afk_keepVA AI F m m2 AOK P02 AK).
    (* ==== want_def(V, &out) (WSITE) ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m2 c) MC2) as (LA2 & LBL2 & errv2 & MO2).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WSITE F RNG d s m2 c LA2 LBL2 errv2 (ac_s1 F + 568) (ac_s1 F) flo fhi (wz 0));
        [ exact AOKs | exact FP | exact MO2 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | unfold A_d2wStmt.D2W_FREE_RAS;
          repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; tauto]|]); apply Forall_nil
        | exact PLP | exact ROOM | exact ARS | exact FRC2
        | rewrite (FSZw (wz 0)); lia
        | clear - FLO ESPn; lia   (* r5: the contract set r4 (board                  ): the out slot below ac_sp F - 32 *)
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A; lia
        | right; rewrite FLO; reflexivity
        | unfold A_A12_head.A_DC12_RET_WD; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR23 & DI1 & MF1 & WV23 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (PR03 : presFA AI F (winVA F) m m3) by (eapply (ASpPres.presFA_trans AI F); [exact P02| exact PR23]).
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m2 m3 AOK PR23 AK2).
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    destruct w as [[[[slot hnv] z] ds0]|].
    2: { (* ======== no stream: SKIP ======== *)
      destruct WR as (-> & _).
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A12_head.dcA_s1 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 0); [lia| intros _| intros X0; exfalso; apply X0; reflexivity].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      refine (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 12%N DSL_SKIP d d1 s1' T X hv' sn st h2 fsv m m3
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(unfold DSL_SKIP; lia) _).
      eapply (A_copyTA.endR_of_mfA srep_defA srep_infA trepA tfpA hp AI glob_shzA F RNG RNG1 d d1 s1' m m3 c1 T X hv' sn
                st h2 fsv 6);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC3 | exact FRC3 | exact AK3
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR03| exact WVA]
        | exact DI1 | exact MF1' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the inlined dsl_zalloc(112) (A_copyZA.copyz_siteA) ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & HV).
    assert (HV' : hv' = wz hnv) by (rewrite HV; destruct (Z.eqb_spec (ac_s1 F + 568) 0); [lia| reflexivity]).
    clear HV. subst hv'. cbv beta iota.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A12_head.dcA_s1 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 pv); [lia| intros X0; lia| intros _].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & SPC3
                       & MI3 & STK3 & AUX3 & RT3 & SZS3 & SW3 & SZV3 & GLOB3 & VH3 & PEN3).
    destruct (stk_split psegs m3 (ac_lo F) (ac_s1 F) (ac_sp F) STK3 ltac:(unfold ARM_STACK_A in *; lia)) as [STL3 _].
    assert (SZL3 : stk_shz0 psegs m3 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A).
    { unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m3 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [| | | | | exact SZS3]; unfold ARM_STACK_A in *; lia. }
    assert (PRE3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA AI (ac_L F) RNG1 (ac_s1 F) (V_A F) 112
                     (ac_lo F) c1 d1 s1' (LBa F LA3 LBL3) m3).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_pre_of_minvA;
        [ exact AOKs | exact FP1 | exact MO3 | exact STL3
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *; lia
        | lia | clear - A32 ESPn; Z.div_mod_to_equations; lia | exact SZL3 | lia ]. }
    (* the frame at m3: the two words the site loads, the tail that holds target_run's record *)
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (ac_s1 F) flo
                         (C8 (wz hnv) :: fhi)) FRC3) as [FLO3 FR568c].
    rewrite FLO in FR568c.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (ac_s1 F + 568)
                         [C8 (wz hnv)] fhi) FR568c) as [_ FHI3].
    change (Z.of_nat (cells_size [C8 (wz hnv)])) with 8 in FHI3.
    replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) in FHI3 by lia.
    (* r2: the live-cap constant is ASpFrame.A_ZCAP_80 (slot 264 = word 33); V + 176 sits at slot 496 = word 62
       (11-15: 472 = word 59) *)
    assert (C264 : rw_cells psegs m3 (ac_s1 F + 264) [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ASpFrame.A_ZCAP_80)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 33 FLO3)).
    assert (C496 : rw_cells psegs m3 (ac_s1 F + 496) [C8 (wz (V_A F + 176))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 62 FLO3)).
    (* target_run's record at m3: the frame's last 16 bytes read the same (the frame's cells at m and at m3), and
       above the frame the memory is kept byte for byte *)
    assert (TR3 : trrec_okA (ac_L F) m3 (ac_s1 F) (bv_unsigned s0)).
    { apply (ASpKitS.trrec_keep_mrdA (ac_L F) m m3 (ac_s1 F) (bv_unsigned s0) TR). intros a Ha.
      destruct (Z_lt_le_dec a (ac_sp F)) as [LT|GE].
      - eapply (rw_cells_same_mrdA m m3 (ac_s1 F + 576) fhi FHI1 FHI3). rewrite FHI. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd.
        rewrite (proj1 (PR03 a ltac:(lia) ltac:(left; split; [lia| unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia]))).
        reflexivity. }
    assert (RMAL : 4096 <= A_A12_head.A_DC12_RET_MAL < 2 ^ 64
                  /\ A_A12_head.A_DC12_RET_MAL <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC)
      by (unfold A_A12_head.A_DC12_RET_MAL, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; cbn; lia).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (A_copyZA.copyz_siteA AI MSETF RESV A_A12_head.A_DC12_CAP A_tr_tailA.A_T_CLAMP A_A12_head.A_DC12_RET_MAL
                A_A12_head.A_DC12_RET_MSET A_A12_head.A_DC12_RET_CPY AddrA.f_deflateCopy RMAL
                A_A12_head.dcA_cap A_A12_head.dcA_malj A_A12_head.dcA_mal A_A12_head.dcA_link
                (ac_L F) RNG1 (ac_s1 F) (V_A F) (ac_lo F) c1 d1 s1' (LBa F LA3 LBL3) m3 FR1 fc1 (wz pv));
        [ exact PRE3 | lia | lia | exact C264 | exact C496 | exact TR3
        | destruct (bv_unsigned s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F));
          (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
        | exact ARS ]. }
    cbv beta. intros [ok d2] s2' RNG2 ms2 PO2.
    unfold A_copyZA.copyz_postA in PO2. destruct PO2 as [FPLE2 CASE].
    destruct ok; cbv beta iota in CASE; cbn [fst snd negb]; cbv beta iota.
    2: { (* ======== the live cap: SKIP ======== *)
      destruct CASE as (LB2 & -> & -> & -> & (y10 & y11 & y12 & ->)).
      apply A_hsiteA.implMDA_retD'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      refine (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 12%N DSL_SKIP d d1 s1' T X (wz hnv) sn st h2 fsv
                m m3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(unfold DSL_SKIP; lia) _).
      eapply (A_copyTA.endR_of_mfA srep_defA srep_infA trepA tfpA hp AI glob_shzA F RNG RNG1 d d1 s1' m m3 c1 T X
                (wz hnv) sn st h2 fsv 6);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC3 | exact FRC3 | exact AK3
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR03| exact WVA]
        | exact DI1 | exact MF1' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== the arena block granted: the copy, the note, the hput, the clamp entry (A_copyTA) ======== *)
    destruct CASE as (p & A & m4 & t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & RAW
                      & ->).
    assert (GR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_grantA AI LIB hp glob_shzA F d1 s1' c1 LA3 LBL3
                   m3 (ac_s1 F) 112 errv3 s2' RNG2 m4 p A).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_siteA;
        first [ exact LR_FRAMEc | exact GS_ACI | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC
              | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact AOKs | exact MO3 | exact FPLE2 | exact RAW
              | (unfold ARM_STACK_A in *; lia) | lia ]. }
    destruct GR as (ZC & VH4 & BR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & BLK4 & RA4 & RSA4).
    pose proof ZC as (MI4 & STA4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & RT4 & SZ4 & SW4 & SZV4 & GS4
                      & FRK4 & PR34 & ZP4).
    change (16 + 112) with 128 in *.
    assert (FRC4 : rw_cells psegs m4 (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi))
      by (apply (FRK4 _ _ FRC3); [lia| rewrite FSZw; lia]).
    assert (PR04 : presFA AI F (winVA F) m m4) by (eapply (ASpPres.presFA_trans AI F); [exact PR03| exact PR34]).
    assert (AK4 : afkA F m4) by exact (ASpKitS.afk_keepVA AI F m3 m4 AOK PR34 AK3).
    pose proof PEN3 as (PEN3m & PEN3r).
    assert (PEN4mK : forall L' RNG' st' LB', AHEAPa L' RNG' st' LB' m4 ->
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m4).
    { intros L' RNG' st' LB' HP4'. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
      all: first [ exact AOKs | exact ZP4 | exact HP3 | exact HP4' | exact PEN3m | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG
                 | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_DSLC
                 | exact ACI_ERRNO ]. }
    assert (PEN4r : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng RNG2)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN3r]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_le_r _ _ _ _ FPLE1 FPLE2) as FPLE02.
    destruct LR4 as (HA & LX4).
    set (c2 := A_sitesA.zgrowA_c c1 A 128) in *.
    set (d2 := A_zallocA.zgrantA d1 p 128) in *.
    pose proof (A_sitesA.zgrantA_fields d1 p 128) as (EA2 & EH2 & ET2 & EB2 & EP2 & EC2 & EL2).
    assert (LX4g : librepAx srep_defA srep_infA trepA tfpA m4 d2 (pws c2) ((p, A, 128) :: LA3) LBL3 HA).
    { eapply (LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m4 d1 d2); [| exact EH2| exact ET2| exact EB2].
      exact (LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TAR m4 d1 (pws c1) LA3 LBL3 HA (p, A, 128) LX4). }
    assert (MO4 : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HA) hp AI glob_shzA F RNG2 d2 s2' m4 c2
                    ((p, A, 128) :: LA3) LBL3 errv3).
    { split; [exact V4|]. split; [exact REL4|]. split; [exact WF4|]. split; [exact CH4|]. split; [exact SCR4|].
      split; [exact HP4|]. split; [exact LX4g|]. split; [exact AEF4|]. split; [exact SO4|].
      split; [exact PAY4|]. split; [exact CFG4|]. split; [exact IB13|]. split; [exact IB23|]. split; [exact IB33|].
      split; [exact ERR4|]. split; [exact UP4|]. split; [exact MI4|]. split; [exact STA4|]. split; [exact AUX4|].
      split; [exact RT4|]. split; [exact SZ4|]. split; [exact SW4|]. split; [exact SZV4|]. split; [exact GS4|].
      split; [exact VH4|]. split; [exact (PEN4mK _ _ _ _ HP4)| exact PEN4r]. }
    (* the             slot's stream representation, from the library at the old list *)
    pose proof LX4 as (_ & (_ & SLR4) & _).
    pose proof (SLR4 (N.to_nat slot) ltac:(lia)) as SL4.
    rewrite <- !nthN_nth, PWS1, NTH1 in SL4.
    unfold slot_repA in SL4. cbn [h_kind h_p h_n] in SL4. destruct SL4 as (_ & _ & _ & SRC4).
    pose proof (mf_pc _ _ _ MF1') as MFpc1. pose proof (mf_fe _ _ _ MF1') as MFfe1. pose proof (mf_prog _ _ _ MF1') as MFpg1.
    eapply (A_copyTA.copy_tail_genA RESV srep_defA srep_infA trepA tfpA hp AI glob_shzA ZKD ZKI HPUT NSITE_P NSITE_H TFP TAR PI
              SDF SIF TRF LVM GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG
              HCI (S := deflate_state) ZO_def K_DEF srep_defA def_blksA keep_def12A
              (fun hk st0 => Api14.deflateCopy14_m hk st0) tkD AddrA.f_deflateCopy STKD A_A12_head.A_DC12_RET_CPY
              A_A12_head.A_DC12_RET_NOTE A_A12_head.A_DC12_RET_HPUT A_A12_head.A_FMT_defcopy12A 12%N TRSD
              (DslBytes.s "def_copy rc="%string)
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_copy_rc
              _ _ _ _ _ DCOPY STKD_OK _ _ _ _ _ _ _ _ _ _
              F RNG RNG2 d d1 d2 s2' m m4 c2 p A LA3 LBL3 errv3 HA slot hnv pv z ds0 6
              (repeat (Z_to_bv 8 0) 112) T X sn st h2 fsv);
      [ exact AOK | exact ESP | exact FP | exact FPLE02 | exact MO4 | exact LX4
      | reflexivity | reflexivity | reflexivity
      | apply A_sitesA.zgrantA_dinv; [exact DI1| lia| exact LIVE]
      | change (d_prog d2) with (d_prog d1); rewrite MFpg1; exact PLP
      | replace 6 with (6 + 0) by reflexivity; eapply mf_trans; [exact MF1'| apply ATopKitA.mf_zgrantA; lia| lia| lia]
      | lia | exact ROOM | lia | unfold ARM_TICKS_MAX; lia
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR04| exact WVA]
      | exact SLT | exact HNR | exact PVR | exact NTH1 | exact PWS1 | exact SRC4 | exact BLK4
      | exact FSV | exact FRC4 | exact AK4 | exact FRM1 | exact ARS
      | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
      | apply Forall_forall; intros t Ht; apply atraces_inA; [exact ATR| apply TRSD_IN; exact Ht] ].
    Unshelve.
    (* the Gen hypotheses of the tail at arm 12: the object ZO_def, the note's format and tag, the three pieces *)
    all: lazymatch goal with
         | |- A_nsiteS.fmt_staticA _ _ = true => vm_compute; reflexivity
         | |- forall _, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.fp_calls _ _ _ = [] =>
             intros rcv; vm_compute; reflexivity
         | |- zlength _ <= 200 => vm_compute; discriminate
         | |- Forall _ _ => apply bytes_ok_s
         | |- 0 <= A_A12_head.A_DC12_RET_CPY < 2^64 /\ _ => unfold A_A12_head.A_DC12_RET_CPY; split; [cbn; lia| reflexivity]
         | |- 0 <= A_A12_head.A_DC12_RET_HPUT < 2^64 /\ _ => unfold A_A12_head.A_DC12_RET_HPUT; split; [cbn; lia| reflexivity]
         | |- _ =>
             first [ exact A_A12_head.dcA_cpy | exact A_A12_head.dcA_noted | exact A_A12_head.dcA_put
                   | exact A_copyL.zline_def_copy | exact mk_zt_def12A
                   | (intros mm L HA0 pv0 z0 s0' H; exact H)
                   | (intros t z0 s0' s1'' n0 H K; exact (mk_zt_def12A t z0 s0' s1'' n0 H K))
                   | (intros z0 s0'; left; split; [reflexivity| exists z0, s0'; reflexivity])
                   | (intros z0 s0'; reflexivity) ]
         end.
  Qed.

  (** r2 (    pattern for the ASan arms,        "How the walk is cut"): the budget lift's two model facts at op 12 *)
  Hypothesis BK12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def
    zser_inf (fun _ => True) 12%N.
  Hypothesis BKK12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def
    zser_inf (fun _ => True) 12%N.

  (** THE ROW:                 EDITION 2 (        ; RA-1), by ArmBudAS.arm_stmtAxTSB_of0 from the core [defcopy12_A] *)
  Theorem A_A12_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A12.A_A12_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A12.A_A12_stmt.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmBudAS.arm_stmtAxTSB_of0 RESV zstepD zkill_def zkill_inf zser_def
             zser_inf LIB hp AI glob_shzA exit_kitA 12%N defcopy12_A BK12 BKK12).
  Qed.
End DefCopy12A.
