(*                      (            ;     ;        RA-1 / RA-2;                   approved the route): THE PROOF OF ROW
   A_A21 (ASan arm 21, dsl.c OP_INF_QUERY, inlined in target_run of the r2 ASan pin         ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A21_proof. Statement:                 EDITION 2 (        , placed at
   D17b/DUA/Tr2/Seg/A_A21): A_A21_stmt := ArmBudAS.arm_stmtAxTSB .. (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA
   ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA .. 21. Theorem A_A21_proof closes it.
   THE MODEL is r2's op (       R4;                             op_inf_query_r2, placed at                              ):
   want_inf ; NULL -> DSL_SKIP ; mark := inflateMark_m st ; note "inf_query mark=%ld\n" ; mark = -65536 ? LIBERR : OK.
   No flag read, no slot store (inflateMark does not change the stream). NOT the 11-15 op ZArmsGen.op_inf_query (8 calls).
   THE PATH, over my placed walk                            (          a21A_s1 .. a21A_s4):
   - a21A_s1: want_inf(V, NULL) (WSITE, hn = 0);
   - a21A_s2: s == NULL -> the r2 SKIP tail +0x2ba0 (         's Sp/A_tr_skipA           arm_skipQA / arm_skipQ_introA /
     arm_skipQ_closeA, over Pf/A_A16_walk.sdA_skip); else inflateMark(s) (MARK, Zi/ZiPureStmtA.inflateMark_stmtA, read-only:
     the slot re-filed with the SAME state by REFILE_S, [call_closeI21] + [refile_same21], as        's A21_topA);
   - a21A_s3: dsl_note(V, "inf_query mark=%ld\n", mark) (NOTE, A_nsiteS.note_siteA_stmt, no stacked word);
   - a21A_s4: s8 = (mark == -65536), s6 from frame slot 456, THE TAIL ENTRY (A_tr_closeA.arm_tailQA).
   The structure is          's r2 A19_topA.iprime_A (        , its r2 conventions: arm_regsA fixes s6 / s10, the tail
   and skip closes take gp tp s0, RA-2's LAWS bundle) with the reads and the store removed; [callpreI19] and
   [blk_ivlsIA_forall19] are A19_topA's (imported,    ); [refile_same21] and [call_closeI21] are        's A21_topA's
   (           relabel e12), word for word (call_closeI21 plus one r2 unfold); the note's format and line lemmas are my plain P_A21_proof's (        ), with
   the A suffix. The core arm21_A is arm_stmtA at the RA-1 instance, lifted by arm_stmtAx_of and ArmBudAS.arm_stmtAxTSB_ofX
   (PS := True) with BK21 / BKK21 (   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateCarDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateCarrier.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_irwStmt ZiPureStmtA A_leafStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsInf1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ShadowKitA A_nsiteS ArmKitM1A ArmKitM2A ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wisiteS A_ksiteS A_ksiteA LibRepAP A_refileIS A_refileA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA A8_axA A_inlrdPA A_tr_tailA A_tr_closeA AFrameWA ASpPres AFpZoneA ATopKitA ASpKitS A4_ubA A38_kitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_zfmts Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.   (* RA-2: the laws bundle *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_skipA.      (* r2: the SKIP tail's close (         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A19_topA.        (* callpreI19, blk_ivlsIA_forall19, sdecZ_lengthP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A21_walk.      (* my placed walk a21A_s1 .. a21A_s4 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sites.Ops Require Op21_r2.   (* R4: r2's op 21 (image-free) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudAS ArmBudA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A21.          (* the row's statement, edition 2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.

(* VERBATIM:         A21_topA (           e12) l.72-79: a re-file with the slot's own content is the identity *)
Lemma refile_same21 : forall (d : DS) slot z st hn, (N.to_nat slot < length (d_h d))%nat ->
  nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
  A_refileIS.refile_iA d slot z st hn = d.
Proof.
  intros d slot z st hn Hi E. unfold A_refileIS.refile_iA. rewrite <- E.
  rewrite set_nthN_set_nth, nthN_nth, A_hsiteA.set_nth_nth_errorA by (apply nth_error_nth'; exact Hi).
  destruct d; reflexivity.
Qed.

(** the note's format and line (dsl.c fa6ddf48 l.1395): my plain P_A21_proof's (         l.222-242), A suffix *)
Definition FMT_inf_query_markA : list Z := str "inf_query mark=%ld" ++ [10; 0].   (* with its NUL *)
Definition query_line_r2A (mark : Z) : list Z := DslBytes.s "inf_query mark="%string ++ sdecZ mark ++ DslZlib.nl.

Lemma line_inf_query_markA : forall mark, -2^63 <= mark < 2^63 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.renders FMT_inf_query_markA
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_li mark] (query_line_r2A mark).
Proof.
  intros mark R. unfold FMT_inf_query_markA, query_line_r2A, DslZlib.nl.
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.pp_line.
Qed.

Lemma query_line_r2A_len : forall mark, 1 <= zlength (query_line_r2A mark) <= 239.
Proof.
  intros mark. unfold query_line_r2A, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (A19_topA.sdecZ_lengthP mark) as L1. cbv delta [DslBytes.byte] in L1.
  generalize dependent (sdecZ mark). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.

Lemma query_line_r2A_bytes : forall mark, Forall (fun ch => 0 <= ch < 256) (query_line_r2A mark).
Proof.
  intros. unfold query_line_r2A, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Section InfQueryA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  (* the concrete representation's frame / VM laws (proved for LibRepFullA: A_libfullA) *)
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.

  (** the arm family has r2's op 21 at index 21 (       R4;                  ) *)
  Hypothesis Z21 : zstepD 21%N = Op21_r2.op_inf_query_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** RULING RA-2: the ASan laws as ONE bundle (sites/asan/AsanLawsA_r2); the 11-15 laws are its fields *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (* transparent (Defined): inlined when the Section closes, so the closed theorems take LAWS, not three laws *)
  Let GS_ACI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.gs_frame_lawA_r2 AI glob_shzA.
  Proof. destruct LAWS; assumption. Defined.
  Let ACI_FILE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.aci_file_lawA_r2 AI.
  Proof. destruct LAWS; assumption. Defined.
  Let ACI_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.aci_buf_lawA_r2 AI.
  Proof. destruct LAWS; assumption. Defined.
  (** the sites: want_inf, the note; the slot's re-file after an in-place call *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis REFILE_S : A_refileIS.refile_infSA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA hp AI
                          glob_shzA.
  (** the call (Zi/ZiPureStmtA: inflateMark, read-only) *)
  Hypothesis MARK : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA.inflateMark_stmtA.

  (**         A21_topA (           e12) l.280-359, word for word plus ONE r2 line (unfold ARM_STACK_A in S1R): A WHOLE LIBRARY CALL ON THE SLOT FROM s1, CLOSED: it wrote
      nothing ([W = []]) or inside the stream's footprint, and below s1; the slot re-filed with the stream's new state
      (REFILE_S), target_run's frame and the locals kept *)
  Lemma call_closeI21 : forall F RNG d s m m' c LA LBL errv HA (slot : N) z st st' hn pv (W : list (Z * Z))
      T X hv sn sti h2 fsv,
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    (W = [] \/ W = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA (LibRepA.bmapA (d_blocks d) LBL) pv st) ->
    munch (W ++ [(ac_lo F, ac_s1 F)]) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) (ac_s1 F) ->
    ZiRepA.srep_infA m' (LibRepA.bmapA (d_blocks d) LBL) HA pv z st' -> LibRepA.inf_blksA st' = LibRepA.inf_blksA st ->
    (LibRepA.CARS st -> LibRepA.CARS st') -> (is_head st' = 0 \/ is_head st' = is_head st) ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn sti h2 fsv m -> afkA F m ->
    MemInvAo LIB hp AI glob_shzA F RNG (A_refileIS.refile_iA d slot z st' hn) s m' c LA LBL errv
    /\ presFA AI F (winVA F) m m' /\ dinv (A_refileIS.refile_iA d slot z st' hn)
    /\ LIBX m' (A_refileIS.refile_iA d slot z st' hn) (pws c) LA LBL HA
    /\ aframeA F T X hv sn sti h2 fsv m' /\ afkA F m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv HA slot z st st' hn pv W T X hv sn sti h2 fsv AOK ESP MO LX DI SLT NTH PWS EW
           MU WM MI' RT' STK' SREP' BLK CRS HD FSV AF AK.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & AEF & _).
    fold (LBa F LA LBL) in HP.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO.
    unfold ARM_STACK_A in S1R.   (* r2: layout38A states S1R over ARM_STACK_A (as A19_topA l.304) *)
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    set (L := LibRepA.bmapA (d_blocks d) LBL) in *.
    (* the slot's block, the stream's blocks *)
    pose proof LX as (_ & (_ & SLR) & _).
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLR (N.to_nat slot) SLT') as SL.
    rewrite <- !nthN_nth, PWS, NTH in SL.
    unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & _ & ILA & _).
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (FWB0 : Forall (fun iv : Z * Z => exists b, In b (LA ++ LBL) /\ ab3_addr b <= fst iv
                                               /\ snd iv <= ab3_addr b + ab3_size b)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA L pv st)).
    { constructor.
      - exists sblk. split; [apply in_or_app; left; apply In_lib_arenaA; apply LibRepAP.pay_arenaA_sub; exact INsblk|].
        cbn [fst snd]. clear - EPV SBSZ. lia.
      - apply A19_topA.blk_ivlsIA_forall19. intros b blk Hb E. exists blk.
        split; [apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ E)| cbn [fst snd]; lia]. }
    assert (FW1_0 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileIS.strm_XIA L pv st a)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA L pv st)).
    { constructor.
      - intros a Ha. left. unfold LibRepA.fp_strmA. cbn [fst snd] in Ha. lia.
      - apply A19_topA.blk_ivlsIA_forall19. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
        split; [exact Hb|]. split; [exact E| exact Ha]. }
    assert (FW1 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileIS.strm_XIA L pv st a) W)
      by (destruct EW as [-> | ->]; [constructor| exact FW1_0]).
    assert (FWB : Forall (fun iv : Z * Z => exists b, In b (LA ++ LBL) /\ ab3_addr b <= fst iv
                                             /\ snd iv <= ab3_addr b + ab3_size b) W)
      by (destruct EW as [-> | ->]; [constructor| exact FWB0]).
    pose proof (A8_tailA.call_frame_okA AI F RNG s LA LBL m m' _ _ (ac_s1 F) AOKs HP MU WM FW1
                  ltac:(clear - ESPn; lia)) as ZPC.
    pose proof (A8_tailA.call_heapA AI F RNG s LA LBL m m' _ (ac_s1 F) AOKs HP MU WM FWB
                  ltac:(clear - S1R ESPn; lia)) as HP'.
    assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrA.img_hi <= fst iv) W).
    { eapply Forall_impl; [| exact FWB]. intros iv (b & Hb & X1 & X2).
      assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact Hb).
      pose proof (blkA_range AI _ _ _ F LA LBL m b HP HbL) as (Xa & _ & Xb).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in Xa. clear - Xa Xb X1 X2. lia. }
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d).
    { eapply (ATopKitA.aef_cells_munchNA _ m m' d AEF MU WM).
      apply Forall_app. split; [eapply Forall_impl; [| exact FWL]; intros iv Xa; exact (proj2 Xa)|].
      constructor; [cbn [fst snd]; clear - S1R AL; lia| constructor]. }
    destruct (REFILE_S F RNG d s m m' c LA LBL errv HA slot z z st st' hn pv (ac_s1 F)
                AOKs MO LX DI SLT NTH PWS ltac:(clear - S1R; lia) ltac:(clear - ESPn; lia)
                ZPC HP' AEF' MI' RT' STK' SREP' BLK CRS HD)
      as (MO' & PR & DIR & LXR).
    assert (AF' : aframeA F T X hv sn sti h2 fsv m').
    { apply (A4_ubA.aframe_keep4A F T X hv sn sti h2 fsv _ m m' FSV AF MU WM).
      apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
      - eapply Forall_impl; [| exact FWL]. intros iv (Xa & Xb). right. clear - Xa S1R. lia.
      - constructor; [cbn [fst snd]; right; lia| constructor]. }
    split; [exact MO'|]. split; [exact PR|]. split; [exact DIR|]. split; [exact LXR|].
    split; [exact AF'| exact (ASpKitS.afk_keepVA AI F m m' AOK PR AK)].
  Qed.

  (** THE STATEMENT: the contract's arm_stmtA at k = 21, word for word *)
  Theorem arm21_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 21%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the tail entry or to the SKIP tail, then the closes ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (fun p s' RNG' ms' =>
                 A_tr_closeA.arm_tailQA LIB hp AI glob_shzA F RNG 21%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                   p s' RNG' ms'
                 \/ A_tr_skipA.arm_skipQA LIB hp AI glob_shzA F RNG 21%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                      p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ. destruct HQ as [HQ|HQ].
         - exact (A_tr_closeA.arm_tailQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                    F RNG 21%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                    a d' s' RNG' ms' HQ).
         - exact (A_tr_skipA.arm_skipQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                    F RNG 21%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                    a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold VSIZE in VLO. unfold ARM_STACK_A in S1R.
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 21%N d) with (zstepD 21%N d).
    rewrite Z21. unfold Op21_r2.op_inf_query_r2.
    (* ---- target_run's frame, split at the out slot (the form want_inf's site takes) ---- *)
    pose proof AF as AF0c. unfold aframeA, aframe_cells in AF0c.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FLO8 : Z.of_nat (cells_size flo) mod 8 = 0) by (subst flo; rewrite aflo_cells_size; reflexivity).
    assert (FLO : Z.of_nat (cells_size flo) = 568) by (subst flo; rewrite aflo_cells_size; reflexivity).
    (* ==== a21A_s1: a0 = V ; a1 = NULL ; jal want_inf ==== *)
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 21%N) with A_A21_walk.A21_ENTRY.
    eapply (A_A21_walk.a21A_s1 FR fc (ac_s1 F) (V_A F) _ RNG m).
    apply evt_done.
    (* ==== w <- want_inf (WSITE, hn = 0) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (WSITE F RNG d s m c LA LBL errv 0 (ac_s1 F) flo fhi hv);
        [ exact AOKs | exact FP | exact MO0 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | exact PLP | exact ROOM | exact ARS | exact AF0c
        | rewrite (FSZw hv); lia
        | clear - FLO ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wisiteS.WI_STACK_A, KILL_STACK_A; lia
        | left; reflexivity
        | exact FLO8
        | unfold A_A21_walk.A21_RET_WI; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wisiteS.wiA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR3 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd].
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    assert (HV0 : hv' = hv) by (destruct w as [[[[slot0 hn0] z0] st0]|];
                                 [destruct WR as (_ & _ & _ & _ & _ & Xh); cbn [Z.eqb] in Xh; exact Xh
                                 | destruct WR as (_ & Xh); exact (Xh eq_refl)]).
    subst hv'.
    assert (PVR : 0 <= pv < 2^64)
      by (destruct w as [[[[slot0 hn0] z0] st0]|]; [destruct WR as (Xh & _); lia| destruct WR as [-> _]; lia]).
    assert (AF3 : aframeA F T X hv sn st h2 fsv m3) by exact FRC3.
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m m3 AOK PR3 AK).
    (* ==== a21A_s2: the NULL test (no machine write) ==== *)
    apply im_prefix.
    eapply (A_A21_walk.a21A_s2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 pv); [ exact PVR | | ].
    - (* ======== pv = 0: no stream: SKIP, by the r2 SKIP tail +0x2ba0 (A_tr_skipA) ======== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WR as (Xh & _); exfalso; lia|].
      apply evt_done. cbv beta iota.
      apply A_hsiteA.implMDA_retD'.
      apply evt_done. cbv beta. right.
      rewrite A_A21_walk.A21_SKIP_eq.
      eapply (A_tr_skipA.arm_skipQ_introA LIB hp AI glob_shzA F RNG RNG1 21%N d d1 s1' T X hv sn st h2 fsv m m3).
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG1 d d1 s1' m m3 _ T X hv sn st h2 fsv 1);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC3 | exact AF3 | exact AK3
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR3| exact WVA]
        | exact DI1 | exact MF1' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ].
    - (* ======== pv <> 0: the stream: inflateMark(s), the note ======== *)
      intros PN.
      destruct w as [[[[slot hnv] z] ist]|]; [| destruct WR as [PV0 _]; exfalso; lia].
      destruct WR as (PVP & SLT & HNR & NTH1 & PWS1 & _).
      apply evt_done. cbv beta iota zeta.
      set (mark := InflateApi2.inflateMark_m ist) in *.
      (* ---- the slot at d1 / c1 ---- *)
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA7 & LBL7 & errv7 & MO7).
      pose proof MO7 as (_ & _ & _ & _ & _ & HP7 & LR7 & AEF7 & _).
      fold (LBa F LA7 LBL7) in HP7.
      destruct LR7 as (HA & LX7).
      pose proof LX7 as (_ & _ & _ & _ & _ & _ & HL16 & _).
      assert (HL : (N.to_nat slot < length (d_h d1))%nat) by lia.
      destruct (A19_topA.callpreI19 AI glob_shzA F RNG1 d1 s1' m3 c1 LA7 LBL7 errv7 HA slot z ist hnv pv (ac_s1 F)
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA.ILEAF_STACK_A (wz A_A21_walk.A21_RET_MARK) fc1
                  AOKs FP1 MO7 LX7 SLT NTH1 PWS1
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA.ILEAF_STACK_A; lia)
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiPureStmtA.ILEAF_STACK_A; clear - ESPn; lia)
                  ltac:(clear - ESPn; lia)
                  ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia)
                  ltac:(unfold A_A21_walk.A21_RET_MARK; rewrite unsigned_lit by (cbn; lia); reflexivity) FRM1)
        as (SR1 & ZP1 & SA1 & ZF1).
      (* ==== inflateMark(s) (MARK; read-only) ==== *)
      apply im_prefix.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (MARK RNG1 m3 (LibRepA.bmapA (d_blocks d1) LBL7) HA FR1 fc1); [exact SR1 | exact ZP1 | exact SA1 | exact ZF1]. }
      cbv beta. intros ms9 (MKR & PO9).
      destruct PO9 as (p0 & p1 & p2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & p3 & p4 & p5 & p6 & fc9 & m9 & -> & FRM9
                       & MU39 & WM39 & MI9 & RT9 & STK9 & SZS9 & SREP9).
      rewrite (unsigned_lit (ac_s1 F)) in MU39, STK9 by (clear - S1R; lia).
      destruct (call_closeI21 F RNG1 d1 s1' m3 m9 c1 LA7 LBL7 errv7 HA slot z ist ist hnv pv [] T X hv sn st h2 fsv
                  AOK ESP MO7 LX7 DI1 SLT NTH1 PWS1 (or_introl eq_refl) MU39 WM39 MI9 RT9 STK9 SREP9 eq_refl (fun x => x)
                  (or_intror eq_refl) FSV AF3 AK3)
        as (MO9 & PR39 & DI9 & LX9 & AF9 & AK9).
      rewrite (refile_same21 d1 slot z ist hnv HL NTH1) in MO9, DI9, LX9.
      pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m9 c1)
                    (ex_intro _ LA7 (ex_intro _ LBL7 (ex_intro _ errv7 MO9)))) as MC9.
      (* ---- the meter (the model wrote nothing since want_inf) ---- *)
      assert (PCR : d_pc d1 <= d_fe d1)
        by (pose proof (mf_pc _ _ _ MF1') as Xa; pose proof (mf_fe _ _ _ MF1') as Xb; clear - Xa Xb RM1 RM2 RM3; lia).
      assert (OBR : d_out_bytes d1 + 239 < 2^63)
        by (pose proof (mf_out_bytes _ _ _ MF1') as Xa; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - Xa RM3; lia).
      (* ==== a21A_s3: s2 = mark ; dsl_note(V, "inf_query mark=%ld\n", mark) (NOTE) ==== *)
      eapply (A_A21_walk.a21A_s3 FR1 fc9 (ac_s1 F) (V_A F) _ RNG1 m9 (wz mark)).
      apply evt_done.
      change (DslBytes.s "inf_query mark="%string ++ sdecZ mark ++ DslZlib.nl) with (query_line_r2A mark).
      apply A_hsiteA.implMDA_bindD_cps.
      eapply im_mono.
      { eapply (NOTE F RNG1 d1 s1' m9 c1 FMT_inf_query_markA (query_line_r2A mark)
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_li mark]
                  A_A21_walk.A_FMT_inf_queryA (ac_s1 F) []);
          [ exact AOKs | exact FP1 | exact MC9 | exact SMF0 | exact SMF3
          | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1R; lia
          | vm_compute; reflexivity
          | cbn [A_nsiteS.args_staticA app];
            split; [split; [exact MKR| rewrite Z_to_bv_unsigned; reflexivity]| exact I]
          | apply line_inf_query_markA; exact MKR
          | vm_compute; reflexivity
          | apply query_line_r2A_len | apply query_line_r2A_bytes | exact OBR | exact FRM9 ]. }
      cbv beta. intros [[] d10] s10' RNG10 ms10 (FPLE10 & PO10).
      destruct PO10 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR10 & fc10 & m10 & -> & FRM10
                       & Ed10 & MC10 & PR910 & MU10 & WM10 & KP10).
      cbn [fst snd] in Ed10, MC10 |- *. subst d10. cbv beta.
      set (l1 := query_line_r2A mark) in *.
      change (A_nsiteS.vnote_dA true l1 d1) with (vnote_d true l1 d1) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply query_line_r2A_len).
      assert (DI10 : dinv (vnote_d true l1 d1)) by (apply vnote_d_dinv; [clear - LL1; lia| exact OBR| exact DI1]).
      assert (MF010 : mf 2 d (vnote_d true l1 d1)).
      { replace 2 with (1 + 1) by reflexivity.
        eapply mf_trans; [exact MF1'| apply vnote_d_mf; [clear - LL1; lia| exact PCR]| lia| lia]. }
      assert (FPLE010 : fpk (ac_L F) RNG RNG10)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLE10]).
      assert (FP10 : fpA F RNG10)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG10 RNG _ _ m AOKs HP FPLE10 FP1).
      destruct (A38_kitA.frame_rngs38A F RNG10 AOK ESP FP10) as (RSo10 & RIMG10).
      (* ---- at m10: target_run's frame (at or above sp: the note keeps it), the locals, the preservation ---- *)
      assert (AF10 : aframeA F T X hv sn st h2 fsv m10).
      { pose proof AF9 as AF9c. unfold aframeA in AF9c |- *.
        eapply A_hsiteA.rw_cells_agreeA; [exact AF9c|]. intros a Ha.
        rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KP10. clear - Ha S1R. lia. }
      assert (AK10 : afkA F m10) by exact (ASpKitS.afk_keepVA AI F m9 m10 AOK PR910 AK9).
      pose proof (A_tr_skipA.aframe_skip_slotA F T X hv sn st h2 fsv m10 AF10) as C456_10.
      assert (PR010 : presFA AI F (winVA F) m m10).
      { eapply (ASpPres.presFA_trans AI F); [exact PR3|].
        eapply (ASpPres.presFA_trans AI F); [exact PR39| exact PR910]. }
      assert (RCV : 0 <= (if mark =? - 65536 then DSL_LIBERR else DSL_OK) <= 2)
        by (unfold DSL_LIBERR, DSL_OK; destruct (mark =? - 65536); lia).
      (* ==== ret (mark = -65536 ? LIBERR : OK): a21A_s4 (s8 = (mark == -65536) ; s6 from the frame) and the tail ==== *)
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A21_walk.a21A_s4 FR10 fc10 (ac_s1 F) (V_A F) _ RNG10 m10 mark (wz SHB));
        [ exact MKR | clear - S1R; lia | clear - S1R; lia | exact C456_10
        | exact (RSo10 456 ltac:(lia) ltac:(lia)) | ].
      intros y10.
      replace (wz (if mark =? - 65536 then 1 else 0)) with (wz (if mark =? - 65536 then DSL_LIBERR else DSL_OK))
        by (unfold DSL_LIBERR, DSL_OK; reflexivity).
      apply evt_done. cbv beta. left.
      eapply (A_tr_closeA.arm_tailQ_introA LIB hp AI glob_shzA F RNG RNG10 21%N (if mark =? - 65536 then DSL_LIBERR else DSL_OK)
                d (vnote_d true l1 d1) s10' T X hv sn st h2 fsv m m10);
        [ exact RCV | ].
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG10 d (vnote_d true l1 d1) s10' m m10 _ T X hv sn st h2 fsv 2);
        [ exact FPLE010 | exact FP10 | exact ESP | exact AOK | exact MC10 | exact AF10 | exact AK10
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR010| exact WVA]
        | exact DI10 | exact MF010 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM10 ].
  Qed.

  (** the machine record's form, by the contract's own lift *)
  Theorem arm21_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 21%N.
  Proof. apply arm_stmtAx_of. exact arm21_A. Qed.

  (** the budget lift's two pure model facts for op 21 (   ; the composition discharges them,    ) *)
  Hypothesis BK21 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.
  Hypothesis BKK21 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 21%N.

  (**                 edition 2's A_A21_stmt, its body word for word *)
  Theorem A_A21_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf
      (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 21%N.
  Proof.
    eapply ArmBudAS.arm_stmtAxTSB_ofX with (PS := fun _ => True);
      [ intros; exact I | exact arm21_Ax | exact BK21 | exact BKK21 ].
  Qed.

                                           
  Theorem A_A21_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A21.A_A21_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A21.A_A21_stmt. exact A_A21_body. Qed.
End InfQueryA.
