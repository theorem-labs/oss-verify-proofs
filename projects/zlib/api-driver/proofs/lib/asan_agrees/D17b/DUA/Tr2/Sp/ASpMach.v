(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 of the machine
   record.        PENDING (          ). FOUR differences from the mover's twin (kept beside as .source), on the
   pattern of the ruler's own record for the plain original (Orig/DslSpec/ArmStmtP.arm_machP, its Orig r1):
   (1) ONE step field: [am_stepA : forall k, k < 28 -> k <> 27 -> ArmBudAS.arm_stmtAxTSB .. k] stands where the twin
       has am_stepA (B form, k <> 2, 22), am_step2A and am_step22A (TB form). The spine enters every arm at one
       place (fragment FL) and holds the frame record, the bound ac_sp F <= s0 and the budget there, so it can give
       them to every arm; an arm's top in the B, TB, S, T or x form lifts to it (ArmBudAS's six lifts). arm_machP
       has the same shape: am_step : forall k, k < 28 -> k <> 27 -> arm_stmtPxB k.
   (2) [ser_def_streamfA] has no patch-13 guard: the original's dsl_serialize has no window check, so the K_DEF
       serializer always returns its stream (ArmStmtP.ser_def_streamf, word for word over the ASan names).
   (3) [am_ser_refuseA] is GONE: the contract (ArmStmtA r3) has no ser_refuse_stmtA, the image no such path.
   (4) NEW, LAST: [lr_ser_nowin13A], arm_machP's lr_ser_nowin13 word for word: the MODEL's z_serD refuses a K_DEF
       stream where DslZlibD.dslp_win13 fires, the original machine does not, so the representation must show it
       never fires at a represented stream.
   Nothing else differs: the librep laws, the image-range fields, the destructors, the four serializers and
   am_ser_noneA are the twin's lines.
   r6 (       , C-ASan part 2,           ): the budget's B form, as U's arm_machU (ArmStmtU.arm_stmtUxB): am_stepA in
   ArmBudA2.arm_stmtAxB and am_step2A in ArmBudA2.arm_stmtAxTB (bud_pre LAST, bud_post of the result in the post).
   The arms lift to it by ArmBudA2's _of lemmas; arm 13 (A13_resetA's P form) only fits this form.
   r5 (         ,           , ArmStmtA r21): am_stepA covers k <> 2; NEW am_step2A, arm 2 in arm_stmtAxT's form
   (its uncompress2 window grant records a trace through target_run's frame record).
   r4 (         ,           ,       's ASK 1 / ASK 2): am_ser_noneA (ArmStmtA r19's ser_none_stmtA), LAST; the
   four serializers' post (ArmStmtA r19's ser_postA) keeps S's shadow.
              ((e) the ASan spine, r3 DRAFT,             r3 = r2 with lr_beginA's last premise the armed flag's cell, as
   pc-inflate's LibRepA ll_beginA states it (      ); r2 over ArmStmtA r9 / A_minvA r4 (         's H17): r2 = r1 with
   lr_frameA / lr_frame_sA / gs_frameA client-wise (A_minvA r4's text), aci_dslA / aci_armedA replaced by H17's five
   image-range fields (A_sitesA's ACI_* text), and gs_spineA's writable shadow narrowed to dsl.c's statics;
   r0          FITTED by                 ;
   r1 adds their two laws, lr_frame_sA and lr_arenaA, and the exit form: exit_kitA, am_stepA on arm_stmtAx,
   am_ser_refuseA): the ASan arm machine,
   the twin of ArmStmtU.arm_machU: the laws of the opaque library representation [librep] / [hp] that the spine uses,
   and the arm-side statements it calls (the 27 library arms, the two destructors, the four serializers). Statement
   only; the composition discharges it with the arm family's proofs (arm 27, mutate, stays a separate premise, as on U).
   - lr_frame / lr_vm / gs_frame / aci_file / aci_buf are A_minvA's Section hypotheses, word for word.
   - lr_begin / lr_statics / lr_fa_ready are U's over the ASan statics: separate globals (AddrA.d_sc_in .. d_sc_win,
     d_ihdr, d_fa_ready, d_dsl_alloc_armed) instead of U's PDSL_STATICS block.
   - The rest is U's over the ASan blocks (ablk3, A_minvA.lib_arenaA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudAS.   (* Orig/ r0: the one form asked of every arm *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).

(** the destructors' entries (A_hclearA's tail jumps) *)
Definition A_DEFLATE_END_M : Z := AddrA.f_deflateEnd.
Definition A_INFLATE_END_M : Z := AddrA.f_inflateEnd.

Section ASpMach.
  Context {rc : runConstT}.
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
  (** r1: ArmStmtA r8's exit cells (the refusing arms' walk into exit()) *)
  Variable exit_kitA : mem -> Prop.

  (** the serializers' streams. Orig/: the original has no patch 13: the K_DEF serializer always returns its stream
      (ArmStmtP.ser_def_streamf) *)
  Definition ser_def_streamfA (d : DS) (o : DslZlib.zobj) (n : Z) : option (list Z) :=
    match o with DslZlib.ZO_def z ds => Some (zser_def (d_t d) n z ds) | _ => None end.
  Definition ser_inf_streamfA (d : DS) (o : DslZlib.zobj) (n : Z) : option (list Z) :=
    match o with DslZlib.ZO_inf z st => Some (zser_inf (d_t d) n z st) | _ => None end.
  Definition ser_bytes_streamfA (d : DS) (o : DslZlib.zobj) (n : Z) : option (list Z) :=
    match o with DslZlib.ZO_raw bs | DslZlib.ZO_zbuf bs => Some bs | _ => None end.

  (** "after dsl_begin" on the D-side (ArmStmtU.begun_ok) *)
  Definition begun_okA (d : DS) : Prop :=
    Forall (fun e => e = h_empty) (d_h d) /\ d_blocks d = [] /\ DslZlib.zt_heads (d_t d) = [] /\ DslZlib.zt_ibufs (d_t d) = []
    /\ DslZlib.zt_ihdr (d_t d) = 0 /\ 1 <= DslZlib.zt_next_hid (d_t d).

  Record arm_machA : Prop := mkArmMachA {
    (** framing (A_minvA r4's LR_FRAME / LR_VM; r2: client-wise, bytes and writability of its own addresses) *)
    lr_frameA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    (** r1 (         's fit       ): the FINE frame, as U's lr_frame_s: dsl.c's own statics only (fa_ready .. sc_win,
        dsl_alloc_armed), so that librep crosses an allocation (           's counters sit in [A_DSLC_LO, A_DSLC_HI));
        r2: client-wise, as lr_frameA *)
    lr_frame_sA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (AddrA.d_fa_ready <= a < AddrA.d_sc_win + 32)
          \/ (AddrA.d_dsl_alloc_armed <= a < AddrA.d_dsl_alloc_armed + 32)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    lr_vmA : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
      d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL;
    (** r1: a fresh arena block (dsl_zalloc: joins the head of the chain and of [LA]) is invisible to it (U's lr_arena) *)
    lr_arenaA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL;
    (** clearing a slot with no library payload (dsl_hclear's empty / K_RAW / K_ZBUF exits) *)
    lr_clearA : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librep m (hclr i d) (set_nthN i ps 0) LA LBL;
    (** after dsl_begin: the four fresh zeroed scratch blocks in sc_in .. sc_win, fa_ready 1, ihdr zero, no library block *)
    lr_beginA : forall m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      begun_okA d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat ->
      DslZlib.zt_win (d_t d) = arr_make (Z.of_N DslZlib.SC_WIN) 0 ->
      rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))] ->
      rw_cells psegs m AddrA.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegs m AddrA.d_sc_win [C8 (wz (A4 + 16))] ->
      rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)] ->
      rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      (* r3 (pc-inflate's LibRepA fit,       ): the armed flag's cell, which lr_staticsA hands back *)
      (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]) ->
      librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [];
    (** once every slot is cleared (end of teardown) the library holds no block *)
    lr_emptyA : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [];
    (** dsl.c's statics are always some cells (dsl_end overwrites them blind); the armed flag a byte *)
    lr_staticsA : forall m d ps LA LBL, librep m d ps LA LBL ->
      (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
      /\ (exists cs, cells_size cs = 48%nat /\ rw_cells psegs m AddrA.d_ihdr cs)
      /\ (exists w, rw_cells psegs m AddrA.d_sc_in [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_out [C8 w])
      /\ (exists w, rw_cells psegs m AddrA.d_sc_dict [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_win [C8 w]);
    lr_fa_readyA : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)];
    (** the K_RAW / K_ZBUF payloads: [n] bytes at the slot's word, inside a non-scratch arena block *)
    lr_bytesA : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t;
    (** a live slot's kind and payload constructor agree; its word is what [hp] says *)
    lr_kindsA : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = DslZlib.K_DEF <-> exists z ds, h_p e = Some (DslZlib.ZO_def z ds))
      /\ (h_kind e = DslZlib.K_INF <-> exists z st, h_p e = Some (DslZlib.ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = DslZlib.K_RAW <-> exists bs, h_p e = Some (DslZlib.ZO_raw bs))
      /\ (h_kind e = DslZlib.K_ZBUF <-> exists bs, h_p e = Some (DslZlib.ZO_zbuf bs));
    lr_hp_noneA : forall pv, hp None pv <-> pv = 0;
    lr_hp_someA : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv;
    lr_hp_nzA : forall o pv, hp (Some o) pv -> 0 < pv;
    (** a library stream's z_stream (112 bytes at the slot's word) sits inside a non-scratch arena block *)
    lr_zstrmA : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arenaA LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t;
    (** the image globals' shadow and the stdout cells (A_minvA r4's GS_FRAME / ACI_FILE / ACI_BUF; r2: GS_FRAME
        client-wise over the interface's client image ranges) *)
    gs_frameA : forall m m', glob_shzA m ->
      (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
         m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
         /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
      glob_shzA m';
    aci_fileA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                           /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv;
    aci_bufA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                          /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv;
    (** r2 (         's G5, H17; A_sitesA's ACI_* text): every image cell MemInvAc and the spine name is a client image
        range of the heap interface, as the stdout cells are *)
    aci_dslcA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                           /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv;
    aci_errnoA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                            /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv;
    aci_gotstdA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA;   (* H35 *)
    aci_stdcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA;   (* H35 *)
    aci_auxvA : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                           /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv;
    (** r1: the composition's glob_shzA holds the shadow facts of the globals target_run itself touches
        (SpineStmtA.glob_shzS) and the writable shadow of dsl.c's statics (r2: not the whole image's, which the heap
        interface does not keep,          's G3); arms keep both (gs_frameA) *)
    gs_spineA : forall m, glob_shzA m -> glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO);
    (** the 27 library arms in the exit form (ArmStmtA r8's arm_stmtAx; arm 27, mutate, is the closure's separate
        premise, as on U); r6: in the B form (the budget's headroom LAST, its bound in the post) *)
    (** Orig/ r0: ONE field in ONE form (ArmBudAS.arm_stmtAxTSB: the frame record, the bound ac_sp F <= s0, the
        budget LAST; the budget's bound in the post). The twin's am_step2A / am_step22A are inside it *)
    am_stepA : forall k, (k < 28)%N -> k <> 27%N ->
      ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA k;
    (** the two destructors, entered with the z_stream's address [pv] of the stream in slot [i] *)
    am_kill_defA : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
      kill_stmtA librep hp AI glob_shzA A_DEFLATE_END_M (zkill_def z ds) pv F i d;
    am_kill_infA : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_inf z st) ->
      kill_stmtA librep hp AI glob_shzA A_INFLATE_END_M (zkill_inf z st) pv F i d;
    (** the four serializers *)
    am_ser_defA : ser_stmtA librep hp AI glob_shzA DslZlib.K_DEF ser_def_streamfA;
    am_ser_infA : ser_stmtA librep hp AI glob_shzA DslZlib.K_INF ser_inf_streamfA;
    am_ser_rawA : ser_stmtA librep hp AI glob_shzA DslZlib.K_RAW ser_bytes_streamfA;
    am_ser_zbufA : ser_stmtA librep hp AI glob_shzA DslZlib.K_ZBUF ser_bytes_streamfA;
    (** r4 (      's ASK 1): dsl_serialize's default case, a live slot without a payload (ArmStmtA r19) *)
    am_ser_noneA : ser_none_stmtA librep hp AI glob_shzA;
    (** Orig/ r0, LAST (arm_machP's lr_ser_nowin13, word for word): the model's z_serD refuses a K_DEF stream when
        patch 13's window check fires (DslZlibD.dslp_win13); the ORIGINAL has no such check, so the representation
        must show it never fires at a represented stream *)
    lr_ser_nowin13A : forall m d ps LA LBL i z ds, librep m d ps LA LBL ->
      h_p (nthN i (d_h d) h_empty) = Some (DslZlib.ZO_def z ds) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.dslp_win13 ds = false
  }.
End ASpMach.
