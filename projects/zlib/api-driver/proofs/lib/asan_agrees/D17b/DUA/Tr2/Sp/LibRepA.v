(* pc-inflate (the ASan librep instance, r0 STATEMENTS,           ;           item 3,          's census 4.1): the ASan
   twin of                  The library representation [librepA] over the ASan blocks (ablk3 = (model pointer,
   address, request size)), generic in the three representations M2 provides (srep_defA, srep_infA, trepA with its
   footprint tfpA); the laws those must satisfy; and the law texts the ASan consumers already take as hypotheses, so
   that the composition discharges them with no consumer change:
   - [lib_lawsA]: arm_machA's fifteen lr_* fields (          's DUA/Sp/ASpMach r2), word for word. They contain
     A_minvA r5's LR_FRAME / LR_VM, A_sitesA's LR_FRAMEc / LR_ARENA, A_hsiteA's LR_CLEAR / LR_KINDS / LR_HP_* /
     LR_ZSTRM and A_fr_E0a's LR_EMPTY / LR_STATICS / LR_FA_READY. ONE premise is added, to [ll_beginA]: the armed
     flag's cell, which [ll_staticsA] hands back (arm_machA r2's lr_beginA does not give it, so no librep meets both);
   - [lr_file_stmtA]: A_hsiteA's LR_FILE, word for word (U: ArmStmtU.lr_file_stmt, outside the record);
   - the discharge statements: [LIB_LAWS_A] at librepA; [LIB_LAWS_AH] and [LR_FILE_AH] at a FIXED header map
     ([librepAH]; U's route X: the file law reads the          before the payload's grant at the same map, so it holds
     at librepAH only); [ARM_OF_H_A] lifts an arm proved at every fixed map to librepA (U's arm_stmtUx_of_H);
   - the update laws the arms' re-file and kill sites take ([LU_REPLACE_A], [LU_SAME_A], [LU_KILL_A]; U's lu_ laws).
   What differs from U:
   - the blocks are ablk3 triples (U: mallocng's block records); the block map [bmapA] returns them;
   - frames are client-wise (A_minvA r4, note sitegaps-0403 G2): a frame keeps the bytes AND the writability
     ([keepsA]); a stream's representation may also read the shadow of its z_stream and of its blocks
     ([with_shadowA]), which LR_FRAME's shadow clause covers; the tables read no shadow (U's trep_fp), so a fresh byte
     payload need only miss ihdr and the older arena, as LR_FILE's premise says;
   - dsl.c's statics are separate globals (AddrA.d_dsl_alloc_armed, d_fa_ready, d_ihdr, d_sc_in .. d_sc_win), not U's
     88-byte block: [statics_cellsA], [fa_ready1A], and trepA's ihdr cells;
   - LibInvD's block ids, LibRepU's slot helpers and its zt_slot_ok are restated here (convertible), and ASpMach's
     begun_okA, so that no U-image file and no unlaid file enters; ZtInvU.ztinv is pointer-generic and used as is.
   Statements only: the proofs follow the fit. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.                  (* the pointer-generic model invariants *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.             (* hfit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateCarDef.  (* CAR *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateCarReq.  (* revision 8 (zlib 1.4): CARq, CARw *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS.            (* pay_arenaA, hput_eA: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZHooksD.   (* KitFacts: set_nth *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** The block map over the ASan blocks (U's lbl_rel / bmap / lrem / brem) *)
(* ===================================================================== *)
(** the library's heap blocks are the D-state's block table entry by entry (same model pointer, same request size, same
    order) *)
Fixpoint lbl_relA (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : Prop :=
  match bl, LBL with
  | [], [] => True
  | (b, (p, n)) :: bl', blk :: LBL' => fst (fst blk) = p /\ ab3_size blk = n /\ lbl_relA bl' LBL'
  | _, _ => False
  end.
Fixpoint bmapA (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) : option ablk3 :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then Some blk else bmapA bl' LBL' b
  | _, _ => None
  end.
(** removing the entry of id [b] from both lists, at the same position; a sequence of removals (the destructor's frees) *)
Fixpoint lremA (b : N) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : list ablk3 :=
  match bl, LBL with
  | (b', _) :: bl', blk :: LBL' => if (b' =? b)%N then LBL' else blk :: lremA b bl' LBL'
  | _, _ => LBL
  end.
Definition bremA (b : N) (bl : list (N * (aptrA * Z))) : list (N * (aptrA * Z)) :=
  match blk_lookup b bl with Some _ => blk_remove b bl | None => bl end.
Fixpoint lremsA (F : list N) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : list ablk3 :=
  match F with [] => LBL | b :: F' => lremsA F' (bremA b bl) (lremA b bl LBL) end.
Fixpoint bremsA (F : list N) (bl : list (N * (aptrA * Z))) : list (N * (aptrA * Z)) :=
  match F with [] => bl | b :: F' => bremsA F' (bremA b bl) end.

(* ===================================================================== *)
(** ** The nullness token, kinds and block ids (U's hpU / kind_of; LibInvD's ids), restated *)
(* ===================================================================== *)
Definition hpA (o : option zobj) (pv : Z) : Prop := match o with None => pv = 0 | Some _ => 0 < pv < 2^64 end.
Definition kind_ofA (o : option zobj) : Z :=
  match o with None => 0 | Some (ZO_raw _) => K_RAW | Some (ZO_zbuf _) => K_ZBUF | Some (ZO_def _ _) => K_DEF
          | Some (ZO_inf _ _) => K_INF end.
Definition oblkA (b : option N) : list N := match b with Some b => [b] | None => [] end.
Definition def_blksA (ds : deflate_state) : list N :=
  ds_self_blk ds :: oblkA (ds_window_blk ds) ++ oblkA (ds_prev_blk ds) ++ oblkA (ds_head_blk ds)
  ++ oblkA (ds_pending_buf_blk ds).
Definition inf_blksA (st : inflate_state) : list N := is_self_blk st :: oblkA (is_window_blk st).
Definition obj_blksA (o : option zobj) : list N :=
  match o with Some (ZO_def _ ds) => def_blksA ds | Some (ZO_inf _ st) => inf_blksA st | _ => [] end.
Definition slots_blksA (h : list (handle zobj)) : list N := flat_map (fun e => obj_blksA (h_p e)) h.

(* ===================================================================== *)
(** ** Footprints and the client-wise frame                               *)
(* ===================================================================== *)
(** the blocks a list of ids names under a block map *)
Definition fp_blksA (L : N -> option ablk3) (ids : list N) (a : Z) : Prop :=
  exists b blk, In b ids /\ L b = Some blk /\ ab3_addr blk <= a < ab3_addr blk + ab3_size blk.
(** the z_stream struct at the slot's word *)
Definition fp_strmA (pv a : Z) : Prop := pv <= a < pv + 112.
(** the addresses of [P] and their shadow bytes *)
Definition with_shadowA (P : Z -> Prop) (a : Z) : Prop := P a \/ exists a', P a' /\ a = shadow_of a'.
(** a change from [m] to [m'] keeps the bytes and the writability at every address of [P] (A_minvA r4's LR_FRAME form) *)
Definition keepsA (m m' : mem) (P : Z -> Prop) : Prop :=
  forall a, 0 <= a < 2^64 -> P a ->
    m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
(** dsl.c's ihdr: 48 bytes *)
Definition ihdr_rangeA (a : Z) : Prop := AddrA.d_ihdr <= a < AddrA.d_ihdr + 48.

(** the z_stream's four cursor cells (U's zs_curw / cur_ivl, AddrA's offsets) *)
Definition zs_curwA (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegs m (pv + AddrA.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrA.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegs m (pv + AddrA.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrA.o_z_stream__avail_out) [C4 ao].
Definition cur_ivlA (pv a : Z) : Prop :=
  (pv + AddrA.o_z_stream__next_in <= a < pv + AddrA.o_z_stream__next_in + 8)
  \/ (pv + AddrA.o_z_stream__avail_in <= a < pv + AddrA.o_z_stream__avail_in + 4)
  \/ (pv + AddrA.o_z_stream__next_out <= a < pv + AddrA.o_z_stream__next_out + 8)
  \/ (pv + AddrA.o_z_stream__avail_out <= a < pv + AddrA.o_z_stream__avail_out + 4).

(* ===================================================================== *)
(** ** The slots (U's slot_words_apart, zt_slot_ok, strm_tfp_apart, bytes_tfp_apart / new), restated *)
(* ===================================================================== *)
Definition slot_words_apartA (h : list (handle zobj)) (ps : list Z) : Prop :=
  forall i j, (i < 16)%nat -> (j < 16)%nat -> i <> j -> h_p (nth i h h_empty) <> None ->
    h_p (nth j h h_empty) <> None -> nth i ps 0 <> nth j ps 0.
(** revision 8 (      , zlib 1.4; boards        and       ): the three carriers an inflate slot keeps: pc-inflate's
    CAR, the requested pair's CARq, and CARw (wrap tied to reqwrap). 1.4's hooked inflateReset / inflateSync restore
    wbits / wrap from (reqwrap, reqbits), so their statements take all three. ZtInvU.INF_CAR's conclusion is this
    conjunction, spelled out *)
Definition CARS (st : inflate_state) : Prop :=
  InflateCarDef.CAR st /\ InflateCarReq.CARq st /\ InflateCarReq.CARw st.
Lemma cars_step : forall s s', (InflateCarDef.CAR s -> InflateCarDef.CAR s') -> (InflateCarReq.CARq s -> InflateCarReq.CARq s') ->
  (InflateCarReq.CARw s -> InflateCarReq.CARw s') -> CARS s -> CARS s'.
Proof. intros s s' HC HQ HW (C & Q & W). exact (conj (HC C) (conj (HQ Q) (HW W))). Qed.
Lemma cars_car : forall s, CARS s -> InflateCarDef.CAR s.
Proof. intros s H. exact (proj1 H). Qed.
Lemma cars_carq : forall s, CARS s -> InflateCarReq.CARq s.
Proof. intros s H. exact (proj1 (proj2 H)). Qed.
Lemma cars_carw : forall s, CARS s -> InflateCarReq.CARw s.
Proof. intros s H. exact (proj2 (proj2 H)). Qed.

Definition zt_slot_okA (t : zt) (e : handle zobj) : Prop :=
  match h_p e with
  | Some (ZO_def _ ds) =>
      (ds_gzhead ds = 0
       \/ (In (ds_gzhead ds) (map fst (zt_heads t)) /\ ZtInvU.hdr_nul (hd_lookup (zt_heads t) (ds_gzhead ds))
           /\ ZtInvU.hdr_xlen (hd_lookup (zt_heads t) (ds_gzhead ds)) /\ ~ In (ds_gzhead ds) (map fst (zt_ibufs t))))
      /\ ZtInvU.def_hdr_ok t (h_n e) ds
  | Some (ZO_inf _ st) =>
      (is_head st = 0 \/ (In (is_head st) (map fst (zt_ibufs t)) /\ ZiHdKept.hfit (hd_lookup (zt_heads t) (is_head st))))
      /\ CARS st   (* revision 8: was InflateCarDef.CAR st *)
  | _ => True
  end.
Definition strm_tfp_apartA (h : list (handle zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a, (i < 16)%nat -> lib_payload (h_p (nth i h h_empty)) = true -> fp_strmA (nth i ps 0) a -> T a -> False.
Definition bytes_tfp_apartA (h : list (handle zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a bs, (i < 16)%nat -> h_p (nth i h h_empty) = Some (ZO_raw bs) \/ h_p (nth i h h_empty) = Some (ZO_zbuf bs) ->
    nth i ps 0 <= a < nth i ps 0 + zlength bs -> T a -> False.
Definition bytes_tfp_newA (T : Z -> Prop) (pv : Z) (e : handle zobj) : Prop :=
  match h_p e with
  | Some (ZO_raw bs) | Some (ZO_zbuf bs) => forall a, pv <= a < pv + zlength bs -> T a -> False
  | _ => True
  end.

(* ===================================================================== *)
(** ** dsl.c's statics the library owns, and the arena it may use         *)
(* ===================================================================== *)
(** the armed flag (a byte) and sc_in .. sc_win (words); ihdr is the tables' (trepA) *)
Definition statics_cellsA (m : mem) : Prop :=
  (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
  /\ (exists w, rw_cells psegs m AddrA.d_sc_in [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_out [C8 w])
  /\ (exists w, rw_cells psegs m AddrA.d_sc_dict [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_win [C8 w]).
Definition fa_ready1A (m : mem) : Prop := rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)].
(** their addresses (inside lr_frame_sA's fine statics ranges and LR_FRAME's [A_DSLC_LO, A_DSLC_HI)) *)
Definition statics_rngA (a : Z) : Prop :=
  (AddrA.d_dsl_alloc_armed <= a < AddrA.d_dsl_alloc_armed + 1) \/ (AddrA.d_fa_ready <= a < AddrA.d_fa_ready + 1)
  \/ (AddrA.d_sc_in <= a < AddrA.d_sc_in + 8) \/ (AddrA.d_sc_out <= a < AddrA.d_sc_out + 8)
  \/ (AddrA.d_sc_dict <= a < AddrA.d_sc_dict + 8) \/ (AddrA.d_sc_win <= a < AddrA.d_sc_win + 8).
(** a payload's bytes / struct sit at the word, inside a payload arena block (all but the four scratch blocks) with room
    for [n] bytes *)
Definition in_lib_arenaA (LA : list ablk3) (pv n : Z) : Prop :=
  exists blk, In blk (A_hsiteS.pay_arenaA LA) /\ pv = ab3_addr blk + 16 /\ 16 + n <= ab3_size blk.
(** "after dsl_begin" on the D-side (          's ASpMach.begun_okA, restated: convertible) *)
Definition begun_okA (d : DS) : Prop :=
  Forall (fun e => e = h_empty) (d_h d) /\ d_blocks d = [] /\ zt_heads (d_t d) = [] /\ zt_ibufs (d_t d) = []
  /\ zt_ihdr (d_t d) = 0 /\ 1 <= zt_next_hid (d_t d).

(* ===================================================================== *)
(** ** The law texts the ASan consumers take, over an opaque [librep] / [hp] *)
(* ===================================================================== *)
Section LawsA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  (** arm_machA r2's lr_* fields, word for word, except [ll_beginA]'s last premise *)
  Record lib_lawsA : Prop := mkLibLawsA {
    ll_frameA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    ll_frame_sA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (AddrA.d_fa_ready <= a < AddrA.d_sc_win + 32)
          \/ (AddrA.d_dsl_alloc_armed <= a < AddrA.d_dsl_alloc_armed + 32)
          \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    ll_vmA : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
      d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL;
    ll_arenaA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL;
    ll_clearA : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
      librep m (hclr i d) (set_nthN i ps 0) LA LBL;
    ll_beginA : forall m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      begun_okA d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat ->
      DslZlib.zt_win (d_t d) = arr_make (Z.of_N DslZlib.SC_WIN) 0 ->
      rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))] ->
      rw_cells psegs m AddrA.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegs m AddrA.d_sc_win [C8 (wz (A4 + 16))] ->
      rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)] ->
      rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      (* the ONE premise arm_machA r2's lr_beginA lacks: the armed flag's cell, which ll_staticsA hands back *)
      (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]) ->
      librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [];
    ll_emptyA : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) ->
      LBL = [] /\ d_blocks d = [];
    ll_staticsA : forall m d ps LA LBL, librep m d ps LA LBL ->
      (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
      /\ (exists cs, cells_size cs = 48%nat /\ rw_cells psegs m AddrA.d_ihdr cs)
      /\ (exists w, rw_cells psegs m AddrA.d_sc_in [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_out [C8 w])
      /\ (exists w, rw_cells psegs m AddrA.d_sc_dict [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_win [C8 w]);
    ll_fa_readyA : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)];
    ll_bytesA : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlib.ZO_raw bs \/ o = DslZlib.ZO_zbuf bs) ->
      h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
      /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t;
    ll_kindsA : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = DslZlib.K_DEF <-> exists z ds, h_p e = Some (DslZlib.ZO_def z ds))
      /\ (h_kind e = DslZlib.K_INF <-> exists z st, h_p e = Some (DslZlib.ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = DslZlib.K_RAW <-> exists bs, h_p e = Some (DslZlib.ZO_raw bs))
      /\ (h_kind e = DslZlib.K_ZBUF <-> exists bs, h_p e = Some (DslZlib.ZO_zbuf bs));
    ll_hp_noneA : forall pv, hp None pv <-> pv = 0;
    ll_hp_someA : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv;
    ll_hp_nzA : forall o pv, hp (Some o) pv -> 0 < pv;
    ll_zstrmA : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arenaA LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t
  }.

  (** A_hsiteA's LR_FILE, word for word: filing a raw / zbuf block that lies in a payload arena block, given the
      library's          before the block's grant (route X) *)
  Definition lr_file_stmtA : Prop :=
    forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N ->
    nthN i (d_h d) h_empty = h_empty ->
    (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> 0 < pv < 2^64 -> bytes_at psegs m pv (to_bytes bs) ->
    (exists p A t, In (p, A, t) (A_hsiteS.pay_arenaA LA) /\ pv = A + 16 /\ 16 + zlength bs <= t) ->
    (forall j, (j < 16)%N -> j <> i -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv) ->
    forall (m0 : mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> d_t d0 = d_t d -> LA = blk :: LA0 ->
    (forall a, pv <= a < pv + zlength bs -> ~ (A_DSLC_LO <= a < A_DSLC_HI) /\ ~ in_ablk3 (lib_arenaA LA0) a) ->
    librep m (sd_h d (set_nthN i (d_h d) (A_hsiteS.hput_eA kind o (zlength bs)))) (set_nthN i ps pv) LA LBL.
End LawsA.

(* ===================================================================== *)
(** ** The representation, generic in M2's three                          *)
(* ===================================================================== *)
Section LibRepA.
  Context {rc : runConstT}.
  (** *** M2's representations, over the ASan blocks: the deflate / inflate stream behind a K_DEF / K_INF slot (memory,
      the block map, the header-id map, the z_stream's address, the z_stream scalars, the state); dsl.c's ihdr + sc_win's
      cells + the gz_header structs and header buffers the arena holds, with its footprint *)
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.

  (** *** their laws, NAMED (the owners prove them for the concrete representations, as U's ZdLawsU / ZiRepU /
      ZtRepLawsU; [rep_lawsA] collects the ones the discharge statements below use) *)
  (** frame: a stream's representation reads its z_stream, the blocks its ids name, and the shadow of both *)
  Definition SREP_DEF_FRAME_A : Prop := forall m m' L HA pv z ds, srep_defA m L HA pv z ds ->
    keepsA m m' (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA L (def_blksA ds) a)) -> srep_defA m' L HA pv z ds.
  Definition SREP_INF_FRAME_A : Prop := forall m m' L HA pv z st, srep_infA m L HA pv z st ->
    keepsA m m' (with_shadowA (fun a => fp_strmA pv a \/ fp_blksA L (inf_blksA st) a)) -> srep_infA m' L HA pv z st.
  (** block map: only the ids the state names matter *)
  Definition SREP_DEF_MAP_A : Prop := forall m L L' HA pv z ds, srep_defA m L HA pv z ds ->
    (forall b, In b (def_blksA ds) -> L' b = L b) -> srep_defA m L' HA pv z ds.
  Definition SREP_INF_MAP_A : Prop := forall m L L' HA pv z st, srep_infA m L HA pv z st ->
    (forall b, In b (inf_blksA st) -> L' b = L b) -> srep_infA m L' HA pv z st.
  (** cursor cells (U's SREP_*_CUR / _CUR_FRAME): a live stream's four cursor cells are words, and rewriting only them
      keeps the representation *)
  Definition SREP_DEF_CUR_A : Prop := forall m L HA pv z ds, srep_defA m L HA pv z ds ->
    exists ni ai no ao : word, zs_curwA m pv ni ai no ao.
  Definition SREP_INF_CUR_A : Prop := forall m L HA pv z st, srep_infA m L HA pv z st ->
    exists ni ai no ao : word, zs_curwA m pv ni ai no ao.
  (** r2: the kept set has the shadow of the WHOLE z_stream (dsl.c's cursor stores change no shadow byte), not only of
      its non-cursor bytes: next_in and next_out fill whole granules, so their shadow bytes are no shadow of a kept
      byte, and a representation with the z_stream's shadow (ZiRepA) could not keep it *)
  Definition SREP_DEF_CUR_FRAME_A : Prop := forall m m' L HA pv z ds, srep_defA m L HA pv z ds ->
    keepsA m m' (fun a => (fp_strmA pv a /\ ~ cur_ivlA pv a) \/ fp_blksA L (def_blksA ds) a
                          \/ (exists a', (fp_strmA pv a' \/ fp_blksA L (def_blksA ds) a') /\ a = shadow_of a')) ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) -> srep_defA m' L HA pv z ds.
  Definition SREP_INF_CUR_FRAME_A : Prop := forall m m' L HA pv z st, srep_infA m L HA pv z st ->
    keepsA m m' (fun a => (fp_strmA pv a /\ ~ cur_ivlA pv a) \/ fp_blksA L (inf_blksA st) a
                          \/ (exists a', (fp_strmA pv a' \/ fp_blksA L (inf_blksA st) a') /\ a = shadow_of a')) ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) -> srep_infA m' L HA pv z st.
  (** header map (U's SREP_*_HA): a stream's representation reads the map only at its own header id *)
  Definition SREP_DEF_HA_A : Prop := forall m L HA HA' pv z ds, srep_defA m L HA pv z ds ->
    HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_defA m L HA' pv z ds.
  Definition SREP_INF_HA_A : Prop := forall m L HA HA' pv z st, srep_infA m L HA pv z st ->
    HA' (is_head st) = HA (is_head st) -> srep_infA m L HA' pv z st.
  (** the tables (U's trep laws): footprint = ihdr + the library arena, no shadow; a fresh arena block is invisible; the
      48 ihdr cells; dsl_begin's state; only (win, ihdr, heads, ibufs) of [zt] matter *)
  Definition TREP_FRAME_A : Prop := forall m m' t LA HA, trepA m t LA HA -> keepsA m m' (tfpA t LA HA) -> trepA m' t LA HA.
  Definition TREP_FP_A : Prop := forall m t LA HA a, trepA m t LA HA -> tfpA t LA HA a ->
    ihdr_rangeA a \/ in_ablk3 (lib_arenaA LA) a.
  Definition TREP_ARENA_A : Prop := forall m t LA HA blk, trepA m t LA HA -> (3 <= length LA)%nat ->
    trepA m t (blk :: LA) HA /\ (forall a, tfpA t (blk :: LA) HA a -> tfpA t LA HA a).
  Definition TREP_CELLS_A : Prop := forall m t LA HA, trepA m t LA HA ->
    exists cs, cells_size cs = 48%nat /\ rw_cells psegs m AddrA.d_ihdr cs.
  (** r1: at ANY header map (U's trep_begin fixed it at [fun _ => None]): with no header the tables read none, and the
      record at a fixed map (LIB_LAWS_AH) needs the begin law there *)
  Definition TREP_BEGIN_A : Prop := forall m t (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (HA : Z -> option Z),
    zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
    rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
    trepA m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] HA.
  Definition TREP_T_A : Prop := forall m t t' LA HA, trepA m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
    zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trepA m t' LA HA.
  Definition rep_lawsA : Prop :=
    SREP_DEF_FRAME_A /\ SREP_INF_FRAME_A /\ SREP_DEF_MAP_A /\ SREP_INF_MAP_A
    /\ TREP_FRAME_A /\ TREP_FP_A /\ TREP_ARENA_A /\ TREP_CELLS_A /\ TREP_BEGIN_A /\ TREP_T_A.

  (** *** the representation *)
  Definition slot_repA (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (LA : list ablk3) (pv : Z)
      (e : handle zobj) : Prop :=
    h_kind e = kind_ofA (h_p e) /\ hpA (h_p e) pv /\
    match h_p e with
    | None => True
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) =>
        h_n e = zlength bs /\ bytes_at psegs m pv (to_bytes bs) /\ in_lib_arenaA LA pv (zlength bs)
    | Some (ZO_def z ds) => in_lib_arenaA LA pv 112 /\ srep_defA m L HA pv z ds
    | Some (ZO_inf z st) => in_lib_arenaA LA pv 112 /\ srep_infA m L HA pv z st
    end.
  (** U's librepUx conjunct by conjunct: the statics, the tables and the sixteen slots, the block table, the block ids,
      the streams and the byte payloads apart from the tables' footprint, the lengths, distinct words, the model
      invariants *)
  Definition librepAx (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (HA : Z -> option Z) : Prop :=
    (statics_cellsA m /\ fa_ready1A m)
    /\ (trepA m (d_t d) LA HA
        /\ forall i, (i < 16)%nat -> slot_repA m (bmapA (d_blocks d) LBL) HA LA (nth i ps 0) (nth i (d_h d) h_empty))
    /\ lbl_relA (d_blocks d) LBL
    /\ Permutation (map fst (d_blocks d)) (slots_blksA (d_h d))
    /\ strm_tfp_apartA (d_h d) ps (tfpA (d_t d) LA HA)
    /\ (4 <= length LA)%nat /\ length (d_h d) = 16%nat /\ length ps = 16%nat
    /\ slot_words_apartA (d_h d) ps
    /\ ZtInvU.ztinv d
    /\ bytes_tfp_apartA (d_h d) ps (tfpA (d_t d) LA HA).
  Definition librepA (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop := exists HA, librepAx m d ps LA LBL HA.
  (** at a fixed header map (U's librepUH, route X) *)
  Definition librepAH (HA : Z -> option Z) : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop :=
    fun m d ps LA LBL => librepAx m d ps LA LBL HA.

  (** one slot's footprint (a stream's with its shadow), for the update laws' frames *)
  Definition slot_fpA (L : N -> option ablk3) (pv : Z) (e : handle zobj) (a : Z) : Prop :=
    match h_p e with
    | None => False
    | Some (ZO_raw bs) | Some (ZO_zbuf bs) => pv <= a < pv + zlength bs
    | Some (ZO_def z ds) => with_shadowA (fun x => fp_strmA pv x \/ fp_blksA L (def_blksA ds) x) a
    | Some (ZO_inf z st) => with_shadowA (fun x => fp_strmA pv x \/ fp_blksA L (inf_blksA st) x) a
    end.

  (* ------------------------------------------------------------------- *)
  (** *** what the instance proves (the composition's inputs)              *)
  (* ------------------------------------------------------------------- *)
  (** the record at librepA (spine, A_minvA, A_sitesA, every arm that files no bytes) *)
  Definition LIB_LAWS_A : Prop := rep_lawsA -> lib_lawsA librepA hpA.
  (** the record and the file law at every fixed header map (the byte filers: hput_siteA's callers, keep, mutate) *)
  Definition LIB_LAWS_AH : Prop := rep_lawsA -> forall HA, lib_lawsA (librepAH HA) hpA.
  Definition LR_FILE_AH : Prop := rep_lawsA -> forall HA, lr_file_stmtA (librepAH HA).
  (** an arm proved at every fixed header map is an arm of librepA (open the map at entry, close the post with it) *)
  Definition ARM_OF_H_A : Prop :=
    forall (RESV : list (Z * Z)) (zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z)
           (zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit)
           (zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit)
           (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
           (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) (glob_shzA exit_kitA : mem -> Prop)
           (k : N),
      (forall HA, arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf (librepAH HA) hpA AI glob_shzA exit_kitA k) ->
      arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf librepA hpA AI glob_shzA exit_kitA k.

  (** the update laws for the arms' sites (U's lu_replace / lu_same / lu_kill over librepUx), with client-wise frames:
      re-file slot [i] with [e'] at [pv'], adding the blocks [nb] / [NL] *)
  Definition LU_REPLACE_A : Prop := rep_lawsA ->
    forall m m' d ps LA LBL HA i e' pv' (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      librepAx m d ps LA LBL HA -> (i < 16)%nat ->
      lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blksA (h_p (nth i (d_h d) h_empty))) (obj_blksA (h_p e')) ->
      keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)) ->
      slot_repA m' (bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strmA pv' a -> tfpA (d_t d) LA HA a -> False) ->
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (d_t d) e' ->
      bytes_tfp_newA (tfpA (d_t d) LA HA) pv' e' ->
      librepAx m' (sd_blocks (sd_h d (set_nth i (d_h d) e')) (nb ++ d_blocks d)) (set_nth i ps pv') LA (NL ++ LBL) HA.
  (** ... with the same blocks *)
  Definition LU_SAME_A : Prop := rep_lawsA ->
    forall m m' d ps LA LBL HA i e' pv',
      librepAx m d ps LA LBL HA -> (i < 16)%nat ->
      Permutation (obj_blksA (h_p (nth i (d_h d) h_empty))) (obj_blksA (h_p e')) ->
      keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a)) ->
      slot_repA m' (bmapA (d_blocks d) LBL) HA LA pv' e' ->
      (lib_payload (h_p e') = true -> forall a, fp_strmA pv' a -> tfpA (d_t d) LA HA a -> False) ->
      (h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (d_t d) e' ->
      bytes_tfp_newA (tfpA (d_t d) LA HA) pv' e' ->
      librepAx m' (sd_h d (set_nth i (d_h d) e')) (set_nth i ps pv') LA LBL HA.
  (** a destructor freed slot [i]'s blocks [F] (in some order) and cleared it *)
  Definition LU_KILL_A : Prop := rep_lawsA ->
    forall m d ps LA LBL HA i F,
      librepAx m d ps LA LBL HA -> (i < 16)%nat -> List.NoDup (map fst (d_blocks d)) ->
      Permutation F (obj_blksA (h_p (nth i (d_h d) h_empty))) ->
      librepAx m (sd_blocks (hclr (N.of_nat i) d) (bremsA F (d_blocks d))) (set_nth i ps 0) LA (lremsA F (d_blocks d) LBL) HA.
End LibRepA.
