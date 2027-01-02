(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/LibRepA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/LibRepA.v (            unreplayed edition, md5
   bff52a5408b60a8ff977b907afa41c31) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RE-DESIGN (           ,                   ): ARM_OF_H_A: 11-15 arm_stmtAx -> r2 arm_stmtAxB:    's budget pre/post;
   same binders, same body otherwise (the 28 AU rows are AU_Akk_stmt := arm_stmtAxB .. kk; AU_C_COMPOSE instantiates
   librep through that form). *)
(* RETARGET r1 G1 (                  ): struct offsets AddrA.o_<x> -> D17b/DUAU/Tr2/AddrAUo.o_<x> (      AddrAU has no o_ rows;
   AddrAUo = the 121 identical rows of r2 DUA AddrA). *)
(* b6 DRAFT, UNBUILT: both twin of                  (template md5         ); made by                         *)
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
   - dsl.c's statics are separate globals (AddrAU.d_dsl_alloc_armed, d_fa_ready, d_ihdr, d_sc_in .. d_sc_win), not U's
     88-byte block: [statics_cellsA], [fa_ready1A], and trepA's ihdr cells;
   - LibInvD's block ids, LibRepU's slot helpers and its zt_slot_ok are restated here (convertible), and ASpMach's
     begun_okA, so that no U-image file and no unlaid file enters; ZtInvU.ztinv is pointer-generic and used as is.
   Statements only: the proofs follow the fit. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.   (*             G1: struct offsets *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.                  (* the pointer-generic model invariants *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.             (* hfit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.  (* CAR *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarReq.  (* revision 8 (zlib 1.4): CARq, CARw *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS.            (* pay_arenaA, hput_eA: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZHooksD.   (* KitFacts: set_nth *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** ** The block map over the ASan blocks (U's lbl_rel / bmap / lrem / brem) *)
(* ===================================================================== *)
(** the library's heap blocks are the D-state's block table entry by entry (same model pointer, same request size, same
    order) *)
Fixpoint lbl_relA (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : Prop :=
  match bl, LBL with
  | [], [] => True
  | (b, (p, n)) :: bl', blk :: LBL' => fst (fst blk) = p /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk = n /\ lbl_relA bl' LBL'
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
  match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_lookup b bl with Some _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.blk_remove b bl | None => bl end.
Fixpoint lremsA (F : list N) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) : list ablk3 :=
  match F with [] => LBL | b :: F' => lremsA F' (bremA b bl) (lremA b bl LBL) end.
Fixpoint bremsA (F : list N) (bl : list (N * (aptrA * Z))) : list (N * (aptrA * Z)) :=
  match F with [] => bl | b :: F' => bremsA F' (bremA b bl) end.

(* ===================================================================== *)
(** ** The nullness token, kinds and block ids (U's hpU / kind_of; LibInvD's ids), restated *)
(* ===================================================================== *)
Definition hpA (o : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) (pv : Z) : Prop := match o with None => pv = 0 | Some _ => 0 < pv < 2^64 end.
Definition kind_ofA (o : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) : Z :=
  match o with None => 0 | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw _) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf _) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def _ _) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF
          | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf _ _) => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF end.
Definition oblkA (b : option N) : list N := match b with Some b => [b] | None => [] end.
Definition def_blksA (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : list N :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_self_blk ds :: oblkA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_blk ds) ++ oblkA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev_blk ds) ++ oblkA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head_blk ds)
  ++ oblkA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_buf_blk ds).
Definition inf_blksA (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) : list N := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_self_blk st :: oblkA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk st).
Definition obj_blksA (o : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) : list N :=
  match o with Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def _ ds) => def_blksA ds | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf _ st) => inf_blksA st | _ => [] end.
Definition slots_blksA (h : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) : list N := flat_map (fun e => obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e)) h.

(* ===================================================================== *)
(** ** Footprints and the client-wise frame                               *)
(* ===================================================================== *)
(** the blocks a list of ids names under a block map *)
Definition fp_blksA (L : N -> option ablk3) (ids : list N) (a : Z) : Prop :=
  exists b blk, In b ids /\ L b = Some blk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk.
(** the z_stream struct at the slot's word *)
Definition fp_strmA (pv a : Z) : Prop := pv <= a < pv + 112.
(** the addresses of [P] and their shadow bytes *)
Definition with_shadowA (P : Z -> Prop) (a : Z) : Prop := P a \/ exists a', P a' /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a'.
(** a change from [m] to [m'] keeps the bytes and the writability at every address of [P] (A_minvA r4's LR_FRAME form) *)
Definition keepsA (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (P : Z -> Prop) : Prop :=
  forall a, 0 <= a < 2^64 -> P a ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
(** dsl.c's ihdr: 48 bytes *)
Definition ihdr_rangeA (a : Z) : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr + 48.

(** the z_stream's four cursor cells (U's zs_curw / cur_ivl, AddrA's offsets) *)
Definition zs_curwA (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (pv : Z) (ni ai no ao : word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__next_in) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ni] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__avail_in) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ai]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__next_out) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 no] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__avail_out) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 ao].
Definition cur_ivlA (pv a : Z) : Prop :=
  (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__next_in <= a < pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__next_in + 8)
  \/ (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__avail_in <= a < pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__avail_in + 4)
  \/ (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__next_out <= a < pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__next_out + 8)
  \/ (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__avail_out <= a < pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AddrAUo.o_z_stream__avail_out + 4).

(* ===================================================================== *)
(** ** The slots (U's slot_words_apart, zt_slot_ok, strm_tfp_apart, bytes_tfp_apart / new), restated *)
(* ===================================================================== *)
Definition slot_words_apartA (h : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) (ps : list Z) : Prop :=
  forall i j, (i < 16)%nat -> (j < 16)%nat -> i <> j -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) <> None ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth j h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) <> None -> nth i ps 0 <> nth j ps 0.
(** revision 8 (      , zlib 1.4; boards        and       ): the three carriers an inflate slot keeps: pc-inflate's
    CAR, the requested pair's CARq, and CARw (wrap tied to reqwrap). 1.4's hooked inflateReset / inflateSync restore
    wbits / wrap from (reqwrap, reqbits), so their statements take all three. ZtInvU.INF_CAR's conclusion is this
    conjunction, spelled out *)
Definition CARS (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR st /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq st /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw st.
Lemma cars_step : forall s s', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR s') -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq s') ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw s') -> CARS s -> CARS s'.
Proof. intros s s' HC HQ HW (C & Q & W). exact (conj (HC C) (conj (HQ Q) (HW W))). Qed.
Lemma cars_car : forall s, CARS s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR s.
Proof. intros s H. exact (proj1 H). Qed.
Lemma cars_carq : forall s, CARS s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq s.
Proof. intros s H. exact (proj1 (proj2 H)). Qed.
Lemma cars_carw : forall s, CARS s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw s.
Proof. intros s H. exact (proj2 (proj2 H)). Qed.

Definition zt_slot_okA (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (e : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) : Prop :=
  match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e with
  | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def _ ds) =>
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds = 0
       \/ (In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds) (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.hdr_nul (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds))
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.hdr_xlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds)) /\ ~ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds) (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ibufs t))))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.def_hdr_ok t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n e) ds
  | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf _ st) =>
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head st = 0 \/ (In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head st) (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ibufs t)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiHdKept.hfit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head st))))
      /\ CARS st   (* revision 8: was InflateCarDef.CAR st *)
  | _ => True
  end.
Definition strm_tfp_apartA (h : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a, (i < 16)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)) = true -> fp_strmA (nth i ps 0) a -> T a -> False.
Definition bytes_tfp_apartA (h : list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a bs, (i < 16)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i h OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) ->
    nth i ps 0 <= a < nth i ps 0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs -> T a -> False.
Definition bytes_tfp_newA (T : Z -> Prop) (pv : Z) (e : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) : Prop :=
  match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e with
  | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs) | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) => forall a, pv <= a < pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs -> T a -> False
  | _ => True
  end.

(* ===================================================================== *)
(** ** dsl.c's statics the library owns, and the arena it may use         *)
(* ===================================================================== *)
(** the armed flag (a byte) and sc_in .. sc_win (words); ihdr is the tables' (trepA) *)
Definition statics_cellsA (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) : Prop :=
  (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 armed)])
  /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w])
  /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]).
Definition fa_ready1A (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 1)].
(** their addresses (inside lr_frame_sA's fine statics ranges and LR_FRAME's [A_DSLC_LO, A_DSLC_HI)) *)
Definition statics_rngA (a : Z) : Prop :=
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed + 1) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready + 1)
  \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in + 8) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out + 8)
  \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict + 8) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win + 8).
(** a payload's bytes / struct sit at the word, inside a payload arena block (all but the four scratch blocks) with room
    for [n] bytes *)
Definition in_lib_arenaA (LA : list ablk3) (pv n : Z) : Prop :=
  exists blk, In blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) /\ pv = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + 16 /\ 16 + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk.
(** "after dsl_begin" on the D-side (          's ASpMach.begun_okA, restated: convertible) *)
Definition begun_okA (d : DS) : Prop :=
  Forall (fun e => e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = [] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = [] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ibufs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = []
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ihdr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = 0 /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_next_hid (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d).

(* ===================================================================== *)
(** ** The law texts the ASan consumers take, over an opaque [librep] / [hp] *)
(* ===================================================================== *)
Section LawsA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  (** arm_machA r2's lr_* fields, word for word, except [ll_beginA]'s last premise *)
  Record lib_lawsA : Prop := mkLibLawsA {
    ll_frameA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
          \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    ll_frame_sA : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win + 32)
          \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed + 32)
          \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL;
    ll_vmA : forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> librep m d' ps LA LBL;
    ll_arenaA : forall m d ps LA LBL b p A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h b -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t b ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL;
    ll_clearA : forall m d ps LA LBL i, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)) = false ->
      librep m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr i d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN i ps 0) LA LBL;
    ll_beginA : forall m d ps (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      begun_okA d -> ps = repeat 0 16%nat -> length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) = 16%nat ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_win (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_WIN) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A2 + 16))] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A3 + 16))] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A4 + 16))] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 1)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A4 + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      (* the ONE premise arm_machA r2's lr_beginA lacks: the armed flag's cell, which ll_staticsA hands back *)
      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 armed)]) ->
      librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [];
    ll_emptyA : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ->
      LBL = [] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = [];
    ll_staticsA : forall m d ps LA LBL, librep m d ps LA LBL ->
      (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 armed)])
      /\ (exists cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs = 48%nat /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr cs)
      /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w])
      /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]);
    ll_fa_readyA : forall m d ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 1)];
    ll_bytesA : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some o -> (o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs \/ o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes bs)
      /\ exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0 = A + 16 /\ 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs <= t;
    ll_kindsA : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF <-> exists z ds, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF <-> exists z st, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = None) /\ (exists pv, hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e) pv /\ 0 <= pv < 2^64)
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW <-> exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF <-> exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs));
    ll_hp_noneA : forall pv, hp None pv <-> pv = 0;
    ll_hp_someA : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv;
    ll_hp_nzA : forall o pv, hp (Some o) pv -> 0 < pv;
    ll_zstrmA : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some o ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (Some o) = true -> exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) /\ A + 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i ps 0 + 112 <= A + t
  }.

  (** A_hsiteA's LR_FILE, word for word: filing a raw / zbuf block that lies in a payload arena block, given the
      library's          before the block's grant (route X) *)
  Definition lr_file_stmtA : Prop :=
    forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty ->
    (kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW /\ o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs) \/ (kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF /\ o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) -> 0 < pv < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes bs) ->
    (exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA LA) /\ pv = A + 16 /\ 16 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs <= t) ->
    (forall j, (j < 16)%N -> j <> i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN j ps 0 <> pv) ->
    forall (m0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d -> LA = blk :: LA0 ->
    (forall a, pv <= a < pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI) /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA0) a) ->
    librep m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.hput_eA kind o (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN i ps pv) LA LBL.
End LawsA.

(* ===================================================================== *)
(** ** The representation, generic in M2's three                          *)
(* ===================================================================== *)
Section LibRepA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  (** *** M2's representations, over the ASan blocks: the deflate / inflate stream behind a K_DEF / K_INF slot (memory,
      the block map, the header-id map, the z_stream's address, the z_stream scalars, the state); dsl.c's ihdr + sc_win's
      cells + the gz_header structs and header buffers the arena holds, with its footprint *)
  Variable srep_defA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.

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
                          \/ (exists a', (fp_strmA pv a' \/ fp_blksA L (def_blksA ds) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) -> srep_defA m' L HA pv z ds.
  Definition SREP_INF_CUR_FRAME_A : Prop := forall m m' L HA pv z st, srep_infA m L HA pv z st ->
    keepsA m m' (fun a => (fp_strmA pv a /\ ~ cur_ivlA pv a) \/ fp_blksA L (inf_blksA st) a
                          \/ (exists a', (fp_strmA pv a' \/ fp_blksA L (inf_blksA st) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
    (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) -> srep_infA m' L HA pv z st.
  (** header map (U's SREP_*_HA): a stream's representation reads the map only at its own header id *)
  Definition SREP_DEF_HA_A : Prop := forall m L HA HA' pv z ds, srep_defA m L HA pv z ds ->
    HA' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds) = HA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds) -> srep_defA m L HA' pv z ds.
  Definition SREP_INF_HA_A : Prop := forall m L HA HA' pv z st, srep_infA m L HA pv z st ->
    HA' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head st) = HA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head st) -> srep_infA m L HA' pv z st.
  (** the tables (U's trep laws): footprint = ihdr + the library arena, no shadow; a fresh arena block is invisible; the
      48 ihdr cells; dsl_begin's state; only (win, ihdr, heads, ibufs) of [zt] matter *)
  Definition TREP_FRAME_A : Prop := forall m m' t LA HA, trepA m t LA HA -> keepsA m m' (tfpA t LA HA) -> trepA m' t LA HA.
  Definition TREP_FP_A : Prop := forall m t LA HA a, trepA m t LA HA -> tfpA t LA HA a ->
    ihdr_rangeA a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a.
  Definition TREP_ARENA_A : Prop := forall m t LA HA blk, trepA m t LA HA -> (3 <= length LA)%nat ->
    trepA m t (blk :: LA) HA /\ (forall a, tfpA t (blk :: LA) HA a -> tfpA t LA HA a).
  Definition TREP_CELLS_A : Prop := forall m t LA HA, trepA m t LA HA ->
    exists cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs = 48%nat /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr cs.
  (** r1: at ANY header map (U's trep_begin fixed it at [fun _ => None]): with no header the tables read none, and the
      record at a fixed map (LIB_LAWS_AH) needs the begin law there *)
  Definition TREP_BEGIN_A : Prop := forall m t (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (HA : Z -> option Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ihdr t = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t = [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ibufs t = [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_win t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_make (Z.of_N OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.SC_WIN) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A4 + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
    trepA m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] HA.
  Definition TREP_T_A : Prop := forall m t t' LA HA, trepA m t LA HA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_win t' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_win t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ihdr t' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ihdr t ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ibufs t' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_ibufs t -> trepA m t' LA HA.
  Definition rep_lawsA : Prop :=
    SREP_DEF_FRAME_A /\ SREP_INF_FRAME_A /\ SREP_DEF_MAP_A /\ SREP_INF_MAP_A
    /\ TREP_FRAME_A /\ TREP_FP_A /\ TREP_ARENA_A /\ TREP_CELLS_A /\ TREP_BEGIN_A /\ TREP_T_A.

  (** *** the representation *)
  Definition slot_repA (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (L : N -> option ablk3) (HA : Z -> option Z) (LA : list ablk3) (pv : Z)
      (e : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = kind_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e) /\ hpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e) pv /\
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e with
    | None => True
    | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs) | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) =>
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes bs) /\ in_lib_arenaA LA pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs)
    | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds) => in_lib_arenaA LA pv 112 /\ srep_defA m L HA pv z ds
    | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st) => in_lib_arenaA LA pv 112 /\ srep_infA m L HA pv z st
    end.
  (** U's librepUx conjunct by conjunct: the statics, the tables and the sixteen slots, the block table, the block ids,
      the streams and the byte payloads apart from the tables' footprint, the lengths, distinct words, the model
      invariants *)
  Definition librepAx (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (HA : Z -> option Z) : Prop :=
    (statics_cellsA m /\ fa_ready1A m)
    /\ (trepA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA
        /\ forall i, (i < 16)%nat -> slot_repA m (bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA LA (nth i ps 0) (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))
    /\ lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL
    /\ Permutation (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) (slots_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d))
    /\ strm_tfp_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ps (tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA)
    /\ (4 <= length LA)%nat /\ length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) = 16%nat /\ length ps = 16%nat
    /\ slot_words_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ps
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.ztinv d
    /\ bytes_tfp_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ps (tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA).
  Definition librepA (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) : Prop := exists HA, librepAx m d ps LA LBL HA.
  (** at a fixed header map (U's librepUH, route X) *)
  Definition librepAH (HA : Z -> option Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop :=
    fun m d ps LA LBL => librepAx m d ps LA LBL HA.

  (** one slot's footprint (a stream's with its shadow), for the update laws' frames *)
  Definition slot_fpA (L : N -> option ablk3) (pv : Z) (e : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) (a : Z) : Prop :=
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e with
    | None => False
    | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs) | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs) => pv <= a < pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs
    | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds) => with_shadowA (fun x => fp_strmA pv x \/ fp_blksA L (def_blksA ds) x) a
    | Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st) => with_shadowA (fun x => fp_strmA pv x \/ fp_blksA L (inf_blksA st) x) a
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
    forall (RESV : list (Z * Z)) (zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z)
           (zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit)
           (zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit)
           (zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z) (zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z)
           (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface) (glob_shzA exit_kitA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop)
           (k : N),
      (forall HA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf (librepAH HA) hpA AI glob_shzA exit_kitA k) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librepA hpA AI glob_shzA exit_kitA k.

  (** the update laws for the arms' sites (U's lu_replace / lu_same / lu_kill over librepUx), with client-wise frames:
      re-file slot [i] with [e'] at [pv'], adding the blocks [nb] / [NL] *)
  Definition LU_REPLACE_A : Prop := rep_lawsA ->
    forall m m' d ps LA LBL HA i e' pv' (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      librepAx m d ps LA LBL HA -> (i < 16)%nat ->
      lbl_relA nb NL -> (forall b x, In b (map fst nb) -> In x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) -> fst x <> b) ->
      Permutation (map fst nb ++ obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))) (obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e')) ->
      keepsA m m' (fun a => statics_rngA a \/ tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA a
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) (nth j ps 0) (nth j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) a)) ->
      slot_repA m' (bmapA (nb ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (NL ++ LBL)) HA LA pv' e' ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e') = true -> forall a, fp_strmA pv' a -> tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA a -> False) ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) e' ->
      bytes_tfp_newA (tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA) pv' e' ->
      librepAx m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e')) (nb ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i ps pv') LA (NL ++ LBL) HA.
  (** ... with the same blocks *)
  Definition LU_SAME_A : Prop := rep_lawsA ->
    forall m m' d ps LA LBL HA i e' pv',
      librepAx m d ps LA LBL HA -> (i < 16)%nat ->
      Permutation (obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))) (obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e')) ->
      keepsA m m' (fun a => statics_rngA a \/ tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA a
                            \/ (exists j, (j < 16)%nat /\ j <> i
                                          /\ slot_fpA (bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) (nth j ps 0) (nth j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) a)) ->
      slot_repA m' (bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA LA pv' e' ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.lib_payload (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e') = true -> forall a, fp_strmA pv' a -> tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA a -> False) ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e' <> None -> forall j, (j < 16)%nat -> j <> i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) <> None -> nth j ps 0 <> pv') ->
      zt_slot_okA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) e' ->
      bytes_tfp_newA (tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA) pv' e' ->
      librepAx m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e')) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i ps pv') LA LBL HA.
  (** a destructor freed slot [i]'s blocks [F] (in some order) and cleared it *)
  Definition LU_KILL_A : Prop := rep_lawsA ->
    forall m d ps LA LBL HA i F,
      librepAx m d ps LA LBL HA -> (i < 16)%nat -> List.NoDup (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) ->
      Permutation F (obj_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty))) ->
      librepAx m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr (N.of_nat i) d) (bremsA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth i ps 0) LA (lremsA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA.
End LibRepA.
