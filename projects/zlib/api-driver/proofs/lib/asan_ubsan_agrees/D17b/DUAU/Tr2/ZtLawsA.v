(*            (shared C5               , rules                ):                        ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* mmap-port (ASan arms 8 / 18's header tables, r3 STATEMENTS             r3 adds TREP_SET_IHDR_A, TREP_IBUF_PUT_A,
   TREP_HEAD_PUT_A (          item 1) with ihdr_apartA / same_bufsA, below TREP_NEW_HEAD_A; r2 fixes LU_NEW_HEAD_A's
   comment (no statement change); r1 adds LU_NEW_HEAD_A, the librep-level law, below;
   r0 STATEMENT, for pc-inflate's fit; pc-inflate         "mmap-port drafts
   TREP_NEW_HEAD_A ... as a separate Definition next to LibRepA's TREP_* texts"): U's DU/ZtLawsU.TREP_NEW_HEAD at the
   ASan trep instance DUA/ZtRepA (trepA, tfpA, head_repA, hkeyA, trep_rangesA, ranges_apartA). A new header record
   under the id zt_new_head picks, filed at a header map HA' that agrees with HA off the id and its three buffer keys,
   with the record's cells (head_repA) at the grown arena and the ranges still apart, leaves the table represented,
   provided the old table's footprint kept its bytes (LibRepA.keepsA, the ASan frame form, as TREP_FRAME_A).
   The one change from U besides the names: the frame premise is keepsA (bytes and writability below 2^64), as
   LibRepA.TREP_FRAME_A states it, in place of U's bytes-only agreement. Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ZtRepA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

Definition TREP_NEW_HEAD_A : Prop :=
  forall (m m' : mem) (t : DslZlib.zt) (LA LA' : list ablk3) (HA HA' : Z -> option Z) (g : gz_header) (pre : list ablk3),
    trepA m t LA HA ->
    0 < fst (DslZlib.zt_new_head t g) -> ~ In (fst (DslZlib.zt_new_head t g)) (map fst (DslZlib.zt_heads t)) ->
    (* nor a stale driver view under the new id (model invariant: ibufs ids are header ids) *)
    ~ In (fst (DslZlib.zt_new_head t g)) (map fst (DslZlib.zt_ibufs t)) ->
    LA' = pre ++ LA ->
    (let id := fst (DslZlib.zt_new_head t g) in
     forall k, k <> id -> k <> hkeyA id 1 -> k <> hkeyA id 2 -> k <> hkeyA id 3 -> HA' k = HA k) ->
    head_repA m' LA' HA' (fst (DslZlib.zt_new_head t g), g) ->
    ranges_apartA (trep_rangesA (snd (DslZlib.zt_new_head t g)) LA' HA') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m' (tfpA t LA HA) ->
    trepA m' (snd (DslZlib.zt_new_head t g)) LA' HA'.

(** r3 (          item 1, arm 18;         cites these): the other three header-table laws, U's DU/ZtLawsU texts
    (TREP_SET_IHDR, TREP_IBUF_PUT, TREP_HEAD_PUT) at the ASan tables, each frame in keepsA form as TREP_NEW_HEAD_A's;
    TREP_IBUF_PUT_A also takes [0 < id] (trepA's view ids are positive).
    [ihdr_apartA] is U's ihdr_apart: no library-arena byte is one of dsl.c's 48 ihdr bytes (a frame would otherwise
    leave the overlap unprotected). *)
Definition ihdr_apartA (LA : list ablk3) : Prop :=
  forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a ->
    ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA a.

(** ihdr (arm 18: after an accepted inflateGetHeader the driver copies the request record) *)
Definition TREP_SET_IHDR_A : Prop :=
  forall (m m' : mem) (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z),
    trepA m t LA HA -> ihdr_apartA LA -> In id (map fst (DslZlib.zt_heads t)) ->
    ihdr_repA m' (DslZlib.zt_set_ihdr t id) HA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m'
      (fun a => tfpA t LA HA a /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA a) ->
    trepA m' (DslZlib.zt_set_ihdr t id) LA HA.

(** the driver's view of a new inflate header's buffers (arm 18's ib_put right after hd_new); no memory change *)
Definition TREP_IBUF_PUT_A : Prop :=
  forall (m : mem) (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z) (b : DslZlib.ibufs),
    trepA m t LA HA ->
    (* the one premise U's text lacks: ZtRepA's trepA keeps view ids positive (route 1), so the new view's id must be;
       arm 18's is the fresh header id *)
    0 < id ->
    (* not the header ihdr names (else a cleared buffer's saved pointer loses its view) *)
    DslZlib.zt_ihdr t <> id ->
    (let g := DslZlib.hd_lookup (DslZlib.zt_heads t) id in
     (forall l, gzh_extra g = Some l -> DslZlib.ib_extra b = Some l)
     /\ (forall l, gzh_name g = Some l -> DslZlib.ib_name b = Some l)
     /\ (forall l, gzh_comment g = Some l -> DslZlib.ib_comm b = Some l)
     (* a fresh view adds no buffer the header lacks *)
     /\ (gzh_extra g = None -> DslZlib.ib_extra b = None) /\ (gzh_name g = None -> DslZlib.ib_name b = None)
     /\ (gzh_comment g = None -> DslZlib.ib_comm b = None)) ->
    trepA m (DslZlib.zt_set_ibufs t (DslZlib.ib_update (DslZlib.zt_ibufs t) id b)) LA HA.

(** a header rewritten in place (arm 18's hd_put after inflateGetHeader): the same buffers (pointers and lengths), new
    contents; [same_bufsA] is U's same_bufs *)
Definition same_bufsA (g g' : gz_header) : Prop :=
  (forall l, gzh_extra g = Some l -> exists l', gzh_extra g' = Some l' /\ length l' = length l)
  /\ (gzh_extra g = None -> gzh_extra g' = None)
  /\ (forall l, gzh_name g = Some l -> exists l', gzh_name g' = Some l' /\ length l' = length l)
  /\ (gzh_name g = None -> gzh_name g' = None)
  /\ (forall l, gzh_comment g = Some l -> exists l', gzh_comment g' = Some l' /\ length l' = length l)
  /\ (gzh_comment g = None -> gzh_comment g' = None)
  (* the caps ihdr_repA copies (inflate never changes them) *)
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.
Definition TREP_HEAD_PUT_A : Prop :=
  forall (m m' : mem) (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z) (g' : gz_header),
    trepA m t LA HA -> ihdr_apartA LA -> In id (map fst (DslZlib.zt_heads t)) ->
    same_bufsA (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
    head_repA m' LA HA (id, g') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m'
      (fun a => tfpA t LA HA a /\ forall r, In r (head_rangesA HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
    (* the driver's view stays consistent (a plain hd_put changes no buffer) *)
    (forall b, In (id, b) (DslZlib.zt_ibufs t) ->
       (forall l, gzh_extra g' = Some l -> DslZlib.ib_extra b = Some l)
       /\ (forall l, gzh_name g' = Some l -> DslZlib.ib_name b = Some l)
       /\ (forall l, gzh_comment g' = Some l -> DslZlib.ib_comm b = Some l)) ->
    trepA m' (DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g')) LA HA.

(** r1: the new header at the library representation (U's DU/LuNewHeadU.LU_NEW_HEAD at LibRepA.librepAx over ZtRepA),
    the law arm 8's hd_new (and arm 18's) uses: the record [g] is represented at the grown arena [pre ++ LA0] under
    HA' = HA plus the new id's keys, its ranges pairwise apart and inside the new blocks, which are apart from the old
    arena's; then the library is represented at the new table. hd_new is a model step: one memory, so no frame premise
    (U's arm 8 meets U's with m' = m). r2 (comment only, pc-inflate       ): the HA laws the slots need
    (LibRepA.SREP_DEF_HA_A / SREP_INF_HA_A) are NOT in [rep_lawsA]; the proof (DUA/LuNewHeadA.lu_new_headA) takes them
    as Section hypotheses, with TREP_NEW_HEAD_A, and does not use the rep_lawsA premise. *)
Definition ranges_in_blocksA (rs : list (Z * Z)) (pre : list ablk3) : Prop :=
  forall r, In r rs -> exists b, In b pre
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= fst r
    /\ fst r + snd r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b
                        + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b.
Definition blocks_apartA (pre LA : list ablk3) : Prop :=
  forall b1 b2, In b1 pre -> In b2 LA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b1
      <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b2
      <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1.

Section LuNewHeadA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  #[local] Abbreviation LX := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepAx srep_defA srep_infA trepA tfpA).

  Definition LU_NEW_HEAD_A : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA ->
    forall (m : mem) (d : dstate aptrA DslZlib.zt DslZlib.zobj) (ps : list Z) (LA0 LBL pre : list ablk3)
           (HA HA' : Z -> option Z) (g : gz_header),
      LX m d ps LA0 LBL HA ->
      (let id := DslZlib.zt_next_hid (d_t d) in
       forall k, k <> id -> k <> hkeyA id 1 -> k <> hkeyA id 2 -> k <> hkeyA id 3 -> HA' k = HA k) ->
      head_repA m (pre ++ LA0) HA' (DslZlib.zt_next_hid (d_t d), g) ->
      ranges_apartA (head_rangesA HA' (DslZlib.zt_next_hid (d_t d), g)) ->
      ranges_in_blocksA (head_rangesA HA' (DslZlib.zt_next_hid (d_t d), g)) pre ->
      blocks_apartA pre LA0 ->
      LX m (sd_t d (snd (DslZlib.zt_new_head (d_t d) g))) ps (pre ++ LA0) LBL HA'.
End LuNewHeadA.
