(*                          (            ,        row 33): r2 port of         D17b/DUA/ZtSyncA.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtSyncA. *)
(*         (ASan arm 20's header write-back, r0 STATEMENT           ,          ): TREP_HEAD_PUT_SYNC_A, unit-d's
   DU/ZtLawsU r2 TREP_HEAD_PUT_SYNC at the ASan tables (DUA/ZtRepA), the law behind the model's hd_put_sync after
   inflate(): the record put back at its id AND the driver's view re-synchronised (ib_sync).
   - [bufs_keptA] is ZtLawsU r2's bufs_kept (= DU/Zi/ZiHdKept.hbufs_kept, word for word, so ZiHdKept's
     inflate_hm_bufs_kept gives it by [exact]): a buffer of the new record is the old one at the same length, or CLEARED
     (None). inflate CLEARS a buffer: EXLEN / NAME / COMMENT set head->extra / name / comment = Z_NULL when the gzip
     header lacks the field (inflate.c:730-731 for extra; InflateHead's harm_EXLEN and hname_like). So ZtLawsA's
     same_bufsA (present stays present) does not hold of inflate's record; a cleared buffer's range leaves the header's
     ranges and stays in the footprint through the view (ZtRepA's clearedA).
   - the premise [zt_ihdr t = id -> In id (map fst (zt_ibufs t))] is U's: ihdr's saved pointers read the view.
   - the frame is keepsA (bytes and writability below 2^64), as ZtLawsA's TREP_HEAD_PUT_A.
   - [tfpA_put_sync_subA] (DUA/ZtSyncPfA) gives the footprint's shrink, which the library's apartness facts need.
   Statement only; the proof is DUA/ZtSyncPfA.trepA_head_put_sync_ok. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ZtRepA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

(** a buffer kept at its length, or cleared; the three caps unchanged (ZtLawsU r2 / ZiHdKept, word for word) *)
Definition buf_keptA (o o' : option (list Z)) : Prop :=
  match o' with None => True | Some l' => exists l, o = Some l /\ length l' = length l end.
Definition bufs_keptA (g g' : gz_header) : Prop :=
  buf_keptA (gzh_extra g) (gzh_extra g') /\ buf_keptA (gzh_name g) (gzh_name g') /\ buf_keptA (gzh_comment g) (gzh_comment g')
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.

(** the model's hd_put_sync (ZArmsGen) on the table: ZtLawsU's put_sync *)
Definition put_syncA (t : DslZlib.zt) (id : Z) (g' : gz_header) : DslZlib.zt :=
  let t1 := DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g') in
  DslZlib.zt_set_ibufs t1
    (DslZlib.ib_update (DslZlib.zt_ibufs t1) id (DslZlib.ib_sync (DslZlib.ib_lookup (DslZlib.zt_ibufs t1) id) g')).

Definition TREP_HEAD_PUT_SYNC_A : Prop :=
  forall (m m' : mem) (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z) (g' : gz_header),
    trepA m t LA HA -> ZtLawsA.ihdr_apartA LA -> In id (map fst (DslZlib.zt_heads t)) ->
    (* the header ihdr names has a view (op_inf_header files the view, then sets ihdr) *)
    (DslZlib.zt_ihdr t = id -> In id (map fst (DslZlib.zt_ibufs t))) ->
    bufs_keptA (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
    head_repA m' LA HA (id, g') ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepA.keepsA m m'
      (fun a => tfpA t LA HA a /\ forall r, In r (head_rangesA HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
    trepA m' (put_syncA t id g') LA HA.
