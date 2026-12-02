(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP ArmStmtSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).



Definition ihdr_apart (LA : list block) : Prop :=
  forall a, Malloc_iface.in_block (ArmStmtSU.lib_arena LA) a -> ~ LibRepP.ihdr_range a.

 
Definition TREP_WIN_GET : Prop :=
  forall m t LA HA, trep m t LA HA ->
    exists b, sc_win_blk LA = Some b /\ rw_cells psegsUS m (blk_addr b + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.zbytes (win_bytes t)].
Definition TREP_WIN_SET : Prop :=
  forall (m m' : mem) t LA HA b w, trep m t LA HA -> ihdr_apart LA -> sc_win_blk LA = Some b ->
    rw_cells psegsUS m' (blk_addr b + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.zbytes (win_bytes (DslZlibS.zt_set_win t w))] ->
    (forall a, tfp t LA HA a -> ~ (blk_addr b + 16 <= a < blk_addr b + 16 + Z.of_N DslZlib.SC_WIN) -> m' (wa a) = m (wa a)) ->
    trep m' (DslZlibS.zt_set_win t w) LA HA.
Definition TREP_WIN_TFP : Prop :=
  forall t w LA HA a, tfp (DslZlibS.zt_set_win t w) LA HA a <-> tfp t LA HA a.

 
Definition TREP_SET_IHDR : Prop :=
  forall (m m' : mem) t LA HA id, trep m t LA HA -> ihdr_apart LA -> In id (map fst (DslZlibS.zt_heads t)) ->
    ihdr_rep m' (DslZlibS.zt_set_ihdr t id) HA ->
    (forall a, tfp t LA HA a -> ~ LibRepP.ihdr_range a -> m' (wa a) = m (wa a)) ->
    trep m' (DslZlibS.zt_set_ihdr t id) LA HA.



Definition TREP_NEW_HEAD : Prop :=
  forall (m m' : mem) t LA LA' HA HA' g pre,
    trep m t LA HA ->
    0 < fst (DslZlibS.zt_new_head t g) -> ~ In (fst (DslZlibS.zt_new_head t g)) (map fst (DslZlibS.zt_heads t)) ->
     
    ~ In (fst (DslZlibS.zt_new_head t g)) (map fst (DslZlibS.zt_ibufs t)) ->
    LA' = pre ++ LA ->
    (let id := fst (DslZlibS.zt_new_head t g) in
     forall k, k <> id -> k <> hkey id 1 -> k <> hkey id 2 -> k <> hkey id 3 -> HA' k = HA k) ->
    head_rep m' LA' HA' (fst (DslZlibS.zt_new_head t g), g) ->
    ranges_apart (trep_ranges (snd (DslZlibS.zt_new_head t g)) LA' HA') ->
    (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) ->
    trep m' (snd (DslZlibS.zt_new_head t g)) LA' HA'.

 
Definition TREP_IBUF_PUT : Prop :=
  forall (m : mem) t LA HA id b, trep m t LA HA ->
    

    DslZlibS.zt_ihdr t <> id ->
    (let g := DslZlib.hd_lookup (DslZlibS.zt_heads t) id in
     (forall l, gzh_extra g = Some l -> DslZlib.ib_extra b = Some l)
     /\ (forall l, gzh_name g = Some l -> DslZlib.ib_name b = Some l)
     /\ (forall l, gzh_comment g = Some l -> DslZlib.ib_comm b = Some l)
      
     /\ (gzh_extra g = None -> DslZlib.ib_extra b = None) /\ (gzh_name g = None -> DslZlib.ib_name b = None)
     /\ (gzh_comment g = None -> DslZlib.ib_comm b = None)) ->
    trep m (DslZlibS.zt_set_ibufs t (DslZlib.ib_update (DslZlibS.zt_ibufs t) id b)) LA HA.



Definition same_bufs (g g' : gz_header) : Prop :=
  (forall l, gzh_extra g = Some l -> exists l', gzh_extra g' = Some l' /\ length l' = length l)
  /\ (gzh_extra g = None -> gzh_extra g' = None)
  /\ (forall l, gzh_name g = Some l -> exists l', gzh_name g' = Some l' /\ length l' = length l)
  /\ (gzh_name g = None -> gzh_name g' = None)
  /\ (forall l, gzh_comment g = Some l -> exists l', gzh_comment g' = Some l' /\ length l' = length l)
  /\ (gzh_comment g = None -> gzh_comment g' = None)
   
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.
Definition TREP_HEAD_PUT : Prop :=
  forall (m m' : mem) t LA HA id g', trep m t LA HA -> ihdr_apart LA -> In id (map fst (DslZlibS.zt_heads t)) ->
    same_bufs (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) g' ->
    head_rep m' LA HA (id, g') ->
    (forall a, tfp t LA HA a -> (forall r, In r (head_ranges HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
               m' (wa a) = m (wa a)) ->
     
    (forall b, In (id, b) (DslZlibS.zt_ibufs t) ->
       (forall l, gzh_extra g' = Some l -> DslZlib.ib_extra b = Some l)
       /\ (forall l, gzh_name g' = Some l -> DslZlib.ib_name b = Some l)
       /\ (forall l, gzh_comment g' = Some l -> DslZlib.ib_comm b = Some l)) ->
    trep m' (DslZlibS.zt_set_heads t (DslZlib.hd_update (DslZlibS.zt_heads t) id g')) LA HA.



Definition buf_kept (o o' : option (list Z)) : Prop :=
  match o' with None => True | Some l' => exists l, o = Some l /\ length l' = length l end.
Definition bufs_kept (g g' : gz_header) : Prop :=
  buf_kept (gzh_extra g) (gzh_extra g') /\ buf_kept (gzh_name g) (gzh_name g') /\ buf_kept (gzh_comment g) (gzh_comment g')
   
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.
 
Definition put_sync (t : DslZlibS.zt) (id : Z) (g' : gz_header) : DslZlibS.zt :=
  let t1 := DslZlibS.zt_set_heads t (DslZlib.hd_update (DslZlibS.zt_heads t) id g') in
  DslZlibS.zt_set_ibufs t1
    (DslZlib.ib_update (DslZlibS.zt_ibufs t1) id (DslZlib.ib_sync (DslZlib.ib_lookup (DslZlibS.zt_ibufs t1) id) g')).
Definition TREP_HEAD_PUT_SYNC : Prop :=
  forall (m m' : mem) t LA HA id g', trep m t LA HA -> ihdr_apart LA -> In id (map fst (DslZlibS.zt_heads t)) ->
    

    (DslZlibS.zt_ihdr t = id -> In id (map fst (DslZlibS.zt_ibufs t))) ->
    bufs_kept (DslZlib.hd_lookup (DslZlibS.zt_heads t) id) g' ->
    head_rep m' LA HA (id, g') ->
    (forall a, tfp t LA HA a -> (forall r, In r (head_ranges HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
               m' (wa a) = m (wa a)) ->
    trep m' (put_sync t id g') LA HA.



Definition TREP_HEAD_READ : Prop :=
  forall (m : mem) t LA HA id, trep m t LA HA -> In id (map fst (DslZlibS.zt_heads t)) ->
    head_rep m LA HA (id, DslZlib.hd_lookup (DslZlibS.zt_heads t) id).

Record ztlawsU : Prop := mkZtLawsU {
  ztl_win_get : TREP_WIN_GET; ztl_win_set : TREP_WIN_SET; ztl_win_tfp : TREP_WIN_TFP;
  ztl_set_ihdr : TREP_SET_IHDR; ztl_new_head : TREP_NEW_HEAD; ztl_ibuf_put : TREP_IBUF_PUT;
  ztl_head_put : TREP_HEAD_PUT; ztl_gz : TREP_GZ_r2;
  ztl_head_put_sync : TREP_HEAD_PUT_SYNC    
}.
