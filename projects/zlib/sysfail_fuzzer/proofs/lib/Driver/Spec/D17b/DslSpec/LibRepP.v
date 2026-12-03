(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts LibInvD.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Definition hpP (o : option zobj) (pv : Z) : Prop := match o with None => pv = 0 | Some _ => 0 < pv < 2^64 end.
Lemma hpP_none pv : hpP None pv <-> pv = 0.  Proof. cbn. tauto. Qed.

Definition kind_of (o : option zobj) : Z :=
  match o with None => 0 | Some (ZO_raw _) => K_RAW | Some (ZO_zbuf _) => K_ZBUF | Some (ZO_def _ _) => K_DEF | Some (ZO_inf _ _) => K_INF
  | Some (ZO_gz _) => K_GZ | Some (ZO_fd _) => K_FD    
  end.

 
Definition fp_blks (L : N -> option block) (ids : list N) (a : Z) : Prop :=
  exists b blk, In b ids /\ L b = Some blk /\ blk_addr blk <= a < blk_addr blk + blk_size blk.
 
Definition fp_strm (pv : Z) (a : Z) : Prop := pv <= a < pv + Z.of_N SIZEOF_z_stream.



Definition slot_words_apart (h : list (handle zobj)) (ps : list Z) : Prop :=
  forall i j, (i < 16)%nat -> (j < 16)%nat -> i <> j -> h_p (nth i h h_empty) <> None ->
    h_p (nth j h h_empty) <> None ->
    ~ ((exists fd, h_p (nth i h h_empty) = Some (ZO_fd fd)) /\ (exists fd, h_p (nth j h h_empty) = Some (ZO_fd fd))) ->
    nth i ps 0 <> nth j ps 0.

 
Definition zt_slot_ok (t : zt) (e : handle zobj) : Prop :=
  match h_p e with
  | Some (ZO_def _ ds) =>
      (ds_gzhead ds = 0
       \/ (In (ds_gzhead ds) (map fst (zt_heads t)) /\ ZtInvU.hdr_nul (hd_lookup (zt_heads t) (ds_gzhead ds))
           /\ ZtInvU.hdr_xlen (hd_lookup (zt_heads t) (ds_gzhead ds)) /\ ~ In (ds_gzhead ds) (map fst (zt_ibufs t))))
      /\ ZtInvU.def_hdr_ok t (h_n e) ds
  | Some (ZO_inf _ st) =>
      (is_head st = 0 \/ (In (is_head st) (map fst (zt_ibufs t)) /\ ZiHdKept.hfit (hd_lookup (zt_heads t) (is_head st))))
      /\ InflateCarDef.CAR st /\ InflateCarReq.CARq st /\ InflateCarReq.CARw st
  | Some (ZO_gz g) => ZtInvGzU.gz_mode_n g (h_n e)
       
  | _ => True
  end.
Definition zt_obj_ok (t : zt) (o : zobj) (n : Z) : Prop := zt_slot_ok t {| h_kind := 0; h_p := Some o; h_n := n |}.

 
Lemma zt_slot_ok_gz : forall t e, zt_slot_ok t e -> ZtInvGzU.gz_slot_mode_ok e.
Proof. intros t e OK g E. unfold zt_slot_ok in OK. rewrite E in OK. exact OK. Qed.
Lemma zt_slot_ok_of_gz : forall t e g, h_p e = Some (ZO_gz g) -> ZtInvGzU.gz_mode_n g (h_n e) -> zt_slot_ok t e.
Proof. intros t e g E M. unfold zt_slot_ok. rewrite E. exact M. Qed.
Lemma zt_slots_gz_mode {bptr} : forall (d : dstate bptr zt zobj), (forall e, In e (d_h d) -> zt_slot_ok (d_t d) e) -> ZtInvU.GZ_SLOT_MODE d.
Proof. intros d H. apply ZtInvGzU.GZ_SLOT_MODE_iff. intros e Hin. exact (zt_slot_ok_gz _ _ (H e Hin)). Qed.

 
Definition strm_tfp_apart (h : list (handle zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a, (i < 16)%nat ->
    ((exists z ds, h_p (nth i h h_empty) = Some (ZO_def z ds)) \/ (exists z st, h_p (nth i h h_empty) = Some (ZO_inf z st))) ->    
    fp_strm (nth i ps 0) a -> T a -> False.
 
Definition bytes_tfp_apart (h : list (handle zobj)) (ps : list Z) (T : Z -> Prop) : Prop :=
  forall i a bs, (i < 16)%nat -> h_p (nth i h h_empty) = Some (ZO_raw bs) \/ h_p (nth i h h_empty) = Some (ZO_zbuf bs) ->
    nth i ps 0 <= a < nth i ps 0 + zlength bs -> T a -> False.
Definition bytes_tfp_new (T : Z -> Prop) (pv : Z) (e : handle zobj) : Prop :=
  match h_p e with
  | Some (ZO_raw bs) | Some (ZO_zbuf bs) => forall a, pv <= a < pv + zlength bs -> T a -> False
  | _ => True
  end.
 
Definition slot_blk (e : handle zobj) : Prop :=
  match h_p e with Some (ZO_def _ ds) => ZdRdiBlkDefU.dsk_blk ds | _ => True end.
Definition DEF_BLK (d : DS) : Prop := forall e, In e (d_h d) -> slot_blk e.

 
Definition slot_fp (L : N -> option block) (pv : Z) (e : handle zobj) (a : Z) : Prop :=
  match h_p e with
  | None => False
  | Some (ZO_raw bs) | Some (ZO_zbuf bs) => pv <= a < pv + zlength bs
  | Some (ZO_def z ds) => fp_strm pv a \/ fp_blks L (def_blks ds) a
  | Some (ZO_inf z st) => fp_strm pv a \/ fp_blks L (inf_blks st) a
  | Some (ZO_gz g) => fp_blks L (GzStateS.gz_blks g) a    
  | Some (ZO_fd _) => False                                
  end.



Lemma brems_rapply : forall F (bl : list (N * (bptr * Z))), LibBlkMap.brems F bl = rapply (map ZF F) [] bl.
Proof. induction F as [|b F IH]; intros bl; cbn; [reflexivity|]. rewrite IH. unfold LibBlkMap.brem. reflexivity. Qed.
