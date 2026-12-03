(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate OIdef to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvCall.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeep ZDefStatus.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadM GzWriteRun.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.



Definition dsz (ds : deflate_state) : Prop :=
  512 <= ds_w_size ds <= 32768 /\ 256 <= ds_hash_size ds <= 65536 /\ 128 <= ds_lit_bufsize ds <= 32768.

 
Definition WQ (g : GzStateS.gzst) : Prop :=
  forall z st, GzStateS.gz_strm g = GzStateS.GzInf z st -> is_wbits st = is_reqbits st /\ is_reqbits st <> 0.



Definition URq (s : inflate_state) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInv.SRNGq s
  /\ (0 <= is_bits s < 64 /\ 0 <= is_hold s < 2 ^ is_bits s)
  /\ match is_window_blk s with
     | Some _ => arr_len (is_window s) = 2 ^ is_wbits s /\ (is_wsize s = 0 \/ is_wsize s = 2 ^ is_wbits s)
     | None => arr_len (is_window s) = 0 /\ is_wsize s = 0
     end.
Definition UIq (s : inflate_state) : Prop :=
  URq s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInv.sinv s
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInv.binv_saved s
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInv.cks s.
 
Definition GzUI (g : GzStateS.gzst) : Prop :=
  forall z st, GzStateS.gz_strm g = GzStateS.GzInf z st -> UIq st.



Definition car4q (st : inflate_state) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR st
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq st
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARw st /\ is_head st = 0.
Definition wbytesq (st : inflate_state) : Prop :=
  forall i, 0 <= i < arr_len (is_window st) -> 0 <= arr_get (is_window st) i < 256.
Definition wbq (st : inflate_state) : Prop := car4q st /\ wbytesq st.
Definition zrngq (z : zstrm) : Prop :=
  0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ 0 <= zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31.
Definition GzWB (g : GzStateS.gzst) : Prop :=
  (forall z st, GzStateS.gz_strm g = GzStateS.GzInf z st -> wbq st /\ zrngq z)
  /\ match GzStateS.gz_in g with Some (_, ii) => List.Forall (fun b => 0 <= b < 256) ii | None => True end.

 
Definition GzCP0 (g : GzStateS.gzst) : Prop :=
  GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0.

Definition OI_D (o : zobj) : Prop :=
  match o with
  | ZO_def _ ds => dleg ds /\ dsz ds
  | ZO_inf _ st => gmode st /\ (is_wbits st = 0 \/ 8 <= is_wbits st <= 23)    
                   

                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq st
  | ZO_gz g => List.NoDup (GzStateS.gz_blks g)    
               /\ ((GzStateS.gz_mode g = GzStateS.GZ_READ /\ GzReadM.gz_rhinv g /\ WQ g /\ GzUI g /\ GzWB g /\ GzCP0 g
                       /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0))    
                   \/ (GzStateS.gz_mode g = GzStateS.GZ_WRITE /\ GzWriteRun.gz_wokw g /\ GzStateS.gz_have g = 0))    
               /\ (GzStateS.gz_err g = Z_MEM_ERROR -> GzStateS.gz_msg g = GzStateS.GzNoMsg)
  | _ => True
  end.

 
Lemma OI_D_gz : forall z, OI_D (ZO_gz z) <->
  List.NoDup (GzStateS.gz_blks z)
  /\ ((GzStateS.gz_mode z = GzStateS.GZ_READ /\ GzReadM.gz_rhinv z /\ WQ z /\ GzUI z /\ GzWB z /\ GzCP0 z /\ (GzStateS.gz_size z = 0 -> GzStateS.gz_how z = GzStateS.LOOK /\ GzStateS.gz_again z = 0))
      \/ (GzStateS.gz_mode z = GzStateS.GZ_WRITE /\ GzWriteRun.gz_wokw z /\ GzStateS.gz_have z = 0))
  /\ (GzStateS.gz_err z = Z_MEM_ERROR -> GzStateS.gz_msg z = GzStateS.GzNoMsg).
Proof. intros z. reflexivity. Qed.

 
Definition GzEA (g : GzStateS.gzst) : Prop :=
  GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0.

 
Definition OI_EA (o : zobj) : Prop :=
  match o with
  | ZO_gz g => GzStateS.gz_mode g = GzStateS.GZ_READ -> GzEA g
  | _ => True
  end.

 
Definition OI_DE (o : zobj) : Prop := OI_D o /\ OI_EA o.

Lemma OI_DE_D : forall o, OI_DE o -> OI_D o.
Proof. intros o H. exact (proj1 H). Qed.

Lemma OI_DE_intro : forall o, OI_D o -> OI_EA o -> OI_DE o.
Proof. intros o H1 H2. exact (conj H1 H2). Qed.

Lemma OI_DE_gz : forall g, OI_DE (ZO_gz g) <->
  OI_D (ZO_gz g) /\ (GzStateS.gz_mode g = GzStateS.GZ_READ -> GzEA g).
Proof. intros g. reflexivity. Qed.

 
Lemma gz_bndU_zero : forall g, GzStateS.gz_pos g = 0 -> GzStateS.gz_skip g = 0 -> GzStateS.gz_have g = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU g.
Proof.
  intros g P S H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_lowU,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_sum, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_BND.
  rewrite P, S, H. split; [split; lia|]. rewrite !Z.add_0_r. apply Z.pow_nonneg. lia.
Qed.

 
Definition OI_B (o : zobj) : Prop :=
  match o with
  | ZO_gz g => GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU g
  | _ => True
  end.

 
Definition OI_DEB (o : zobj) : Prop := OI_DE o /\ OI_B o.

Lemma OI_DEB_DE : forall o, OI_DEB o -> OI_DE o.
Proof. intros o H. exact (proj1 H). Qed.

Lemma OI_DEB_intro : forall o, OI_DE o -> OI_B o -> OI_DEB o.
Proof. intros o H1 H2. exact (conj H1 H2). Qed.

Lemma OI_DEB_gz : forall g, OI_DEB (ZO_gz g) <->
  OI_DE (ZO_gz g) /\ (GzStateS.gz_mode g = GzStateS.GZ_READ -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_bndU g).
Proof. intros g. reflexivity. Qed.

 
Definition rqk (s : inflate_state) : Z * Z := (is_reqwrap s, is_reqbits s).
Lemma CARq_rqk : forall s s', rqk s' = rqk s ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq s ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq s'.
Proof.
  intros s s' E H. unfold rqk in E. injection E as E1 E2.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq in *. rewrite E1, E2. exact H.
Qed.
Lemma rqk_bits : forall s s', rqk s' = rqk s -> is_reqbits s' = is_reqbits s.
Proof. intros s s' E. unfold rqk in E. injection E as _ E2. exact E2. Qed.

Theorem OI_D_def : forall z ds, OI_D (ZO_def z ds) -> deflateStateCheck ds = false.
Proof. intros z ds [H _]. exact H. Qed.
Theorem OI_D_inf : forall z st, OI_D (ZO_inf z st) -> inflateStateCheck st = false.
Proof. intros z st [G _]. apply (proj1 (gmode_check st)). exact G. Qed.
