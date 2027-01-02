(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarReq.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.    
Import ListNotations.
Open Scope Z_scope.



Definition def_hdr_ok (t : DslZlibS.zt) (n : Z) (ds : deflate_state) : Prop :=
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds
  /\ (Z.abs (ds_wrap ds) = 2 -> 15 < DslZlib.WB_OF n)
  /\ (Z.land n DslZlib.DEF_USED = 0 -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE).    

Section ZtInv.
  Context {bptr : Type}.
  #[local] Notation DSt := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

   
  Definition HDR_IDS_FRESH (d : DSt) : Prop :=
    Forall (fun e : Z * gz_header => 0 < fst e < DslZlibS.zt_next_hid (DState.d_t d)) (DslZlibS.zt_heads (DState.d_t d))
    /\ 1 <= DslZlibS.zt_next_hid (DState.d_t d).

   
  Definition IBUF_IDS (d : DSt) : Prop :=
    forall id b, In (id, b) (DslZlibS.zt_ibufs (DState.d_t d)) -> In id (map fst (DslZlibS.zt_heads (DState.d_t d))).

   
  Definition hdr_nul (g : gz_header) : Prop :=
    (forall l, gzh_name g = Some l -> In 0 l) /\ (forall l, gzh_comment g = Some l -> In 0 l).

   
  Definition DEF_GZHEAD_NUL (d : DSt) : Prop :=
    forall e z ds, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlibS.ZO_def z ds) ->
      ds_gzhead ds = 0
      \/ (In (ds_gzhead ds) (map fst (DslZlibS.zt_heads (DState.d_t d)))
          /\ hdr_nul (DslZlib.hd_lookup (DslZlibS.zt_heads (DState.d_t d)) (ds_gzhead ds))).

   
  Definition INF_HEAD_IDS (d : DSt) : Prop :=
    forall e z st, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlibS.ZO_inf z st) ->
      is_head st = 0 \/ In (is_head st) (map fst (DslZlibS.zt_heads (DState.d_t d))).

  

  Definition IHDR_VIEW (d : DSt) : Prop :=
    DslZlibS.zt_ihdr (DState.d_t d) <> 0 -> In (DslZlibS.zt_ihdr (DState.d_t d)) (map fst (DslZlibS.zt_ibufs (DState.d_t d))).

   
  

  Definition INF_HEAD_FIT (d : DSt) : Prop :=
    forall e z st, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlibS.ZO_inf z st) -> is_head st <> 0 ->
      ZiHdKept.hfit (DslZlib.hd_lookup (DslZlibS.zt_heads (DState.d_t d)) (is_head st)).

  

  Definition hdr_xlen (g : gz_header) : Prop :=
    forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= zlength l.
  Definition DEF_GZHEAD_XLEN (d : DSt) : Prop :=
    forall e z ds, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlibS.ZO_def z ds) -> ds_gzhead ds <> 0 ->
      hdr_xlen (DslZlib.hd_lookup (DslZlibS.zt_heads (DState.d_t d)) (ds_gzhead ds)).

  

  Definition HEAD_ROLES (d : DSt) : Prop :=
    (forall e z ds, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlibS.ZO_def z ds) ->
       ~ In (ds_gzhead ds) (map fst (DslZlibS.zt_ibufs (DState.d_t d))))
    /\ (forall e z st, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlibS.ZO_inf z st) ->
       is_head st = 0 \/ In (is_head st) (map fst (DslZlibS.zt_ibufs (DState.d_t d)))).

  

  

  Definition INF_CAR (d : DSt) : Prop :=
    forall e z st, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlibS.ZO_inf z st) ->
      InflateCarDef.CAR st /\ InflateCarReq.CARq st /\ InflateCarReq.CARw st.    

  

  Definition WIN_BYTES (d : DSt) : Prop :=
    arr_len (DslZlibS.zt_win (DState.d_t d)) = Z.of_N DslZlib.SC_WIN
    /\ (forall j, 0 <= arr_get (DslZlibS.zt_win (DState.d_t d)) j < 256).

   
  Definition DEF_HDRP (d : DSt) : Prop :=
    forall e z ds, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlibS.ZO_def z ds) ->
      def_hdr_ok (DState.d_t d) (DslState.h_n e) ds.

   
  Definition GZ_SLOT_MODE (d : DSt) : Prop :=
    forall e g, In e (DState.d_h d) -> DslState.h_p e = Some (DslZlibS.ZO_gz g) ->
      (GzStateS.gz_mode g = GzStateS.GZ_READ /\ DslState.h_n e = DslZlibS.GZ_R)
      \/ (GzStateS.gz_mode g = GzStateS.GZ_WRITE /\ DslState.h_n e = DslZlibS.GZ_W).

   
  Definition ZT_ERRNO_RANGE (d : DSt) : Prop := - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d) < 2 ^ 31.

  Definition ztinv (d : DSt) : Prop :=
    HDR_IDS_FRESH d /\ IBUF_IDS d /\ DEF_GZHEAD_NUL d /\ INF_HEAD_IDS d /\ IHDR_VIEW d
    /\ INF_HEAD_FIT d /\ DEF_GZHEAD_XLEN d /\ HEAD_ROLES d /\ INF_CAR d
    /\ WIN_BYTES d /\ DEF_HDRP d /\ GZ_SLOT_MODE d /\ ZT_ERRNO_RANGE d.
End ZtInv.
