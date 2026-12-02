(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateParams DeflateInvHash Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
Import ListNotations.
Local Open Scope Z_scope.



Definition rdi_r4 (ds : deflate_state) : Prop :=
  (-2^31 <= ds_strategy ds < 2^31 /\ -2^31 <= ds_last_flush ds < 2^31
   /\ -2^31 <= ds_nice_match ds < 2^31 /\ -2^31 <= ds_match_available ds < 2^31)
  /\ (Deflate.deflateStateCheck ds = false /\ 0 <= ds_matches ds <= 2
      /\ -2 <= ds_last_flush ds <= 5
      /\ -2^63 <= ds_block_start ds
      /\ ((ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE \/ ds_status ds = EXTRA_STATE \/ ds_status ds = NAME_STATE
           \/ ds_status ds = COMMENT_STATE \/ ds_status ds = HCRC_STATE) -> ds_bi_valid ds < 8))
  /\ (0 <= ds_sym_next ds /\ ds_lit_bufsize ds + ds_sym_next ds <= ds_pending_buf_size ds).

Definition RDI_TUNE : Prop :=
  forall (ds : deflate_state) (z : zstrm) (good lazy nice chain : Z),
    rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    -2^31 <= good < 2^31 -> -2^31 <= lazy < 2^31 -> -2^31 <= nice < 2^31 -> -2^31 <= chain < 2^31 ->
    (0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096 /\ (ds_level ds <> 0 -> 1 <= chain)) ->    
    ZdRdiDefU.dsk_rdi (fst (deflateTune_m ds good lazy nice chain)) z.

Definition RDI_SETHDR : Prop :=
  forall (ds : deflate_state) (z : zstrm) (hid : Z),
    rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z -> 0 < hid ->
    ZdRdiDefU.dsk_rdi (fst (deflateSetHeader_m ds hid)) z.



Definition RDI_RESETKEEP : Prop :=
  forall (ds : deflate_state) (z : zstrm),
    rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->                             
    let r := Api14.deflateResetKeep14_m ds (mkZCall [] 0 z) in ZdRdiDefU.dsk_rdi (fst r) (zr_strm (snd r)).

Definition RDI_RESET : Prop :=
  forall (ds : deflate_state) (z : zstrm),
    rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    let r := Api14.deflateReset14_m ds (mkZCall [] 0 z) in ZdRdiDefU.dsk_rdi (fst r) (zr_strm (snd r)).

Definition RDI_PRIME : Prop :=
  forall (ds : deflate_state) (z : zstrm) (bits value : Z),
    rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> (Deflate.deflateStateCheck ds = false -> ds_pending ds = 0) ->
    (Deflate.deflateStateCheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->                                     
    ZdRdiDefU.dsk_rdi (fst (Api14.deflatePrime14_m ds bits value)) z.

 
Definition rdi_apisU : Prop := RDI_TUNE /\ RDI_SETHDR /\ RDI_RESETKEEP /\ RDI_RESET /\ RDI_PRIME.





Definition HZ1 (ds : deflate_state) : Prop :=
  ds_level ds = 0 -> 0 <= ds_matches ds < 2 ->
  exists Ins, DeflateInvHash.hc_inv Ins (ds_strstart ds + ds_matches ds * ds_w_size ds) (ds_w_size ds) (ds_head ds)
                                    (ds_prev ds) (ds_hash_size ds).
Definition RDI_PARAMS_SWITCH : Prop :=
  forall (ds : deflate_state) (z : zstrm) (level strategy : Z),
    rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z -> HZ1 ds -> 0 <= level <= 9 -> 0 <= strategy <= Z_FIXED ->
    ((negb (strategy =? ds_strategy ds) || negb (DeflateParams.cfg_func level =? DeflateParams.cfg_func (ds_level ds)))
       = true -> ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0 /\ (level = 0 -> ds_sym_next ds = 0)) ->
    ZdRdiDefU.dsk_rdi (DeflateParams.deflateParams_switch ds level strategy) z.
