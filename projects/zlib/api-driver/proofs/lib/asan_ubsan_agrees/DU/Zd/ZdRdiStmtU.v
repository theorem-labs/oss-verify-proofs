(*              (the RDI text's per-               -11-01,          ): the facts ZdLiftU r17 takes as one Section
   hypothesis [rdi_apisU], one per state-changing small call whose lift rebuilds srep_def r17: the call keeps
   ZdRdiDefU.dsk_rdi from its input to its result, at the result's stream, under the facts the lift has (srep_def r16's
   model triple and dsk_rdi of the input) and the call statement's own premises on its arguments (ZdStmt2DU). The
   proofs are        's (          item 2); a row that needs a premise the statement lacks says so, and the statement
   gains it (deflatePrime's INIT / GZIP:                           item 3). Pending, GetDictionary and Bound keep the
   state and the stream, so their lifts pass dsk_rdi through and need no row. deflate() is ZdDeflCall*'s RDI_DEFL. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateParams DeflateInvHash Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.
Import ListNotations.
Local Open Scope Z_scope.

(** the model triple srep_def r16 carries: ZdRepU's (and ZdRepP's) dsk_ranges4 / dsk_legal / dsk_sym word for word, so
    this file stays image free and serves U and P alike (convertible with both) *)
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
    (0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096 /\ (ds_level ds <> 0 -> 1 <= chain)) ->   (* r17b:                item 1 *)
    ZdRdiDefU.dsk_rdi (fst (deflateTune_m ds good lazy nice chain)) z.

Definition RDI_SETHDR : Prop :=
  forall (ds : deflate_state) (z : zstrm) (hid : Z),
    rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z -> 0 < hid ->
    ZdRdiDefU.dsk_rdi (fst (deflateSetHeader_m ds hid)) z.

(* zlib 1.4 (                 , STATEMENT CHANGE of the allowed kind; TEAM-BOARD        /       ): the three rows
   below name the lead's 1.4 model rows spec/zmodel/Api14's deflateResetKeep14_m / deflateReset14_m /
   deflatePrime14_m where they named DeflateApi2's 1.3.1 rows (the call statements ZdStmt2DU / ZdStmt2DP / ZdStmt2A
   name the 1.4 rows since the arm switch). Premises unchanged. The 1.3.1 forms and their proofs are kept as
   ZdRdiRkBaseU.rdi_resetkeep131 / rdi_reset131 and ZdRdiPostTPU.rdi_prime131.
   s2b            (the     's              ): RDI_RESETKEEP LOSES the premise `(ds_level ds = 0 -> ds_matches ds =
   0)`. It was the 1.3.1 guard (1.3.1's keep-reset zeroed matches); the 1.4 keep-reset keeps matches at level 0, and
   the row's proof never read it. The decided driver guard no longer gives it. *)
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

(** the bundle ZdLiftU r17 takes *)
Definition rdi_apisU : Prop := RDI_TUNE /\ RDI_SETHDR /\ RDI_RESETKEEP /\ RDI_RESET /\ RDI_PRIME.

(** r17d (               item 1): deflateParams' switch keeps the RDI text. It is a row of its own, outside rdi_apisU:
    Params is not a ZdLiftU lift. ZdParamsU proves the statement directly and takes this row as a Section hypothesis
    beside ZD_BLOCK, the inner flush, whose dsk_rdi comes from RDI_DEFLATE. The switch runs on the input when nothing
    is flushed (last_flush = -2, or neither the func class nor the strategy changes), and on the flush's result
    otherwise. A func-class or strategy change always meets a block boundary with nothing looked ahead: after the
    flush through Params' own BUF_ERROR check (`ss - bs + la = 0`), without it through D2's refusal. *)
(** r17g (                   ,        's        gap note): the level-0 hash, ZdDeqU.HZ's first half (every srep_def
    caller holds it in its DEQs); and sym_next = 0 at a switch TO level 0 (DI's di_sn0; no other class change reads sym_next) *)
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
