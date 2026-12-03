(*              (Part D, the deflate top, the early-return split,           ): ZdLib2DU's DFACTS (at SAFEU) at gzhead 0,
   split on deflate()'s three early returns: an early call is ZdDeflEarlyU.dfacts_early (no RDI premise), every other
   call is F0's ZdDeflF0U.dfacts0_cov (SAFEG6x, lifted to SAFEU). Left named: F0a's MI / BSL / IBV (RDI's), and on the
   non-early calls the classes the run instance does not cover yet: FINISH_STATE with input and RANK (       's RANK
   branch). unit-d (         ,           ): INIT / GZIP with pending bytes is covered now (finding 4). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflEarly6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLib2DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflEarlyU.
Local Open Scope Z_scope.

(** dfacts is monotone in its SAFE *)
Lemma dfacts_mono : forall (S1 S2 : gz_header -> deflate_state -> Z -> Prop) gzh ds ds' gh zc flush,
  (forall g d f, S1 g d f -> S2 g d f) ->
  ZdDeflTopU.dfacts S1 gzh ds ds' gh zc flush -> ZdDeflTopU.dfacts S2 gzh ds ds' gh zc flush.
Proof. intros S1 S2 gzh ds ds' gh zc flush H (A & B). split; [apply H; exact A | exact B]. Qed.

Theorem dfacts_g0 : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  (* MI *)
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  (* on a call with no early return: the classes RANK owns *)
  (flush <= Z_BLOCK -> out_cap <> 0 -> (ds_status ds = FINISH_STATE -> flush = Z_FINISH) ->
     (ds_status ds = FINISH_STATE -> inb = [])
     /\ Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = false) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts ZdLib2DU.SAFEU gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV COV.
  destruct (Z_lt_le_dec Z_BLOCK flush) as [EB|FB].
  { exact (ZdDeflEarlyU.dfacts_early m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
             (or_introl EB)). }
  destruct (Z.eq_dec out_cap 0) as [O0|OA].
  { exact (ZdDeflEarlyU.dfacts_early m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
             (or_intror (or_intror O0))). }
  destruct (Z.eq_dec (ds_status ds) FINISH_STATE) as [EF|NF].
  - destruct (Z.eq_dec flush Z_FINISH) as [F4|F4].
    2: { exact (ZdDeflEarlyU.dfacts_early m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                  (or_intror (or_introl (conj EF F4)))). }
    destruct (COV FB OA (fun _ => F4)) as (FI & RK).
    destruct (ZdDeflF0U.dfacts0_cov m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW
                HP AD BSL IBV FB OA (fun _ => conj F4 (FI EF)) RK) as (ds2 & DQ2 & SA2 & DF).
    exists ds2. split; [exact DQ2|]. split; [exact SA2|].
    exact (dfacts_mono _ _ gzh ds ds2 gh _ flush (fun g d f H => or_introl H) DF).
  - destruct (COV FB OA (fun X => False_ind _ (NF X))) as (FI & RK).
    destruct (ZdDeflF0U.dfacts0_cov m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW
                HP AD BSL IBV FB OA (fun X => False_ind _ (NF X)) RK) as (ds2 & DQ2 & SA2 & DF).
    exists ds2. split; [exact DQ2|]. split; [exact SA2|].
    exact (dfacts_mono _ _ gzh ds ds2 gh _ flush (fun g d f H => or_introl H) DF).
Qed.
