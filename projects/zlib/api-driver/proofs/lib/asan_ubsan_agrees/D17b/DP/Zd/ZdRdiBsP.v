(*              (the RDI text's projections, item (c),           ): the P twin of               , over
   ZdRepP.srep_def r17 (the same model conjuncts as U):
   - bslibv0_P: ZdDeflUnionP.bslibv0_stmtP (D2P_BSLIBV0); bslibv0_zcP: ZdC1P.bslibv0_stmtZcP (C1P_BSLIBV0).
   Both go through ZdRdiBsU.bslibv0_model. Each statement is word for word its binder. Model facts only. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiBsU.
Local Open Scope Z_scope.

Lemma bslibv0_P : forall (m : word -> option byte) L HA pv z ds (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepP.srep_def m L HA pv z ds -> ds_gzhead ds = 0 ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
  /\ (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
      \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
        ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8).
Proof.
  intros m L HA pv z ds gzh inb out_cap flush (ds' & _ & (S & p & gh & SA) & _ & LG & _ & RD) G.
  destruct SA as (ZS & _). destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & _).
  destruct LG as (_ & _ & _ & _ & HB).
  apply (ZdRdiBsU.bslibv0_model gzh ds z inb out_cap flush RD); [| exact TI | exact TO | exact DT | exact G].
  intros [X|X]; apply HB; [left | right; left]; exact X.
Qed.

Lemma bslibv0_zcP : forall (m : word -> option byte) L HA pv z ds (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepP.srep_def_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds -> ds_gzhead ds = 0 ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
  /\ (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
      \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
        ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8).
Proof.
  intros m L HA pv z ds gzh inb out_cap flush (ds' & _ & (S & p & gh & SA) & _ & LG & _ & RD) G.
  destruct SA as (ZS & _). destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & _).
  destruct LG as (_ & _ & _ & _ & HB).
  apply (ZdRdiBsU.bslibv0_model gzh ds z inb out_cap flush RD); [| exact TI | exact TO | exact DT | exact G].
  intros [X|X]; apply HB; [left | right; left]; exact X.
Qed.
