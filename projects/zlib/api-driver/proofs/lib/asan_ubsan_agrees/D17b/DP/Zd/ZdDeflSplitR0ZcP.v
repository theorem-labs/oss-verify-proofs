(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                      , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D, the RANK split and Z1b's third class, P side,           ): the P twin of
   DU/Zd/ZdDeflSplitRU (                       ): ZdLib3DP's DFACTS (at SAFEP3) split by call class, at gzhead 0
   and at gzhead <> 0: an early call is ZdDeflEarlyZcP.dfacts_earlyP, a call of the RANK / FINISH-with-input class
   ZdDeflRankP's dfactsR_cov0P / dfactsR_covGP (SAFER,        's        run), at gzhead <> 0 a call the entry flush
   stops at GZIP_STATE ZdDeflFrontP.dfactsF_covGP (SAFEF,       ), every other call ZdDeflF0ZcP.dfacts0_covP /
   ZdDeflFGP.dfactsG_cov2P (SAFEG6pB) with        's ZdGzkFb2U.FB6_gz. No call-class premise is left. Left named
   as on U: MI / BSL / IBV (gzhead 0) and MIG (gzhead <> 0). NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflRank6p DeflFront6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflRankU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdDeflTopP ZdSafe0bP ZdLib2DP ZdLib3DP ZdDeflF0ZcP
  ZdDeflEarlyZcP ZdDeflSplitP ZdDeflRankZcP ZdDeflSplitRP.
Import ListNotations.
Local Open Scope Z_scope.

(** the exists form of dfacts is monotone in its SAFE *)
Lemma ex_monoP : forall (S1 S2 : gz_header -> deflate_state -> Z -> Prop) (m : word -> option byte) L HA pv z ds S p gh
    gzh zc flush,
  (forall g d f, S1 g d f -> S2 g d f) ->
  (exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds'' S p gh
     /\ ZdDeflTopP.dfacts S1 gzh ds ds'' gh zc flush) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts S2 gzh ds ds'' gh zc flush.
Proof.
  intros S1 S2 m L HA pv z ds S p gh gzh zc flush H (ds2 & A & B & C).
  exists ds2. split; [exact A|]. split; [exact B|]. exact (ZdDeflSplitP.dfacts_monoP S1 S2 gzh ds ds2 gh zc flush H C).
Qed.


(** ZdLib3DP's DFACTS at gzhead 0: no call-class premise *)
Theorem dfacts_g0RP : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  (ZdRepP.srep_def_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  (* MI *)
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts ZdLib3DP.SAFEP3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV.
  destruct (Z_lt_le_dec Z_BLOCK flush) as [EB|FB].
  { exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush ZdDeflSplitRP.p_e
             (ZdDeflEarlyZcP.dfacts_earlyP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_introl EB))). }
  destruct (Z.eq_dec out_cap 0) as [O0|OA].
  { exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush ZdDeflSplitRP.p_e
             (ZdDeflEarlyZcP.dfacts_earlyP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_intror (or_intror O0)))). }
  destruct (Z.eq_dec (ds_status ds) FINISH_STATE) as [EF|NF].
  - destruct (Z.eq_dec flush Z_FINISH) as [F4|F4].
    2: { exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush ZdDeflSplitRP.p_e
                  (ZdDeflEarlyZcP.dfacts_earlyP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                     (or_intror (or_introl (conj EF F4))))). }
    destruct inb as [|b inb'].
    + (* FINISH, no input: the instance *)
      apply (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush ZdDeflSplitRP.p_g).
      apply (ZdDeflF0ZcP.dfacts0_covP m L HA pv z ds ds' S p gh gzh [] out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW HP
               AD BSL IBV FB OA (fun _ => conj F4 eq_refl)).
      rewrite F4. apply ZdDeflRankU.rank_err_fin.
    + (* FINISH with input:        's run. The class is asserted by tactics: an ltac:(discriminate) inside the class
         term did not end in 100 s *)
      assert (CL : ZdDeflRankU.rcls ds (b :: inb') out_cap z flush).
      { right. split; [exact EF|]. split; [exact F4|]. discriminate. }
      apply (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush ZdDeflSplitRP.p_r).
      exact (ZdDeflRankZcP.dfactsR_cov0P m L HA pv z ds ds' S p gh gzh (b :: inb') out_cap flush SR DQ SA BYR IL OC FL HD
               G DW DI0 HW HP AD BSL IBV FB OA CL).
  - destruct (Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush) eqn:RK.
    + (* RANK's Z_BUF_ERROR:        's run *)
      assert (F4 : flush <> Z_FINISH) by (intros E; rewrite E, ZdDeflRankU.rank_err_fin in RK; discriminate).
      apply (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush ZdDeflSplitRP.p_r).
      exact (ZdDeflRankZcP.dfactsR_cov0P m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
               G DW DI0 HW HP AD BSL IBV FB OA (or_introl (conj NF (conj F4 RK)))).
    + (* the instance *)
      exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush ZdDeflSplitRP.p_g
               (ZdDeflF0ZcP.dfacts0_covP m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW
                  HP AD BSL IBV FB OA (fun X => False_ind _ (NF X)) RK)).
Qed.

