(*              (Part D, the RANK split and Z1b's third class, P side,           ): the P twin of
   DU/Zd/ZdDeflSplitRU (                       ): ZdLib3DP's DFACTS (at SAFEP3) split by call class, at gzhead 0
   and at gzhead <> 0: an early call is ZdDeflEarlyP.dfacts_earlyP, a call of the RANK / FINISH-with-input class
   ZdDeflRankP's dfactsR_cov0P / dfactsR_covGP (SAFER,        's        run), at gzhead <> 0 a call the entry flush
   stops at GZIP_STATE ZdDeflFrontP.dfactsF_covGP (SAFEF,       ), every other call ZdDeflF0P.dfacts0_covP /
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdGzkFb2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflRankU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFrontU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdDeflTopP ZdSafe0bP ZdLib2DP ZdLib3DP ZdDeflF0P
  ZdDeflEarlyP ZdDeflSplitP ZdDeflFGP ZdDeflRankP ZdDeflFrontP.
Import ListNotations.
Local Open Scope Z_scope.

(** the exists form of dfacts is monotone in its SAFE *)
Lemma ex_monoP : forall (S1 S2 : gz_header -> deflate_state -> Z -> Prop) (m : word -> option byte) L HA pv z ds S p gh
    gzh zc flush,
  (forall g d f, S1 g d f -> S2 g d f) ->
  (exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
     /\ ZdDeflTopP.dfacts S1 gzh ds ds'' gh zc flush) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts S2 gzh ds ds'' gh zc flush.
Proof.
  intros S1 S2 m L HA pv z ds S p gh gzh zc flush H (ds2 & A & B & C).
  exists ds2. split; [exact A|]. split; [exact B|]. exact (ZdDeflSplitP.dfacts_monoP S1 S2 gzh ds ds2 gh zc flush H C).
Qed.

Lemma p_e : forall g d f, ZdLib2DP.SAFEP g d f -> ZdLib3DP.SAFEP3 g d f.
Proof. intros g d f H. left. left. exact H. Qed.
Lemma p_g : forall g d f, ZdSafe0bP.SAFEG6pB g d f -> ZdLib3DP.SAFEP3 g d f.
Proof. intros g d f H. left. left. left. exact H. Qed.
Lemma p_r : forall g d f, DeflRank6p.SAFER g d f -> ZdLib3DP.SAFEP3 g d f.
Proof. intros g d f H. left. right. exact H. Qed.
Lemma p_f : forall g d f, DeflFront6p.SAFEF g d f -> ZdLib3DP.SAFEP3 g d f.
Proof. intros g d f H. right. exact H. Qed.

(** ZdLib3DP's DFACTS at gzhead 0: no call-class premise *)
Theorem dfacts_g0RP : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepP.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  (* MI *)
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts ZdLib3DP.SAFEP3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV.
  destruct (Z_lt_le_dec Z_BLOCK flush) as [EB|FB].
  { exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_e
             (ZdDeflEarlyP.dfacts_earlyP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_introl EB))). }
  destruct (Z.eq_dec out_cap 0) as [O0|OA].
  { exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_e
             (ZdDeflEarlyP.dfacts_earlyP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_intror (or_intror O0)))). }
  destruct (Z.eq_dec (ds_status ds) FINISH_STATE) as [EF|NF].
  - destruct (Z.eq_dec flush Z_FINISH) as [F4|F4].
    2: { exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_e
                  (ZdDeflEarlyP.dfacts_earlyP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                     (or_intror (or_introl (conj EF F4))))). }
    destruct inb as [|b inb'].
    + (* FINISH, no input: the instance *)
      apply (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_g).
      apply (ZdDeflF0P.dfacts0_covP m L HA pv z ds ds' S p gh gzh [] out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW HP
               AD BSL IBV FB OA (fun _ => conj F4 eq_refl)).
      rewrite F4. apply ZdDeflRankU.rank_err_fin.
    + (* FINISH with input:        's run. The class is asserted by tactics: an ltac:(discriminate) inside the class
         term did not end in 100 s *)
      assert (CL : ZdDeflRankU.rcls ds (b :: inb') out_cap z flush).
      { right. split; [exact EF|]. split; [exact F4|]. discriminate. }
      apply (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_r).
      exact (ZdDeflRankP.dfactsR_cov0P m L HA pv z ds ds' S p gh gzh (b :: inb') out_cap flush SR DQ SA BYR IL OC FL HD
               G DW DI0 HW HP AD BSL IBV FB OA CL).
  - destruct (Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush) eqn:RK.
    + (* RANK's Z_BUF_ERROR:        's run *)
      assert (F4 : flush <> Z_FINISH) by (intros E; rewrite E, ZdDeflRankU.rank_err_fin in RK; discriminate).
      apply (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_r).
      exact (ZdDeflRankP.dfactsR_cov0P m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
               G DW DI0 HW HP AD BSL IBV FB OA (or_introl (conj NF (conj F4 RK)))).
    + (* the instance *)
      exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_g
               (ZdDeflF0P.dfacts0_covP m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW
                  HP AD BSL IBV FB OA (fun X => False_ind _ (NF X)) RK)).
Qed.

(** ZdLib3DP's DFACTS at gzhead <> 0, FB6's transfer bound: no call-class premise *)
Theorem dfacts_gnRP : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepP.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  (* MIG *)
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts ZdLib3DP.SAFEP3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DG W HW HP AD BY.
  pose proof (fun g s b l t => ZdGzkFb2U.FB6_gz s g b l t) as FB6gz.
  destruct (Z_lt_le_dec Z_BLOCK flush) as [EB|FB].
  { exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_e
             (ZdDeflEarlyP.dfacts_earlyP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_introl EB))). }
  destruct (Z.eq_dec out_cap 0) as [O0|OA].
  { exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_e
             (ZdDeflEarlyP.dfacts_earlyP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_intror (or_intror O0)))). }
  destruct (Z.eq_dec (ds_status ds) FINISH_STATE) as [EF|NF].
  - destruct (Z.eq_dec flush Z_FINISH) as [F4|F4].
    2: { exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_e
                  (ZdDeflEarlyP.dfacts_earlyP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                     (or_intror (or_introl (conj EF F4))))). }
    destruct inb as [|b inb'].
    + (* FINISH, no input: the instance (not GZIP_STATE, so the room premise is empty) *)
      assert (RK : Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall [] out_cap z))) flush = false)
        by (rewrite F4; apply ZdDeflRankU.rank_err_fin).
      assert (RM : ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap)
        by (intros Gz; rewrite EF in Gz; unfold FINISH_STATE, GZIP_STATE in Gz; lia).
      exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_g
               (ZdDeflFGP.dfactsG_cov2P m L HA pv z ds ds' S p gh gzh [] out_cap flush FB6gz DQ SA BYR IL OC FL HD G DG
                  W HW HP AD BY FB OA RK RM (fun _ => conj F4 eq_refl))).
    + (* FINISH with input:        's run *)
      assert (CL : ZdDeflRankU.rcls ds (b :: inb') out_cap z flush).
      { right. split; [exact EF|]. split; [exact F4|]. discriminate. }
      exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_r
               (ZdDeflRankP.dfactsR_covGP m L HA pv z ds ds' S p gh gzh (b :: inb') out_cap flush SR DQ SA BYR IL OC FL
                  HD G DG W HW HP AD BY FB OA CL)).
  - destruct (Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush) eqn:RK.
    + (* RANK's Z_BUF_ERROR:        's run *)
      assert (F4 : flush <> Z_FINISH) by (intros E; rewrite E, ZdDeflRankU.rank_err_fin in RK; discriminate).
      exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_r
               (ZdDeflRankP.dfactsR_covGP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DG
                  W HW HP AD BY FB OA (or_introl (conj NF (conj F4 RK))))).
    + destruct (Z.eq_dec (ds_status ds) GZIP_STATE) as [EG|NG];
        [destruct (Z.eq_dec (ds_pending ds) 0) as [P0|PN];
           [|destruct (Z_le_gt_dec out_cap (ds_pending ds)) as [RM|RM]] |].
      * (* GZIP_STATE, nothing pending: the instance *)
        assert (RM : ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap)
          by (intros _ P; contradiction).
        exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_g
                 (ZdDeflFGP.dfactsG_cov2P m L HA pv z ds ds' S p gh gzh inb out_cap flush FB6gz DQ SA BYR IL OC FL HD G
                    DG W HW HP AD BY FB OA RK RM (fun X => False_ind _ (NF X)))).
      * (* the entry flush fills the output at GZIP_STATE:        's front run *)
        assert (FC : ZdDeflFrontU.fcls ds out_cap) by (split; [exact EG | split; [exact PN | exact RM]]).
        exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_f
                 (ZdDeflFrontP.dfactsF_covGP m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G
                    DG W HW HP AD BY FB OA FC)).
      * (* GZIP_STATE, room for the pending bytes: the instance *)
        assert (RM' : ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap)
          by (intros _ _; lia).
        exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_g
                 (ZdDeflFGP.dfactsG_cov2P m L HA pv z ds ds' S p gh gzh inb out_cap flush FB6gz DQ SA BYR IL OC FL HD G
                    DG W HW HP AD BY FB OA RK RM' (fun X => False_ind _ (NF X)))).
      * (* not GZIP_STATE: the instance *)
        assert (RM : ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap)
          by (intros Gz; contradiction).
        exact (ex_monoP _ _ m L HA pv z ds S p gh gzh _ flush p_g
                 (ZdDeflFGP.dfactsG_cov2P m L HA pv z ds ds' S p gh gzh inb out_cap flush FB6gz DQ SA BYR IL OC FL HD G
                    DG W HW HP AD BY FB OA RK RM (fun X => False_ind _ (NF X)))).
Qed.
