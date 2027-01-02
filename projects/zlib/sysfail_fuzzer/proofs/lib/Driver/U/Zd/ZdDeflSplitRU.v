(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflInst6x. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflRank6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflFront6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLib2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLib3DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflEarlyU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflSplitU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflFGU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdGzkFb2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflRankU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflFrontU.
Import ListNotations.
Local Open Scope Z_scope.

 
Lemma ex_mono : forall (S1 S2 : gz_header -> deflate_state -> Z -> Prop) (m : word -> option byte) L HA pv z ds S p gh
    gzh zc flush,
  (forall g d f, S1 g d f -> S2 g d f) ->
  (exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
     /\ ZdDeflTopU.dfacts S1 gzh ds ds'' gh zc flush) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts S2 gzh ds ds'' gh zc flush.
Proof.
  intros S1 S2 m L HA pv z ds S p gh gzh zc flush H (ds2 & A & B & C).
  exists ds2. split; [exact A|]. split; [exact B|]. exact (ZdDeflSplitU.dfacts_mono S1 S2 gzh ds ds2 gh zc flush H C).
Qed.

Lemma u_e : forall g d f, ZdLib2DU.SAFEU g d f -> ZdLib3DU.SAFEU3 g d f.
Proof. intros g d f H. left. left. exact H. Qed.
Lemma u_g : forall g d f, DeflInst6x.SAFEG6x g d f -> ZdLib3DU.SAFEU3 g d f.
Proof. intros g d f H. left. left. left. exact H. Qed.
Lemma u_r : forall g d f, DeflRank6u.SAFER g d f -> ZdLib3DU.SAFEU3 g d f.
Proof. intros g d f H. left. right. exact H. Qed.
Lemma u_f : forall g d f, DeflFront6u.SAFEF g d f -> ZdLib3DU.SAFEU3 g d f.
Proof. intros g d f H. right. exact H. Qed.

 
Theorem dfacts_g0R : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
   
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
   
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts ZdLib3DU.SAFEU3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV.
  destruct (Z_lt_le_dec Z_BLOCK flush) as [EB|FB].
  { exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_e
             (ZdDeflEarlyU.dfacts_early m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_introl EB))). }
  destruct (Z.eq_dec out_cap 0) as [O0|OA].
  { exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_e
             (ZdDeflEarlyU.dfacts_early m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_intror (or_intror O0)))). }
  destruct (Z.eq_dec (ds_status ds) FINISH_STATE) as [EF|NF].
  - destruct (Z.eq_dec flush Z_FINISH) as [F4|F4].
    2: { exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_e
                  (ZdDeflEarlyU.dfacts_early m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                     (or_intror (or_introl (conj EF F4))))). }
    destruct inb as [|b inb'].
    +  
      apply (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_g).
      apply (ZdDeflF0U.dfacts0_cov m L HA pv z ds ds' S p gh gzh [] out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW HP
               AD BSL IBV FB OA (fun _ => conj F4 eq_refl)).
      rewrite F4. apply ZdDeflRankU.rank_err_fin.
    + 

      assert (CL : ZdDeflRankU.rcls ds (b :: inb') out_cap z flush).
      { right. split; [exact EF|]. split; [exact F4|]. discriminate. }
      apply (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_r).
      exact (ZdDeflRankU.dfactsR_cov0 m L HA pv z ds ds' S p gh gzh (b :: inb') out_cap flush SR DQ SA BYR IL OC FL HD
               G DW DI0 HW HP AD BSL IBV FB OA CL).
  - destruct (Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush) eqn:RK.
    +  
      assert (F4 : flush <> Z_FINISH) by (intros E; rewrite E, ZdDeflRankU.rank_err_fin in RK; discriminate).
      apply (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_r).
      exact (ZdDeflRankU.dfactsR_cov0 m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
               G DW DI0 HW HP AD BSL IBV FB OA (or_introl (conj NF (conj F4 RK)))).
    +  
      exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_g
               (ZdDeflF0U.dfacts0_cov m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW
                  HP AD BSL IBV FB OA (fun X => False_ind _ (NF X)) RK)).
Qed.

 
Theorem dfacts_gnR : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
   
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts ZdLib3DU.SAFEU3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DG W HW HP AD BY.
  pose proof (fun g s b l t => ZdGzkFb2U.FB6_gz s g b l t) as FB6gz.
  destruct (Z_lt_le_dec Z_BLOCK flush) as [EB|FB].
  { exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_e
             (ZdDeflEarlyU.dfacts_early m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_introl EB))). }
  destruct (Z.eq_dec out_cap 0) as [O0|OA].
  { exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_e
             (ZdDeflEarlyU.dfacts_early m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                (or_intror (or_intror O0)))). }
  destruct (Z.eq_dec (ds_status ds) FINISH_STATE) as [EF|NF].
  - destruct (Z.eq_dec flush Z_FINISH) as [F4|F4].
    2: { exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_e
                  (ZdDeflEarlyU.dfacts_early m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD
                     (or_intror (or_introl (conj EF F4))))). }
    destruct inb as [|b inb'].
    +  
      assert (RK : Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall [] out_cap z))) flush = false)
        by (rewrite F4; apply ZdDeflRankU.rank_err_fin).
      assert (RM : ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap)
        by (intros Gz; rewrite EF in Gz; unfold FINISH_STATE, GZIP_STATE in Gz; lia).
      exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_g
               (ZdDeflFGU.dfactsG_cov2 m L HA pv z ds ds' S p gh gzh [] out_cap flush FB6gz DQ SA BYR IL OC FL HD G DG
                  W HW HP AD BY FB OA RK RM (fun _ => conj F4 eq_refl))).
    +  
      assert (CL : ZdDeflRankU.rcls ds (b :: inb') out_cap z flush).
      { right. split; [exact EF|]. split; [exact F4|]. discriminate. }
      exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_r
               (ZdDeflRankU.dfactsR_covG m L HA pv z ds ds' S p gh gzh (b :: inb') out_cap flush SR DQ SA BYR IL OC FL
                  HD G DG W HW HP AD BY FB OA CL)).
  - destruct (Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush) eqn:RK.
    +  
      assert (F4 : flush <> Z_FINISH) by (intros E; rewrite E, ZdDeflRankU.rank_err_fin in RK; discriminate).
      exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_r
               (ZdDeflRankU.dfactsR_covG m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DG
                  W HW HP AD BY FB OA (or_introl (conj NF (conj F4 RK))))).
    + destruct (Z.eq_dec (ds_status ds) GZIP_STATE) as [EG|NG];
        [destruct (Z.eq_dec (ds_pending ds) 0) as [P0|PN];
           [|destruct (Z_le_gt_dec out_cap (ds_pending ds)) as [RM|RM]] |].
      *  
        assert (RM : ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap)
          by (intros _ P; contradiction).
        exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_g
                 (ZdDeflFGU.dfactsG_cov2 m L HA pv z ds ds' S p gh gzh inb out_cap flush FB6gz DQ SA BYR IL OC FL HD G
                    DG W HW HP AD BY FB OA RK RM (fun X => False_ind _ (NF X)))).
      *  
        assert (FC : ZdDeflFrontU.fcls ds out_cap) by (split; [exact EG | split; [exact PN | exact RM]]).
        exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_f
                 (ZdDeflFrontU.dfactsF_covG m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G
                    DG W HW HP AD BY FB OA FC)).
      *  
        assert (RM' : ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap)
          by (intros _ _; lia).
        exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_g
                 (ZdDeflFGU.dfactsG_cov2 m L HA pv z ds ds' S p gh gzh inb out_cap flush FB6gz DQ SA BYR IL OC FL HD G
                    DG W HW HP AD BY FB OA RK RM' (fun X => False_ind _ (NF X)))).
      *  
        assert (RM : ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap)
          by (intros Gz; contradiction).
        exact (ex_mono _ _ m L HA pv z ds S p gh gzh _ flush u_g
                 (ZdDeflFGU.dfactsG_cov2 m L HA pv z ds ds' S p gh gzh inb out_cap flush FB6gz DQ SA BYR IL OC FL HD G
                    DG W HW HP AD BY FB OA RK RM (fun X => False_ind _ (NF X)))).
Qed.
