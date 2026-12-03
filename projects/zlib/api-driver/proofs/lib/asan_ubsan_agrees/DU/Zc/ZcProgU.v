(** * DU/Zc/ZcProgU: compress2's progress (unit-d, ZC_U; C2_PROG of ZcC2LoopU). Image-free: model facts only.

    A pass of compress2_body that returns Z_OK consumed input or produced output, so the loop's measure c2M drops and
    the model's fuel covers every machine pass. The argument follows DeflInvCore's stage lemmas along deflate_core
    (RefDeflateHdr5.deflate_core_front): every Z_OK exit either leaves avail_out = 0 (the front's pending flush,
    the header, the trailer) or comes from the compressors with CPROG (blocks_inv: avail_out = 0, or the cursors
    moved). dcore's bookkeeping (next_in + avail_in = ILEN, avail_out + |out| = OCAP) turns either into a consumed byte
    or an output byte. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  RefDeflateHdr5 DeflateInv DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateHdr1 RefDeflateHdr2 RefDeflateRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Prog.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

  (** a Z_OK return of deflate_core on Z_FINISH consumed input or produced output *)
  Theorem core_prog : forall s, dcore ws hs PBL ILEN OCAP tot0 s ->
    snd (deflate_core s Z_FINISH) = Z_OK ->
    0 < cs_next_in (ds_strm (fst (deflate_core s Z_FINISH))) \/ 0 < zlength (cs_out_rev (ds_strm (fst (deflate_core s Z_FINISH)))).
  Proof.
    intros s D. assert (HF : 0 <= Z_FINISH < 16) by (unfold Z_FINISH; lia).
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s D) as BB0.
    rewrite deflate_core_front. unfold front_spec.
    pose proof (f1_inv ws hs PBL ILEN OCAP tot0 Z_FINISH HF s D) as F1.
    destruct (RefDeflateHdr1.f1_spec s Z_FINISH) as [[s1 rc1]|].
    { destruct F1 as [_ R1]. cbn [fst snd]. intros E. subst rc1. exfalso. clear -R1. cbv in R1. destruct R1; discriminate. }
    destruct F1 as (F5 & A0 & SFF).
    assert (OC : 0 < OCAP) by (clear -BB0 A0; lia).
    destruct (f2_inv ws hs PBL ILEN OCAP tot0 HPBL Z_FINISH HF s D F5 A0) as [_ P2].
    destruct (RefDeflateHdr2.f2_spec s Z_FINISH) as [s2 rc2 | s2 | s2].
    - destruct P2 as (D2 & _ & A2). cbn [fst snd]. intros E. right.
      pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s2 D2) as BB. rewrite (A2 E) in BB. clear -BB OC. lia.
    - destruct P2 as (Z2 & NF2 & A2 & _).
      destruct (f3_inv ws hs PBL ILEN OCAP tot0 HPBL s2 Z2 NF2) as (_ & _ & P3).
      destruct (f3_spec s2) as [s3 [rc3|]].
      + destruct P3 as (D3 & _ & A3). cbn [fst snd]. intros _. right.
        pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s3 D3) as BB. rewrite A3 in BB. clear -BB OC. lia.
      + destruct P3 as (Z3 & SB3 & _). unfold blocks_or_idle.
        destruct (blocks_cond s3 Z_FINISH) eqn:BC.
        * destruct (blocks_inv ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL Z_FINISH HF s3 Z3 SB3 F5) as [_ BP].
          pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s3 (proj1 Z3)) as BB3.
          destruct (blocks_body s3 Z_FINISH) as [s4 [rc4|]].
          -- destruct BP as (D4 & _ & CP). cbn [fst snd]. intros _.
             pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s4 D4) as BB4.
             unfold CPROG in CP. destruct CP as [A4|[[_ X]|(L1 & L2 & L3)]].
             ++ right. rewrite A4 in BB4. clear -BB4 OC. lia.
             ++ exfalso. clear -X. cbv in X. discriminate X.
             ++ destruct (Z.eq_dec (cs_avail_out (ds_strm s3)) 0) as [Z0|NZ].
                ** right. rewrite Z0 in L1. clear -BB4 L1 OC. lia.
                ** destruct (L3 ltac:(clear -BB3 NZ; lia) ltac:(intros X; exfalso; clear -X; cbv in X; discriminate X)) as [S1|S1].
                   --- right. clear -BB3 BB4 S1. lia.
                   --- left. clear -BB3 BB4 S1. lia.
          -- destruct BP as (D4 & P4 & PO4 & SN4 & SF4 & _).
             destruct (tail_inv ws hs PBL ILEN OCAP tot0 HPBL Z_FINISH s4 (conj D4 (conj P4 PO4)) SN4 SF4) as (_ & TD & _ & TA).
             intros E. right.
             pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ TD) as BB. rewrite (TA E eq_refl) in BB. clear -BB OC. lia.
        * exfalso. unfold blocks_cond in BC. rewrite SB3 in BC.
          replace (negb (Z_FINISH =? Z_NO_FLUSH)) with true in BC by reflexivity.
          replace (negb (BUSY_STATE =? FINISH_STATE)) with true in BC by reflexivity.
          cbn [andb] in BC. rewrite !Bool.orb_true_r in BC. discriminate BC.
    - destruct P2 as (Z2 & SF2 & AI2 & A2 & _). pose proof (proj1 Z2) as D2.
      pose proof (di_finlook _ _ _ _ (co_inv _ _ _ _ _ _ _ D2) SF2) as [L2 SN2].
      unfold blocks_or_idle.
      replace (blocks_cond s2 Z_FINISH) with false
        by (unfold blocks_cond; rewrite AI2, L2, SF2, !Z.eqb_refl; cbn [negb orb andb]; rewrite Bool.andb_false_r; reflexivity).
      change (Z_FINISH =? Z_NO_FLUSH) with false. cbv iota.
      destruct (tail_inv ws hs PBL ILEN OCAP tot0 HPBL Z_FINISH s2 Z2 SN2 ltac:(intros _; exact SF2)) as (_ & TD & _ & TA).
      intros E. right.
      pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ TD) as BB. rewrite (TA E eq_refl) in BB. clear -BB OC. lia.
  Qed.

  (** the same as one sum, with the result's cursors in range (core_inv's dcore of the result) *)
  Corollary core_prog_sum : forall s, dcore ws hs PBL ILEN OCAP tot0 s ->
    snd (deflate_core s Z_FINISH) = Z_OK ->
    0 <= cs_next_in (ds_strm (fst (deflate_core s Z_FINISH))) /\ 0 <= zlength (cs_out_rev (ds_strm (fst (deflate_core s Z_FINISH))))
    /\ 0 < cs_next_in (ds_strm (fst (deflate_core s Z_FINISH))) + zlength (cs_out_rev (ds_strm (fst (deflate_core s Z_FINISH)))).
  Proof.
    intros s D E. assert (HF : 0 <= Z_FINISH < 16) by (unfold Z_FINISH; lia).
    destruct (core_inv ws hs PBL ILEN OCAP tot0 tfb_safe_holds tfb_room_holds HPBL Z_FINISH HF s D) as (_ & D1 & _).
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D1) as BB.
    destruct (core_prog s D E) as [P|P]; clear -BB P; lia.
  Qed.
End Prog.
