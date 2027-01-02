(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_hsiteS KillKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflateBlockKeepA.
From Stdlib Require Import Permutation.
Import ListNotations.
Local Open Scope Z_scope.
Section Preserve.
Context {rc:runConstT}.
Local Notation AHEAPa := (AMalloc_iface.AHEAP AI).
Local Notation CI := (AMalloc_iface.aci AI).
  Definition yokA (Y : Z -> Prop) : Prop :=
    forall a, Y a -> 0 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI /\ ~ statics_rngA a /\ ~ ihdr_rangeA a
                     /\ alib_w a.

  Lemma presFA_refileIGA : forall F RNG s LA LBL LBLh sp m m' L' RNG' st' (X Y : Z -> Prop),
    yokA Y ->
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m -> ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ (X a \/ Y a) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    AHEAPa L' RNG' st' (LBa F LA LBLh) m' ->
    (forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) ->
    presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG s LA LBL LBLh sp m m' L' RNG' st' X Y YOK AOK HP SPL SPS ZP HP' XIN.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (XB : forall a, X a -> exists b, In b (LA ++ LBL) /\ ab3_addr b <= a < ab3_addr b + ab3_size b
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                   /\ ab3_addr b + ab3_size b <= ATOP
                   /\ In (to_ablock b) (LBa F LA LBL)).
    { intros a Xa. destruct (XIN a Xa) as (b & Hb & Hr). exists b. split; [exact Hb|]. split; [exact Hr|].
      pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror Hb))) as (BK & _ & BT).
      split; [exact BK|]. split; [exact BT|]. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
     
    assert (NLB : forall bq b, In bq (ac_lb F) -> In b (LA ++ LBL) -> to_ablock bq <> to_ablock b).
    { intros bq b Hq Hb. pose proof ND as ND2. unfold LBa in ND2. rewrite map_app, <- app_assoc in ND2.
      eapply nodup_app_neq; [exact ND2| apply in_map; exact Hq|].
      apply in_or_app; left. apply in_map. exact Hb. }
    assert (NFK : forall bq b, In bq (ac_fk F) -> In b (LA ++ LBL) -> bq <> to_ablock b).
    { intros bq b Hq Hb E. pose proof ND as ND2. unfold LBa in ND2.
      apply (nodup_app_neq _ _ (to_ablock b) bq ND2); [apply in_map; apply in_or_app; right; exact Hb| exact Hq| symmetry; exact E]. }
     
    assert (XNS : forall a', 0 <= a' < 2^47 -> ~ X (shadow_of a')).
    { intros a' Ha' Xa. destruct (XB _ Xa) as (b & Hb & Hr & BK & BT & _).
      assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
      { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK. unfold SHB, HIGHMEM_LO in SR. lia. }
    intros a Ha HC. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
    - apply ZP; [exact Ha| left; lia|].
      intros [Xa|Ya]; [destruct (XB a Xa) as (b & _ & Hr & _ & BT & _); lia|].
      destruct (YOK a Ya) as (Y1 & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Y1. lia.
    - apply ZP; [exact Ha| |].
      + right; right; left. exists (to_ablock bq). split.
        * apply in_or_app; left; apply in_map. apply in_or_app; left; exact Hb.
        * destruct bq as [[pb Ab] kb]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
      + intros [Xa|Ya].
        2: { destruct (YOK a Ya) as (Y1 & _).
             pose proof (blkA_range AI _ _ _ F LA LBL m bq HP (in_or_app _ _ _ (or_introl Hb))) as (BKq & _ & _).
             destruct bq as [[pb Ab] kb]. unfold ab3_addr, ab3_size in Hr, BKq. cbn [fst snd] in Hr, BKq.
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKq, Y1. lia. }
        destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
        assert (INq : In (to_ablock bq) (LBa F LA LBL))
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                    (NLB bq b Hb Hb')) as [D|D];
          destruct bq as [[pb Ab] kb]; destruct b as [[pb' Ab'] kb'];
          unfold ab3_addr, ab3_size in Hr, Hr'; cbn [fst snd] in Hr, Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; right; left; exists bq; split; [apply in_or_app; right; exact Hb| exact Hr]|].
      intros [Xa|Ya].
      2: { destruct (YOK a Ya) as (Y1 & _).
           pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                         (in_or_app _ _ _ (or_intror Hb))) as (B0 & _ & _).
           unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0, Y1. lia. }
      destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      assert (INq : In bq (LBa F LA LBL)) by (apply in_or_app; right; exact Hb).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INq INb
                  (NFK bq b Hb Hb')) as [D|D];
        destruct b as [[pb' Ab'] kb']; unfold ab3_addr, ab3_size in Hr'; cbn [fst snd] in Hr'; cbn in D; lia.
    - apply ZP; [exact Ha| right; left; exact Hi|].
      intros [Xa|Ya]; [| destruct (YOK a Ya) as (_ & _ & _ & Y4); exact (NA Y4)].
      destruct (XB a Xa) as (b & Hb' & Hr' & _ & _ & INb).
      destruct Hi as (iv & Hiv & Hri).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INb) as (B0 & _ & _).
      destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. cbn in B0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI, B0. lia.
    - destruct Ha' as [X1|(bq & Hb & Hr)].
      + apply ZP; [exact Ha| |].
        * right; right; right. exists a'.
          split; [left; lia| symmetry; apply KillKitSA.shad_shadow_of].
        * intros [Xa|Ya]; [exact (XNS a' ltac:(lia) Xa)|].
          destruct (YOK _ Ya) as (Y1 & _). unfold shadow_of, SHB in Y1. rewrite Z.shiftr_div_pow2 in Y1 by lia.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Y1. Z.div_mod_to_equations. lia.
      + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
        * destruct (KillKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP
                      (in_or_app _ _ _ (or_intror Hb)) HP' (in_or_app _ _ _ (or_intror Hb)) Hr) as [E W].
          split; [exact E| intros _; exact W].
        * pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_or_app _ _ _ (or_intror Hb))) as (B0 & _ & BB). cbn in B0, BB.
          apply ZP; [| |].
          -- unfold shadow_of, SHB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0.
             rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          -- right; right; right. exists a'.
             split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
             symmetry; apply KillKitSA.shad_shadow_of.
          -- unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0.
             intros [Xa|Ya]; [exact (XNS a' ltac:(lia) Xa)|].
             destruct (YOK _ Ya) as (Y1 & _). unfold shadow_of, SHB in Y1. rewrite Z.shiftr_div_pow2 in Y1 by lia.
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Y1. Z.div_mod_to_equations. lia.
  Qed.
  Lemma yok_hookA : yokA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA.
  Proof.
    intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Ha.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, statics_rngA, ihdr_rangeA, alib_w, A_DSLC_LO, A_DSLC_HI.
    lia.
  Qed.
End Preserve.
