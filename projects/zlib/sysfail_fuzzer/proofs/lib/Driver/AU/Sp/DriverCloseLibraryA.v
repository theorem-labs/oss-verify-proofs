(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
Import -(notations) ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
Open Scope Z_scope.

Theorem drop HA m m' d d' ps LA LBL i g s' e' :
  LibRepFullA.librepFullAH HA m d ps LA LBL -> (i < 16)%N ->
  h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) ->
  d_h d' = set_nthN i (d_h d) h_empty ->
  d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' ->
  d_blocks d' = bremsA (GzStateS.gz_blks g) (d_blocks d) -> List.NoDup (map fst (d_blocks d)) ->
  ZtInvU.ztinv d' ->
  keepsA m m' (fun a => with_shadowA (fun x =>
      LibBlkMapA.in_ablk3 (lremsA (GzStateS.gz_blks g) (d_blocks d) LBL) x \/
      LibBlkMapA.in_ablk3 (A_minvA.lib_arenaA LA) x) a \/ (statics_rngA a \/ ihdr_rangeA a)) ->
  LibRepFullA.librepFullAH HA m' d' (set_nthN i ps 0) LA (lremsA (GzStateS.gz_blks g) (d_blocks d) LBL).
Proof.
  intros LX Hi Hg Eh Et Eb ND ZI' AG. pose proof LibRepFullA.rep_lawsA_full as RL.
  pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT & GZDF & GZIF & GZRF & GZDM & GZIM & GZRM & TFT).
  rewrite !nthN_nth in *. rewrite set_nthN_set_nth in Eh. rewrite set_nthN_set_nth.
  assert (Hi' : (N.to_nat i < 16)%nat) by lia.
  pose proof (LibRepAP.LU_KILL_A_ok _ _ _ _ _ _ _ RL m d ps LA LBL HA (N.to_nat i)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) LX Hi' ND
                ltac:(rewrite Hg; apply Permutation_refl)) as K1.
  assert (K2 : LibRepFullA.librepFullAH HA
                 m' (sd_blocks (hclr (N.of_nat (N.to_nat i)) d) (bremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) (d_blocks d)))
                 (set_nth (N.to_nat i) ps 0) LA (lremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) (d_blocks d) LBL)).
  { eapply LibRepAP.lrx_frame_genA with (Sx := fun a => statics_rngA a \/ ihdr_rangeA a); try eassumption.
    - intros a H. left. exact H.
    - intros a H. right. exact H.
    - intros a Ha0 Ha. apply (AG a Ha0). destruct Ha as [(b & Hb & Rb)|[(b & Hb & Rb)|[Hs|(a' & Ha' & ->)]]].
      + left; left; left. exists b. split; [exact Hb| unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size, ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size in *; lia].
      + left; left; right. exists b. split; [exact Hb| unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size, ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size in *; lia].
      + right. exact Hs.
      + left; right. exists a'. split; [| reflexivity].
        destruct Ha' as [(b & Hb & Rb)|(b & Hb & Rb)]; [left| right]; exists b; (split; [exact Hb| unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size, ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size in *; lia]). }
  eapply LibRepAP.lrx_tA; try eassumption.
  all: first [ (rewrite Eh; unfold hclr; rewrite set_nthN_set_nth, Nat2N.id; reflexivity)
             | (rewrite Eb; reflexivity)
             | (rewrite Et; reflexivity) ].
Qed.
