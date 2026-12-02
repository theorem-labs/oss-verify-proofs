(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ARep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pLay. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JS0.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.

   
  Lemma vis_al8 : forall bn, In bn asan_vis_app -> zv V (fst bn) mod 8 = 0 /\ (zv V (fst bn) + zv V (snd bn)) mod 8 = 0.
  Proof.
    intros bn Hin. unfold asan_vis_app in Hin.
    

    destruct Hin as [<- | Hin].
    { cbn [fst snd zv].
      repeat match goal with |- context [V ?k] => generalize (V k); intro end.
      split; Z.div_mod_to_equations; lia. }
    destruct Hin as [<- | Hin]; [cbn [fst snd zv]; split; Z.div_mod_to_equations; lia |].
    do 2 (destruct Hin as [<- | Hin]; [cbn [fst snd zv]; split; Z.div_mod_to_equations; lia |]).
    do 2 (destruct Hin as [<- | Hin]; [cbn [fst snd zv]; split; Z.div_mod_to_equations; lia |]).
    do 2 (destruct Hin as [<- | Hin]; [cbn [fst snd zv]; split; Z.div_mod_to_equations; lia |]).
    do 2 (destruct Hin as [<- | Hin]; [cbn [fst snd zv]; split; Z.div_mod_to_equations; lia |]).
    do 2 (destruct Hin as [<- | Hin]; [cbn [fst snd zv]; split; Z.div_mod_to_equations; lia |]).
    repeat (destruct Hin as [<- | Hin]; [cbn [fst snd zv]; split; Z.div_mod_to_equations; lia |]).
    destruct Hin.
  Qed.

  Lemma j_shad_zero : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= x < 2 ^ 47 -> (x < AsanCtrl.LOW_SHADOW_ADDR \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= x) ->
    (forall bn, In bn asan_vis_app -> ~ (zv V (fst bn) <= x < zv V (fst bn) + zv V (snd bn))) ->
    m (wa (shad x)) = Some (Z_to_bv 8 0).
  Proof.
    intros x H1 H2 NV. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. unfold AsanCtrl.LOW_SHADOW_ADDR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in H2. apply (j_sh0 _ _ _ _ _ _ J).
    - unfold MainEntry.ashadow, shad, ASHOFF, AsanCtrl.LOW_SHADOW_ADDR, AsanCtrl.LOW_SHADOW_LEN, AsanCtrl.HIGH_SHADOW_ADDR, AsanCtrl.HIGH_SHADOW_LEN. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia.
    - intros (bn & Hin & Hb). apply (NV bn Hin). destruct (vis_al8 bn Hin) as (A1 & A2).
      unfold shad, MainEntry.ASHOFF, ASHOFF in *. rewrite Z.shiftr_div_pow2 in Hb by lia. change (2 ^ 3) with 8 in Hb.
      clear - Hb A1 A2. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma j_space_novis : forall U x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg (jL (bv_unsigned (en_sp en)) V U) <= x ->
    x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg (jL (bv_unsigned (en_sp en)) V U) + K_SPACE_SIZE ->
    forall bn, In bn asan_vis_app -> ~ (zv V (fst bn) <= x < zv V (fst bn) + zv V (snd bn)).
  Proof.
    intros U x H1 H2. rewrite (j_space en V U) in H1, H2. pose proof (j_v208 en inp w V m mo J) as (B208 & B209).
    unfold K_SPACE_SIZE in H2. change (2 ^ 37) with 137438953472 in H2.
    pose proof (j_V _ _ _ _ _ _ J 0%nat) as B0. pose proof (j_V _ _ _ _ _ _ J 10%nat) as B10.
    intros bn Hin. unfold asan_vis_app in Hin.
    repeat (destruct Hin as [<- | Hin];
            [ cbn [fst snd zv];
              lazymatch goal with
              | |- ~ (?A <= x < ?A + ?n) =>
                  first [ let D := fresh "D" in
                          jdisj V J (4096 * V 208%nat) 137439023104 A n D; clear - D H1 H2 B209; lia
                        | clear - H1 H2 B208 B209; lia ]
              end |]).
     
    destruct Hin as [<- | Hin]; [| destruct Hin]. cbn [fst snd zv].
    pose proof (j_usp en inp w V m mo J) as (R & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.A_USP_FLOOR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KEND in R. pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 16 * V 6%nat <= 4095) by (rewrite (j_V6 _ _ _ _ _ _ J); Z.div_mod_to_equations; lia).
    let D := fresh "D" in
    jdisj V J (4096 * V 208%nat) 137439023104 (32768 * V 0%nat + 4096 * V 10%nat + -8388608) 140737496743936 D;
    clear - D H1 H2 B208 B209 R SP B6 B6'; lia.
  Qed.

   
  Lemma j_azero_space : forall U Q n, let SB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg (jL (bv_unsigned (en_sp en)) V U) in
    SB <= Q -> Q mod 8 = 0 -> 0 <= n -> Q + 8 * n <= SB + K_SPACE_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.azero m (shad Q) n.
  Proof.
    intros U Q n SB H1 H2 H3 H4.
    pose proof (j_space_rng en inp w V m mo J U) as (S1 & S2). fold SB in S1, S2.
    pose proof (j_space_ok en inp w V m mo J HAT U) as (_ & S3 & _). fold SB in S3.
    unfold K_SPACE_SIZE in H4. change (2 ^ 37) with 137438953472 in H4.
    assert (Z0 : forall i, 0 <= i < n -> m (wa (shad Q + i)) = Some (Z_to_bv 8 0)).
    { intros i Hi.
      replace (shad Q + i) with (shad (Q + 8 * i)).
      2:{ unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      apply j_shad_zero; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI; lia | unfold AsanCtrl.LOW_SHADOW_ADDR, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; lia |].
      apply (j_space_novis U); fold SB; unfold K_SPACE_SIZE; lia. }
    split; [exact Z0|].
    split; [unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    split; [unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    intros i Hi. unfold wview. rewrite (Z0 i Hi). discriminate.
  Qed.

  Lemma j_ashadow_avail : forall U c, 1 <= c < K_NUM_CLASSES ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.ashadow_avail (jL (bv_unsigned (en_sp en)) V U) (jst (jL (bv_unsigned (en_sp en)) V U)) m c.
  Proof.
    intros U c Hc. unfold K_NUM_CLASSES in Hc.
    pose proof (j_space_rng en inp w V m mo J U) as (S1 & S2).
    pose proof (j_space_ok en inp w V m mo J HAT U) as (SAL & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.ashadow_avail, get_cls, jst, ainit. cbn [a_cls]. rewrite lookup_empty.
    cbn [default aclass0 c_mapped_user c_mapped_free_array].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.afreearr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ARep.aregion, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION, shlen. rewrite !Z.add_0_r.
    change (2 ^ 32) with 4294967296. rewrite !Z.sub_0_r. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    split; (apply (j_azero_space U); [lia | | Z.div_mod_to_equations; lia | unfold K_SPACE_SIZE; Z.div_mod_to_equations; lia]).
    - unfold K_ALIGN in SAL. Z.div_mod_to_equations. lia.
    - unfold K_ALIGN in SAL. Z.div_mod_to_equations. lia.
  Qed.
End JS0.
