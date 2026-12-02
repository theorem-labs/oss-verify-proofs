(* r2 edition (the rename map; T-path imports re-pointed to their placed Tr2 homes) of tree T's                        md5               *)
(*            (J2-P,           ): the start-up's zero shadow outside its visible ranges, as AREP needs it. MainEntry's
   ashadow0 gives a zero byte at every shadow address of the two shadow bands that no visible range (asan_vis_app, 14
   page-aligned ranges: the mmaps, the res region's info page, the image, the stack) covers. [j_shad_zero] states it per
   application address x; the 31 classes' ashadow_avail follow (their regions lie in the res mmap, apart from every
   other visible range by the start-up's PDisj facts). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require MainEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase ARep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pFldC A_j2pSym A_j2pRep2 A_j2pRep4 A_j2pRep5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pLay A_j2pRep1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Section JS0.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.

  (** every visible range is 8-aligned at both ends *)
  Lemma vis_al8 : forall bn, In bn asan_vis_app -> zv V (fst bn) mod 8 = 0 /\ (zv V (fst bn) + zv V (snd bn)) mod 8 = 0.
  Proof.
    intros bn Hin. unfold asan_vis_app in Hin.
    (* the first range sits at V 2680: a unary nat index that Z.div_mod_to_equations walks (1.3-1.8 s per side), so its
       V terms are generalized to plain variables first *)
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

  Lemma j_shad_zero : forall x, ABase.AIMG_HI <= x < 2 ^ 47 -> (x < 0x7fff7000 \/ 0x10007fff8000 <= x) ->
    (forall bn, In bn asan_vis_app -> ~ (zv V (fst bn) <= x < zv V (fst bn) + zv V (snd bn))) ->
    m (wa (shad x)) = Some (Z_to_bv 8 0).
  Proof.
    intros x H1 H2 NV. unfold ABase.AIMG_HI in H1. apply (j_sh0 _ _ _ _ _ _ J).
    - unfold MainEntry.ashadow, shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia.
    - intros (bn & Hin & Hb). apply (NV bn Hin). destruct (vis_al8 bn Hin) as (A1 & A2).
      unfold shad, MainEntry.ASHOFF, ASHOFF in *. rewrite Z.shiftr_div_pow2 in Hb by lia. change (2 ^ 3) with 8 in Hb.
      clear - Hb A1 A2. Z.div_mod_to_equations. lia.
  Qed.

  (** an address inside the reserved space is in no visible range *)
  Lemma j_space_novis : forall U x, ABase.al_space_beg (jL (bv_unsigned (en_sp en)) V U) <= x ->
    x < ABase.al_space_beg (jL (bv_unsigned (en_sp en)) V U) + K_SPACE_SIZE ->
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
    (* the stack (its length is symbolic: up to 2^47) *)
    destruct Hin as [<- | Hin]; [| destruct Hin]. cbn [fst snd zv].
    pose proof (j_usp en inp w V m mo J) as (R & _). pose proof (j_Vsp _ _ _ _ _ _ J) as SP.
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 16 * V 6%nat <= 4095) by (rewrite (j_V6 _ _ _ _ _ _ J); Z.div_mod_to_equations; lia).
    let D := fresh "D" in
    jdisj V J (4096 * V 208%nat) 137439023104 (32768 * V 0%nat + 4096 * V 10%nat + -8388608) 140737496743936 D;
    clear - D H1 H2 B208 B209 R SP B6 B6'; lia.
  Qed.

  (** a zero, writable shadow over any 8-aligned piece of the reserved space *)
  Lemma j_azero_space : forall U Q n, let SB := ABase.al_space_beg (jL (bv_unsigned (en_sp en)) V U) in
    SB <= Q -> Q mod 8 = 0 -> 0 <= n -> Q + 8 * n <= SB + K_SPACE_SIZE -> ARep.azero m (shad Q) n.
  Proof.
    intros U Q n SB H1 H2 H3 H4.
    pose proof (j_space_rng en inp w V m mo J U) as (S1 & S2). fold SB in S1, S2.
    pose proof (j_space_ok en inp w V m mo J HAT U) as (_ & S3 & _). fold SB in S3.
    unfold K_SPACE_SIZE in H4. change (2 ^ 37) with 137438953472 in H4.
    assert (Z0 : forall i, 0 <= i < n -> m (wa (shad Q + i)) = Some (Z_to_bv 8 0)).
    { intros i Hi.
      replace (shad Q + i) with (shad (Q + 8 * i)).
      2:{ unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      apply j_shad_zero; [unfold ABase.AIMG_HI; lia | lia |].
      apply (j_space_novis U); fold SB; unfold K_SPACE_SIZE; lia. }
    split; [exact Z0|].
    split; [unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    split; [unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
    intros i Hi. unfold wview. rewrite (Z0 i Hi). discriminate.
  Qed.

  Lemma j_ashadow_avail : forall U c, 1 <= c < K_NUM_CLASSES ->
    ARep.ashadow_avail (jL (bv_unsigned (en_sp en)) V U) (jst (jL (bv_unsigned (en_sp en)) V U)) m c.
  Proof.
    intros U c Hc. unfold K_NUM_CLASSES in Hc.
    pose proof (j_space_rng en inp w V m mo J U) as (S1 & S2).
    pose proof (j_space_ok en inp w V m mo J HAT U) as (SAL & _).
    unfold ARep.ashadow_avail, get_cls, jst, ainit. cbn [a_cls]. rewrite lookup_empty.
    cbn [default aclass0 c_mapped_user c_mapped_free_array].
    unfold ARep.afreearr, ARep.aregion, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION, shlen. rewrite !Z.add_0_r.
    change (2 ^ 32) with 4294967296. rewrite !Z.sub_0_r. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    split; (apply (j_azero_space U); [lia | | Z.div_mod_to_equations; lia | unfold K_SPACE_SIZE; Z.div_mod_to_equations; lia]).
    - unfold K_ALIGN in SAL. Z.div_mod_to_equations. lia.
    - unfold K_ALIGN in SAL. Z.div_mod_to_equations. lia.
  Qed.
End JS0.
