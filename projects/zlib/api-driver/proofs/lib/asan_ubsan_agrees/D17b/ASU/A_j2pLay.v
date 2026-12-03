From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep5.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition find_pdisj (a : zexp) (n : Z) (b : zexp) (k : Z) : option pfact :=
  find (fun f => match f with
                 | PDisj a' n' b' k' =>
                     (lf_eqb (lin a) (lin a') && Z.eqb n n' && lf_eqb (lin b) (lin b') && Z.eqb k k')
                     || (lf_eqb (lin a) (lin b') && Z.eqb n k' && lf_eqb (lin b) (lin a') && Z.eqb k n')
                 | _ => false end) asan_pure_facts.

Ltac jdisj V J A n B k H :=
  let a := reif V A in let b := reif V B in
  let f := eval vm_compute in (find_pdisj a n b k) in
  lazymatch f with
  | Some ?F => pose proof (pfact_find V _ F (j_pfc _ _ _ V _ _ J) ltac:(vm_compute; reflexivity)) as H;
               cbn [pfact_ok zv] in H
  end.

Ltac jpvar V J k H :=
  let f := eval vm_compute in (find (fun f => match f with PVar k' _ _ => Nat.eqb k k' | _ => false end) asan_pure_facts) in
  lazymatch f with
  | Some ?F => pose proof (pfact_find V _ F (j_pfc _ _ _ V _ _ J) ltac:(vm_compute; reflexivity)) as H;
               cbn [pfact_ok] in H
  end.

Ltac jdisj_img V J A n H :=
  let a := reif V A in
  let f := eval vm_compute in
    (find (fun f => match f with
                    | PDisj a' n' (ZLit b') _ => lf_eqb (lin a) (lin a') && Z.eqb n n' && Z.eqb b' ABase.AIMG_LO
                    | PDisj (ZLit b') _ a' n' => lf_eqb (lin a) (lin a') && Z.eqb n n' && Z.eqb b' ABase.AIMG_LO
                    | _ => false end) asan_pure_facts) in
  lazymatch f with
  | Some ?F => pose proof (pfact_find V _ F (j_pfc _ _ _ V _ _ J) ltac:(vm_compute; reflexivity)) as H;
               cbn [pfact_ok zv] in H
  end.

Section JL.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.

  Ltac jaobj k n :=
    unfold ALayout.aobj, ABase.sclr, ABase.iclr, ABase.KLS, ABase.AIMG_LO, ABase.AIMG_HI;
    let P := fresh "P" in let D1 := fresh "D" in let D2 := fresh "D" in let D5 := fresh "D" in
    jpvar V J k P;
    jdisj V J (4096 * V k) n (32768 * V 0%nat + 4096 * V 10%nat + -8388608) 140737496743936 D1;
    jdisj V J (4096 * V k) n 2147446784 17592186048512 D2;
    first [ jdisj_img V J (4096 * V k) n D5 | assert (D5 : True) by exact I ];
    pose proof (j_Vsp _ _ _ _ _ _ J) as SPk; pose proof (j_V6 _ _ _ _ _ _ J) as E6k;
    pose proof (j_V _ _ _ _ _ _ J 6%nat) as B6k;
    pose proof (j_usp en inp w V m mo J) as (Rk & _);
    assert (B6k' : 16 * V 6%nat <= 4095) by (rewrite E6k; Z.div_mod_to_equations; lia);
    rewrite HAT;
    split; [rewrite Z.mul_comm; apply Z_mod_mult|];
    clear - P D1 D2 D5 SPk B6k B6k' Rk; lia.

  Variable U : list (list Z).
  Hypothesis HU : (length U <= 4096)%nat.

  Lemma j_ao_stack : let L := jL (bv_unsigned (en_sp en)) V U in
    ABase.al_bot L + 0x800000 = ABase.al_top L /\ ABase.al_top L mod 4096 = 0 /\ ABase.al_top L <= 2^47
    /\ (ATOP - 160 <= ABase.al_bot L <= ATOP + 3936).
  Proof using HAT HU J.
    intros L. pose proof (j_top en inp w V m mo J U) as TOP. pose proof (j_bot en inp w V m mo J U) as BOT.
    pose proof (j_v344 en inp w V m mo J) as (Q1 & Q2).
    unfold L. rewrite TOP, BOT, HAT.
    pose proof (j_Vsp _ _ _ _ _ _ J) as SPs. pose proof (j_usp en inp w V m mo J) as (Rs & _).
    pose proof (j_V _ _ _ _ _ _ J 0%nat) as B0s. pose proof (j_V _ _ _ _ _ _ J 10%nat) as B10s.
    assert (E : 32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat = 4096 * (8 * V 0%nat + V 10%nat + V 344%nat)) by ring.
    rewrite E. split; [lia|]. split; [rewrite Z.mul_comm; apply Z_mod_mult|].
    rewrite <- E. clear - Q1 Q2 SPs Rs B0s B10s. lia.
  Qed.

  Lemma j_alayout_ok : ALayout.alayout_ok (jL (bv_unsigned (en_sp en)) V U).
  Proof using HAT HU J.
    pose proof (j_space_ok en inp w V m mo J HAT U) as (SAL & _).
    pose proof (j_space en V U) as SB. pose proof (j_v208 en inp w V m mo J) as (B208 & B209).
    pose proof (j_top en inp w V m mo J U) as TOP. pose proof (j_bot en inp w V m mo J U) as BOT.
    pose proof (j_v344 en inp w V m mo J) as (Q1 & Q2).
    constructor.
    all: try (rewrite SB in * ).

    all: try lazymatch goal with
         | |- ABase.al_bot _ + _ = ABase.al_top _ /\ _ => exact j_ao_stack
         | |- (length U <= _)%nat => unfold ABase.AUMAX; change (Z.to_nat 4096) with 4096%nat; exact HU
         end.
    40: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    39: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    38: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    37: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    36: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    35: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    34: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    33: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    32: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    31: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    30: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    29: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    28: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    27: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    26: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    25: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    24: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    23: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    22: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    21: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    20: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    19: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    18: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    17: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    16: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    15: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    14: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    13: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    12: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    11: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    10: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    9: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    8: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    7: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    6: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    5: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    4: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    3: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    2: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    1: (unfold ALayout.al_res, ALayout.al_dtls, ABase.al_t, ABase.al_ctx, ABase.al_nodes, ABase.al_store,
           ABase.al_fake, ABase.al_ptr_array, jL; cbn [ABase.al_V ABase.al_U];
         rewrite ?jV_91, ?jV_220, ?jV_221, ?jV_222, ?jV_239, ?jV_240, ?jV_241, ?jV_258, ?jV_323, ?jV_406,
           ?jV_485, ?jV_486, ?jV_503, ?jV_584; try (unfold jV; cbn [Nat.eqb]));
       try lazymatch goal with
         | |- ALayout.aobj (4096 * V ?k) ?n => jaobj k n
         | |- ALayout.adisj (4096 * V ?a) ?n (4096 * V ?b) ?k =>
             let D := fresh "D" in jdisj V J (4096 * V a) n (4096 * V b) k D; unfold ALayout.adisj; lia
         end.
    all: try (unfold K_ALIGN in SAL; exact SAL).
    all: try lia.
    unfold ABase.AUMAX. change (Z.to_nat 4096) with 4096%nat. exact HU.
  Qed.
End JL.
