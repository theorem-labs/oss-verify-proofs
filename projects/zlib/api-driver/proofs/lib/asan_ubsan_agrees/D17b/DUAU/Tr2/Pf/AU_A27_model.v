(*                      (             ,     ;            ,    ;            's YES to the Section       ): the model-side
   facts of the AU arm-27 (OP_MUTATE) proof, D17b/DUAU/Tr2/Pf/AU_A27_model.v.
   - the head: dsl_flag (ArmKit25A.flagD) then dsl_choice 3 (A_hsiteA.choiceDA 3) against the machine's dsl_flag(V) then
     dsl_u8(V) at flag_vmc (Pf/AU_A27_mach.au27_head): the kind flag, the mode byte, V's record after both;
   - the five reads after dsl_hget: dsl_u16, dsl_u16, dsl_choice 255 = five u8 reads over the placed              
     u5_dsA / u5_vsA / u5_simA (the cursors au27_mid reads at, u5_vsA c 0 .. 4). The pattern of AU_A05_lib.u5_reads_simA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A05_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ArmKit25A.   (* mf, prstep, flagD, dkeepA_* : LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA zt zobj).
Module L5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A05_lib.

(* ===================================================================== *)
(** ** the head: the kind flag, then choice(3)'s byte                    *)
(* ===================================================================== *)
(** dsl_flag then dsl_choice 3 on the model, against flag_vmc then one u8 read on V's record *)
Lemma u27_head_simA : forall hp PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d -> dinv d -> DState.d_pc d <= DState.d_fe d ->
  let P := to_bytes (DState.d_prog d) in
  let d1 := snd (flagD d) in let d2 := snd (choiceDA 3 d1) in
  Z.b2z (fst (flagD d)) = flag_val c P
  /\ Z.of_N (fst (choiceDA 3 d1)) = u8_val (flag_vmc c P) P mod 3
  /\ vm_rel hp PAY CFG d2 (set_pc (flag_vmc c P) (u8_pc (flag_vmc c P))) /\ vm_wf d2
  /\ dkeepA d d2 /\ mf 0 d d2 /\ dinv d2.
Proof.
  intros hp PAY CFG d c R W DI LE P d1 d2.
  pose proof (flag_sim hp PAY CFG d c R W) as (FV & R1 & W1 & K1). fold P in FV, R1.
  pose proof (flagD_mf d LE) as MF1. pose proof (flagD_dinv d DI) as DI1. fold d1 in R1, W1, K1, MF1, DI1.
  assert (PR1 : DState.d_prog d1 = DState.d_prog d) by (destruct K1 as (X & _); exact X).
  pose proof (u8_simA hp PAY CFG d1 (flag_vmc c P) R1 W1) as (V2 & R2 & W2 & K2).
  rewrite PR1 in V2. fold P in V2.
  assert (E2 : d2 = snd (u8DA d1)) by (unfold d2, choiceDA; destruct (u8DA d1); reflexivity).
  assert (C2 : Z.of_N (fst (choiceDA 3 d1)) = fst (u8DA d1) mod 3).
  { pose proof (u8_val_range (flag_vmc c P) P) as RB. rewrite <- V2 in RB. revert RB.
    unfold choiceDA. destruct (u8DA d1) as [b d1']. cbn [fst snd]. intros RB.
    change ((3 =? 0)%N) with false. cbv iota. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
  pose proof (u8D_prstep d1) as PS2. rewrite <- E2 in PS2.
  pose proof (mf_pcfe _ _ _ MF1) as PC1.
  rewrite <- E2 in R2, W2, K2.
  split; [exact FV|].
  split; [rewrite C2, V2; reflexivity|].
  split; [exact R2|]. split; [exact W2|].
  split; [eapply dkeepA_trans; [exact K1| exact K2]|].
  split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF1| apply prstep_mf; [exact PS2| exact PC1]| lia| lia]|].
  eapply prstep_dinv; [exact PS2| exact PC1| exact DI1].
Qed.

(* ===================================================================== *)
(** ** the five reads after dsl_hget: u16, u16, choice(255)               *)
(* ===================================================================== *)
Lemma u27_u16_dsA : forall (d : DS) k, ArmKitM1A.u16DA (L5.u5_dsA d k) =
  (fst (u8DA (L5.u5_dsA d k)) + 256 * fst (u8DA (L5.u5_dsA d (S k))), L5.u5_dsA d (S (S k))).
Proof.
  intros d k. rewrite !L5.u5_dsA_S. unfold ArmKitM1A.u16DA.
  destruct (u8DA (L5.u5_dsA d k)) as [a d1]. cbn [fst snd]. destruct (u8DA d1) as [b d2]. reflexivity.
Qed.

Lemma u27_choice_dsA : forall (d : DS) k,
  choiceDA 255 (L5.u5_dsA d k) = ((Z.to_N (fst (u8DA (L5.u5_dsA d k))) mod 255)%N, L5.u5_dsA d (S k)).
Proof. intros d k. rewrite L5.u5_dsA_S. unfold choiceDA. destruct (u8DA (L5.u5_dsA d k)) as [a d1]. reflexivity. Qed.

Lemma u27_reads_simA : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (DState.d_prog d) in
  snd (choiceDA 255 (snd (ArmKitM1A.u16DA (snd (ArmKitM1A.u16DA (L5.u5_dsA d 0)))))) = L5.u5_dsA d 5
  /\ fst (ArmKitM1A.u16DA (L5.u5_dsA d 0)) = u8_val (L5.u5_vsA c 0) P + 256 * u8_val (L5.u5_vsA c 1) P
  /\ fst (ArmKitM1A.u16DA (snd (ArmKitM1A.u16DA (L5.u5_dsA d 0)))) = u8_val (L5.u5_vsA c 2) P + 256 * u8_val (L5.u5_vsA c 3) P
  /\ Z.of_N (fst (choiceDA 255 (snd (ArmKitM1A.u16DA (snd (ArmKitM1A.u16DA (L5.u5_dsA d 0)))))))
       = u8_val (L5.u5_vsA c 4) P mod 255.
Proof.
  intros hp PAY CFG d c R W P.
  assert (SV : forall n, fst (u8DA (L5.u5_dsA d n)) = u8_val (L5.u5_vsA c n) P)
    by (intros n; destruct (L5.u5_simA hp PAY CFG d c n R W) as (_ & _ & _ & _ & _ & X); exact X).
  (* rewrites only: the kernel must not convert nested u8DA terms *)
  rewrite u27_u16_dsA. cbn [fst snd]. rewrite u27_u16_dsA. cbn [fst snd]. rewrite u27_choice_dsA. cbn [fst snd].
  rewrite !SV.
  pose proof (u8_val_range (L5.u5_vsA c 4) P).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
Qed.
