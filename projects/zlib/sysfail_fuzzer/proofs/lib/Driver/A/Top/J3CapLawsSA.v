(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD CapsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA OwnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokPrimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation tripleA := (bptr * aptr * Z)%type.

Definition RXcapA : list tripleA -> Z -> Prop := RXcap_A PRIM_CAP_A CNT_CAP_A.
Definition CAP_A (live : Z) (A : list tripleA) (B : list (N * tripleA)) (E : list tripleA) : Prop :=
  Forall (fun b => 16 <= snd b <= 16 + 65536) A /\ zsum2 A = live /\ live <= LIVE_MAX
  /\ Forall (fun b => 1 <= snd b <= LIBREQ) (map snd B) /\ Z.of_nat (length B) <= LIBB
  /\ Forall (fun b => 64512 < snd b) E /\ (length E <= 1)%nat
  /\ Z.of_nat (length B) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK <= LIBB.
Definition LROOM_A (l : nat) (c : Z) : Prop :=
  Z.of_nat l + c + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK <= LIBB.
 
Ltac splits_cap := split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].

Lemma LIBREQ_eq : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.LIBREQ_D = LIBREQ.  Proof. reflexivity. Qed.
Lemma KGZ_TK_nonneg : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK.
Proof. compute. intro H. discriminate H. Qed.
Lemma zsum2_nonneg (A : list tripleA) : Forall (fun b => 16 <= snd b <= 16 + 65536) A -> 0 <= zsum2 A.
Proof. induction 1 as [|b A Hb _ IH]; unfold zsum2 in *; cbn [fold_right] in *; lia. Qed.
Lemma CAP_A_live_nonneg live A B E : CAP_A live A B E -> 0 <= live.
Proof. intros (HA & Hs & _). rewrite <- Hs. exact (zsum2_nonneg A HA). Qed.
 
Lemma CAP_A_kgz : forall live A B E, CAP_A live A B E ->
  Z.of_nat (length B) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK <= LIBB.
Proof. intros live A B E (_ & _ & _ & _ & _ & _ & _ & HK). exact HK. Qed.

 
Lemma DH_arena_A : forall live A B E n, CAP_A live A B E -> (n <= DSL_BUF_MAX Lz)%N ->
  (Z.to_N live + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N -> RXcapA (A ++ map snd B ++ E) (Z.of_N (DSL_ARENA_HDR Lz + n)).
Proof.
  intros live A B E n (HA & Hs & Hl & HB & HBn & HE & HEn & HK) Hn Hc. cbn [DSL_BUF_MAX DSL_ARENA_HDR DSL_LIVE_MAX Lz] in Hn, Hc |- *.
  pose proof (zsum2_nonneg A HA). rewrite N2Z.inj_add. change (Z.of_N 16) with 16.
  apply N2Z.inj_le in Hn. change (Z.of_N 65536) with 65536 in Hn.
  apply rxcap_arena; [exact HA| | lia| exact HB| rewrite length_map; exact HBn| exact HE| exact HEn].
  rewrite LIVE_MAX_val. apply N2Z.inj_le in Hc. rewrite !N2Z.inj_add, Z2N.id in Hc by lia.
  change (Z.of_N 16) with 16 in Hc. change (Z.of_N 4194304) with 4194304 in Hc. lia.
Qed.
Lemma CAP_push_A : forall live A B E (pq : bptr * aptr) n, CAP_A live A B E -> (n <= DSL_BUF_MAX Lz)%N ->
  (Z.to_N live + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N ->
  CAP_A (live + Z.of_N (DSL_ARENA_HDR Lz + n)) ((pq, Z.of_N (DSL_ARENA_HDR Lz + n)) :: A) B E.
Proof.
  intros live A B E pq n (HA & Hs & Hl & HB & HBn & HE & HEn & HK) Hn Hc. cbn [DSL_BUF_MAX DSL_ARENA_HDR DSL_LIVE_MAX Lz] in Hn, Hc |- *.
  pose proof (zsum2_nonneg A HA). apply N2Z.inj_le in Hc. rewrite !N2Z.inj_add, Z2N.id in Hc by lia. apply N2Z.inj_le in Hn.
  change (Z.of_N 16) with 16 in Hc. change (Z.of_N 65536) with 65536 in Hn. change (Z.of_N 4194304) with 4194304 in Hc.
  unfold CAP_A. rewrite LIVE_MAX_val. rewrite N2Z.inj_add. change (Z.of_N 16) with 16.
  split; [constructor; [cbn [snd]; lia| exact HA]|]. split; [unfold zsum2 in Hs |- *; cbn [fold_right snd]; lia|].
  split; [lia|]. exact (conj HB (conj HBn (conj HE (conj HEn HK)))).
Qed.
Lemma CAP_release_A : forall live A B E, CAP_A live A B E -> CAP_A 0 [] B E.
Proof.
  intros live A B E (HA & Hs & Hl & HB & HBn & HE & HEn & HK). unfold CAP_A. rewrite LIVE_MAX_val.
  splits_cap; [constructor| reflexivity| lia| exact HB| exact HBn| exact HE| exact HEn| exact HK].
Qed.

 
Lemma DH_lib_A : forall live A B E req, CAP_A live A B E -> LROOM_A (length B) 1 ->
  1 <= req <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.LIBREQ_D -> RXcapA (A ++ map snd B ++ E) req.
Proof.
  intros live A B E req (HA & Hs & Hl & HB & HBn & HE & HEn & HK) HR Hr. unfold LROOM_A in HR. rewrite LIBREQ_eq in Hr.
  pose proof KGZ_TK_nonneg.
  apply rxcap_lib; [exact HA| lia| exact HB| rewrite length_map; lia| exact HE| exact HEn| exact Hr].
Qed.
Lemma CAP_lpush_A : forall live A B E b (pq : bptr * aptr) req, CAP_A live A B E -> LROOM_A (length B) 1 ->
  1 <= req <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.LIBREQ_D -> CAP_A live A ((b, (pq, req)) :: B) E.
Proof.
  intros live A B E b pq req (HA & Hs & Hl & HB & HBn & HE & HEn & HK) HR Hr. unfold LROOM_A in HR. rewrite LIBREQ_eq in Hr.
  pose proof KGZ_TK_nonneg.
  unfold CAP_A. cbn [map length].
  splits_cap; [exact HA| exact Hs| exact Hl| constructor; [cbn [snd]; lia| exact HB]| lia| exact HE| exact HEn| lia].
Qed.
Lemma CAP_sub_A : forall live A B B' E, incl (map snd B') (map snd B) -> (length B' <= length B)%nat ->
  CAP_A live A B E -> CAP_A live A B' E.
Proof.
  intros live A B B' E Hi Hlen (HA & Hs & Hl & HB & HBn & HE & HEn & HK). unfold CAP_A.
  splits_cap; [exact HA| exact Hs| exact Hl| | lia| exact HE| exact HEn| lia].
  rewrite Forall_forall in HB |- *. intros x Hx. exact (HB x (Hi x Hx)).
Qed.
Lemma LROOM_mono_A : forall l c c', 0 <= c' <= c -> LROOM_A l c -> LROOM_A l c'.
Proof. unfold LROOM_A. lia. Qed.
Lemma LROOM_push_A : forall l c, 0 <= c -> LROOM_A l (1 + c) -> LROOM_A (S l) c.
Proof. unfold LROOM_A. lia. Qed.
Lemma LROOM_rem_A : forall l l' c, (l' <= l)%nat -> LROOM_A l c -> LROOM_A l' c.
Proof. unfold LROOM_A. lia. Qed.

 
Lemma CL_A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.CapLaws RXcapA CAP_A LROOM_A.
Proof.
  split; [exact DH_arena_A| exact CAP_push_A| exact CAP_release_A| exact DH_lib_A| exact CAP_lpush_A| exact CAP_sub_A
         | exact LROOM_mono_A| exact LROOM_push_A| exact LROOM_rem_A].
Qed.



Lemma LIB_ARM_ROOM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.CapsD.LIB_CAP
  + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KGZ_TK
  <= LIBB.
Proof. unfold LIBB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.LIBB_SA. lia. Qed.

 
Lemma CAP_start_A : forall (E : list tripleA), Forall (fun b => 64512 < snd b) E -> (length E <= 1)%nat -> CAP_A 0 [] [] E.
Proof.
  intros E HE HEn. pose proof LIB_ARM_ROOM as HR. pose proof LIBB_val as HV.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.CapsD.LIB_CAP,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM in HR.
  unfold CAP_A. rewrite LIVE_MAX_val.
  splits_cap; [constructor| reflexivity| lia| constructor| cbn; lia| exact HE| exact HEn| cbn; lia].
Qed.

 
Lemma LROOM_A_arm : forall l, Z.of_nat l <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.CapsD.LIB_CAP ->
  LROOM_A l OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM.
Proof. intros l Hl. pose proof LIB_ARM_ROOM as HB. unfold LROOM_A. lia. Qed.
