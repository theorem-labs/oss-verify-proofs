(*                (J3 (e),           ): the ASan instance of RSimD's capacity-law record (draft r1: CapLaws RXcap CAP LROOM).
   CAP_A live A B E: the arena's blocks are 16 .. 16 + 65536 bytes and live IS their sum (so 0 <= live), under
   DSL_LIVE_MAX; the library's at most LIBB blocks ask 1 .. LIBREQ_MAX bytes each; the caller's E is at most one secondary.
   LROOM_A l c: a library of l blocks has room for c more under LIBB. The two capacity laws are J3CapSites'. *)
From Stdlib Require Import ZArith NArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require RSimD CapsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA OwnA J3CapSites.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation tripleA := (bptr * aptr * Z)%type.

Definition RXcapA : list tripleA -> Z -> Prop := RXcap_A PRIM_CAP_A CNT_CAP_A.
Definition CAP_A (live : Z) (A : list tripleA) (B : list (N * tripleA)) (E : list tripleA) : Prop :=
  Forall (fun b => 16 <= snd b <= 16 + 65536) A /\ zsum2 A = live /\ live <= LIVE_MAX
  /\ Forall (fun b => 1 <= snd b <= LIBREQ) (map snd B) /\ Z.of_nat (length B) <= LIBB
  /\ Forall (fun b => 64512 < snd b) E /\ (length E <= 1)%nat.
Definition LROOM_A (l : nat) (c : Z) : Prop := Z.of_nat l + c <= LIBB.
(** CAP_A's seven conjuncts, in order *)
Ltac splits_cap := split; [| split; [| split; [| split; [| split; [| split]]]]].

Lemma LIBREQ_eq : RSimD.LIBREQ_D = LIBREQ.  Proof. reflexivity. Qed.
Lemma zsum2_nonneg (A : list tripleA) : Forall (fun b => 16 <= snd b <= 16 + 65536) A -> 0 <= zsum2 A.
Proof. induction 1 as [|b A Hb _ IH]; unfold zsum2 in *; cbn [fold_right] in *; lia. Qed.
Lemma CAP_A_live_nonneg live A B E : CAP_A live A B E -> 0 <= live.
Proof. intros (HA & Hs & _). rewrite <- Hs. exact (zsum2_nonneg A HA). Qed.

(** the arena site *)
Lemma DH_arena_A : forall live A B E n, CAP_A live A B E -> (n <= DSL_BUF_MAX Lz)%N ->
  (Z.to_N live + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N -> RXcapA (A ++ map snd B ++ E) (Z.of_N (DSL_ARENA_HDR Lz + n)).
Proof.
  intros live A B E n (HA & Hs & Hl & HB & HBn & HE & HEn) Hn Hc. cbn [DSL_BUF_MAX DSL_ARENA_HDR DSL_LIVE_MAX Lz] in Hn, Hc |- *.
  pose proof (zsum2_nonneg A HA). rewrite N2Z.inj_add. change (Z.of_N 16) with 16.
  apply N2Z.inj_le in Hn. change (Z.of_N 65536) with 65536 in Hn.
  apply rxcap_arena; [exact HA| | lia| exact HB| rewrite length_map; exact HBn| exact HE| exact HEn].
  unfold LIVE_MAX. apply N2Z.inj_le in Hc. rewrite !N2Z.inj_add, Z2N.id in Hc by lia.
  change (Z.of_N 16) with 16 in Hc. change (Z.of_N 4194304) with 4194304 in Hc. lia.
Qed.
Lemma CAP_push_A : forall live A B E (pq : bptr * aptr) n, CAP_A live A B E -> (n <= DSL_BUF_MAX Lz)%N ->
  (Z.to_N live + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N ->
  CAP_A (live + Z.of_N (DSL_ARENA_HDR Lz + n)) ((pq, Z.of_N (DSL_ARENA_HDR Lz + n)) :: A) B E.
Proof.
  intros live A B E pq n (HA & Hs & Hl & HB & HBn & HE & HEn) Hn Hc. cbn [DSL_BUF_MAX DSL_ARENA_HDR DSL_LIVE_MAX Lz] in Hn, Hc |- *.
  pose proof (zsum2_nonneg A HA). apply N2Z.inj_le in Hc. rewrite !N2Z.inj_add, Z2N.id in Hc by lia. apply N2Z.inj_le in Hn.
  change (Z.of_N 16) with 16 in Hc. change (Z.of_N 65536) with 65536 in Hn. change (Z.of_N 4194304) with 4194304 in Hc.
  unfold CAP_A, LIVE_MAX. rewrite N2Z.inj_add. change (Z.of_N 16) with 16.
  split; [constructor; [cbn [snd]; lia| exact HA]|]. split; [unfold zsum2 in Hs |- *; cbn [fold_right snd]; lia|].
  split; [lia|]. auto.
Qed.
Lemma CAP_release_A : forall live A B E, CAP_A live A B E -> CAP_A 0 [] B E.
Proof. intros live A B E (HA & Hs & Hl & HB & HBn & HE & HEn). unfold CAP_A, LIVE_MAX. splits_cap; [constructor| reflexivity| lia| exact HB| exact HBn| exact HE| exact HEn]. Qed.

(** the library site and the room *)
Lemma DH_lib_A : forall live A B E req, CAP_A live A B E -> LROOM_A (length B) 1 -> 1 <= req <= RSimD.LIBREQ_D ->
  RXcapA (A ++ map snd B ++ E) req.
Proof.
  intros live A B E req (HA & Hs & Hl & HB & HBn & HE & HEn) HR Hr. unfold LROOM_A in HR. rewrite LIBREQ_eq in Hr.
  apply rxcap_lib; [exact HA| lia| exact HB| rewrite length_map; exact HR| exact HE| exact HEn| exact Hr].
Qed.
Lemma CAP_lpush_A : forall live A B E b (pq : bptr * aptr) req, CAP_A live A B E -> LROOM_A (length B) 1 ->
  1 <= req <= RSimD.LIBREQ_D -> CAP_A live A ((b, (pq, req)) :: B) E.
Proof.
  intros live A B E b pq req (HA & Hs & Hl & HB & HBn & HE & HEn) HR Hr. unfold LROOM_A in HR. rewrite LIBREQ_eq in Hr.
  unfold CAP_A. cbn [map length]. splits_cap; [exact HA| exact Hs| exact Hl| constructor; [cbn [snd]; lia| exact HB]| lia| exact HE| exact HEn].
Qed.
Lemma CAP_sub_A : forall live A B B' E, incl (map snd B') (map snd B) -> (length B' <= length B)%nat ->
  CAP_A live A B E -> CAP_A live A B' E.
Proof.
  intros live A B B' E Hi Hlen (HA & Hs & Hl & HB & HBn & HE & HEn). unfold CAP_A. splits_cap; [exact HA| exact Hs| exact Hl| | lia| exact HE| exact HEn].
  rewrite Forall_forall in HB |- *. intros x Hx. exact (HB x (Hi x Hx)).
Qed.
Lemma LROOM_mono_A : forall l c c', 0 <= c' <= c -> LROOM_A l c -> LROOM_A l c'.
Proof. unfold LROOM_A. lia. Qed.
Lemma LROOM_push_A : forall l c, 0 <= c -> LROOM_A l (1 + c) -> LROOM_A (S l) c.
Proof. unfold LROOM_A. lia. Qed.
Lemma LROOM_rem_A : forall l l' c, (l' <= l)%nat -> LROOM_A l c -> LROOM_A l' c.
Proof. unfold LROOM_A. lia. Qed.

(** THE ASan INSTANCE of the record *)
Lemma CL_A : RSimD.CapLaws RXcapA CAP_A LROOM_A.
Proof.
  split; [exact DH_arena_A| exact CAP_push_A| exact CAP_release_A| exact DH_lib_A| exact CAP_lpush_A| exact CAP_sub_A
         | exact LROOM_mono_A| exact LROOM_push_A| exact LROOM_rem_A].
Qed.

(** the top's start: cli.c's one input buffer (a secondary) with nothing held *)
Lemma CAP_start_A : forall (E : list tripleA), Forall (fun b => 64512 < snd b) E -> (length E <= 1)%nat -> CAP_A 0 [] [] E.
Proof. intros E HE HEn. unfold CAP_A, LIVE_MAX, LIBB. splits_cap; [constructor| reflexivity| lia| constructor| cbn; lia| exact HE| exact HEn]. Qed.

(** J3 (e) (d),           FIT        (a): the library's arm-boundary cap plus one arm's grants stays under LIBB, stated
    ONCE; the ASan top's room discharge cites this, never the numbers *)
Lemma LIB_ARM_ROOM : CapsD.LIB_CAP + RSimD.ARM_ROOM <= LIBB.
Proof. unfold CapsD.LIB_CAP, RSimD.ARM_ROOM, LIBB. lia. Qed.
(** ... so a library within its arm-boundary cap (ArmSpec.li_facts' lf_count) has the arm interface's room *)
Lemma LROOM_A_arm : forall l, Z.of_nat l <= CapsD.LIB_CAP -> LROOM_A l RSimD.ARM_ROOM.
Proof. intros l Hl. pose proof LIB_ARM_ROOM as HB. unfold LROOM_A. lia. Qed.
