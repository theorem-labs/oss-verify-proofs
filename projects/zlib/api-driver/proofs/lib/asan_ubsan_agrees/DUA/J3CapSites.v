(*                (J3 (e),           ): the ASan instance's RXcap (OwnA r4's RXcap_A at PRIM_CAP =         , CNT_CAP =
          ) from the dsl-level facts of a malloc site: the arena (sizes 16 .. 16 + 65536 summing to the live counter,
   under DSL_LIVE_MAX = 4 MiB), the library (at most LIBB blocks, sizes 1 .. LIBREQ_MAX), the caller's read_all buffer
   (at most one block, a secondary). Arithmetic only: whichever way the RSimD edit carries these facts to a site, the
   site's discharge is one of the two lemmas below. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA OwnA.
Import ListNotations.
Open Scope Z_scope.

Definition PRIM_CAP_A : Z := 96010176.
Definition CNT_CAP_A : Z := 1011630.
Definition LIVE_MAX : Z := 4194304.     (* DslState.DSL_LIVE_MAX *)
Definition LIBREQ : Z := 8388640.       (* ArmSpec.LIBREQ_MAX *)
Definition LIBB : Z := 100.             (* the library blocks a site may see (80 at an arm boundary, plus the arm's grants) *)

(** the class bytes a list of paired blocks costs (RXcap_A's sum) *)
Definition cbytes {A} (X : list (A * Z)) : Z := fold_right (fun b acc => prim_bytes (snd b) + acc) 0 X.
Definition zsum2 {A} (X : list (A * Z)) : Z := fold_right (fun b acc => snd b + acc) 0 X.

Lemma cbytes_app {A} (X Y : list (A * Z)) : cbytes (X ++ Y) = cbytes X + cbytes Y.
Proof. induction X as [|x X IH]; cbn [app]; unfold cbytes in *; cbn [fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma prim_bytes_le_any : forall m, 0 <= m -> 0 <= prim_bytes m <= 65536.
Proof.
  intros m Hm. unfold prim_bytes. destruct (is_primary m) eqn:Hp; [|lia].
  pose proof (primary_class_facts m Hm Hp) as F. cbv zeta in F. destruct F as (_ & _ & F3 & _). lia.
Qed.

Lemma prim_bytes_le_lin : forall m, 0 <= m -> prim_bytes m <= 2 * m + 128.
Proof.
  intros m Hm. destruct (Z_le_gt_dec m 64512) as [L|G].
  - destruct (class_size_bound m ltac:(lia)) as (Hp & HB & _). unfold prim_bytes. rewrite Hp. exact HB.
  - unfold prim_bytes. rewrite large_not_primary by lia. lia.
Qed.

Lemma prim_bytes_sec : forall m, 64512 < m -> prim_bytes m = 0.
Proof. intros m Hm. unfold prim_bytes. rewrite large_not_primary by exact Hm. reflexivity. Qed.

(** the arena: every block at least 16 bytes, so its class bytes are at most ten times its live bytes *)
Lemma cbytes_arena {A} (ar : list (A * Z)) : Forall (fun b => 16 <= snd b <= 16 + 65536) ar ->
  cbytes ar <= 2 * zsum2 ar + 128 * Z.of_nat (length ar) /\ 16 * Z.of_nat (length ar) <= zsum2 ar.
Proof.
  induction ar as [|b ar IH]; intros HF; [cbn; lia|].
  apply Forall_cons_iff in HF as [Hb HF]. destruct (IH HF) as [I1 I2].
  pose proof (prim_bytes_le_lin (snd b) ltac:(lia)).
  unfold cbytes, zsum2 in *. cbn [fold_right length]. lia.
Qed.

Lemma cbytes_lib {A} (bl : list (A * Z)) : Forall (fun b => 1 <= snd b <= LIBREQ) bl ->
  0 <= cbytes bl <= 65536 * Z.of_nat (length bl).
Proof.
  induction bl as [|b bl IH]; intros HF; [cbn; lia|].
  apply Forall_cons_iff in HF as [Hb HF]. specialize (IH HF).
  pose proof (prim_bytes_le_any (snd b) ltac:(lia)). unfold cbytes in *. cbn [fold_right length]. lia.
Qed.

Lemma cbytes_sec {A} (E : list (A * Z)) : Forall (fun b => 64512 < snd b) E -> cbytes E = 0.
Proof.
  induction E as [|b E IH]; intros HF; [reflexivity|]. apply Forall_cons_iff in HF as [Hb HF].
  unfold cbytes in *. cbn [fold_right]. rewrite prim_bytes_sec by exact Hb. rewrite IH by exact HF. lia.
Qed.

(** THE ARENA SITE (RSimD.dsl_zalloc_R): a grant of 16 + n under dsl.c's live check *)
Lemma rxcap_arena : forall (ar bl E : list (bptr * aptr * Z)) n,
  Forall (fun b => 16 <= snd b <= 16 + 65536) ar -> zsum2 ar + (16 + n) <= LIVE_MAX -> 0 <= n <= 65536 ->
  Forall (fun b => 1 <= snd b <= LIBREQ) bl -> Z.of_nat (length bl) <= LIBB ->
  Forall (fun b => 64512 < snd b) E -> (length E <= 1)%nat ->
  RXcap_A PRIM_CAP_A CNT_CAP_A (ar ++ bl ++ E) (16 + n).
Proof.
  intros ar bl E n HA HL Hn HB HBn HE HEn.
  destruct (cbytes_arena ar HA) as [A1 A2]. pose proof (cbytes_lib bl HB) as B1. pose proof (cbytes_sec E HE) as E1.
  pose proof (prim_bytes_le_any (16 + n) ltac:(lia)) as N1.
  assert (S : fold_right (fun b acc => prim_bytes (snd b) + acc) 0 (ar ++ bl ++ E) = cbytes ar + cbytes bl + cbytes E)
    by (change (cbytes (ar ++ bl ++ E) = cbytes ar + cbytes bl + cbytes E); rewrite !cbytes_app; lia).
  unfold RXcap_A. rewrite S, !length_app. unfold PRIM_CAP_A, CNT_CAP_A, LIVE_MAX, LIBB, Q_MAX in *. lia.
Qed.

(** THE LIBRARY SITE (ZArmsFactsR.replayD_R): a zlib grant of req bytes, with at most LIBB - 1 library blocks before it *)
Lemma rxcap_lib : forall (ar bl E : list (bptr * aptr * Z)) req,
  Forall (fun b => 16 <= snd b <= 16 + 65536) ar -> zsum2 ar <= LIVE_MAX ->
  Forall (fun b => 1 <= snd b <= LIBREQ) bl -> Z.of_nat (length bl) + 1 <= LIBB ->
  Forall (fun b => 64512 < snd b) E -> (length E <= 1)%nat -> 1 <= req <= LIBREQ ->
  RXcap_A PRIM_CAP_A CNT_CAP_A (ar ++ bl ++ E) req.
Proof.
  intros ar bl E req HA HL HB HBn HE HEn Hr.
  destruct (cbytes_arena ar HA) as [A1 A2]. pose proof (cbytes_lib bl HB) as B1. pose proof (cbytes_sec E HE) as E1.
  pose proof (prim_bytes_le_any req ltac:(lia)) as N1.
  assert (S : fold_right (fun b acc => prim_bytes (snd b) + acc) 0 (ar ++ bl ++ E) = cbytes ar + cbytes bl + cbytes E)
    by (change (cbytes (ar ++ bl ++ E) = cbytes ar + cbytes bl + cbytes E); rewrite !cbytes_app; lia).
  unfold RXcap_A. rewrite S, !length_app. unfold PRIM_CAP_A, CNT_CAP_A, LIVE_MAX, LIBB, LIBREQ, Q_MAX in *. lia.
Qed.

(** the caps the two lemmas use are OwnA r4's satisfiable caps (         's B3s2J3Fit4: ALLOC_CAP = UWIN - 2 K_USER_MAP - 64) *)
Lemma caps_ok_A : caps_okA PRIM_CAP_A (UWIN - 2 * K_USER_MAP - 64) CNT_CAP_A.
Proof. unfold caps_okA, PRIM_CAP_A, CNT_CAP_A, QSEC, UWIN, K_USER_MAP, K_MAX_SIZE, Q_MAX, Q_CACHE, K_CHUNKS_BLOCK, K_PTRARR_RESERVE. lia. Qed.
