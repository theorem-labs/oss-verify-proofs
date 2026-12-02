(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanCtrlProps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA OwnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require CapsD RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokPrimSA.
Import ListNotations.
Open Scope Z_scope.

 
Definition PRIM_CAP_A : Z :=
  (8 * (UWIN - 2 * K_USER_MAP - 64) - 29 * (Q_MAX + Q_CACHE)) / 8 - K_MAX_SIZE - K_USER_MAP.
Definition CNT_CAP_A : Z := K_PTRARR_RESERVE / 8 - QSEC - 2 * K_CHUNKS_BLOCK.
 
Definition LIVE_MAX : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.CapsD.ARENA_LIVE_MAX.
Definition LIBREQ : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.LIBREQ_D.
Definition LIBB : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.LIBB_SA.

Lemma PRIM_CAP_A_val : PRIM_CAP_A = 96010176.  Proof. reflexivity. Qed.
Lemma CNT_CAP_A_val : CNT_CAP_A = 1011630.  Proof. reflexivity. Qed.
Lemma LIVE_MAX_val : LIVE_MAX = 4194304.  Proof. reflexivity. Qed.
Lemma LIBREQ_val : LIBREQ = 8388640.  Proof. reflexivity. Qed.
Lemma LIBB_val : LIBB = 185.  Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.LIBB_SA_val. Qed.

 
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
  unfold RXcap_A. rewrite S, !length_app.
  rewrite PRIM_CAP_A_val, CNT_CAP_A_val. rewrite LIVE_MAX_val in HL. rewrite LIBB_val in HBn. unfold Q_MAX. lia.
Qed.

 
Lemma rxcap_lib : forall (ar bl E : list (bptr * aptr * Z)) req,
  Forall (fun b => 16 <= snd b <= 16 + 65536) ar -> zsum2 ar <= LIVE_MAX ->
  Forall (fun b => 1 <= snd b <= LIBREQ) bl -> Z.of_nat (length bl) + 1 <= LIBB ->
  Forall (fun b => 64512 < snd b) E -> (length E <= 1)%nat -> 1 <= req <= LIBREQ ->
  RXcap_A PRIM_CAP_A CNT_CAP_A (ar ++ bl ++ E) req.
Proof.
  intros ar bl E req HA HL HB HBn HE HEn Hr.
  destruct (cbytes_arena ar HA) as [A1 A2]. pose proof (cbytes_lib bl HB) as B1. pose proof (cbytes_sec E HE) as E1.
  rewrite LIBREQ_val in Hr.
  pose proof (prim_bytes_le_any req ltac:(lia)) as N1.
  assert (S : fold_right (fun b acc => prim_bytes (snd b) + acc) 0 (ar ++ bl ++ E) = cbytes ar + cbytes bl + cbytes E)
    by (change (cbytes (ar ++ bl ++ E) = cbytes ar + cbytes bl + cbytes E); rewrite !cbytes_app; lia).
  unfold RXcap_A. rewrite S, !length_app.
  rewrite PRIM_CAP_A_val, CNT_CAP_A_val. rewrite LIVE_MAX_val in HL. rewrite LIBB_val in HBn. unfold Q_MAX. lia.
Qed.

 
Lemma caps_ok_A : caps_okA PRIM_CAP_A (UWIN - 2 * K_USER_MAP - 64) CNT_CAP_A.
Proof.
  rewrite PRIM_CAP_A_val, CNT_CAP_A_val.
  unfold caps_okA, QSEC, UWIN, K_USER_MAP, K_MAX_SIZE, Q_MAX, Q_CACHE, K_CHUNKS_BLOCK, K_PTRARR_RESERVE. lia.
Qed.
Lemma PRIM_CAP_A_max : ~ caps_okA (PRIM_CAP_A + 1) (UWIN - 2 * K_USER_MAP - 64) CNT_CAP_A.
Proof.
  rewrite PRIM_CAP_A_val, CNT_CAP_A_val.
  unfold caps_okA, QSEC, UWIN, K_USER_MAP, K_MAX_SIZE, Q_MAX, Q_CACHE, K_CHUNKS_BLOCK, K_PTRARR_RESERVE. lia.
Qed.
Lemma CNT_CAP_A_max : ~ caps_okA PRIM_CAP_A (UWIN - 2 * K_USER_MAP - 64) (CNT_CAP_A + 1).
Proof.
  rewrite PRIM_CAP_A_val, CNT_CAP_A_val.
  unfold caps_okA, QSEC, UWIN, K_USER_MAP, K_MAX_SIZE, Q_MAX, Q_CACHE, K_CHUNKS_BLOCK, K_PTRARR_RESERVE. lia.
Qed.



Lemma read_all_buf_max : 65536 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Driver.MAX_INPUT
  /\ 65536 * 2 ^ 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Driver.MAX_INPUT
  /\ forall j : nat, 65536 * 2 ^ Z.of_nat j < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Driver.MAX_INPUT ->
       (S j <= 10)%nat /\ 65536 * 2 ^ Z.of_nat (S j) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Driver.MAX_INPUT.
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Driver.MAX_INPUT. split; [lia|]. split; [reflexivity|].
  intros j Hj.
  assert (J9 : (j <= 9)%nat).
  { destruct (Nat.le_gt_cases j 9) as [H|H]; [exact H|]. exfalso.
    assert (P : 2 ^ 10 <= 2 ^ Z.of_nat j) by (apply Z.pow_le_mono_r; lia).
    change (2 ^ 10) with 1024 in P. lia. }
  split; [lia|].
  assert (P : 2 ^ Z.of_nat (S j) <= 2 ^ 10) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 10) with 1024 in P. lia.
Qed.
