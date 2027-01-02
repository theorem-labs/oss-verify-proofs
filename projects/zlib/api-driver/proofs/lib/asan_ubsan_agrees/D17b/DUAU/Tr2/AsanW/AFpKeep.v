(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                              ,                
   11-15 ASan+UBSan text D17b/Both/AsanW/AFpKeep.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(*           (the release path after NodesA's DONTNEED step,                      item 1: "the release-path machine
   contracts (afree_post's fp_le on the secondary release, ARecycleS):          's";           's        red at
   ASysRelP:173; r0           , NEW): madvise(MADV_DONTNEED) gives its pages back, so NodesA.fstepA lets the footprint
   drop the advised range, and a release contract can no longer promise [fp_le RNG RNG']. It promises [fp_keep W RNG
   RNG'] instead: every footprint range apart from the intervals [W] is kept. fp_le gives it; it composes by appending
   W; a range apart from W survives it (rng_fp_keep). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
Import ListNotations.
Open Scope Z_scope.

(** [lo, lo + n) lies apart from every interval [fst iv, snd iv) of W *)
Definition apart (lo n : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv => lo + n <= fst iv \/ snd iv <= lo) W.

(** every footprint range apart from W is kept *)
Definition fp_keep (W : list (Z * Z)) (R R' : footprint) : Prop :=
  forall b (j : nat), R b j -> apart b (Z.of_nat j) W -> R' b j.

Lemma fp_le_keep : forall W R R', fp_le R R' -> fp_keep W R R'.
Proof. intros W R R' H b j Hb _. exact (H b j Hb). Qed.

Lemma fp_keep_refl : forall W R, fp_keep W R R.
Proof. intros W R b j Hb _. exact Hb. Qed.

Lemma fp_keep_nil : forall R R', fp_keep [] R R' -> fp_le R R'.
Proof. intros R R' H b j Hb. apply H; [exact Hb| constructor]. Qed.

Lemma apart_app : forall lo n W1 W2, apart lo n (W1 ++ W2) <-> apart lo n W1 /\ apart lo n W2.
Proof. intros lo n W1 W2. unfold apart. rewrite Forall_app. tauto. Qed.

Lemma apart_incl : forall lo n W W', incl W W' -> apart lo n W' -> apart lo n W.
Proof.
  intros lo n W W' Hi H. unfold apart in *. rewrite Forall_forall in *. intros iv Hiv. apply H, Hi, Hiv.
Qed.

Lemma fp_keep_trans : forall W1 W2 R R' R'', fp_keep W1 R R' -> fp_keep W2 R' R'' -> fp_keep (W1 ++ W2) R R''.
Proof.
  intros W1 W2 R R' R'' H1 H2 b j Hb Ha. apply apart_app in Ha as [A1 A2]. apply H2; [apply H1|]; assumption.
Qed.

Lemma fp_keep_le_l : forall W R R' R'', fp_le R R' -> fp_keep W R' R'' -> fp_keep W R R''.
Proof. intros W R R' R'' H1 H2 b j Hb Ha. apply H2; [apply H1, Hb| exact Ha]. Qed.

Lemma fp_keep_le_r : forall W R R' R'', fp_keep W R R' -> fp_le R' R'' -> fp_keep W R R''.
Proof. intros W R R' R'' H1 H2 b j Hb Ha. apply H2, H1; assumption. Qed.

(** more intervals, fewer ranges kept *)
Lemma fp_keep_weaken : forall W W' R R', incl W W' -> fp_keep W R R' -> fp_keep W' R R'.
Proof. intros W W' R R' Hi H b j Hb Ha. apply H; [exact Hb| exact (apart_incl _ _ _ _ Hi Ha)]. Qed.

(** a wider interval, fewer ranges kept *)
Lemma fp_keep_widen : forall b e b' e' R R', b' <= b -> e <= e' -> fp_keep [(b, e)] R R' -> fp_keep [(b', e')] R R'.
Proof.
  intros b e b' e' R R' Hb He H x j Hx Ha. apply H; [exact Hx|].
  inversion Ha as [|iv W' Hiv _]; subst. cbn [fst snd] in Hiv. constructor; [cbn [fst snd]; lia| constructor].
Qed.

(** a footprint range apart from W survives *)
Lemma rng_fp_keep : forall W R R' lo n, fp_keep W R R' -> rng R lo n -> apart lo n W -> rng R' lo n.
Proof.
  intros W R R' lo n H (A & B & HR) Ha. split; [exact A|]. split; [exact B|].
  intros b j Hb Hj. apply H; [apply HR; assumption|].
  unfold apart in *. rewrite Forall_forall in *. intros iv Hiv. destruct (Ha iv Hiv); lia.
Qed.

(** one interval, by its two sides *)
Lemma rng_fp_keep1 : forall b e R R' lo n, fp_keep [(b, e)] R R' -> rng R lo n -> lo + n <= b \/ e <= lo -> rng R' lo n.
Proof.
  intros b e R R' lo n H Hr Hd. eapply rng_fp_keep; [exact H| exact Hr|]. constructor; [exact Hd| constructor].
Qed.

(** the madvise step: NodesA.fstepA's NMadvise clause, in fp_keep's form *)
Lemma fstepA_madvise_keep : forall addr len adv rsp R R',
  fstepA (NMadvise addr len adv) rsp R R' ->
  fp_keep [(bv_unsigned (Z_to_bv 64 addr),
            bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))] R R'.
Proof.
  intros addr len adv rsp R R' HF b j Hb Ha. inversion Ha as [|iv W' Hiv _]; subst. cbn [fst snd] in Hiv.
  apply HF; [exact Hb| lia].
Qed.

Lemma fstepS_madvise_keep : forall addr len adv rsp R R',
  fstepS (NMadvise addr len adv) rsp R R' ->
  fp_keep [(bv_unsigned (Z_to_bv 64 addr),
            bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))] R R'.
Proof. intros addr len adv rsp R R' HF. exact (fstepA_madvise_keep _ _ _ _ _ _ (fstepS_fstepA _ _ _ _ HF)). Qed.
