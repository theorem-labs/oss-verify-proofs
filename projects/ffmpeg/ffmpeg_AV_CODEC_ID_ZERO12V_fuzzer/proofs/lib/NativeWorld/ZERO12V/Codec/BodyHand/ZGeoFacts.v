(* SCRATCH, runtime receipt pending. Geometry transport only; no callee hypothesis is discharged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK1b YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZFrame ZCov ZArithZ ZInv ZRow ZGbLift.
Definition pv_geo (pv : nat -> Z) : Prop :=
  2 <= pv 80%nat <= 2 ^ 21 /\ 1 <= pv 81%nat <= 2 ^ 21 /\ B3 (pv 80%nat) <= pv 88%nat /\ pv 81%nat * pv 88%nat < 2 ^ 31 /\
  2 * pv 80%nat <= pv 85%nat /\ hw2 (pv 80%nat) <= pv 86%nat /\ hw2 (pv 80%nat) <= pv 87%nat /\
  pv 85%nat < 2 ^ 31 /\ pv 86%nat < 2 ^ 31 /\ pv 87%nat < 2 ^ 31 /\
  4096 <= pv 9%nat <= pv 82%nat /\ pv 82%nat + pv 85%nat * (pv 81%nat - 1) + 2 * pv 80%nat <= pv 10%nat /\
  4096 <= pv 11%nat <= pv 83%nat /\ pv 83%nat + pv 86%nat * (pv 81%nat - 1) + hw2 (pv 80%nat) <= pv 12%nat /\
  4096 <= pv 13%nat <= pv 84%nat /\ pv 84%nat + pv 87%nat * (pv 81%nat - 1) + hw2 (pv 80%nat) <= pv 14%nat /\
  4096 <= pv 15%nat /\ pv 15%nat + pv 81%nat * pv 88%nat <= pv 16%nat /\
  pv 10%nat <= 2 ^ 47 /\ pv 12%nat <= 2 ^ 47 /\ pv 14%nat <= 2 ^ 47 /\ pv 16%nat <= 2 ^ 47.
Lemma pro_geo : forall regs fr sv pv dat,
 bv_unsigned (getr regs 9%bv) = pv 80%nat ->
 bv_unsigned (getr regs 24%bv) = pv 88%nat ->
 (forall n, In n [9;10;11;12;13;14;15;16;81;82;83;84;85;86;87]%nat -> 0 <= pv n < 2 ^ 64) ->
 pv_geo pv -> geo (env_pro regs fr sv pv dat).
Proof.
intros regs fr sv pv dat H9 H24 R G.
assert (UV : forall n, In n [9;10;11;12;13;14;15;16;81;82;83;84;85;86;87]%nat -> u (env_pro regs fr sv pv dat) n = pv n).
{ intros n Hn. apply pro_u; [|exact (R n Hn)]. cbn in Hn. repeat destruct Hn as [<-|Hn]; try contradiction; lia. }
unfold geo. cbv [aW aST aH AY YEND AU UEND AV VEND PKT PEND].
rewrite (UV 9%nat ltac:(cbn; tauto)), (UV 10%nat ltac:(cbn; tauto)), (UV 11%nat ltac:(cbn; tauto)), (UV 12%nat ltac:(cbn; tauto)), (UV 13%nat ltac:(cbn; tauto)), (UV 14%nat ltac:(cbn; tauto)), (UV 15%nat ltac:(cbn; tauto)), (UV 16%nat ltac:(cbn; tauto)), (UV 81%nat ltac:(cbn; tauto)), (UV 82%nat ltac:(cbn; tauto)), (UV 83%nat ltac:(cbn; tauto)), (UV 84%nat ltac:(cbn; tauto)), (UV 85%nat ltac:(cbn; tauto)), (UV 86%nat ltac:(cbn; tauto)), (UV 87%nat ltac:(cbn; tauto)).
assert (U9 : u (env_pro regs fr sv pv dat) (rA 9) = pv 80%nat).
{ unfold u. rewrite pro_ew by lia. exact H9. }
assert (U24 : u (env_pro regs fr sv pv dat) (rA 24) = pv 88%nat).
{ unfold u. rewrite pro_ew by lia. exact H24. }
rewrite U9, U24. exact G.
Qed.
Lemma pro_geo2 : forall regs fr sv pv dat,
 (forall n, In n [81;85;86;87]%nat -> 0 <= pv n < 2 ^ 64) ->
 0 <= pv 85%nat * (pv 81%nat - 1) < 2 ^ 31 ->
 0 <= pv 86%nat * (pv 81%nat - 1) < 2 ^ 31 ->
 0 <= pv 87%nat * (pv 81%nat - 1) < 2 ^ 31 ->
 geo2 (env_pro regs fr sv pv dat).
Proof.
intros regs fr sv pv dat R H0 H1 H2. unfold geo2, aH.
rewrite !pro_u by (try (apply R; cbn; tauto); lia).
exact (conj H0 (conj H1 H2)).
Qed.
