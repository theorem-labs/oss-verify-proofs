(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5bb-carry (          , the RTC carry, W5AB half): W5BB/RTC_rec.v, RT-both, from W5AB/RTC_rec.v md5                                  by                     (counted rules; comments below may name RT-ASan addresses) *)
(** * W5AB.RTC_rec —                   (                  RTC, a runtime for the zlib call).  NEW.
    RTB (W5AB/RTB_rec) pins the A-world fake-frame list to [] (ART_B's second conjunct), so zlib's own class-0 / 1 / 2
    fake frames cannot live in it (vacuity catch 14:       's ZzSmPreEmpty).  RTC is the same product state
    rtsA * fsst with that one conjunct dropped, and both fake-frame lists in rt_frames:
      ART_C B m      := ART_B B m without `frames (fst B) = []`;
      rt_frames RTC  := frames (fst B) ++ frames_B B      (zlib's frames first, then the class-5 ones);
      every other field as RTB's.
    The BOUNDARY with RTB, used where a zlib call is entered and left:
    - [ART_B_C]: an RTB state is an RTC state, with the same frames ([frames_C_nil]);
    - [ART_C_B]: an RTC state with no A-world frame is an RTB state;
    - [frames_C_held_nil]: an RTC state whose frames are among [(ff, 5)] (envAX's incl clause) has no A-world frame,
      because ART_A's fs_wf admits only classes 0, 2, 1 there ([ART_A_frames_cls]). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.

(** ** the runtime *)
Definition frames_C (B : rtsB) : list (Z * nat) := frames (fst B) ++ frames_B B.

Definition ART_C (B : rtsB) (m : mem) : Prop :=
  ART_A (fst B) m
  /\ fs_hintv (FSB_B B) 5 m (fss_hint (snd B)) /\ fs_flags (FSB_B B) 5 m (fss_flags (snd B))
  /\ fs_free_frames (FSB_B B) 5 m (fss_flags (snd B))
  /\ flags_ok 5 (fss_flags (snd B)) /\ 0 <= fss_hint (snd B) < 2 ^ 64
  /\ fs5_busy_rep B m.

Definition RTC : rt_sig :=
  mkRTS rtsB ART_C (fun B mo => ARTM_A (fst B) mo) live_B frames_C (fun B => rtA_allow (fst B)) sp0_B
    (fun B => rtA_credit (fst B)) (fun B => l_vsh (lay (fst B))).

(** ** the A-world frames are classes 0, 2, 1 only *)
Lemma ART_A_frames_cls : forall (S : rtsA) (m : mem) f k, ART_A S m -> In (f, k) (frames S) ->
  (k = 0 \/ k = 2 \/ k = 1)%nat.
Proof.
  intros S m f k H Hin. unfold ART_A in H. destruct H as (Hwf & _).
  unfold rt_wf in Hwf. destruct Hwf as (_ & _ & _ & _ & _ & Hfs & _).
  unfold fs_wf in Hfs. destruct Hfs as (_ & _ & _ & Hall & _).
  rewrite Forall_forall in Hall. exact (proj1 (Hall (f, k) Hin)).
Qed.

(** ** the boundary with RTB *)
Lemma ART_C_A : forall B m, ART_C B m -> ART_A (fst B) m.
Proof. intros B m H. exact (proj1 H). Qed.

Lemma ART_B_C : forall B m, ART_B B m -> ART_C B m.
Proof.
  intros B m (HA & _ & H1 & H2 & H3 & H4 & H5 & H6).
  exact (conj HA (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6)))))).
Qed.

Lemma ART_C_B : forall B m, ART_C B m -> frames (fst B) = [] -> ART_B B m.
Proof.
  intros B m (HA & H1 & H2 & H3 & H4 & H5 & H6) E.
  exact (conj HA (conj E (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6))))))).
Qed.

Lemma ART_B_frames_nil : forall B m, ART_B B m -> frames (fst B) = [].
Proof. intros B m H. exact (proj1 (proj2 H)). Qed.

Lemma frames_C_nil : forall B, frames (fst B) = [] -> frames_C B = frames_B B.
Proof. intros B E. unfold frames_C. rewrite E. reflexivity. Qed.

Lemma frames_C_held_nil : forall B m ff, ART_C B m -> incl (frames_C B) [(ff, 5%nat)] -> frames (fst B) = [].
Proof.
  intros B m ff H Hinc. destruct (frames (fst B)) as [|[f k] r] eqn:E; [reflexivity|]. exfalso.
  assert (Hin : In (f, k) (frames_C B)) by (unfold frames_C; rewrite E; left; reflexivity).
  destruct (Hinc _ Hin) as [Heq|[]]. injection Heq as E1 E2. subst f k.
  assert (HinA : In (ff, 5%nat) (frames (fst B))) by (rewrite E; left; reflexivity).
  destruct (ART_A_frames_cls (fst B) m ff 5%nat (ART_C_A B m H) HinA) as [Hk|[Hk|Hk]]; discriminate Hk.
Qed.

(** an RTC state at a zlib call's env point (frames among [(ff, 5)]) is an RTB state with the same frames *)
Theorem ART_C_held : forall B m ff, ART_C B m -> incl (frames_C B) [(ff, 5%nat)] ->
  ART_B B m /\ frames_C B = frames_B B.
Proof.
  intros B m ff H Hinc. pose proof (frames_C_held_nil B m ff H Hinc) as E.
  split; [exact (ART_C_B B m H E) | exact (frames_C_nil B E)].
Qed.

(** and the other way: an RTB state is an RTC state with the same frames *)
Theorem ART_B_held : forall B m, ART_B B m -> ART_C B m /\ frames_C B = frames_B B.
Proof.
  intros B m H. split; [exact (ART_B_C B m H) | exact (frames_C_nil B (ART_B_frames_nil B m H))].
Qed.
