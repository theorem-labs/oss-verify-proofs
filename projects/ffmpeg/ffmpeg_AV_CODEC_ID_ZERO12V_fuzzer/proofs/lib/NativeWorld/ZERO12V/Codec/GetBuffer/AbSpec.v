(* Experiment 11: the av_buffer_allocz contract with the harness room bound made concrete (exp3 round 2, 8.8:
   SmallMapBudget.full_256m_room proves every request of at most 2^28 + 64 bytes succeeds while at most 42 blocks,
   each of at most 2^28 + 64 bytes here, are live), the two facts needed to compose allocating calls (the owned set
   only grows outside the fresh blocks; the live-block count grows by exactly 3), and the generic fresh-block
   lemmas: live blocks are pairwise disjoint, and user-block cells are writable. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

Definition AB_ROOM : nat := 42.
Definition AB_MAX : Z := 2 ^ 28 + 64.
Definition in_rng (L : layout) (p : sptr) (n a : Z) : Prop := ptr_addr L p <= a < ptr_addr L p + n.
Variable ABstk : Z.
Definition S_buffer_allocz2 : scontract Z :=
  SC ABstk (fun n => [n]) (fun _ _ _ => False)
     (fun h n => 1 <= n <= AB_MAX /\ (length (user_blocks (h_A h)) + 3 <= AB_ROOM)%nat /\
                 (forall p m, In (p, m) (user_blocks (h_A h)) -> m <= AB_MAX))
     (fun h n h' r => exists (pr pb pd : sptr),
        keeps_blocks h h' /\ hframe (fun _ => False) (fun _ => False) h h' /\
        st_init_done (h_A h') = st_init_done (h_A h) /\
        length (user_blocks (h_A h')) = (length (user_blocks (h_A h)) + 3)%nat /\
        (forall p m, In (p, m) (user_blocks (h_A h')) -> In (p, m) (user_blocks (h_A h)) \/ (p, m) = (pr, 24) \/ (p, m) = (pb, 48) \/ (p, m) = (pd, n)) /\
        In (pr, 24) (user_blocks (h_A h')) /\ ~ In (pr, 24) (user_blocks (h_A h)) /\
        In (pb, 48) (user_blocks (h_A h')) /\ ~ In (pb, 48) (user_blocks (h_A h)) /\
        In (pd, n) (user_blocks (h_A h')) /\ ~ In (pd, n) (user_blocks (h_A h)) /\
        (pd, n) <> (pr, 24) /\ (pd, n) <> (pb, 48) /\
        r = ptr_addr (h_L h') pr /\
        h8 h' r (ptr_addr (h_L h') pb) /\ h8 h' (r + 8) (ptr_addr (h_L h') pd) /\ h8 h' (r + 16) n /\
        h8 h' (ptr_addr (h_L h') pb) (ptr_addr (h_L h') pd) /\ h8 h' (ptr_addr (h_L h') pb + 8) n /\
        hzero h' (ptr_addr (h_L h') pd) n)
     s_noexit.

Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.

Lemma pairwise_nth : forall {T} (R : T -> T -> Prop) l i j x y, pairwise R l -> (i < j)%nat ->
  nth_error l i = Some x -> nth_error l j = Some y -> R x y.
Proof.
intros T R l. induction l as [|z t IH]; intros i j x y P Hij Hi Hj; [destruct i; discriminate|].
destruct P as [P1 P2]. destruct i as [|i]; destruct j as [|j]; try lia.
- cbn in Hi, Hj. injection Hi as <-. apply P1. exact (nth_error_In _ _ Hj).
- cbn in Hi, Hj. exact (IH i j x y P2 ltac:(lia) Hi Hj).
Qed.
(* two different live blocks are disjoint *)
Lemma blk_disj : forall L A m md p n q k, MR L A m md -> In (p, n) (user_blocks A) -> In (q, k) (user_blocks A) ->
  (p, n) <> (q, k) -> ptr_addr L p + n <= ptr_addr L q \/ ptr_addr L q + k <= ptr_addr L p.
Proof.
intros L A m md p n q k HMR Hp Hq Hne. pose proof (mr_blocks_disjoint B MR LAWS L A m md HMR) as P.
apply In_nth_error in Hp as [i Hi]. apply In_nth_error in Hq as [j Hj].
assert (Hne' : i <> j) by (intros Heq; subst j; rewrite Hi in Hj; apply Hne; congruence).
unfold blocks in P.
assert (Mi : nth_error (map (fun b => (ptr_addr L (fst b), snd b)) (user_blocks A)) i = Some (ptr_addr L p, n)) by exact (map_nth_error _ _ _ Hi).
assert (Mj : nth_error (map (fun b => (ptr_addr L (fst b), snd b)) (user_blocks A)) j = Some (ptr_addr L q, k)) by exact (map_nth_error _ _ _ Hj).
destruct (Nat.lt_ge_cases i j) as [Hl|Hl].
- pose proof (pairwise_nth _ _ i j _ _ P Hl Mi Mj) as R. cbv [YO0f.ranges_disjoint fst snd] in R. lia.
- pose proof (pairwise_nth _ _ j i _ _ P ltac:(lia) Mj Mi) as R. cbv [YO0f.ranges_disjoint fst snd] in R. lia.
Qed.
(* user-block cells are writable and not owned *)
Lemma user_writable : forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  writable_at zsegs m (ptr_addr L p + i).
Proof.
intros L A m md p n i HMR Hin Hi. destruct (mr_blocks B MR LAWS L A m md p n i HMR Hin Hi) as ([b Hb] & _).
unfold writable_at, wview. rewrite Hb. discriminate.
Qed.
Lemma user_range : forall L A m md p n, MR L A m md -> In (p, n) (user_blocks A) ->
  4096 <= ptr_addr L p /\ ptr_addr L p + n <= alloc_ceiling /\ ptr_addr L p mod 16 = 0.
Proof.
intros L A m md p n HMR Hin. destruct (mr_blocks_range B MR LAWS L A m md p n HMR Hin) as [H1 H2].
split; [exact H1|]. split; [exact H2|]. exact (mr_blocks_aligned B MR LAWS L A m md p n HMR Hin).
Qed.
End c.
End NativeWorldImage.
