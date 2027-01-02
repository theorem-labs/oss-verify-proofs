(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0d.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0d.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed, and its addresses and numbers named by Reusable/YAddr.v, which holds this fuzz target's plain binary's values; musl's vmlock, which this binary's __vm_wait reads and zlib's binary does not link, added to the static memory the proofs track, and the proofs extended to it; the fuzz target's own globals that its harness writes or reads (ms_hw, ms_hr) added. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0d.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YO0d.v: its malloc_leaf, renamed aligned_leaf and restated with calloc's stack allowance. *)
(* The aligned_alloc(16, n) contract, in calloc's shape (call_pre_k / call_post_k with CALLOC_STACK). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YK11 YK15 YM06 YP09 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d.
Import ListNotations.
Open Scope Z_scope.
Section a. Context {fx : PropExec.FPState}.
Variable segs : list Segment.
(* a contract's leaves followed by a further run *)
Lemma mreal_SR_post {R} : forall (t : itree astate R) c (P Q : R -> config -> Prop),
  mreal segs c t P -> (forall r c', P r c' -> SR segs c' (Q r)) -> mreal segs c t Q.
Proof.
induction t as [r | q s k IH | e]; intros c P Q H HPQ; cbn in *.
- eapply SR_bind; [exact H | exact (HPQ r)].
- eapply SR_mono; [exact H|]. intros c1 Hk. destruct q;
  try (destruct Hk as (J & nx & bit & i0 & Hn & Hc & Hcl); exists J, nx, bit, i0;
       split; [exact Hn|]; split; [intros i; eapply IH; [apply Hc | exact HPQ] | exact Hcl]).
  destruct Hk as (z & Hz & Hc). exists z. split; [exact Hz|]. eapply IH; [exact Hc | exact HPQ].
- exact I.
Qed.
End a.
Section b. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Variable B : malloc_syms.
Variable MR : MR_t.
Let segs := ms_segs B.
Definition aligned_leaf (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (n : Z)
(r : option sptr * astate) (c' : config) : Prop :=
exists L' regs' mem' md',
c' = mkCfg (mkst regs' (getr regs 1) mem' (seg_rom segs)) md' /\
call_post_k B MR CALLOC_STACK L A regs mem md (fun _ => False) L' (snd r) regs' mem' md' /\
match fst r with
| None => getr regs' 10 = Z_to_bv 64 0 /\ user_blocks (snd r) = user_blocks A
| Some q => getr regs' 10 = Z_to_bv 64 (ptr_addr L' q) /\ ptr_addr L' q <> 0 /\
(exists l1 l2, user_blocks (snd r) = l1 ++ (q, n) :: l2 /\ user_blocks A = l1 ++ l2) /\
(allzero_block (snd r) q = true ->
forall i, 0 <= i < n -> mbyte segs mem' (ptr_addr L' q + i) = Some (Z_to_bv 8 0))
end.
(* aligned_alloc(16, n) at pc, with __malloc_replaced (at repl) zero *)
Definition aligned16_realizes (pc repl : Z) : Prop :=
forall L A regs mem md n,
call_pre_k B MR CALLOC_STACK L A regs mem md ->
getr regs 10 = Z_to_bv 64 16 -> getr regs 11 = Z_to_bv 64 n -> 0 <= n < MMAP_THRESHOLD ->
(forall i, 0 <= i < 4 -> mbyte segs mem (repl + i) = Some (Z_to_bv 8 0)) ->
mreal segs (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom segs)) md)
(malloc n A)
(aligned_leaf L A regs mem md n).
End b.
