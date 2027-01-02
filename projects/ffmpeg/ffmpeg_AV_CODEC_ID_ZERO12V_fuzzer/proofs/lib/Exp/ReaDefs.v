(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0d.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the revision's launch (CONFIG_RSEQ-sized auxv, execfn, group id, launch premises); the vDSO pair and its reserved region; the reserved-region ledger; the page-rounded brk; the node obligation sys_rob and the new system calls); with libreac/fuzz_boxreg's repair of its copy of this file (its proofs/lib/Reusable/YO0d.v). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/omx-clap-core/fuzz_state/proofs/lib/Reusable/YO0d.v: its realloc statements only, restated for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer. *)
(* Rea port: the general realloc statements of omx-clap-core/fuzz_state/proofs/lib/Reusable/YO0d.v (any size,
   0 <= n < 2^62, and realloc(NULL, n)), restated for VNULL's kit, whose YO0d has only the big-block mremap form.
   VNULL's src0_msyms has ms_realloc = None (the kit file is not ours to change), so the realloc entry is named here
   ([rea_ms_realloc]) and the ported proofs read it in place of [ms_realloc src0_msyms].
   musl's realloc: the 4-byte stub `realloc` (j __libc_realloc) at 0x1c1264, __libc_realloc at 0x1c1268 (1088 bytes),
   __mremap at 0x1c4d30 (212 bytes), from ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.plain.tsv. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YK11 YK0s YK0i YK15 YM06 YM02 YP09 YO0i YO0f YO0x YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YH03.
Import ListNotations.
Open Scope Z_scope.
Definition src0_A_realloc : Z := CA_export_realloc.  Definition src0_E_realloc : Z := CA_export___libc_realloc.
Definition src0_A_mremap : Z := CA_export_mremap.  Definition src0_E_mremap : Z := (src0_A_mremap + 212).
Definition rea_ms_realloc : option Z := Some src0_A_realloc.
Section d. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Section u.
Variable B : malloc_syms.
Variable MR : MR_t.
Let segs := ms_segs B.
Definition realloc_realizes : Prop :=
forall pc L A regs mem md p nold n,
rea_ms_realloc = Some pc ->
call_pre_k B MR REALLOC_STACK L A regs mem md ->
In (p, nold) (user_blocks A) ->
getr regs 10 = Z_to_bv 64 (ptr_addr L p) -> getr regs 11 = Z_to_bv 64 n ->
0 <= n < 2 ^ 62 ->
mreal segs (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom segs)) md)
(realloc (Some p) n A)
(realloc_leaf B MR L A regs mem md p nold n).
Definition realloc_null_leaf (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model)
(n : Z) (r : option sptr * astate) (c' : config) : Prop :=
exists L' regs' mem' md',
c' = mkCfg (mkst regs' (getr regs 1) mem' (seg_rom segs)) md' /\
call_post_k B MR REALLOC_STACK L A regs mem md (fun _ => False) L' (snd r) regs' mem' md' /\
match fst r with
| None => getr regs' 10 = Z_to_bv 64 0 /\ user_blocks (snd r) = user_blocks A
| Some q => getr regs' 10 = Z_to_bv 64 (ptr_addr L' q) /\ ptr_addr L' q <> 0 /\
(exists l1 l2, user_blocks (snd r) = l1 ++ (q, n) :: l2 /\ user_blocks A = l1 ++ l2)
end.
Definition realloc_null_realizes : Prop :=
forall pc L A regs mem md n,
rea_ms_realloc = Some pc ->
call_pre_k B MR REALLOC_STACK L A regs mem md ->
getr regs 10 = Z_to_bv 64 0 -> getr regs 11 = Z_to_bv 64 n -> 0 <= n < 2 ^ 62 ->
mreal segs (mkCfg (mkst regs (Z_to_bv 64 pc) mem (seg_rom segs)) md)
(realloc None n A)
(realloc_null_leaf L A regs mem md n).
End u.
End d.
