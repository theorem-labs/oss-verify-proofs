(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: the contracts of the format entries that plugin-hostd/fuzz_command calls and cgif_file_fuzzer does not (snprintf, sprintf), in the form cgif_file_fuzzer's lib/YG0d.v states its interceptor contracts; the text they write is the one fuzz_command's own plain proof states for musl's printf core (lib/Prog/printf_facts_c.v), with its argument premise restated over the asan view of memory. *)
(* Modified by Theorem Labs, 2026-10: copied from lib/A/Rt/RtFormat.v for fuzz_command.asan-ubsan: module paths and that image's addresses (the snprintf and sprintf chains, musl's bodies, the interceptor slots and the stack-guard cells). *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/plugin-hostd/fuzz_command/lib/B/Rt/RtFormat.v (donor image sha256 bbe55d24d096), with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: the comment on the entries and their window gives the stack-guard cells over which both contracts state aguard_ok's two reads as this image's, 0xa3e98 -> 0x5ff838 (the GOT slot and __stack_chk_guard, A_SSP_GOT and A_SSP_GUARD of lib/B/Rt/RtAPI.v), where it gave fuzz_command.asan-ubsan's 0xa6bf8 -> 0x604158, and says that both contracts, rt_snprintf and rt_sprintf of lib/B/Rt/RtAPI.v, state aguard_ok's two reads, where it said both entries; that comment also gives this image's snprintf chain and musl bodies (snprintf 0x43af0 -> ___interceptor_snprintf 0x490e0 -> the vsnprintf interceptor 0x48cf0 -> slot 0xa4fa8 -> musl vsnprintf 0x9a508, the vfprintf trampoline 0x43ae4 -> 0x48c3c -> slot 0xa4fa0 -> musl vfprintf 0x973dc -> printf_core 0x9758c, pad 0x984f0), where it gave fuzz_command.asan-ubsan's, says that the sprintf chain and the measured worst cases are fuzz_command's, as this image has no sprintf entry, gives the windows as 2 * ESTACK for snprintf and 3 * ESTACK for sprintf, where it gave one window of 3 * ESTACK, and calls the format definitions this unit's copies of fuzz_command's; the comment on the shared contracts cites a commit of fuzz_manifest, gives FR_cmd the shape of this image's FF_fm (lib/B/FMsnprintfFmI.v), where it gave FR_cmd fuzz_manifest's FF_fm shape, which main does not have (fuzz_manifest has it), and gives the sprintf glue 4,752 as fuzz_command's. *)
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK11 YK0s YK0i YK15 YK0j YK18 YP09.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK04 YA0i.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YA0n.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG00 YG0a YG01.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YG0f.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG0v.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YG0n YG0d.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.Rt Require Import RtDefs.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.Rt Require RtPFCmd.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Prog Require printf_facts_c.
Import ListNotations.
Open Scope Z_scope.

Module PF := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Prog.printf_facts_c.

(* The entries, on the pinned image: snprintf 0x43af0 -> ___interceptor_snprintf 0x490e0 -> the vsnprintf
   interceptor 0x48cf0, which calls musl's vsnprintf through the slot at 0xa4fa8 (value 0x9a508); this image has
   no sprintf entry (RtAPI's PC_sprintf is 0); fuzz_command.asan-ubsan's runs sprintf 0x451cc -> ___interceptor_sprintf
   0x49f74 -> the vsprintf interceptor 0x49bbc, slot 0xa7d00 (value 0x9e194): musl's vsprintf there is five
   instructions and tail-jumps to the vsnprintf trampoline 0x451c4 (0x9e1a4), so a sprintf call runs the vsnprintf
   interceptor a second time. musl's vsnprintf reaches the printf core through the vfprintf trampoline 0x43ae4 ->
   0x48c3c -> slot 0xa4fa0 -> musl vfprintf 0x973dc -> printf_core 0x9758c. The pieces of the format, the text they
   produce and an argument's shape are this unit's copies of fuzz_command's plain definitions (fuzz_command's
   lib/Prog/printf_facts_c.v:10-91); only the premise that each pointer argument is readable is restated over the asan view.

   The windows are 2 * ESTACK for snprintf (CMD_SNP_K) and 3 * ESTACK for sprintf (CMD_SP_K), as below; fuzz_command
   measured the worst case below the trampoline's entry sp at 6,672 bytes for snprintf and 8,816 for sprintf, against
   5936 for the same chain without ASan (fuzz_command's lib/Prog/snprintf_c.v:17 SNPRINTF_K). Every musl body of the
   chain (vsnprintf 0x9a508, vfprintf 0x973dc, printf_core 0x9758c, pad 0x984f0) is built with the stack protector, so
   both contracts state aguard_ok's two reads over the cells 0xa3e98 -> 0x5ff838. A wider window would not fit the budget the
   program interface gives the fuzz-target entry (LLVMF_STK). *)

Section b. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Section c.
Variable segs : list Segment.
Variable B : asyms.

Local Notation PRE stk := (ecall_pre_stk segs B stk).
Local Notation RD stk := (aread_ok segs stk).
Local Notation WR stk := (awrite_ok segs B stk).
Local Notation STR := (astr_at segs).
Local Notation POST stk := (art_post segs B stk).

Definition apf_arg_ok (stk : Z) (W : world segs) (regs : bvmap 5 word) (mem : word -> option byte)
(D n : Z) (r : word) (a : PF.pf_arg) : Prop :=
match a with
| PF.AInt v => -2^31 <= v < 2^31 /\ bv_unsigned r mod 2^32 = v mod 2^32
| PF.AU64 u => bv_unsigned r = u
| PF.APtr s =>
Forall (fun c => 0 < c < 256) s /\
0 < bv_unsigned r /\
STR W mem (bv_unsigned r) (PF.pf_bytes s) /\
RD stk W regs mem (bv_unsigned r) (Z.of_nat (length s) + 1) /\
atail_vis segs W mem (bv_unsigned r + Z.of_nat (length s)) /\
(bv_unsigned r + Z.of_nat (length s) + 1 <= D \/ D + n <= bv_unsigned r)
end.

Fixpoint apf_args_ok (stk : Z) (W : world segs) (regs : bvmap 5 word) (mem : word -> option byte)
(D n : Z) (rs : list word) (args : list PF.pf_arg) : Prop :=
match args, rs with
| [], _ => True
| a :: args', r :: rs' => apf_arg_ok stk W regs mem D n r a /\ apf_args_ok stk W regs mem D n rs' args'
| _ :: _, [] => False
end.

(* snprintf(d, n, fmt, ...) and sprintf(d, fmt, ...). Since 2026-10-29 these are the stream's shared contracts
   (omx-clap-core/fuzz_manifest's lib/A/FMsnprintfShared.v) instantiated at this
   image's format family FR_cmd, so there is one text per function across the units: see lib/B/Rt/RtPFCmd.v, which
   states asnprintf_sh and asprintf_sh over the copies RtPFShared.v, RtPFPf.v, RtPFSx.v, RtPFupoison.v. For the GXA
   route FR_cmd has the shape of this image's FF_fm (lib/B/FMsnprintfFmI.v), the read-only lists are the image's two read-only
   segments, and the one premise our texts change in the shared one is consts_view over those lists, replaced by
   RtDefs.rt_rom_view (the unowned read-only bytes; the proof gets the owned ones from AR, as lib/A/Rt/RtPFCv.v does).
   The earlier local forms were dropped: the shared post is FP-existential by design (GXA's
   pop_arg loses fa0), which a `forall fx` form cannot give, and the shared text carries six premises the local one
   lacked (rounding mode 0 at entry, every %.*s precision >= 1, the format kept off the destination, |s| + 8 < 2^31,
   the word tail after each string kept off the destination, and dest_off_globals). Windows: CMD_SNP_K = 2 * ESTACK
   (glue 2,608 on this image + GXA's VF_DEPTH 5,552 = 8,160) and CMD_SP_K = 3 * ESTACK (fuzz_command's sprintf glue
   4,752 + 5,552 = 10,304, the vsnprintf interceptor run twice); a caller may lift either with RtPFSx.sh_asnprintf_mono.
   The apf_arg_ok / apf_args_ok definitions above are kept for the callers that still name them. *)
Definition asnprintf_realizes (pc gotw guard : Z) : Prop := RtPFCmd.asnprintf_sh segs B pc gotw guard.

Definition asprintf_realizes (pc gotw guard : Z) : Prop := RtPFCmd.asprintf_sh segs B pc gotw guard.
End c.
End b.

