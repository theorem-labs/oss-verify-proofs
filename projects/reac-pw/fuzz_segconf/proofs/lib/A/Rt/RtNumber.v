(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: the contracts of the number entries that plugin-hostd/fuzz_command calls and cgif_file_fuzzer does not (atoi, strtol), in the form cgif_file_fuzzer's lib/YG0d.v states its interceptor contracts; the value each one returns and the cells it writes are the ones fuzz_command's own plain proof states for musl's strtol. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/plugin-hostd/fuzz_command/lib/A/Rt/RtNumber.v (donor image sha256 c0661b96b5bd), with its module paths changed and its addresses moved to reac-pw/fuzz_segconf's ASan build. *)
(* Modified by Theorem Labs, 2026-11: the comment on flagb gives the stack-guard cells that the guard loads read as this image's, 0xa36d8 -> 0x5ff078 (the GOT slot and __stack_chk_guard, A_SSP_GOT and A_SSP_GUARD of lib/A/Rt/RtAPI.v), where it gave fuzz_command.asan's 0xa7098 -> 0x6045d8; the comments on the entries, on flagb and on the runtime's flags give this image's strtol chain (0x43ab8 -> 0x4b62c -> StrtolFixAndCheck 0x55418, musl's strtol 0x9a23c through the slot 0xa48c0, guard load 0x9a26c, exit check 0x9a2c4-0x9a2cc), flag objects (0xa97f8, 0x13db28) and flag byte 0xa9815, GetEnv 0x68cd4, ParseStringFromEnv 0x67a84, .got word 0xa2a90 and __asan_default_options 0x84888, and name the GetEnv word 0xa6430 and its loads, __wrap_getenv 0x8e8d8 and the string 0x1df81 as fuzz_command.asan's, where they gave fuzz_command.asan's addresses as this image's; they say that this image has no atoi entry, that the strtol contract gives [s10_val] (of this unit's plain proof), that the strtol entry runs musl's strtol here and fuzz_command's atoi entry runs it in fuzz_command's image, and that the atoi entry, atoi_val and lib/Prog/atoi_c.v are fuzz_command's, where they said that both entries return [s10_val] and run musl's strtol, called this unit's plain proof fuzz_command's, and gave the atoi entry as this image's and lib/Prog/atoi_c.v unqualified; the comment on flagb says that the atoi entry that reads the replace_str flag byte is fuzz_command's and reads that byte of its own image, where it gave that entry as this image's; the comment on the atoi contract's errno premise names fuzz_command's atoi walk, its lib/A/Bz/A/I_atoiw.v, where it gave I_atoiw.v, a file this unit does not have, as the walk's; the end-pointer comments say the aligned caller is fuzz_command's and this unit's one call passes NULL, and give this image's range [0xa2a40, 0x13dc1e) that the walk keeps the end pointer apart from, where they gave the aligned caller as this unit's and fuzz_command.asan's range [0xa63e0, 0x142cde); its line references point at the lines they name, and the one into fuzz_command's lib/Prog/atoi_c.v at atoi_val's lines, where it named lines that hold the end of atoi_acc and the start of atoi_val. *)
(* Modified by Theorem Labs, 2026-12: other line numbers in 3 comments. *)
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK11 YK0s YK0i YK15 YK0j YK18 YP09.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK04 YA0i YA0n.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG00 YG0a YG01 YG0f YG0v YG0n YG0d.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Rt Require Import RtDefs.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Prog Require __intscan_c.
Import ListNotations.
Open Scope Z_scope.

Module PIS := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Prog.__intscan_c.

(* The entries, on the pinned image: strtol 0x43ab8 -> 0x4b62c -> StrtolFixAndCheck 0x55418 (no atoi entry:
   PC_atoi = 0). The wrapper calls musl's strtol through the slot at 0xa48c0 (value 0x9a23c), so the strtol contract gives the
   value musl's __intscan computes with the saturation of a signed long: [s10_val] of this unit's plain proof
   (lib/Prog/__intscan_c.v:36), and both contracts leave the errno cell at [s10_errno] (:40).

   fuzz_command's atoi entry is NOT musl's atoi: it calls strtol with base 10 and truncates the result to int
   (ASan's atoi interceptor), where musl's atoi accumulates in int. The two agree on every string whose value fits
   in a signed long, and differ on a string of more than 18 digits, where strtol saturates. The contract therefore
   states the value of the entry as [bv_swrap 32 (s10_val str)], not as fuzz_command's plain proof's [atoi_val]
   (fuzz_command's lib/Prog/atoi_c.v:17-24). A program walk that needs them to be the same value needs the digits of the string
   bounded; the difference is reported to this port. *)

Section b. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Section c.
Variable segs : list Segment.
Variable B : asyms.

Local Notation PRE stk := (ecall_pre_stk segs B stk).
Local Notation RD stk := (aread_ok segs stk).
Local Notation WR stk := (awrite_ok segs B stk).
Local Notation STR := (astr_at segs).
Local Notation POST stk := (art_post segs B stk).

(* [flagb] is the address of the runtime's replace_str flag byte (the byte at 0xa97f8 + 29 = 0xa9815 of this image). The
   atoi entry, fuzz_command's (this image has none), reads that flag byte of its image and, when it is zero, calls musl's own atoi, which accumulates in int, instead of strtol, which
   saturates. The two values differ past a signed long, so the contract pins the byte: this is the only entry of
   fuzz_command whose RESULT depends on a flag. The strtol entry runs musl's __strtol_internal 0x9a23c (fuzz_command's
   atoi entry runs it too, in its image), which is built with the stack protector (guard load 0x9a26c, exit check 0x9a2c4-0x9a2cc, the object at 0xa36d8 -> 0x5ff078), so both
   contracts carry aguard_ok. The others read a flag byte as well (strcmp 0x13db28 + 250,
   strlen + 251, strspn and strcspn + 247, strndup + 252, strncmp/strcat/strdup + 0, strcat/strdup/strtol/strcpy
   0xa97f8 + 29, vsnprintf/vsprintf + 84), but on both branches those entries call the same musl code and return
   the same value; the flag changes only which checks of the range run. *)
(* No environment reaches the runtime's flags in this image. The runtime parses ASAN_OPTIONS through its own
   GetEnv 0x68cd4 (called from ParseStringFromEnv 0x67a84), and that GetEnv first loads a word of .got and returns
   NULL unless the word is zero (fuzz_command.asan's word 0xa6430: 0x6a4a8 ld, 0x6a4ac beqz, 0x6a4b0 li a0,0; this
   image's word is 0xa2a90, R_gate1 of lib/A/AFih.v and R_g1 of lib/A/AFii.v, which are 0xa6430 in fuzz_command's files, and the addresses of its loads are not recorded here). The word is 1 in the image and lies in .got, read-only image data, so
   it is 1 for every run and every envp. The program's own getenv is sealed as well (__wrap_getenv, 0x8e8d8 in
   fuzz_command.asan, returns NULL), and __asan_default_options 0x84888 returns a fixed string (fuzz_command.asan's
   0x1df81, "allocator_may_return_null=1"). So the byte is 1 after start-up for every run, and the premise below
   is a const cell of the per-binary record, which the start-up certificate fixes; a caller discharges it from the record. *)
Definition aatoi_realizes (pc flagb gotw guard : Z) : Prop :=
forall ly S W regs mem md x str ev,
aview segs (w_H W) mem flagb = Some 1 ->
aguard_ok segs W mem gotw guard ->
PRE (3 * ESTACK) ly S W regs mem md ->
getr regs 10 = w64 x -> 0 < x ->
STR W mem x str ->
RD (3 * ESTACK) W regs mem x (astr_len str + 1) ->
(* 8 bytes of band room past the string: the kit's chk_ok needs region_in_mem p 8 (lib/A/Bz/A/I_consts.v:24-25) *)
amem_range x (astr_len str + 8) ->
atail_vis segs W mem (x + astr_len str) ->
rd32 (aview segs (w_H W) mem) (as_errno B) ev ->
(* the string does not hold the errno cell (fuzz_command's atoi walk, its lib/A/Bz/A/I_atoiw.v:247; aread_ok carries no ownership) *)
(x + astr_len str + 1 <= as_errno B \/ as_errno B + 4 <= x) ->
rt_rom_view segs B W mem ->
SRr segs W (cfg_at segs pc regs mem md)
(POST (3 * ESTACK) ly S W regs mem md (aerrno_cell B)
(fun regs' mem' => getr regs' 10 = w64 (bv_swrap 32 (PIS.s10_val str)) /\
rd32 (aview segs (w_H W) mem') (as_errno B) (bv_unsigned (PIS.s10_errno str (Z_to_bv 64 ev))))).

(* strtol(nptr, endptr, 10). fuzz_command calls it from [number] with a live endptr and base 10. *)
Definition astrtol_realizes (pc gotw guard : Z) : Prop :=
forall ly S W regs mem md x e str ev,
aguard_ok segs W mem gotw guard ->
PRE (3 * ESTACK) ly S W regs mem md ->
getr regs 10 = w64 x -> getr regs 11 = w64 e -> getr regs 12 = w64 10 -> 0 < x -> 0 < e ->
STR W mem x str -> x + astr_len str + 1 < 2 ^ 64 ->
RD (3 * ESTACK) W regs mem x (astr_len str + 1) ->
(* 8 bytes of band room past the string: the kit's chk_ok needs region_in_mem p 8 (lib/A/Bz/A/I_consts.v:24-25) *)
amem_range x (astr_len str + 8) ->
atail_vis segs W mem (x + astr_len str) ->
WR (3 * ESTACK) ly S W regs mem e 8 ->
(* 8 bytes of band room past the endptr cell: the kit's chk_ok needs region_in_mem p 8 (lib/A/Bz/A/I_consts.v:24-25) *)
amem_range e 16 ->
(e + 8 <= x \/ x + astr_len str + 1 <= e) ->
(e + 8 <= as_errno B \/ as_errno B + 4 <= e) ->
(* the walk covers the aligned end pointer only (I_strtolw.v:93, I_strtolfix.v:424, :482-483); the code itself
   does a plain sd, which LPS permits misaligned; fuzz_command's one caller's is aligned, this unit's one call passes NULL *)
e mod 8 = 0 ->
(* the end pointer cell lies outside the image's span: the walk writes it through the cleaned store (no read-only
   byte), apart from the stack-protector guard (I_strtolw.v:105) and from [0xa2a40, 0x13dc1e) (:107,
   I_strtolfix.v:426) *)
(forall a, e <= a < e + 8 -> ~ in_zr a (ly_img ly)) ->
(* the string does not hold the errno cell (I_strtolw.v:114) *)
(as_errno B + 4 <= x \/ x + astr_len str + 1 <= as_errno B) ->
rd32 (aview segs (w_H W) mem) (as_errno B) ev ->
rt_rom_view segs B W mem ->
SRr segs W (cfg_at segs pc regs mem md)
(POST (3 * ESTACK) ly S W regs mem md (fun a => (e <= a < e + 8) \/ aerrno_cell B a)
(fun regs' mem' => getr regs' 10 = w64 (PIS.s10_val str) /\
rdword (aview segs (w_H W) mem') e = Some (x + PIS.s10_end str) /\
rd32 (aview segs (w_H W) mem') (as_errno B) (bv_unsigned (PIS.s10_errno str (Z_to_bv 64 ev))))).

End c.
End b.
