(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded. *)
(* Modified by Theorem Labs, 2026-12: the library files that moved to the shared proof library are named by their full
   paths there; other line numbers in 1 comment. *)
(* Modified by Theorem Labs, 2026-12: 2 line numbers in comments corrected. *)
(* libreac/fuzz_decode's ASan calloc runtime contract: the unit-generic kit of lib/Reusable/YGCalloc.v at the
   addresses measured in this unit's two ASan images.  fuzz_decode is the only unit of the 14 whose ASYMS has
   as_calloc = Some 0x540d0: check_round_trip calls calloc, so its TFIB_T walk needs this contract where
   cgif_file_fuzzer's needs only malloc and free.

   Addresses (ORIGINAL binaries, FACTS, read with capstone from
   fuzz_decode.{asan,asan-ubsan};
   the twins' loaded PROGBITS equal the published, stripped pins of harness.yaml):

   |                                   | image A (.asan) | image B (.asan-ubsan) |
   |---|---|---|
   | __wrap_calloc / __interceptor_trampoline_calloc (4 bytes, `j`) | 0x540d0 | 0x5411c |
   | ___interceptor_calloc (368 bytes, 92 insns)                    | 0x544cc | 0x54518 |
   | __asan::asan_calloc (224 bytes, 56 insns)                      | 0x32e38 | 0x32e84 |
   | __asan::Allocator::Allocate (the callee calloc shares with malloc) | 0x324b0 | 0x324fc |
   | pc the allocation's stack trace records (ra of GetCurrentPc, interceptor + 0xd4) | 0x545a0 | 0x545ec |
   | __sanitizer::allocator_may_return_null (1 byte, .bss)          | 0x12c6a1 | 0x12cc21 |
   | __sanitizer::allocator_out_of_memory (1 byte, .bss; the Allocate statement's oomb) | 0x12c6a0 | 0x12cc20 |
   | __asan::instance (3632 bytes, a0 of Allocate)                  | 0xa6dd8 | 0xa7358 |
   | loaded image (PT_LOAD) lo .. end                               | 0x10000 .. 0x6534f0 | 0x10000 .. 0x5f5bb8 |

   Image B's calloc chain is image A's, moved by +0x4c: the trampoline, the interceptor and the entry have the
   same sizes and the same bytes word for word except three lo12 immediates that name data, which the two images
   place differently (A 0x545a4 the flags pointer load, A 0x32e6c the `addi` that forms &instance, A 0x32ea8 the
   `real_memset` GOT load; B's are at +0x4c).  The two tables above were read out of each binary separately.

   The contract is stated here over an [asyms] record [B] of the image, as the unit's TFIB_T walk will take it:
   the kit's predicates are the allocator model's (lib/Reusable/YG0d.v), the image's segments are
   lib/A/AB1v.v's [tfibsegs] / [decodesegsB0], and the Allocate contract the walk consumes is
   M1 (lib/Reusable/YGAlloc.v, the by-path copy of AllocG.v) at this image's Allocate pc, allocator instance and
   out-of-memory byte, with the call site's a2 = 8, a4 = 1 and a5 = 0.  The call
   rule is instantiated at this unit's own walk layer: YCbq.v:350 ajournal and YCbq.v:839 acall_kept, with the
   meter YC5d.v:17-20 ameter_ops left as the parameter [MT] that cgif's own rule carries (cgif instantiates it at
   ameter_triv, YCbp.v:17).

   THE CALL SITE.  The whole image calls the trampoline 0x540d0 once: check_round_trip (0x80bc8) at 0x80c4c
   `jal 0x540d0`, with
     a1 (sz) = 1       : 0x80c48 `addi a1, zero, 1`, a constant;
     a0 (nm) = s4      : 0x80c3c `mv a0, s4`, where 0x80c18 `mul s7, a3, a2`, 0x80c1c `slli s4, s7, 1`,
                         0x80c20 `add s4, s4, s7`, so nm = 3 * (a3 * a2); or nm = 1 when s7 = 0
                         (0x80c40 `bnez s7, 0x80c48`, 0x80c44 `addi a0, zero, 1`).
   (The two calls just before it, 0x80c28 and 0x80c34, go to the malloc trampoline 0x540cc.)  In image B the one
   call site is 0x80de4, inside check_round_trip 0x80d54.

   The seven runtime addresses of the table above were checked pair by pair with a Theorem Labs lane's port_addr_check.py
   (A against B): 8 SAME-SYMBOL, and one DIFFERENT-SYMBOL on the call site
   alone (check_round_trip + 0x84 against + 0x90), which is the harness-code difference just named, not a port
   error.

   NO OVERFLOW ARM FOR THIS UNIT.  The kit's [acalloc_overflow_realizesP] returns NULL with errno = ENOMEM only
   under the premise that the runtime's allocator_may_return_null byte is not zero at the call
   (A 0x600b8 `auipc` + 0x600bc `lb a0, 0xd1(a0)` + 0x600c0 `snez a0, a0`, the byte 0x12c6a1).  That byte is
   .bss: it is 0 in the image and start-up writes it from the harness's __asan_default_options (A 0x81d20
   returns the string at 0x1dec1, "allocator_may_return_null=1"), so its value at the call is a START-UP fact,
   which this unit's start-up certificate does not yet carry.  It is therefore NOT provably 1 here, and this file
   instantiates no overflow arm: it does not need one, because the single call site above passes the constant
   sz = 1, so nm * sz = nm < 2 ^ 64 refutes the arm's premise outright.  The same holds for Allocate's
   allocation-size-too-big path (inside Allocate, A 0x326bc `slli a0, a1, 0x28` = 2 ^ 40, A 0x326c4 / 0x326c8,
   A 0x326d4): nm = 3 * a3 * a2 is bounded by the program's constants, far below both 2 ^ 28 (the in-range arm's
   room premise) and 2 ^ 40.

   HOW THE WALK DISCHARGES REFUSAL.  As cgif discharges malloc's (A/AD1n.v:24-34 tfib_malloc_site): the room
   premises 0 <= n < MALLOC_MAX and blocks_bytes S + n <= LIVE_MAX at n = nm * sz = 3 * a3 * a2 feed
   YG0d.v:526-527 ml_malloc_ns (fst r = PNull -> ns = false), whose ns is forced true by the granted flag of
   YG0d.v:184 amreal_SRr04 (YG0d.v:175 last_flag_true, :175 atok_apath_flag); a kernel answer of 0 ends the path
   as a refusal, not as a NULL return.  [decode_acalloc04_A] is that in call-rule form, with 4096 <= res. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YK11 YM05 YA0n YG00 YG0f YGCalloc.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YCbq YC5d.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AB1v.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Lib Require Import DecodeCallocKit.
Import ListNotations.
Open Scope Z_scope.

(* The plain build's sink instances are global (lib/Reusable/YI5b.v:12 src0_sink_head, YI5c.v:15 src0_sink,
   YI5c.v:45 src0_sink_laws, and the ubsan twins under lib/U/Reusable), so an ASan statement that leaves a
   YCbq kit rule's sink argument open silently resolves to one of them.  All six are dropped from
   instance resolution here (the guard text libreac/fuzz_boxreg uses), so every ASan statement of this unit has
   to name its sink head and a bare one fails to elaborate - which makes the build find any remaining implicit
   use.  Nothing is lost: a file that wants the plain instance names it, as lib/A/AsanTop.v:47 does for the
   plain slot contract. *)
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require YI5b YI5c.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.U.Reusable Require YI5b YI5c.
#[global] Remove Hints
OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable.YI5b.src0_sink_head
OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable.YI5c.src0_sink
OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable.YI5c.src0_sink_laws
OSSVerify.Proofs.reac_pw.fuzz_link.lib.U.Reusable.YI5b.src0_sink_head
OSSVerify.Proofs.reac_pw.fuzz_link.lib.U.Reusable.YI5c.src0_sink
OSSVerify.Proofs.reac_pw.fuzz_link.lib.U.Reusable.YI5c.src0_sink_laws : typeclass_instances.

(* The ASan images' own sink heads: musl's open-file list head `ofl_head` (8 bytes, .bss), by symbol in the
   ORIGINAL unstripped twins - fuzz_decode.asan 0x652308, fuzz_decode.asan-ubsan 0x652888 (the plain build's is
   0x4eb00).  The type is written by its full path (lib/Reusable's YI16, which YCbq.v uses). *)
Definition DEC_A_ofl_head : Z := 0x652308.
Definition dec_A_sink_head : OSSVerify.Common.Reusable.YI16.sink_head :=
{| OSSVerify.Common.Reusable.YI16.sk_ofl_head := DEC_A_ofl_head |}.

(* Image A (fuzz_decode.asan). *)
Definition DEC_A_wrap_calloc : Z := 0x540d0.
Definition DEC_A_icpt_calloc : Z := 0x544cc.
Definition DEC_A_asan_calloc : Z := 0x32e38.
Definition DEC_A_allocate : Z := 0x324b0.
Definition DEC_A_calloc_ra0 : Z := 0x545a0.
Definition DEC_A_amrn : Z := 0x12c6a1.
Definition DEC_A_oom : Z := 0x12c6a0.
Definition DEC_A_instance : Z := 0xa6dd8.

(* The call sites, for the walk that discharges the room premises.  The harness's own code is NOT the same in the
   two images (UBSan adds checks), so the site is at a different offset in each: A check_round_trip + 0x84,
   B check_round_trip + 0x90.  Measured in each binary by scanning every FUNC for a jump to that image's calloc
   trampoline; each image has exactly one. *)
Definition DEC_A_check_round_trip : Z := 0x827d4.
Definition DEC_A_calloc_site : Z := 0x82c74.

Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Section a.
Variable B : asyms.
Variable MT : ameter_ops.

(* The ASan image: the Allocate contract this walk consumes, the in-range calloc contract, the thin caller walk
   from the one to the other, and the call rule a program walk uses at the calloc site. *)
Definition decode_aalloc_A : Prop :=
aalloc_realizes_cgif tfibsegs B DEC_A_instance DEC_A_oom DEC_A_allocate CF_CALLOC.
Definition decode_acalloc_A : Prop :=
acalloc_realizes_cgif tfibsegs B DEC_A_wrap_calloc DEC_A_calloc_ra0 DEC_CALLOC_MAX DEC_CALLOC_DEPTH.
Definition decode_acalloc_of_allocate_A : Prop :=
acalloc_of_allocate_cgif tfibsegs B DEC_A_instance DEC_A_oom
DEC_A_wrap_calloc DEC_A_calloc_ra0 DEC_A_allocate DEC_CALLOC_MAX DEC_CALLOC_DEPTH.
Definition decode_acalloc04_A : Prop :=
acalloc04_rule tfibsegs B (as_universe B) (@ajournal _ dec_A_sink_head tfibsegs B) (acall_kept tfibsegs B)
(mo_ok MT) (mo_le MT) (mo_malloc MT) DEC_A_wrap_calloc DEC_A_calloc_ra0 DEC_CALLOC_MAX DEC_CALLOC_DEPTH.
End a.
End d.
