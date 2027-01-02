(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 23-27, 32-35, 47, 59-60, 62-68, 73-79, 81-86, 88-95, 97-102, 104-110, 112-113, 119-131, 133-134: RCTX, RMLOCK, RLIBC, RNEED_LOCKS, RGOT_SSP and 17 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PImg.v (lines 106, 108: RPAGE_SIZE, RAUXV_CELL); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_iface.v (lines 24-25, 27, 30-32, 35-37, 49-50, 52-54, 132-133, 146-147, 155-173, 175-189: RMALLOC_SYM, RMALLOC_STACK, ralloc_static, RHEAP, rclient_addr and 5 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 143, 300-307, 309-315: rauxv_list, rauxv_ok with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; its Require of SFModel dropped. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Prog/malloc_c.v, SHA-256
   a55864f0beffe22f980345ec3b9b9e075b99022e899bf86759cd9150e52f9c00; the items that hold data of Prog/malloc_c.v;
   comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Prog/malloc_c_data.v,
   SHA-256 7e364b7a4034a9071d9bd61af6cc121d908d39095067ad3a1324275c1f779639; with the module paths of this target. *)
(* 2 modules: data of the program that stood in malloc_c (rmalloc, rmalloc_2). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.MemImageType LinuxProcessSem.RiscvSemantics
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require HeapS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require RunConst.

Module rmalloc.
Import Stdlib.ZArith.ZArith LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.MemImageType Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List
  Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu Prog.HeapS
  Stdlib.Lists.List.ListNotations.
Section B1.
Context (SY : HeapS.t) (k1 k2 k3 k4 k5 : Z).
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Definition ref_reserved : list (Z * Z) := [(0x10000, HeapS.x_seg1_len SY); (k1, HeapS.x_seg2_len SY); (k2, 0x1000);
    (k3, k4)].
Definition RATP : Z := (HeapS.s____environ SY + 208)%Z.
Definition RERRNO : Z := (HeapS.s____environ SY + 44)%Z.
End B1.
End rmalloc.

Module rmalloc_2.
Import Stdlib.ZArith.ZArith LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.MemImageType Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List
  Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu Plain.RunDraw
  Stdlib.Lists.List.ListNotations.
Section B5.
Context (k1 k2 k3 k4 k5 : Z).
Local Open Scope Z_scope.
Context {rc : runConstT}.
Definition rblock_range (A n : Z) : Prop :=
    0 < A /\ A mod 16 = 0 /\ 0 <= n /\ A + n <= ATOP /\ (A + n <= 0x10000 \/ k5 <= A).
End B5.
End rmalloc_2.
