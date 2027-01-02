(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 18, 31-32, 36-40, 79: amem, AIMG_LO, AIMG_HI, KLS, sclr and 3 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AQConst.v (lines 12-14, 27: AQUAR_Q, AQ_MAX, qsz with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aput.v (lines 20-31, 33-46: putA_post, putA_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 19-28: poison_cells with its section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_tail.v (lines 98, 105-111, 113-140, 142-156, 158-169, 171-180, 182-198, 200-222: ek_nb, ek_fst, ek_lst, ek_delta, ek_b and 8 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_tailR.v (lines 99-115, 117-143: put_to_refill_post, put_to_refill_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afreeC_iface.v (lines 19-30, 32-36, 38-39, 41-59, 61-83: dk_preC, dk_postC, put_frame, put_torec_post, put_torec_stmt with their sections' context), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c.v,
   SHA-256 b82a83ddf2eb914b41398140b353b611c04d12a3af68cb94d9196116442dc8c6; items without data of
   A/Prog/_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c.v.
   *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.v,
   SHA-256 e3ce40899729725139cad7a86a387946d49f3a7e609e31de57952af217e26162; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from
   _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c
   (put_tail, put_tail_2). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.MemImageType LinuxProcessSem.RiscvSemantics
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.

Module put_tail.
Import Stdlib.ZArith.ZArith LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.MemImageType Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List
  Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Definition qsz (lst : Z) : Z := if lst =? 0 then 8 else 8192.
End put_tail.

Module put_tail_2.
Import Stdlib.ZArith.ZArith LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.MemImageType Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List
  Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Cells Stdlib.Lists.List.ListNotations ATypes.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Definition ek_b (ek : enq_kind) (lst : Z) : Z := match ek with EkAppend _ _ _ _ _ _ _ _ => lst | EkNew _ _ _ _ _ _ _ _ _ _ b _ => b end.
Definition ek_delta (ek : enq_kind) (n : Z) : Z := match ek with EkAppend _ _ _ _ _ _ _ _ => n | EkNew _ _ _ _ _ _ _ _ _ _ _ _ => n + 8192 end.
Definition dk_glst (g : gqd) (lst : Z) : Z := if g_drain g then g_lst g else lst.
Definition tcache_post (g : gqd) (nb' fst' lst' qb' : Z) : list cell :=
    if g_drain g then [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    else [C8 (Z_to_bv 64 nb'); C8 (Z_to_bv 64 fst'); C8 (Z_to_bv 64 lst'); C8 (Z_to_bv 64 qb')].
Definition ek_nb (ek : enq_kind) (nb : Z) : Z := match ek with EkAppend _ _ _ _ _ _ _ _ => nb | EkNew _ _ _ _ _ _ _ _ _ _ _ _ => nb + 1 end.
Definition ek_fst (ek : enq_kind) (fst0 : Z) : Z :=
    match ek with EkAppend _ _ _ _ _ _ _ _ => fst0 | EkNew full _ _ _ _ _ _ _ _ _ b _ => if full then fst0 else b end.
Definition ek_lst (ek : enq_kind) (lst : Z) : Z := match ek with EkAppend _ _ _ _ _ _ _ _ => lst | EkNew _ _ _ _ _ _ _ _ _ _ b _ => b end.
End put_tail_2.
