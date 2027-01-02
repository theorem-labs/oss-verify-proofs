(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Import Segs6a.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition A_UARGOT : Z := AddrA.a___asan_stack_malloc_0_2.



Definition rt_asan_mem (mem : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell s6a_segs mem AddrA.a___asan_memcpy_1 8
    AddrA.d__ZN6__asan21replace_intrin_cachedE
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell s6a_segs mem AddrA.d__ZN6__asan21replace_intrin_cachedE 1 1
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell s6a_segs mem AddrA.d__ZN14__interception11real_memcpyE 8 AddrA.f_memcpy
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell s6a_segs mem AddrA.d__ZN14__interception11real_memsetE 8 AddrA.f_memset.

 
Definition rt_layoutA (m : word -> option byte) : Prop :=
  

  

  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells s6a_segs m AddrA.a___asan_memcpy_3
    [C8 (Z_to_bv 64 AddrA.d__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 AddrA.d___asan_shadow_memory_dynamic_address); C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemBegE);
     C8 (Z_to_bv 64 AddrA.d__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64 AddrA.d__ZN6__asan11kHighMemEndE)]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells s6a_segs m AddrA.d__ZN6__asan11kHighMemEndE
        
       [C8 (Z_to_bv 64 (2^47 - 1)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)].

Definition rt_cellsA (m : word -> option byte) : Prop :=
  shbase_ok s6a_segs m /\ uar_on s6a_segs m
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells s6a_segs m A_UARGOT [C8 (Z_to_bv 64 A_UAR)]
  /\ rt_asan_mem m
  /\ rt_layoutA m.
