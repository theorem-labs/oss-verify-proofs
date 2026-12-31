(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: alayout, abkind and ablock moved to lib/A/Prog/ATypes.v; uchain named from its one
   definition in lib/A/Prog/AGen.v; amem, AREQMAX, AIMG_LO, AIMG_HI, KLS, sclr, iclr, ablk, ablk_sub, AINSTANCE, al_t,
   al_ctx, al_space_beg moved to lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v (a file that loads no image, for the
   walks for any image), into its module ABase, which this file Exports; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused
   section variables on 2 section lemmas. Addresses of this build written as names of its symbol module, Symbols.Asan,
   with offsets; a duplicate definition deleted (one copy is kept in asan_agrees_alloc_forced_only/LibA/NodesA.v); 12
   definitions and lemmas that only the ck/ copies used moved to ck/C7.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells Exec MachineStepsAndNumberGoals Frame Arr ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Export KitCore.ABase.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Definition AMALLOC_SYM : Z := Symbols.Asan.s___interceptor_trampoline_malloc.
Definition AFREE_SYM : Z := Symbols.Asan.s___interceptor_trampoline_free.
Definition AMALLOC_PC : Z := Symbols.Asan.s____interceptor_malloc_pc8.
Definition AFREE_PC : Z := Symbols.Asan.s____interceptor_free_p138.
Definition AMALLOC_STACK : Z := 4096.
Definition AFREE_STACK : Z := 4096.
Definition ATP : Z := 0x5d4990.
Definition UDEPTH : nat := 28%nat.

Definition ARELRO_LO : Z := 0x99000.
Definition ARELRO_HI : Z := 0x9b000.

Section ABLK. Context {rc : runConstT}.

End ABLK.

Definition artcells (m : amem) : Prop :=
     rw_cells asegs m Symbols.Asan.Sec.s_got_p40 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE)]
  /\ rw_cells asegs m Symbols.Asan.Sec.s_got_p50 [C8 (Z_to_bv 64
    Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
    Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.Asan.s___asan_shadow_memory_dynamic_address);
                                C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                  Symbols.Asan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                  Symbols.Asan.s__ZN6__asan11kHighMemEndE)]
  /\ rw_cells asegs m 0x9a2f0 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan21replace_intrin_cachedE)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 Symbols.Asan.s_memcpy); C8
    (Z_to_bv 64 Symbols.Asan.s_memset)]
  /\ rw_cells asegs m Symbols.Asan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells asegs m Symbols.Asan.s___asan_option_detect_stack_use_after_return [C4 (Z_to_bv 64 1)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8
    (Z_to_bv 64 0)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN6__asanL19malloc_context_sizeE [C4 (Z_to_bv 64 30)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p20 [C8 (Z_to_bv 64 0x1e00010000)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p78 [C8 (Z_to_bv 64 18446744073709551615)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN14__interception12real_vprintfE [C8 (Z_to_bv 64 Symbols.Asan.s_vprintf); C8
    (Z_to_bv 64 Symbols.Asan.s_vfprintf)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 Symbols.Asan.s_memchr)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN14__interception9real_readE [C8 (Z_to_bv 64 Symbols.Asan.s_read)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64 Symbols.Asan.s_fwrite)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN14__interception12real_strnlenE [C8 (Z_to_bv 64 Symbols.Asan.s_strnlen)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 Symbols.Asan.s_memchr)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_p50 [C8 (Z_to_bv 64 4294967296)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE_pf8 [C8 (Z_to_bv 64 0x101010101010101)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE_p60 [C1 (Z_to_bv 8 1)]
  /\ rw_cells asegs m Symbols.Asan.s__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)].

Definition ATP88 : Z := 0x5d4938.
Definition ATSD : Z := Symbols.Asan.s___pthread_tsd_main.


Definition al_sp0 (L : alayout) : Z := 32768 * al_V L 0%nat + 16 * al_V L 6%nat.
Definition al_top (L : alayout) : Z := page_round_up_Z (al_sp0 L - 0xa0).
Definition al_bot (L : alayout) : Z := al_top L - 0x800000.
Definition al_ptr_array (L : alayout) : Z := 4096 * al_V L 239%nat.
Definition al_nodes (L : alayout) : Z := 4096 * al_V L 485%nat.
Definition al_store (L : alayout) : Z := 4096 * al_V L 486%nat.
Definition al_fake (L : alayout) : Z := 4096 * al_V L 406%nat.
Definition AUMAX : Z := 4096.

Notation HB p A n := (mkABlock (ABHeap p) A n).

Definition in_block (LB : list ablock) (a : Z) : Prop :=
  exists b, In b LB /\ ab_addr b <= a < ab_addr b + ab_size b.
Definition in_fake (LB : list ablock) (a : Z) : Prop :=
  exists cls A n, In (mkABlock (ABFake cls) A n) LB /\ A <= a < A + n.

Definition abkind_eqb (k k' : abkind) : bool :=
  match k, k' with
  | ABHeap p, ABHeap p' => (p =? p')%N
  | ABFake c, ABFake c' => c =? c'
  | _, _ => false
  end.
Definition lb_remove (p : aptr) (LB : list ablock) : list ablock :=
  filter (fun b => negb (abkind_eqb (ab_kind b) (ABHeap p))) LB.
Definition hb_ids (LB : list ablock) : list aptr :=
  flat_map (fun b => match ab_kind b with ABHeap p => [p] | ABFake _ => [] end) LB.

Definition ablock_range {rc : runConstT} (A n : Z) : Prop :=
  ablk A (A + n) /\ 0 <= n /\ A + n <= ATOP /\ A mod 16 = 0.

Definition ablock_shadow (m : amem) (A n : Z) : Prop :=
  forall g, 0 <= g -> 8 * g < n ->
    m (wa (shad A + g)) = Some (Z_to_bv 8 (if 8 * g + 8 <=? n then 0 else n - 8 * g)).


Notation uchain := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.T_uchain.uchain asegs).
Notation uc_stop := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.T_uchain.uc_stop asegs).


