(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: module names: AllocRoom and 7 other modules in place of removed files with the same code; AllocSlots and 5 other modules in place of removed files that only loaded them. *)
(* Modified by Theorem Labs, 2026-12: its Require sentences are grouped by folder. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YK11 YM05 YO0f YO0d YO09 YL0g YL0i YI14 YI16
  YL01.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib Require Import Contract AllocSlots AllocRoom SlotAgree.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.U Require Import Img0 FrameAPI.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.U.Prog.CF Require Import ContractCF FrameCF.
Import ListNotations.
Local Open Scope Z_scope.

(* U/Prog/StatementHalts.v's frame_facts_ubsan for the cut-free slot: the same conjuncts in the same order, with the
   agreement shape's room (sb_cap b = CAP_AG) and the cut-free allocator facts (FrameCF.frame_allocator). *)
Definition frame_facts_cg (B : malloc_syms) (API : forall rc : RunCeil, AllocAPI B) (LS : lib_shape)
    (SH : sink_head) (SK : sink_syms) (empty : Z) : Prop :=
    ms_segs B = rsegs /\
    ms_malloc B = 0x16c7c /\ ms_free B = 0x16b3c /\ ms_realloc B = (Some 0x184e8) /\ ms_calloc B = None /\
    (forall rc : RunCeil, errno_addr B + 4 <= @alloc_ceiling rc) /\
    ms_guard B = 0x53e98 /\ ms_got_guard B = 0x22888 /\
    ms_ctx B = 0x53f30 /\ ms_lock B = 0x53f28 /\ ms_libc B = 0x53eb8 /\ ms_size_classes B = 0x10584 /\
    ms_small_cnt B = 0x105e4 /\ ms_med_cnt B = 0x105ff /\ ms_debruijn B = 0x10564 /\ ms_tp B = 0x33c28 /\
    ms_errno_off B = -164 /\ ms_replaced B = None /\ ms_vmlock B = None /\ ms_debruijn_len B = 32 /\
    @sk_ofl_head SH = 0x542e8 /\ @sk_ofl_lock SK = 0x542e0 /\ @sk_threaded SK = 0x53eb8 + 1 /\
    empty = 0x33b20 /\ 0 < empty < 2 ^ 62 /\
    (forall a, ms_ctx B <= a < ms_ctx B + CTX_SIZE -> Mem.ro_addr (ms_segs B) (Z_to_bv 64 a) = false) /\
    (forall a, in_globals frame_G a -> in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) /\
       ~ (errno_addr B <= a < errno_addr B + 4)) /\
    (forall a, in_globals frame_RELRO a ->
       in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) /\
       ~ (errno_addr B <= a < errno_addr B + 4)) /\
    (forall pl fs K, @LIBK LS pl fs K = K (LL 0 fs [])) /\
    (forall n b, @lib_delta LS n b = b) /\
    (forall b n, @lib_room LS b n -> sb_live b <= 64 /\ 0 <= sb_bytes b <= 2 ^ 28 /\ sb_cap b = CAP_AG) /\
    (forall (rc : RunCeil) (fx : FPState), @FrameCF.frame_allocator rc fx B (API rc)).
