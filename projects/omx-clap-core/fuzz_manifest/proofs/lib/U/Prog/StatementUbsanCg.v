(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: module names: Contract and 6 other modules in place of removed files with the same code; Reusable.YK11 and 5 other modules in place of removed files that only loaded them. *)
(* Modified by Theorem Labs, 2026-12: its Require sentences are grouped by folder. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.Reusable Require Import YK11 YM05 YO0d YO0f YO09 YP09 YL0g YL0i
  YL01 YI14 YI16.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib Require Import Contract SlotAgree.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.U Require Import FrameAPI Img0.
From OSSVerify.Proofs.omx_clap_core.fuzz_manifest.lib.U.Prog Require Import Ledger StatementUbsan.
Import ListNotations.
Local Open Scope Z_scope.

(* The cut-free (agreement) slot statement of fuzz_manifest's ubsan build: the twin of StatementUbsan.slot_fill with
   lib_contract_cg (SlotAgree.v) in place of lib_contract_g, for an agreement frame. frame_facts_cg is
   StatementUbsan.frame_facts with the agreement room (128 <= sb_cap b <= CAP_AG) in place of sb_cap b = CAPMAX in
   its lib_room conjunct; the slot also takes the cut-free allocator contracts and the source limit (LIMLAW: 2^34 <= vm_limit). *)
Definition frame_facts_cg (B : malloc_syms) (API : forall rc : RunCeil, AllocAPI B) (LS : lib_shape)
    (SH : sink_head) (SK : sink_syms) (ra empty : Z) : Prop :=
    ms_segs B = rsegs /\ ra mod 2 = 0 /\
    ms_malloc B = 0x14f8c /\ ms_free B = 0x14e4c /\ ms_realloc B = None /\ ms_calloc B = None /\
    (forall rc : RunCeil, errno_addr B + 4 <= @alloc_ceiling rc) /\
    ms_guard B = 0x4f978 /\ ms_got_guard B = 0x1e368 /\
    ms_ctx B = 0x4fa10 /\ ms_lock B = 0x4fa08 /\ ms_libc B = 0x4f998 /\ ms_size_classes B = 0x10508 /\
    ms_small_cnt B = 0x10568 /\ ms_med_cnt B = 0x10583 /\ ms_debruijn B = 0x104e8 /\ ms_tp B = 0x2f708 /\
    ms_errno_off B = -164 /\ ms_replaced B = None /\ ms_vmlock B = None /\ ms_debruijn_len B = 32 /\
    @sk_ofl_head SH = 0x4fdc8 /\ @sk_ofl_lock SK = 0x4fdc0 /\ @sk_threaded SK = 0x4f998 + 1 /\
    empty = 0x2f600 /\ 0 < empty < 2 ^ 62 /\
    (forall a, ms_ctx B <= a < ms_ctx B + CTX_SIZE -> Mem.ro_addr (ms_segs B) (Z_to_bv 64 a) = false) /\
    (forall a, in_globals frame_G a -> in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) /\
       ~ (errno_addr B <= a < errno_addr B + 4)) /\
    (forall a, in_globals frame_RELRO a ->
       in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) /\
       ~ (errno_addr B <= a < errno_addr B + 4)) /\
    (forall pl fs K, @LIBK LS pl fs K = K (LL 0 fs [])) /\
    (forall n b, @lib_delta LS n b = b) /\
    (forall b n, @lib_room LS b n -> sb_live b <= 64 /\ 0 <= sb_bytes b <= 2 ^ 28 /\ 128 <= sb_cap b <= CAP_AG) /\
    (forall (rc : RunCeil) (fx : FPState), @frame_allocator rc fx B (API rc)).

Definition slot_fill_cg : Prop :=
  forall (B : malloc_syms) (API : forall rc : RunCeil, AllocAPI B)
         (LS : lib_shape) (SH : sink_head) (SK : sink_syms) (ra empty : Z),
    frame_facts_cg B API LS SH SK ra empty ->
    (forall (rc : RunCeil) (fx : FPState), @malloc_contract_cf fx rc B (API rc)) ->
    (forall (rc : RunCeil) (fx : FPState), @free_contract_cf fx rc B (API rc)) ->
    (forall (rc : RunCeil) L A mem md, aa_MR (API rc) L A mem md -> 2 ^ 34 <= vm_limit (m_vmmaps md)) ->
    forall (rc : RunCeil) (fx : FPState) (j : nat), (j < 4)%nat ->
      @lib_contract_cg fx rc LS B (API rc) SH SK manifest_G frame_RELRO (omx_GI B) j ENTRY ra empty SLOT_STACK.
