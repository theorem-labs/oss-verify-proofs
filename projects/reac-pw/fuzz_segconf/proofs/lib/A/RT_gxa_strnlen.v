(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/omx-clap-core/fuzz_preset/lib/A/PSbz_str.v, with its module paths and module names changed; 125 of its 195 lines of code are new or changed and 89 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: relocated from omx-clap-core/fuzz_manifest lib/A/FMgxa_bzcj.v (a working branch) to libreac/fuzz_boxreg.asan-ubsan: module paths changed; 0 address numerals relocated (port_addr_check 0767e70e074a predict mode, symbol + offset). *)
(* Modified by Theorem Labs, 2026-11: made from proofs/libreac/fuzz_boxreg/lib/B/Rt/FMgxa_bzcj.v, with its module paths changed; 83 of its 219 lines of code are new or changed and 59 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/plugin-hostd/fuzz_reply/lib/B/RT_gxa_calls.v, with its module paths and addresses changed; 8 of its 111 lines of code are new or changed and 116 lines of the source are left out. *)
(* Copied from proofs/omx-clap-core/fuzz_manifest/lib/A/RT_gxa_strnlen.v; relocated to plugin-hostd/fuzz_command.asan by the GXA address relocator (target fuzz_command.asan): module paths changed; 11 address numerals moved (address checker 0767e70e074a, predict mode, fm.asan -> fuzz_command.asan, symbol + offset; the relocator's table for this file); GXA symbol keys kept (0x21920). *)
(* GXA's interceptor call contract for strnlen (lib/CJ/RL/GXA/StrnlenCall.v:31 strnlen_stack_contract),
   discharged at the ASan instance A_img (RT_IImgA.v:107) on the pinned fuzz_segconf.asan.

   This file proves no new function.  It composes proofs that are already in the tree:
   - the shared ASan runtime proofs' Bz interceptor walk of ___interceptor_strnlen 0x43d50 (lib/A/Bz/A/I_strnlen.v istrnlen_spec, relocated
     here from fuzz_state), which calls REAL(strnlen) = musl strnlen 0x9ae88 (I_strnlenw.v:83 musl_strnlen_spec);
   - its two section hypotheses: rip_stmt (lib/A/Bz/A/R_isPoisoned.v rip_proof) and memchr_stmt
     (lib/A/FMmch.v mch_proof);
   - GXA's call-contract statement, which it takes as a Context in G_printf_core.v.
   What it adds is glue only:
   - the trampoline: GXA's call target `sym 0x21920` is __wrap_strnlen = __interceptor_trampoline_strnlen 0x43a10
     under A_img (RT_IImgA.v:74), and that is one instruction, a `j` to ___interceptor_strnlen 0x43d50 (strnlen_tramp_step);
   - the vocabulary: lib/A/FMgxa_bzcj.v's generic Bz <-> CJ bridge (bz_cj_evt, mem_inv_cj_bz / mem_inv_bz_cj,
     ms_cj_bz, mkR_cj_bz, seg_rom_cj_bz), shared with the memcpy and memset contracts.
   What a caller supplies: strn_ready (below) is exactly what istrnlen_spec asks beyond the contract's own
   premises; strn_ready_intro proves it from GXA's own ASan vocabulary (AsanFacts.v pf_rng / shadow_rw), the
   stack placement and ASan's runtime cells, the shadow half through FMgxa_bzcj.v's chk_ok_of_pf_rng.
   Numerals introduced here, each keyed on its fuzz_segconf.asan symbol + offset:
     0x43a10  __wrap_strnlen = __interceptor_trampoline_strnlen + 0  (the A_img row KV 0x21920 0x43a10)
     0x43d50  ___interceptor_strnlen + 0                             (the target of the j at 0x43a10; istrnlen_spec's entry pc) *)
(* Modified by Theorem Labs, 2026-10: relocated to omx-clap-core fuzz_manifest.asan; from proofs/plugin-hostd/fuzz_reply/lib/A/RT_gxa_calls.v, module path fuzz_reply -> fuzz_manifest, FRsl -> FMmch, renamed RT_gxa_calls.v -> RT_gxa_strnlen.v, its image-generic lemmas moved to lib/A/FMgxa_bzcj.v, and 2 fuzz_reply.asan address numerals re-imaged by symbol + offset: __interceptor_trampoline_strnlen 0x42190 -> 0x45134, ___interceptor_strnlen 0x424c4 -> 0x4547c (comments: musl memchr 0x963d0 -> 0x924a8, musl strnlen 0x96e48 -> 0x92f68). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: its line references point at the lines they name; the comments on the composition, the trampoline and strn_ready now give this image's, fuzz_segconf.asan's, addresses (__wrap_strnlen 0x43a10, whose one `j` goes to ___interceptor_strnlen 0x43d50, musl strnlen 0x9ae88, musl memchr 0x9a2f8) and name fuzz_segconf.asan as the pinned image, where they gave other images' addresses (0x45134 and 0x4547c, fuzz_command.asan's __wrap_strnlen and ___interceptor_strnlen; 0x92f68 and 0x924a8, fuzz_manifest.asan's musl strnlen and memchr), fuzz_manifest.asan's `j 415f8` listing line and fuzz_manifest.asan as the pinned image; the 2026-10 line above on the relocation to fuzz_manifest.asan is, word for word, a 2026-10 line of fuzz_command's lib/A/RT_gxa_strnlen.v, and its 0x45134 and 0x4547c are fuzz_command.asan's __interceptor_trampoline_strnlen and ___interceptor_strnlen, where fuzz_manifest's line (lib/A/RT_gxa_strnlen.v) gives fuzz_manifest.asan's 0x412cc and 0x415f8. *)
(* Modified by Theorem Labs, 2026-12: the library files that moved to the shared proof library are named by their full
   paths there; other line numbers in 4 comments; its first line is now the comment for machine-generated data. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib Require Import Tac ImageA SysStep.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Spec Require Import StrFun.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib Require Import StoreFast.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.A Require Import Shadow R_small R_m2s R_thread I_consts I_qck X_atexit IcptSpec D_kit I_ikit I_musl I_memchrw I_strnlenw I_strnlen.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Common.PropExec.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib.MState.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib.Exec.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib.Mem.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib.Frame.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.A.R_isPoisoned.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.FMmch.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.PropExec.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.MState.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.Exec.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.Mem.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.Frame.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.Reloc.RStep.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.StrnlenCall.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.AsanFacts.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.RT_IImgA.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.FMgxa_bzcj.
Import ListNotations.
Open Scope Z_scope.

Module BzP := OSSVerify.Common.A.Bz.Common.PropExec.
Module BzS := OSSVerify.Common.A.Bz.Lib.MState.
Module BzE := OSSVerify.Common.A.Bz.Lib.Exec.
Module BzM := OSSVerify.Common.A.Bz.Lib.Mem.
Module BzF := OSSVerify.Common.A.Bz.Lib.Frame.
Module BzRIP := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.A.R_isPoisoned.
Module FMM := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.FMmch.
Module CJP := OSSVerify.Common.CJ.Lib.PropExec.
Module CJS := OSSVerify.Common.CJ.Lib.MState.
Module CJE := OSSVerify.Common.CJ.Lib.Exec.
Module CJM := OSSVerify.Common.CJ.Lib.Mem.
Module CJF := OSSVerify.Common.CJ.Lib.Frame.
Module CJR := OSSVerify.Common.CJ.RL.Reloc.RStep.
Module GXS := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.StrnlenCall.
Module GXF := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.AsanFacts.
Module RTA := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.RT_IImgA.
Module BC := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.FMgxa_bzcj.

(* ---- the trampoline: one `j`, in the Bz tree's words ---- *)

(* __interceptor_trampoline_strnlen = __wrap_strnlen 0x43a10: a `j` to ___interceptor_strnlen 0x43d50 *)
Lemma strnlen_tramp_step : forall (Q : machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem),
  evt asegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (Z_to_bv 64 0x43d50) fc None m (seg_rom asegs)) ->
  evt asegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (Z_to_bv 64 0x43a10) fc None m (seg_rom asegs)).
Proof. intros until m. intros H. lstep. exact H. Qed.

(* GXA's call target, under A_img: the strnlen trampoline __wrap_strnlen (RT_IImgA.v:74) *)
Lemma A_sym_strnlen : @CJR.sym RTA.A_img 0x21920 = 0x43a10.
Proof. vm_compute. reflexivity. Qed.

(* ---- the contract ---- *)

(* What istrnlen_spec asks beyond what strnlen_stack_contract already gives, over the same memory m, with
   sp = bv_unsigned sp, s = bv_unsigned a0, n = bv_unsigned a1 and the walk's stack floor sp - STRN_DEPTH:
   - the stack window lies above ASan's high shadow and below 2^63;
   - the bytes the interceptor checks, [s, s + min (strnlen_res n buf + 1) n), end at or below 2^47;
   - those bytes pass the interceptor's range check (chk_ok: shadow says addressable, the quick check's two
     aligned shadow words are readable, the range is application memory of at most 2^40 bytes);
   - ASan's runtime cells: the mem-to-shadow cells (m2s_cells: the GOT words of
     __asan_shadow_memory_dynamic_address, kMidMemBeg, kMidMemEnd, kHighMemEnd and their values), the cells
     the strnlen interceptor reads (icells_sn: the GOT words of common_flags_dont_use and of the shadow
     address, the shadow offset 0x7fff8000, asan_inited = 1, the flag byte common_flags_dont_use+251 = 1), the
     cells the memchr interceptor reads under musl strnlen (icells_mc: REAL(memchr) = musl memchr 0x9a2f8
     among them), and REAL(strnlen) = musl strnlen 0x9ae88 (icells_sns).
   The checked length is GXA's pc_guard bound (G_printf_core_common.v:166-167): the caller there holds
   `pf_rng m S L` and `Z.min (strnlen_res N buf + 1) N <= L`, which is what strn_ready_intro takes. *)
Definition strn_ready (m : word -> option byte) (sp s n : Z) (buf : list byte) : Prop :=
  kHighShadowEnd < sp - GXS.STRN_DEPTH /\ sp < 2 ^ 63
  /\ s + Z.min (strnlen_res n buf + 1) n <= 2 ^ 47
  /\ chk_ok m s (Z.min (strnlen_res n buf + 1) n)
  /\ m2s_cells m /\ icells_sn m /\ icells_mc m /\ icells_sns m.

Theorem strnlen_stack_contract_A : @GXS.strnlen_stack_contract RTA.A_img strn_ready.
Proof.
  unfold GXS.strnlen_stack_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m buf
    S0 BUF OK MI SEPS ST (LOLO & SPH & SH & CS & M2S & IC & ICM & ICS).
  unfold GXS.STRN_DEPTH in *.
  rewrite A_sym_strnlen.
  apply BC.bz_cj_evt.
  pose proof (bv_unsigned_in_range 64 a1) as N0. change (bv_modulus 64) with (2 ^ 64) in N0.
  assert (LEN : 0 <= memchr_chk 0 (bv_unsigned a1) buf
                /\ memchr_chk 0 (bv_unsigned a1) buf = Z.min (strnlen_res (bv_unsigned a1) buf + 1) (bv_unsigned a1)).
  { unfold memchr_chk, strnlen_res. destruct (find_byte 0 (firstn (Z.to_nat (bv_unsigned a1)) buf)) as [i|] eqn:FB.
    - destruct (find_byte_Some _ _ _ FB) as (Hi & _). rewrite length_firstn in Hi. lia.
    - lia. }
  destruct LEN as (LEN0 & LENE).
  assert (BUFb : bytes_at asegs m (bv_unsigned a0) buf) by exact BUF.
  apply (BzE.evt_mono asegs (istrnlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
            (strnlen_res (bv_unsigned a1) buf) (bv_unsigned sp - 4384) m)).
  - rewrite BC.ms_cj_bz, BC.mkR_cj_bz, BC.seg_rom_cj_bz.
    apply strnlen_tramp_step.
    assert (EA0 : a0 = Z_to_bv 64 (bv_unsigned a0)) by (symmetry; apply Z_to_bv_bv_unsigned).
    assert (EA1 : a1 = Z_to_bv 64 (bv_unsigned a1)) by (symmetry; apply Z_to_bv_bv_unsigned).
    assert (STb : stk asegs m (bv_unsigned sp - 4384) (bv_unsigned sp)) by exact ST.
    assert (OKb : strnlen_ok (bv_unsigned a0) (bv_unsigned a1) buf) by exact OK.
    assert (CSb : chk_ok m (bv_unsigned a0) (strnlen_chk (bv_unsigned a1) buf))
      by (unfold strnlen_chk; rewrite LENE; exact CS).
    exact (istrnlen_spec BzRIP.rip_proof FMM.mch_proof
             ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             (bv_unsigned a0) (bv_unsigned a1) buf (bv_unsigned sp - 4384)
             EA0 EA1 STb ltac:(lia) LOLO SPH ltac:(lia) ltac:(lia) ltac:(unfold strnlen_chk; lia)
             BUFb OKb SEPS CSb M2S IC ICM ICS (BC.mem_inv_cj_bz m MI)).
  - intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST').
    assert (BUF' : bytes_at asegs m' (bv_unsigned a0) buf).
    { apply (BzF.bytes_at_transport asegs [(bv_unsigned sp - 4384, bv_unsigned sp)] m m' (bv_unsigned a0) buf BUFb MU).
      cbn [BzF.disjoint_from]. split; [lia | exact I]. }
    unfold GXS.strnlen_stack_post.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
    split; [exact E|]. split; [exact MU|]. split; [exact WM|].
    split; [exact (BC.mem_inv_bz_cj m' MI')|]. split; [exact ST'| exact BUF'].
Qed.

(* ---- what a caller supplies: strn_ready from GXA's own ASan vocabulary ---- *)

(* strn_ready from what GXA's printf_core caller holds at a strnlen call (pc_guard, G_printf_core_common.v:166-167:
   the stack placement, `pf_rng m S L` with `Z.min (strnlen_res N buf + 1) N <= L`), a readable shadow and
   ASan's runtime cells.  pc_guard states pf_rng at the entry memory; GXA's pf_rng_kept and munch_meta
   (AsanFacts.v:130, 144) carry it to the call's memory. *)
Lemma strn_ready_intro : forall (m : word -> option byte) sp S N L buf,
  kHighShadowEnd < sp - GXS.STRN_DEPTH -> sp < 2 ^ 63 ->
  @GXF.pf_rng RTA.A_img m S L -> @GXF.shadow_rw RTA.A_img m -> Z.min (strnlen_res N buf + 1) N <= L ->
  m2s_cells m -> icells_sn m -> icells_mc m -> icells_sns m ->
  strn_ready m sp S N buf.
Proof.
  intros m sp S N L buf H1 H2 PR SRW HL C1 C2 C3 C4.
  split; [exact H1|]. split; [exact H2|]. split.
  - destruct PR as (_ & (_ & _ & Hpn & _) & _). unfold GXF.APPMEM_END in Hpn. lia.
  - split; [exact (BC.chk_ok_of_pf_rng m S L _ PR SRW HL)|].
    exact (conj C1 (conj C2 (conj C3 C4))).
Qed.
