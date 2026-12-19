(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/jsoncons/fuzz_msgpack_encoder/lib/CJ/Ref/Mh_0118.v, with its module paths, module names and addresses changed; 1147 of its 1229 lines of code are new or changed and 2359 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/plugin-hostd/fuzz_reply/lib/Prog/drain_b_seg.v, with its module paths, module names and numbers changed; 578 of its 664 lines of code are new or changed and 1143 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/plugin-hostd/fuzz_reply/lib/U/Prog/relay_finish_seg.v, with its module paths and module names changed; 360 of its 432 lines of code are new or changed and 592 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/plugin-hostd/fuzz_command/lib/U/Prog/CF/RecKindB.v, with its module paths and module names changed; 186 of its 219 lines of code are new or changed and 399 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: relocated from plugin-hostd/fuzz_reply (a working branch) to libreac/fuzz_boxreg.asan by symbol + offset pairing (port_addr_check 5033540ba83b predict mode; boxreg's interceptor and runtime code is instruction-for-instruction fuzz_reply's modulo numerals): 4 address numeral(s) rewritten, module paths changed; GXA sym KEYS (the donor key space, `sym RTA.A_img 0x...`) kept unrelocated. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/libreac/fuzz_boxreg/lib/A/RT_gxa_calls.v, with its module paths and addresses changed; 11 of its 111 lines of code are new or changed and 119 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-10: moved from image B (fuzz_preset.asan-ubsan f8f98a95), to the #102 pin B' (fuzz_preset.asan-ubsan d663f82d, unstripped c90d4fa5): 15 address numerals by the frozen alreloc (sha256 c4338d099cfb8025, same-unit move, --assume-source), each by symbol + offset in both images, or for a .rodata string by its unique content in both; GXA keys and history lines kept (report and decisions: the relocation record, the internal file resolve-B-why.tsv). *)
(* Modified by Theorem Labs, 2026-10: relocated onto omx-clap-core/fuzz_preset.asan-ubsan (image B, f8f98a95) from proofs/omx-clap-core/fuzz_manifest/lib/A/RT_gxa_strnlen.v: module paths (lib/A/RT_gxa_strnlen.v -> lib/AU/PSnpL3/RT_gxa_strnlen.v; lib/A/{Spec,Strw,Ox} -> preset's own lib/... (byte-identical modulo module paths, reused); lib/A/RT_IImgA (A_img / A_img_vsn) -> lib/CJ/RL/I/IImgB (N_img_asan / N_img_vsn)) and the address numerals by alreloc (sha256 c4338d099cfb8025, --build asan-ubsan --from-build asan), each by symbol + offset in both images (per-numeral report: the relocation record, B-run). *)
(* GXA's interceptor call contract for strnlen (lib/CJ/RL/GXA/StrnlenCall.v:30 strnlen_stack_contract),
   discharged at the ASan instance A_img (RT_IImgA.v:102) on the pinned fuzz_manifest.asan.

   This file proves no new function.  It composes proofs that are already in the tree:
   - the ASan runtime proofs' Bz interceptor walk of ___interceptor_strnlen 0x43128 (lib/A/Bz/A/I_strnlen.v istrnlen_spec, relocated
     here from fuzz_state), which calls REAL(strnlen) = musl strnlen 0x9c390 (I_strnlenw.v:81 musl_strnlen_spec);
   - its two section hypotheses: rip_stmt (lib/A/Bz/A/R_isPoisoned.v rip_proof) and memchr_stmt
     (lib/A/FMmch.v mch_proof);
   - GXA's call-contract statement, which it takes as a Context in G_printf_core.v.
   What it adds is glue only:
   - the trampoline: GXA's call target `sym 0x21920` is __wrap_strnlen = __interceptor_trampoline_strnlen 0x42e08
     under A_img (RT_IImgA.v:69), and that is one instruction, `j 43128 <___interceptor_strnlen>` (32c0006f);
   - the vocabulary: lib/A/FMgxa_bzcj.v's generic Bz <-> CJ bridge (bz_cj_evt, mem_inv_cj_bz / mem_inv_bz_cj,
     ms_cj_bz, mkR_cj_bz, seg_rom_cj_bz), shared with the memcpy and memset contracts.
   What a caller supplies: strn_ready (below) is exactly what istrnlen_spec asks beyond the contract's own
   premises; strn_ready_intro proves it from GXA's own ASan vocabulary (AsanFacts.v pf_rng / shadow_rw), the
   stack placement and ASan's runtime cells, the shadow half through FMgxa_bzcj.v's chk_ok_of_pf_rng.
   Numerals introduced here, each keyed on its fuzz_manifest.asan symbol + offset:
     0x42e08  __wrap_strnlen = __interceptor_trampoline_strnlen + 0  (the A_img row KV 0x21920 0x42e08)
     0x43128  ___interceptor_strnlen + 0                             (the target of the j at 0x42e08; istrnlen_spec's entry pc) *)
(* Modified by Theorem Labs, 2026-10: relocated to omx-clap-core fuzz_manifest.asan; from proofs/plugin-hostd/fuzz_reply/lib/A/RT_gxa_calls.v, module path fuzz_reply -> fuzz_manifest, FRsl -> FMmch, renamed RT_gxa_calls.v -> RT_gxa_strnlen.v, its image-generic lemmas moved to lib/A/FMgxa_bzcj.v, and 2 fuzz_reply.asan address numerals re-imaged by symbol + offset: __interceptor_trampoline_strnlen 0x42190 -> 0x42d0c, ___interceptor_strnlen 0x424c4 -> 0x4302c (comments: musl memchr 0x963d0 -> 0x9b518, musl strnlen 0x96e48 -> 0x9bea0). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require Import A.PSnpBz.Lib.Tac AU.PSnpBz.Lib.ImageA A.PSnpBz.Lib.SysStep.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require Import A.PSnpBz.Spec.StrFun.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require Import A.PSnpBz.Lib.StoreFast.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require Import A.PSnpBz.P.Str_tac A.PSnpBz.P.Startup_glue.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib Require Import A.PSnpBz.A.Shadow AU.PSnpBz.A.R_small AU.PSnpBz.A.R_m2s AU.PSnpBz.A.R_thread AU.PSnpBz.A.I_consts AU.PSnpBz.A.I_qck AU.PSnpBz.A.X_atexit A.PSnpBz.A.IcptSpec AU.PSnpBz.A.D_kit AU.PSnpBz.A.I_ikit AU.PSnpBz.A.I_musl AU.PSnpBz.A.I_memchrw AU.PSnpBz.A.I_strnlenw AU.PSnpBz.A.I_strnlen.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Common.PropExec.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Lib.MState.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Lib.Exec.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Lib.Mem.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Lib.Frame.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU.PSnpBz.A.R_isPoisoned.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU.PSnpL3.FMmch.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.PropExec.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.MState.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.Exec.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.Mem.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.Frame.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.RL.Reloc.RStep.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.RL.GXA.StrnlenCall.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.RL.GXA.AsanFacts.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.RL.I.IImgB.
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU.PSnpL3.FMgxa_bzcj.
Import ListNotations.
Open Scope Z_scope.

Module BzP := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Common.PropExec.
Module BzS := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Lib.MState.
Module BzE := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Lib.Exec.
Module BzM := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Lib.Mem.
Module BzF := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.A.PSnpBz.Lib.Frame.
Module BzRIP := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU.PSnpBz.A.R_isPoisoned.
Module FMM := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU.PSnpL3.FMmch.
Module CJP := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.PropExec.
Module CJS := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.MState.
Module CJE := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.Exec.
Module CJM := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.Mem.
Module CJF := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.Lib.Frame.
Module CJR := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.RL.Reloc.RStep.
Module GXS := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.RL.GXA.StrnlenCall.
Module GXF := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.RL.GXA.AsanFacts.
Module RTA := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.CJ.RL.I.IImgB.
Module BC := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU.PSnpL3.FMgxa_bzcj.

(* ---- the trampoline: one `j`, in the Bz tree's words ---- *)

(* __interceptor_trampoline_strnlen = __wrap_strnlen 0x42e08: `j 43128 <___interceptor_strnlen>` (32c0006f) *)
Lemma strnlen_tramp_step : forall (Q : machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem),
  evt asegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (Z_to_bv 64 0x43128) fc None m (seg_rom asegs)) ->
  evt asegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (Z_to_bv 64 0x42e08) fc None m (seg_rom asegs)).
Proof. intros until m. intros H. lstep. exact H. Qed.

(* GXA's call target, under A_img: the strnlen trampoline __wrap_strnlen (RT_IImgA.v:69) *)
Lemma A_sym_strnlen : @CJR.sym RTA.N_img_asan 0x21920 = 0x42e08.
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
     cells the memchr interceptor reads under musl strnlen (icells_mc: REAL(memchr) = musl memchr 0x9ba08
     among them), and REAL(strnlen) = musl strnlen 0x9c390 (icells_sns).
   The checked length is GXA's pc_guard bound (G_printf_core_common.v:157-158): the caller there holds
   `pf_rng m S L` and `Z.min (strnlen_res N buf + 1) N <= L`, which is what strn_ready_intro takes. *)
Definition strn_ready (m : word -> option byte) (sp s n : Z) (buf : list byte) : Prop :=
  kHighShadowEnd < sp - GXS.STRN_DEPTH /\ sp < 2 ^ 63
  /\ s + Z.min (strnlen_res n buf + 1) n <= 2 ^ 47
  /\ chk_ok m s (Z.min (strnlen_res n buf + 1) n)
  /\ m2s_cells m /\ icells_sn m /\ icells_mc m /\ icells_sns m.

Theorem strnlen_stack_contract_A : @GXS.strnlen_stack_contract RTA.N_img_asan strn_ready.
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

(* strn_ready from what GXA's printf_core caller holds at a strnlen call (pc_guard, G_printf_core_common.v:157-158:
   the stack placement, `pf_rng m S L` with `Z.min (strnlen_res N buf + 1) N <= L`), a readable shadow and
   ASan's runtime cells.  pc_guard states pf_rng at the entry memory; GXA's pf_rng_kept and munch_meta
   (AsanFacts.v:128, 142) carry it to the call's memory. *)
Lemma strn_ready_intro : forall (m : word -> option byte) sp S N L buf,
  kHighShadowEnd < sp - GXS.STRN_DEPTH -> sp < 2 ^ 63 ->
  @GXF.pf_rng RTA.N_img_asan m S L -> @GXF.shadow_rw RTA.N_img_asan m -> Z.min (strnlen_res N buf + 1) N <= L ->
  m2s_cells m -> icells_sn m -> icells_mc m -> icells_sns m ->
  strn_ready m sp S N buf.
Proof.
  intros m sp S N L buf H1 H2 PR SRW HL C1 C2 C3 C4.
  split; [exact H1|]. split; [exact H2|]. split.
  - destruct PR as (_ & (_ & _ & Hpn & _) & _). unfold GXF.APPMEM_END in Hpn. lia.
  - split; [exact (BC.chk_ok_of_pf_rng m S L _ PR SRW HL)|].
    exact (conj C1 (conj C2 (conj C3 C4))).
Qed.
