(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Copied from proofs/omx-clap-core/fuzz_manifest/lib/A/FMgxa_mem.v; relocated to plugin-hostd/fuzz_command.asan by the GXA address relocator (target fuzz_command.asan): module paths changed; 5 address numerals moved (address checker 0767e70e074a, predict mode, fm.asan -> fuzz_command.asan, symbol + offset; the relocator's table for this file); GXA symbol keys kept (0x21334, 0x21738). *)
(* Modified by Theorem Labs, 2026-10: relocated from lib/A/<same path> to fuzz_command.asan-ubsan by the image-B address relocator (the A-to-B address map, keyed by the image maps' symbol names and by code; GXA symbol keys kept), whose check table lists every changed numeral *)
(* GXA's interceptor call contracts for memcpy and memset (lib/CJ/RL/GXA/CopyCall.v:31-43 memcpy_stack_contract,
   SetCall.v:30-39 memset_stack_contract), discharged at the ASan instance A_img (RT_IImgA.v:107) on the pinned
   fuzz_segconf.asan-ubsan, and memset also at A_img_vsn (RT_IImgA.v:118), which RT_gxa_inst.v:113 consumes.  The twin of
   RT_gxa_strnlen.v (strnlen); names, predicates and file shape follow proofs/plugin-hostd/fuzz_reply/lib/A/RT_gxa_calls_mem.v.
   The first two lines are the header of plugin-hostd/fuzz_command's lib/B/FMgxa_mem.v, which this file copies: its code is that file's with this unit's module paths and three address numerals moved to fuzz_segconf.asan-ubsan's (0x57678 -> 0x55968, 0x57674 -> 0x55964 twice).
   The two contract proofs are adapted from the same composition, already Qed at fuzz_manifest.asan under other image
   instances, in proofs/omx-clap-core/fuzz_manifest/lib:
     memcpy_stack_contract_A  adapted from  lib/A/Prog/vfprintf_snf_closed.v:180-236 memcpy_bridge_R
                                             (@CopyCall.memcpy_stack_contract VSF.N_img_vf copy_okR)
     memset_stack_contract_A  adapted from  lib/A/Prog/vsnprintf_F.v:53-103 memset_bridge_P
                                             (@SetCall.memset_stack_contract InstAsanA.N_img_asan set_okP)
   Adapted to A_img, to copy_ready / set_ready (their guards copy_okR / set_okP less 0 <= D, 0 <= S, 0 <= N and the
   Bz mem_inv, which the contracts supply), to FMgxa_bzcj.v's bridge in place of evt_to_cj (fuzz_manifest's
   AsanCallFacts.v) and CJBridge.v's mem_inv_to_cj, and to this file's rw_cb_cj_bz / rw_cb_bz_cj in place of
   BzCallBridge.v's rw_cb_to_bz / rw_cb_of_bz.  CJBridge.v and BzCallBridge.v are not Required (both Require
   MemNorm.v, and BzCallBridge.v Requires AsanRT.v too; this file's Require closure has neither).
   This file proves no new function.  It composes walks that are already in the tree, at fuzz_segconf.asan-ubsan's own
   addresses (the shared ASan runtime proofs' Bz tree; nothing is relocated):
   - memcpy: the Bz walk of the memcpy interceptor 0x56338 (lib/B/Bz/A/I_memcpy.v imemcpy_spec, over I_memcpyw.v /
     I_memcpyw2.v), with its two Section hypotheses rip_stmt (R_isPoisoned.v rip_proof) and memcpy_stmt (musl
     memcpy 0x9aba0: RT_mem_bz.v mc_proof, from the libc walks lib/B/Prog/RtG_memcpy.v and RtG_memcpy_same.v).
     I_amemcpy.v (amemcpy_spec, the walk entered at 0x5596c) is Required for memcpy_stmt, which it states and
     imemcpy_spec takes; amemcpy_spec is not used for this contract (lib/B/Prog/asan_memcpy.v applies it).
   - memset: the Bz walk of the memset interceptor 0x56048 (lib/B/Bz/A/I_imemset.v imemset_spec, over I_memsetw.v),
     with rip_stmt and memset_callZ_stmt (musl memset 0x9afd4: RT_mem_bz.v ms_callZ_proof, from lib/B/Prog/RtG_memset.v).
   - the trampolines: lib/B/Bz/A/I_tramp.v tramp_memcpy (__wrap_memcpy 0x55968, one `j` to 0x56338) and
     tramp_memset (__wrap_memset 0x55964, one `j` to 0x56048).
   - the CJ / Bz vocabulary bridge lib/B/FMgxa_bzcj.v (bz_cj_evt, mem_inv_cj_bz, mem_inv_bz_cj, chk_ok_of_pf_rng).
   What it adds is glue only: GXA's call targets under A_img (`sym 0x21334` = 0x55968, `sym 0x21738` = 0x55964,
   RT_IImgA.v:72-73; A_img_vsn has the same 0x21738 row), the CB-cell conversion between the two trees (an Inductive
   in each; stk, bytes_at, munch and wmono are the same terms in both and cross by `exact`), and the two ready
   predicates.
   The ready predicates are exactly what the interceptor walks ask beyond the contracts' own premises, with the
   walk's stack floor lo := sp - DEPTH.  GXA's depths equal the walks', with no slack: the memcpy interceptor's
   frame is 2160 bytes (I_memcpy.v: its callees run at sp - 2160) and region_is_poisoned below it takes 80
   (I_consts.v rip_stmt), 2240 = COPY_DEPTH; the memset interceptor's frame is 64 + 2080 = 2144 (I_imemset.v
   carve_frame) plus 80, 2224 = SET_DEPTH.
   - copy_ready m sp d s n: the stack window lies above ASan's high shadow and below 2^63; both ranges end at or
     below 2^47; the destination is off the walk's stack window (the source is already, by the contract); both
     ranges pass the interceptor's range check (chk_ok); ASan's mem-to-shadow cells (m2s_cells) and the cells the
     memcpy interceptor reads (icells: the GOT words 0xa3210 / 0xa3d78 of the shadow cell and of the flag byte
     0xad499, the flag byte = 1, the shadow offset 0x7fff8000, and REAL(memcpy) = musl memcpy 0x9aba0 at 0xa50a0).
   - set_ready m sp d n: when 0 <= n, the same for the one destination range, with icells_ms (REAL(memset) = musl
     memset 0x9afd4 at 0xa50a8).  The length premise is there because GXA's pc_guard (G_printf_core_common.v:158-165)
     asks set_ready at every D + N + 8 <= q with N unbounded below, where sp < 2^63 cannot follow; the contracts
     apply set_ready only to bv_unsigned lengths, which are non-negative.
   copy_ready_intro / set_ready_intro prove them from GXA's own ASan vocabulary (AsanFacts.v pf_rng / shadow_rw),
   the stack placement and ASan's runtime cells, as RT_gxa_strnlen.v's strn_ready_intro does.
   Numerals introduced here, each keyed on its fuzz_segconf.asan-ubsan symbol + offset:
     0x55968  __wrap_memcpy + 0  (the A_img row KV 0x21334 0x55968; I_tramp.v tramp_memcpy's source pc)
     0x55964  __wrap_memset + 0  (the A_img row KV 0x21738 0x55964; I_tramp.v tramp_memset's source pc) *)
(* Modified by Theorem Labs, 2026-10: set_ready asked only when 0 <= n (GXA's pc_guard, G_printf_core_common.v:157, bounds sp only through D + N with N unbounded below, so set_ready's sp < 2 ^ 63 made it unsatisfiable); memset_stack_contract_A and set_ready_intro re-proved for it. *)
(* Modified by Theorem Labs, 2026-12: the library files that moved to the shared proof library are named by their full
   paths there; other line numbers in 4 comments; its first line is now the comment for machine-generated data. *)
(* Modified by Theorem Labs, 2026-12: 2 line numbers in comments corrected. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib Require Import A.Bz.Lib.Tac B.Bz.Lib.ImageA A.Bz.Lib.SysStep.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib Require Import A.Bz.Spec.StrFun.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib Require Import A.Bz.Lib.StoreFast.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib Require Import A.Bz.P.Str_tac A.Bz.P.Startup_glue.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib Require Import A.Bz.A.Shadow B.Bz.A.R_small B.Bz.A.R_m2s B.Bz.A.R_thread B.Bz.A.I_consts B.Bz.A.I_qck B.Bz.A.X_atexit B.Bz.A.D_kit B.Bz.A.I_tramp B.Bz.A.I_memcpyw B.Bz.A.I_memcpyw2 B.Bz.A.I_amemcpy B.Bz.A.I_memcpy B.Bz.A.I_memsetw B.Bz.A.F_memset B.Bz.A.I_imemset.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib.Exec.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib.Mem.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib.Frame.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib.Cells.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.A.Bz.Lib.Step.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.Bz.A.R_isPoisoned.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.MState.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.Mem.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.Frame.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.Cells.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.Lib.Step.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.Reloc.RStep.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.CopyCall.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.SetCall.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.AsanFacts.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.RT_IImgA.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.FMgxa_bzcj.
Require OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.RT_mem_bz.
Import ListNotations.
Open Scope Z_scope.

Module BzE := OSSVerify.Common.A.Bz.Lib.Exec.
Module BzM := OSSVerify.Common.A.Bz.Lib.Mem.
Module BzF := OSSVerify.Common.A.Bz.Lib.Frame.
Module BzCl := OSSVerify.Common.A.Bz.Lib.Cells.
Module BzSt := OSSVerify.Common.A.Bz.Lib.Step.
Module BzRIP := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.Bz.A.R_isPoisoned.
Module CJS := OSSVerify.Common.CJ.Lib.MState.
Module CJM := OSSVerify.Common.CJ.Lib.Mem.
Module CJF := OSSVerify.Common.CJ.Lib.Frame.
Module CJCl := OSSVerify.Common.CJ.Lib.Cells.
Module CJSt := OSSVerify.Common.CJ.Lib.Step.
Module CJR := OSSVerify.Common.CJ.RL.Reloc.RStep.
Module GXC := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.CopyCall.
Module GXM := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.SetCall.
Module GXF := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.CJ.RL.GXA.AsanFacts.
Module RTA := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.RT_IImgA.
Module BC := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.FMgxa_bzcj.
Module RMB := OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.RT_mem_bz.

(* ---- GXA's call targets: the trampolines (RT_IImgA.v:72-73) ---- *)

(* __wrap_memcpy 0x55968: `j` to the memcpy interceptor 0x56338 (I_tramp.v tramp_memcpy) *)
Lemma A_sym_memcpy : @CJR.sym RTA.A_img 0x21334 = 0x55968.
Proof. vm_compute. reflexivity. Qed.

(* __wrap_memset 0x55964: `j` to the memset interceptor 0x56048 (I_tramp.v tramp_memset) *)
Lemma A_sym_memset : @CJR.sym RTA.A_img 0x21738 = 0x55964.
Proof. vm_compute. reflexivity. Qed.

(* musl vsnprintf's instance has the same memset row *)
Lemma A_sym_vsn_memset : @CJR.sym RTA.A_img_vsn 0x21738 = 0x55964.
Proof. vm_compute. reflexivity. Qed.

(* Both instances' segments are fuzz_segconf.asan-ubsan's loaded segments (RT_IImgA.v:107, :118), the Bz tree's asegs.
   Each is stated against asegs on purpose: `change (img_segs A_img_vsn) with (img_segs A_img)` did not finish in
   300 s (measured), the unifier comparing the two records' sym fields, tsym over two different tables. *)
Lemma A_segs : @CJR.img_segs RTA.A_img = asegs.
Proof. reflexivity. Qed.

Lemma A_vsn_segs : @CJR.img_segs RTA.A_img_vsn = asegs.
Proof. reflexivity. Qed.

(* ---- the CB cell, an Inductive in each tree ---- *)

Lemma rw_cb_cj_bz : forall m a k bs,
  @CJSt.rw_cells (@CJR.img_segs RTA.A_img) m a [CJCl.CB k bs] -> BzSt.rw_cells asegs m a [BzCl.CB k bs].
Proof. intros m a k bs [[Hwf Hb] Hw]. split; [split|]; [exact Hwf | exact Hb | exact Hw]. Qed.

Lemma rw_cb_bz_cj : forall m a k bs,
  BzSt.rw_cells asegs m a [BzCl.CB k bs] -> @CJSt.rw_cells (@CJR.img_segs RTA.A_img) m a [CJCl.CB k bs].
Proof. intros m a k bs [[Hwf Hb] Hw]. split; [split|]; [exact Hwf | exact Hb | exact Hw]. Qed.

(* ---- memcpy ---- *)

Definition copy_ready (m : word -> option byte) (sp d s n : Z) : Prop :=
  kHighShadowEnd < sp - GXC.COPY_DEPTH /\ sp < 2 ^ 63
  /\ d + n <= 2 ^ 47 /\ s + n <= 2 ^ 47
  /\ (n = 0 \/ d + n <= sp - GXC.COPY_DEPTH \/ sp <= d)
  /\ chk_ok m s n /\ chk_ok m d n
  /\ m2s_cells m /\ icells m.

(* adapted from omx-clap-core/fuzz_manifest's lib/A/Prog/vfprintf_snf_closed.v:180-236 memcpy_bridge_R *)
Theorem memcpy_stack_contract_A : @GXC.memcpy_stack_contract RTA.A_img copy_ready.
Proof.
  unfold GXC.memcpy_stack_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m src junk SRC LEN DST OV SSEP MI ST G.
  destruct G as (HS & QT & DN & SN & SEP & CS & CD & M2S & IC).
  pose proof (bv_unsigned_in_range 64 a0) as R0. pose proof (bv_unsigned_in_range 64 a1) as R1.
  pose proof (bv_unsigned_in_range 64 a2) as R2. unfold bv_modulus in R0, R1, R2.
  change (2 ^ Z.of_N 64) with (2 ^ 64) in R0, R1, R2.
  assert (EN : Z.of_nat (length src) = bv_unsigned a2) by (rewrite LEN; apply Z2Nat.id; lia).
  rewrite A_sym_memcpy.
  apply BC.bz_cj_evt.
  apply (BzE.evt_mono asegs (imemcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
            (bv_unsigned a0) (bv_unsigned a1) src (bv_unsigned sp - GXC.COPY_DEPTH) m)).
  { rewrite BC.ms_cj_bz, BC.mkR_cj_bz, BC.seg_rom_cj_bz.
    apply tramp_memcpy.
    apply (imemcpy_spec BzRIP.rip_proof RMB.mc_proof
             ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m (bv_unsigned a0) (bv_unsigned a1) src junk (bv_unsigned sp - GXC.COPY_DEPTH));
      rewrite ?EN.
    - symmetry. apply Z_to_bv_bv_unsigned.
    - symmetry. apply Z_to_bv_bv_unsigned.
    - symmetry. apply Z_to_bv_bv_unsigned.
    - exact ST.
    - unfold GXC.COPY_DEPTH. lia.
    - exact HS.
    - exact QT.
    - lia.
    - lia.
    - exact DN.
    - exact SN.
    - lia.
    - unfold GXC.COPY_DEPTH in SSEP. right. exact SSEP.
    - unfold GXC.COPY_DEPTH in SEP. exact SEP.
    - exact SRC.
    - rewrite LEN. exact (rw_cb_cj_bz m _ _ _ DST).
    - exact CS.
    - exact CD.
    - exact M2S.
    - exact IC.
    - exact (BC.mem_inv_cj_bz m MI). }
  intros ms' HQ.
  destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                  E & MU & WM & MI' & ST' & RW & B).
  rewrite EN in MU. rewrite LEN in RW.
  unfold GXC.memcpy_stack_post.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [rewrite E, Z_to_bv_bv_unsigned; reflexivity|].
  split; [exact MU|].
  split; [exact WM|].
  split; [exact (BC.mem_inv_bz_cj m' MI')|].
  split; [exact ST'|].
  split; [exact (rw_cb_bz_cj m' _ _ _ RW) | exact B].
Qed.

(* copy_ready from what GXA's caller holds at a memcpy call (sn_write_ready, CopyCall.v:48-53: the stack placement,
   the destination inside the caller's buffer and the source inside a range GXA calls addressable), a readable
   shadow and ASan's runtime cells. *)
Lemma copy_ready_intro : forall (m : word -> option byte) sp d s n Ld Ls,
  kHighShadowEnd < sp - GXC.COPY_DEPTH -> sp < 2 ^ 63 -> 0 <= n ->
  (n = 0 \/ d + n <= sp - GXC.COPY_DEPTH \/ sp <= d) ->
  @GXF.pf_rng RTA.A_img m d Ld -> @GXF.pf_rng RTA.A_img m s Ls -> @GXF.shadow_rw RTA.A_img m ->
  n <= Ld -> n <= Ls ->
  m2s_cells m -> icells m ->
  copy_ready m sp d s n.
Proof.
  intros m sp d s n Ld Ls H1 H2 N0 SEPD PD PS SRW HD HS C1 C2.
  split; [exact H1|]. split; [exact H2|].
  split; [destruct PD as (_ & (_ & _ & Hpn & _) & _); unfold GXF.APPMEM_END in Hpn; lia|].
  split; [destruct PS as (_ & (_ & _ & Hpn & _) & _); unfold GXF.APPMEM_END in Hpn; lia|].
  split; [exact SEPD|].
  split; [exact (BC.chk_ok_of_pf_rng m s Ls n PS SRW HS)|].
  split; [exact (BC.chk_ok_of_pf_rng m d Ld n PD SRW HD)|].
  exact (conj C1 C2).
Qed.

(* ---- memset ---- *)

Definition set_ready (m : word -> option byte) (sp d n : Z) : Prop :=
  0 <= n ->
  kHighShadowEnd < sp - GXM.SET_DEPTH /\ sp < 2 ^ 63
  /\ d + n <= 2 ^ 47
  /\ (n = 0 \/ d + n <= sp - GXM.SET_DEPTH \/ sp <= d)
  /\ chk_ok m d n
  /\ m2s_cells m /\ icells_ms m.

(* adapted from omx-clap-core/fuzz_manifest's lib/A/Prog/vsnprintf_F.v:53-103 memset_bridge_P *)
Theorem memset_stack_contract_A : @GXM.memset_stack_contract RTA.A_img set_ready.
Proof.
  unfold GXM.memset_stack_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m junk DST MI ST G.
  pose proof (bv_unsigned_in_range 64 a0) as R0. pose proof (bv_unsigned_in_range 64 a1) as RC.
  pose proof (bv_unsigned_in_range 64 a2) as R2. unfold bv_modulus in R0, RC, R2.
  change (2 ^ Z.of_N 64) with (2 ^ 64) in R0, RC, R2.
  destruct (G (proj1 R2)) as (HS & QT & DN & SEP & CK & M2S & IC).
  rewrite A_sym_memset.
  apply BC.bz_cj_evt.
  apply (BzE.evt_mono asegs (imemset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
            (bv_unsigned a0) (bv_unsigned a1) (bv_unsigned a2) (bv_unsigned sp - GXM.SET_DEPTH) m)).
  { rewrite BC.ms_cj_bz, BC.mkR_cj_bz, BC.seg_rom_cj_bz.
    apply tramp_memset.
    apply (imemset_spec BzRIP.rip_proof RMB.ms_callZ_proof
             ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m (bv_unsigned a0) (bv_unsigned a1) (bv_unsigned a2) junk
             (bv_unsigned sp - GXM.SET_DEPTH)).
    - symmetry. apply Z_to_bv_bv_unsigned.
    - symmetry. apply Z_to_bv_bv_unsigned.
    - symmetry. apply Z_to_bv_bv_unsigned.
    - exact ST.
    - unfold GXM.SET_DEPTH. lia.
    - exact HS.
    - exact QT.
    - lia.
    - lia.
    - exact DN.
    - lia.
    - unfold GXM.SET_DEPTH in SEP. exact SEP.
    - exact (rw_cb_cj_bz m _ _ _ DST).
    - exact CK.
    - exact M2S.
    - exact IC.
    - exact (BC.mem_inv_cj_bz m MI). }
  intros ms' HQ.
  destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                  E & MU & WM & MI' & ST' & RW).
  unfold GXM.memset_stack_post.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [rewrite E, Z_to_bv_bv_unsigned; reflexivity|].
  split; [exact MU|].
  split; [exact WM|].
  split; [exact (BC.mem_inv_bz_cj m' MI')|].
  split; [exact ST'|].
  exact (rw_cb_bz_cj m' _ _ _ RW).
Qed.

(* musl vsnprintf's instance (RT_gxa_inst.v:113).  A_img_vsn differs from A_img only at 0x7f000400 and has the same
   segments (RT_IImgA.v:116-118), so once the call target and the segments are rewritten to A_img's the A_img proof
   is the proof. *)
Theorem memset_stack_contract_Avsn : @GXM.memset_stack_contract RTA.A_img_vsn set_ready.
Proof.
  unfold GXM.memset_stack_contract, GXM.memset_stack_post.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m junk DST MI ST G.
  rewrite A_sym_vsn_memset, <- A_sym_memset.
  rewrite A_vsn_segs in DST, MI, ST |- *. rewrite <- A_segs in DST, MI, ST |- *.
  pose proof (memset_stack_contract_A ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m junk DST MI ST G) as H.
  unfold GXM.memset_stack_post in H.
  exact H.
Qed.

(* set_ready from what GXA's caller holds at a memset call: the stack placement, the destination inside a range GXA
   calls addressable, a readable shadow and ASan's runtime cells. *)
Lemma set_ready_intro : forall (m : word -> option byte) sp d n Ld,
  kHighShadowEnd < sp - GXM.SET_DEPTH -> sp < 2 ^ 63 -> 0 <= n ->
  (n = 0 \/ d + n <= sp - GXM.SET_DEPTH \/ sp <= d) ->
  @GXF.pf_rng RTA.A_img m d Ld -> @GXF.shadow_rw RTA.A_img m -> n <= Ld ->
  m2s_cells m -> icells_ms m ->
  set_ready m sp d n.
Proof.
  intros m sp d n Ld H1 H2 N0 SEPD PD SRW HD C1 C2 _.
  split; [exact H1|]. split; [exact H2|].
  split; [destruct PD as (_ & (_ & _ & Hpn & _) & _); unfold GXF.APPMEM_END in Hpn; lia|].
  split; [exact SEPD|].
  split; [exact (BC.chk_ok_of_pf_rng m d Ld n PD SRW HD)|].
  exact (conj C1 C2).
Qed.
