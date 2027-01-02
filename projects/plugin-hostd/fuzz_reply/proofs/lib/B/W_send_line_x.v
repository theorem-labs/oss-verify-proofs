(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: the IMAGE B (fuzz_reply.asan-ubsan) walk of fuzz_reply's send_line, closed, in
   the form of the cgif walks of proofs/cgif/cgif_file_fuzzer/lib/A/ACfj.v (segments joined at cut points).
   Structure ported from image A's lib/A/W_send_line.v (a working branch: pb_send_line_g /
   pb_send_line); no theorem crosses images.
   send_line (fuzz_reply.asan-ubsan 0x82854, 168 instructions): the entry segment (W_send_line_entry.v sl_entry)
   closed with the loop segment (W_send_line_loop.v pb_sl_loop_cut: the EINTR, dead and data rounds), whose data round
   is the growth half (W_send_line_grow.v sl_grow, N -> J through realloc) and the copy half (W_send_line_datab.v
   sl_copy, J -> L or X through __asan_memcpy); every exit goes through the epilogue (W_send_line_cx.v sl_epi).
   The Section hypotheses are W_send_line_cx.v's, verbatim: runtime sites AERRNO AMEMCPY AREALLOC; instance LAWS MTL
   TL HG HGR HROMO HGO HERRNO HERRZ HERRW HERRAL; placement HV9..HV12 HH18 HH20..HH25 HRGD. *)
(* Modified by Theorem Labs, 2026-10: the IMAGE B (fuzz_reply.asan-ubsan) walk of fuzz_reply's send_line, in the
   form of the cgif walks of proofs/cgif/cgif_file_fuzzer/lib/A/AC8h.v (call sites), lib/A/AC8b.v (a loop over
   concrete cut states) and lib/A/ACfj.v (segments joined at cut points).
   REUSE (rule 24): proof-index send_line (2026-10-29T14:19Z) finds only the released UBSan proofs lib/U/Prog/
   send_line*.v (another image) and does not cover lib/B; git grep over working branches finds two donors and no lib/B
   W_send_line* or pb_send_line (checker line `R24BSendLine: CONFIRM`).  Ported here, STRUCTURE only (no theorem
   crosses either framework):
   - image A, new framework: a working branch lib/A/W_send_line_cx.v / _entry.v / _loop.v /
     _datab_cx.v / _grow_cx.v / W_send_line.v (pb_send_line_g, sl_grow_stmt its one premise) and the copy half
     a working branch lib/A/W_send_line_datab.v (sl_copy);
   - image B, old framework: a working branch lib/B/Prog/send_line_*.v (send_line_b.v:2283
     send_line_holds; its cuts, its trap handling and its data arm send_line_seg.v asl_grow_call / asl_copy_call).
   send_line (line, len) at 0x82854 (relay.c:66-86, fuzz_send inlined from fuzz_reply.c:278-313), 168 instructions,
   frame 144 (13 saved registers at 40(sp) .. 136(sp); the auipc values of g_client_broken, g_send_max, g_capout,
   g_out and g_send_dead spilled at 0(sp), 8(sp), 16(sp), 24(sp), 32(sp)).  Its cuts (offsets from send_line):
   - L    0x828f8 (+0xa4, A_sl_loop): the loop head, `sent < len`, before the UBSan pointer checks of line + sent;
   - N    0x829cc (+0x178, A_sl_n): a data round after n = min(len - sent, g_send_max or len - sent);
   - J    0x82a08 (+0x1b4, A_sl_join): the join of the grown and the not grown g_out, before the copy;
   - X    0x82aa0 (+0x24c, A_sl_epi): the epilogue.
   The statements below: sl_loop_stmt (from L), sl_grow_stmt (N to J through realloc), sl_copy_stmt (J to L or X),
   sl_entry_stmt (the entry, given the loop).  Image B differs from A where the UBSan checks are (11 trap sites, all
   to the `unimp` at 0x82adc, closed by lib/B/W_traps.v), where the globals are reached (B keeps fewer auipc values in
   registers and spills five), and in the errno tail: B re-reads errno after every store to it (0x82980) where A's
   compiler knew the value.
   Section hypotheses (each a kit name: W_journal.v, W_sites.v, W_kit.v, W_contract.v, W_shadow_pin.v):
   - runtime: AERRNO (aerrno_realizes at __errno_location), AMEMCPY (aintrin_realizes OCpy at __asan_memcpy),
     AREALLOC (arealloc_cf_rule at the realloc trampoline);
   - instance: LAWS, MTL (the meter's laws), TL (PALib), HG (gx_ok of G_SL), HGR (G_SL is no read-only byte), HROMO
     (rom_out of G_SL), HGO (gx_ok of aout_at's three read-only cells), HERRNO (as_errno = as_tp - 164), HERRZ (azs
     of errno), HERRW (errno's bytes writable), HERRAL (errno is 4-aligned: the ALIGN4 traps 0x82930 / 0x82964);
   - placement (the pinned PB_fr / fr_globals_b decide each by vm_compute): HV9 .. HV12 (the objects read by PLdHi)
     and HH18, HH20 .. HH25 (the kept and spilled auipc values the walk stores and loads through), HRGD (the cells
     pairwise apart). *)
(* Modified by Theorem Labs, 2026-10-30 (a Theorem Labs lane, row G-BSL-b):
   made from W_send_line.v and W_send_line_cx.v's Section header: pb_send_line_x, the walk closed over ARx in room form
   (sl_spec_x at A_send_lineP) from sl_entry_x, pb_sl_loop_cut_x, sl_copy_x and sl_grow_x (the B twin of a Theorem Labs lane's
   lib/A/W_send_line_x.v) *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Theorem Labs, 2026-10-30 (a Theorem Labs lane, a Theorem Labs lane row G-BSL-b): the IMAGE B (fuzz_reply.asan-ubsan) walk of
   fuzz_reply's send_line (0x82854) over ANY allocator relation ARx with its laws and HP0 and any room record RP, the
   B twin of lib/A/W_send_line_x.v (sha256 bc4a66f45e10; internal record): the entry
   (W_send_line_entry_x.v sl_entry_x), the loop (W_send_line_loop_x.v pb_sl_loop_cut_x over the data round's two
   halves), the copy half (W_send_line_datab_x.v sl_copy_x, a Theorem Labs lane) and the growth half (W_send_line_grow_x.v
   sl_grow_x), each taken by `eapply <theorem>; eassumption` over this Section's hypotheses, lib/B/W_send_line_cx_x.v's
   header word for word (B's numerals: HCTX_slr at + 0x1a0 = 0x829f4, HERRAL, HV9..HV12, HH18, HH20..HH25, A_OBJ 30).
   The conclusion is W_contract_x.v's sl_spec_x at A_send_lineP (= BASE + AF_fr_send_line), the form of the B
   consumers' SL_x (lib/B/W_relay_event_x_top.v:60 at a Theorem Labs lane; k3's ReplyBTop.v Context).
   proves no function (kind: segment lemma of send_line's walk: the assembly of its segments). *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation Setoid.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YCbn YP0b YP0a.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YG0v.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YK04 YA0i YA0n YA0o YCbm YA0q.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YG00 YG0a YG01 YG0f YG0n YG0d YCbq.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YP0d YP0c YC80 YC81 YO0a YN1e YI00 YC5d.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Prog Require Import HarnessRep RelayRep gestures_end_b_c.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Prog Require send_line_c send_line_b_c.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import
W_syms W_listing W_pl W_kit W_rep W_journal W_sites W_contract W_frame W_shadow_pin W_send_line_rb W_send_line_cx.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require ReplyGuardB.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YCbqG FCiface.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import W_kit_x W_journal_x W_sites_x W_contract_x.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import
W_send_line_cx_x W_send_line_datab_cx_x W_send_line_grow_cx_x W_send_line_entry_x W_send_line_loop_x W_send_line_grow_x
W_send_line_datab_x.
(* route R: the send_line contract texts at a world relation R (a Theorem Labs lane's W_send_line_xR.v) and SRrG *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import W_send_line_xR.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YA0nH.
Import ListNotations.
Local Unset Lia Cache. Local Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Open Scope bv_scope.
Open Scope Z_scope.
Section a. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Context {SK : YI16.sink_head}.
Section b.
Context {PI : PAImg fr_prog_listing}.
#[local] Abbreviation SEGS := (@pa_segs _ fr_prog_listing PI).
#[local] Abbreviation VAL := (@pa_val _ fr_prog_listing PI).
#[local] Abbreviation SIGMA := (@pa_sigma _ fr_prog_listing PI).
#[local] Abbreviation BASE := (@pa_val _ fr_prog_listing PI A_TEXT).
Section c.
Variable B : asyms.
Variable PST : list (Z * Z).
Variable ARx : alayout -> astate -> list Z -> world SEGS -> (word -> option byte) -> Model -> Prop.
Variable MT : ameter_ops.
Variable RP : roomp.
Variable MMAX : Z.
Variable RG : rep_globals.
Context {hl : Z}.
Hypothesis LAWS : AR_laws_x SEGS B ARx hl.
(* a Theorem Labs lane's HP0 ruling: the generic relation holds at the empty ghost list only *)
Hypothesis HP0 : forall ly S Hp W mem md, ARx ly S Hp W mem md -> Hp = [].
(* a live block's request is below 2 ^ 30 (image A's BLKM text, W_LLVMFuzzerTestOneInput_exit_x.v:270; the top states it
   at ARX from the cf instance's AR_blocks_law_cf): the copy half's memcpy at 0x82a34 needs n < 2 ^ 32 *)
Hypothesis BLKM : forall ly S Hp W mem md p n, ARx ly S Hp W mem md -> In (p, n) (ablocks B ly S) -> n < 2 ^ 30.
(* W_send_line_cx.v:99-107, AR-free *)
Hypothesis HG : gx_ok SEGS B (G_SL B RG).
Hypothesis HGR : forall a, inG (G_SL B RG) a -> ~ in_rom SEGS a.
Hypothesis HROMO : rom_out SEGS B (G_SL B RG).
Hypothesis HGO : gx_ok SEGS B [(rg_client RG, 4); (rg_send_dead RG, 1); (rg_send_max RG, 8)].
Hypothesis MTL : ameter_laws MT.
Hypothesis TL : PALib B.
(* W_send_line_cx.v:109-111, the runtime and allocator sites over ARx (the allocator's at RP) *)
Hypothesis AERRNO : aerrno_realizes_x B ARx (SIGMA WS_errno_location).
Hypothesis AMEMCPY : aintrin_realizes_x SEGS B ARx OCpy (SIGMA WS_asan_memcpy).
(* The realloc site rule in its caller-context form (W_journal_x.v Section hc), as the top's ARE_x states it
   (CTX_AREALLOC, YCk0.v:34, holds [0x829f4]; YCk0.v:175 is send_line's edge to it); send_line hands the rule a cut
   chain (ch = []), so the trace is the return address alone (image A.. form). *)
Variable CTX_R : list (list Z).
Hypothesis AREALLOC : arealloc_cf_rule_c_x SEGS B PST ARx MT MMAX RP CTX_R (SIGMA WS_realloc).
Hypothesis HCTX_slr : In [BASE + AF_fr_send_line + 0x1a0] CTX_R.   (* realloc returns to 0x829f4 *)
(* W_send_line_cx.v:114-141, AR-free *)
Hypothesis HERRNO : as_errno B = as_tp B - 164.
Hypothesis HERRZ : azs B (as_errno B) 4.
Hypothesis HERRW : forall i, 0 <= i < 4 -> writable_at SEGS (fun _ => None) (as_errno B + i).
Hypothesis HERRAL : as_errno B mod 4 = 0.
Hypothesis HV9 : VAL (A_OBJ 9) = rg_client RG.
Hypothesis HV10 : VAL (A_OBJ 10) = rg_client_broken RG.
Hypothesis HV11 : VAL (A_OBJ 11) = rg_send_eintr RG.
Hypothesis HV12 : VAL (A_OBJ 12) = rg_nout RG.
Hypothesis HH18 : VAL (A_HI 18) + 1212 = rg_client_broken RG.
Hypothesis HH20 : VAL (A_HI 20) + 1372 = rg_send_eintr RG.
Hypothesis HH21 : VAL (A_HI 21) + 1328 = rg_send_dead RG.
Hypothesis HH22 : VAL (A_HI 22) + 1252 = rg_send_max RG.
Hypothesis HH23 : VAL (A_HI 23) + 1372 = rg_nout RG.
Hypothesis HH24 : VAL (A_HI 24) + 1976 = rg_capout RG.
Hypothesis HH25 : VAL (A_HI 25) + 2000 = rg_out RG.
Hypothesis HRGD : zpairwise_disjoint
[(VAL (A_OBJ 0), VAL (A_OBJ 0) + 8); (VAL (A_OBJ 30), VAL (A_OBJ 30) + 8);
 (rg_client RG, rg_client RG + 4); (rg_client_broken RG, rg_client_broken RG + 1);
 (rg_send_eintr RG, rg_send_eintr RG + 1); (rg_send_dead RG, rg_send_dead RG + 1);
 (rg_send_max RG, rg_send_max RG + 8); (rg_nout RG, rg_nout RG + 8);
 (rg_capout RG, rg_capout RG + 8); (rg_out RG, rg_out RG + 8);
 (as_errno B, as_errno B + 4)].
(* ---- route R (a working note, not in this delivery (sha256 2e856ce788dd; internal record) sec 0): this Section's texts at a world relation R.  Each <name>_xR below is <name>_x
   with the journal ajournal_gx_x -> ajournal_gx_xR .. R, SRr SEGS -> SRrG SEGS R, sl_post_x / sl_spec_x -> their R
   twins (W_send_line_xR.v, R right after ARx), every carrier or walk it names -> its R twin, and the walk on
   W_journal_x.v's G chain (RUNG / RUNTOG, W_kit_x.v's paj_run_tok_xR / paj_run_to_tok_xR, W_kit.v's paj_branch_xR
   as BRR, SRrG_bind / SRrG_mono / SRrG_ret); every other token is the strict text's.  At R := wle each is its strict twin by conversion;
   pb_send_line_x after this Section is pb_send_line_xR at wle. ---- *)
Section wR.
Variable R : world SEGS -> world SEGS -> Prop.
Hypothesis R_refl : forall W, R W W.
Hypothesis R_trans : forall W1 W2 W3, R W1 W2 -> R W2 W3 -> R W1 W3.
Hypothesis WLE_R : forall W W', @wle SEGS W W' -> R W W'.
Variable RO : (word -> option byte) -> Prop.
Variable HA : alayout -> astate -> bvmap 5 word -> list (Z * Z * Z) -> Z -> Z -> Prop.
Hypothesis RO_ARx : forall ly S Hp (W : world SEGS) mem md, ARx ly S Hp W mem md -> RO mem.
Hypothesis HA_call : forall lyc Sc regsT ch p n, mo_ok MT Sc (mo_malloc MT n + mo_free MT) -> HA lyc Sc regsT ch p n.
Hypothesis AREALLOC_R : arealloc_cf_rule_c_xR SEGS B PST ARx MT MMAX RP RO HA CTX_R R (SIGMA WS_realloc).
(* W_send_line_x.v:155 pb_send_line_x at R *)
Theorem pb_send_line_xR : sl_spec_xR B PST ARx R MT RP MMAX RG A_send_lineP.
Proof.
assert (GROW : sl_grow_stmt_xR B PST ARx MT RP MMAX RG R)
  by (eapply W_send_line_grow_x.sl_grow_xR with (RO := RO) (HA := HA); eassumption).
assert (COPY : sl_copy_stmt_xR B PST ARx MT RP MMAX RG R) by (eapply W_send_line_datab_x.sl_copy_xR; eassumption).
assert (LOOP : sl_loop_stmt_xR B PST ARx MT RP MMAX RG R)
  by (eapply W_send_line_loop_x.pb_sl_loop_cut_xR; eassumption).
eapply W_send_line_entry_x.sl_entry_xR; first [exact LOOP | eassumption].
Qed.
End wR.
(* send_line's walk over ARx, closed: no premise beyond this Section's hypotheses.  It is pb_send_line_xR at R := wle
   (sl_spec_x_wle), RO / HA := True and AREALLOC_R from AREALLOC (W_journal_x.v arealloc_cf_rule_c_xR_of_x); part 3c took
   memnorm out of the realloc rule, so the R Section asks nothing the strict one does not give. *)
Theorem pb_send_line_x : sl_spec_x B PST ARx MT RP MMAX RG A_send_lineP.
Proof.
rewrite sl_spec_x_wle.
eapply (pb_send_line_xR (@wle SEGS)) with (RO := fun _ => True) (HA := fun _ _ _ _ _ _ => True).
all: first [ eassumption | (intros; exact I) | (intros ?; apply wle_refl)
  | (intros ? ? ? H1 H2; eapply wle_trans; [exact H1 | exact H2]) | (intros ? ? H; exact H)
  | (eapply arealloc_cf_rule_c_xR_of_x; eassumption) ].
Qed.
End c.
End b.
End a.
