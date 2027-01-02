(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzIA.IA_InitRF, ASan 1.4:             's 1.4 IA_InitR segments with the stream in the held FAKE FRAME
      (            ,           ,                       after g-residue's                 of           ).
    [ii_w1RF] / [ii_w2aRF] / [ii_w2bRF] / [ii_w3RF] are IA_InitR's [ii_w1R] / [ii_w2aR] / [ii_w2bR] / [ii_w3R]
    with the stream's chunk premise [In (Sg, ng) (rt_live RT S)] swapped for the frame premise
    [In (Sf, kf) (rt_frames RT S)] (with [Sf <= S /\ S + 112 <= Sf + fs_size kf - 8]) and a zsh premise for
    the stream's shadow.  Every other proof line is IA_InitR's.  The definitions stay in IA_InitR (Required).
    Not ported: none (the 1.3.1 IA_InitRF's ii_w1RF / ii_w2RF are this file's ii_w1RF / ii_w2aRF + ii_w2bRF). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dresetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzWA.WA_DInit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtIinitJ14_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation symaddr x := ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Notation wz := (Z_to_bv 64).

Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.

Section IINITRF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section MidF.
Variables (sp lo S Sf : Z) (kf : nat) (gp tp : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte).
Hypothesis LO : lo + 112 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo.
Hypothesis RG : Sf <= S /\ S + 112 <= Sf + fs_size kf - 8.
Hypothesis SSH : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis SHL : shad S + 14 <= lo.

(** ASan 1.4: the entry to rt_zalloc's entry.  The frame (112), version NULL check, the shadow GOT read (s6), the version
    byte's shadow, stream_size 112, version[0] '1', strm non-NULL, msg := NULL, zalloc / zfree kept (both non-NULL),
    then the indirect call [jalr a3] with a0 = opaque (NULL), a1 = 1, a2 = 7176, ra =        .  The callee-saved
    registers at the call: s0 = S + 80, s1 = S + 72, s3 = S, s4 = S + 64, s6 = SHB, s7 / s8 / s10 = the shadow of
    S + 72 / S + 80 / S + 64, s11 = wb; s2 / s5 / s9 untouched. *)
Lemma ii_w1RF : forall (Σ : rts RT) (wb : Z) (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (jmsg jstate : word) (jrest : list byte) (vb : byte) F fc (m : mem),
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sf, kf) (rt_frames RT Σ) ->
  ro_cells asegs m (shad IAR_ZVERSION) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) ->
  ro_cells asegs m IAR_ZVERSION [C1 (Z_to_bv 8 49)] ->
  rw_cells asegs m S (iar_strm0 ni ai ti no ao to p1 p2 jmsg jstate jrest) ->
  zsh asegs m S 14 ->
  evt asegs (fun ms => exists (m1 : mem) (x4 x5 x6 x7 : word) (j0 : list byte),
      ms = MS (mkR (wz IAR_IINIT_RA14) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz 0) (wz 1) (wz 7176)
                   (wz IAR_ZALLOC) x4 x5 x6 x7 s2 (wz S) (wz (S + 64)) s5 (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB))
                   (wz (Z.shiftr (S + 80) 3 + SHB)) s9 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz wb) t3 t4 t5 t6)
              F (wz IAR_ZALLOC) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 112, sp); (S + 48, S + 88)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -112)
      /\ rw_cells asegs m1 (sp + -112) (ia_saved14 j0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (iar_strm1 IAR_ZALLOC IAR_ZFREE ni ai ti no ao to p1 p2 jstate jrest))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz wb) (wz IAR_ZVERSION) (wz 112) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IA_INFLATE_INIT2) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RG SSH SHL.
  intros until m. intros STK CC MI HA LOW ING VB VBOK VBY CELLS ZSH.
  unfold IA_INFLATE_INIT2, IAR_IINIT_RA14, IAR_ZVERSION, IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry,
    RtImageA.rta_zfree_entry, ia_saved14 in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range (symaddr (RtSymsA.sec_rodata + 0x10e20)) ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 112, sp); (S + 48, S + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 112, sp); (S + 48, S + 88)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists Sf, kf. split; [exact ING| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  apply P.Z_dinit_kit.box in VBOK.
  unfold iar_strm0, zs_pub in CELLS. cbn [app] in CELLS.
  unfold IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in CELLS.
  carve_frame 112%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame: 13 saves, a4 := -6, version non-NULL *)
  zstep. do 13 zstep.
  zstep. zstep. brF.
  (* the shadow GOT read, the version byte's shadow *)
  zstep. zstep. clear G1. zstep.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes asegs mm (wz (Z.shiftr (symaddr (RtSymsA.sec_rodata + 0x10e20)) 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at asegs mm (shad (symaddr (RtSymsA.sec_rodata + 0x10e20))) [C1 vb] 0%nat (C1 vb) 1); [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. apply P.Z_dinit_kit.unbox in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia.
  zstep.
  destruct VBOK as [H0 | H1];
    [ rewrite H0; if_false
    | ifT; zstep; change (Z.land (symaddr (RtSymsA.sec_rodata + 0x10e20)) 7) with 0; zstep; ifT_s ].
  (* stream_size 112, version[0] '1', strm non-NULL *)
  all: zstep; zstep; try brF.
  all: zstep; zstep; zstep; try brF.
  all: zstep; try brF.
  (* msg = NULL *)
  all: zstep; ck3; sl; zs.
  (* zalloc non-NULL (rt_zalloc): add s4; check; ld; add s0,a0,80;              taken, the default store skipped *)
  all: zstep; ck3; sl; zstep; zstep; zstep; try brT.
  (* zfree non-NULL (rt_zfree): add s1; check; ld;              taken, the default store skipped *)
  all: zstep; ck3; sl; zstep; zstep; try brT.
  (*        : zalloc's shadow again; s11 := wb; opaque's shadow *)
  all: zstep; sl.
  all: zstep; ck3; sl.
  (*        : s3 := strm; zalloc and opaque loaded; ZALLOC(strm, 1, 7176) = the indirect call of rt_zalloc *)
  all: zstep; zstep; zstep; zstep; zstep; zstep; zstep.
  all: apply evt_done; do 6 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact STK|]; split; [exact FR|].
  all: unfold iar_strm1, zs_pub; cbn [app]; exact CELLS.
Qed.

(** [K], a branch fact or an equation about [wb], for each windowBits that the harness can make. *)
Local Ltac wb_cases WBC :=
  revert WBC; clear; intros WBC; repeat (destruct WBC as [->|WBC]); try subst;
  vm_compute; intros; first [reflexivity | discriminate | match goal with K : _ = _ -> False |- _ =>
    exact (K eq_refl) end].
Local Ltac iar_at_pc p := lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Local Ltac iar_go p := repeat (tryif iar_at_pc p then fail else first [ brT | brF | zstep ]).

(** ASan 1.4: from rt_zalloc's return with the block [A] (pc        ) to __asan_memset(A + 8, 0, 7168): the NULL check,
    s2 := A, s5 := A + 8, the call (return        ).  No store. *)
Lemma ii_w2aRF : forall (Σ : rts RT) (wb A : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  0 < A -> A + 7176 <= 2 ^ 47 ->
  evt asegs (fun ms => ms = MS (mkR (wz IAR_MEMSET_RA14) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72))
                                 (wz (A + 8)) (wz 0) (wz 7168) a3 a4 a5 a6 a7 (wz A) (wz S) (wz (S + 64)) (wz (A + 8)) (wz SHB)
                                 (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s9
                                 (wz (Z.shiftr (S + 64) 3 + SHB)) (wz wb) t3 t4 t5 t6)
                         F (wz e_asan_memset) fc None m (seg_rom asegs))
    (MS (mkR (wz IAR_IINIT_RA14) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) (wz A) a1 a2 a3 a4 a5 a6 a7 s2
             (wz S) (wz (S + 64)) s5 (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s9
             (wz (Z.shiftr (S + 64) 3 + SHB)) (wz wb) t3 t4 t5 t6)
        F (wz IAR_IINIT_RA14) fc None m (seg_rom asegs)).
Proof using LO LOS SPH RS RG.
  intros until m. intros A0 AH.
  unfold IAR_IINIT_RA14, IAR_MEMSET_RA14, e_asan_memset in *.
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  zhide.
  zstep; try brF.
  iar_go (symaddr Symbols.Asan.s___asan_memset).
  apply evt_done. reflexivity.
Qed.

(** ASan 1.4: from __asan_memset's return (       ) to inflateReset's entry (       , return        ):
    strm->state = A (S + 56), state->strm = strm (A + 0), mode = HEAD (A + 8), inflateReset2's checks (zalloc / zfree
    non-NULL) and its windowBits at every [iar_wb_ok] value, wrap / reqwrap (A + 16 / A + 20), wbits / reqbits
    (A + 68 / A + 64), then jal inflateReset with a0 = strm. *)
Lemma ii_w2bRF : forall (Σ : rts RT) (wb A zal zfr : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 : word) (jstate : word)
    (jrest : list byte) (v0 : word) F fc (m : mem),
  iar_zpair zal zfr ->
  iar_wb_ok wb ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (Sf, kf) (rt_frames RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  0 < A -> A mod 8 = 0 -> A + 7176 <= lo -> (S + 112 <= A \/ A + 7176 <= S) ->
  rw_cells asegs m S (iar_strm1 zal zfr ni ai ti no ao to p1 p2 jstate jrest) ->
  rw_cells asegs m A (iar_head_z v0) ->
  zsh asegs m S 14 -> (A + 7176 <= shad S \/ shad S + 14 <= A) ->
  evt asegs (fun ms => exists (m1 : mem) (x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                                  x28 x29 x30 x31 : word),
      ms = MS (mkR (wz IAR_IRESET_RA14) (wz (sp + -112)) gp tp x5 x6 x7 x8 x9 (wz S) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz IAR_IRESET14) fc None m1 (seg_rom asegs)
      /\ munch [(S + 56, S + 64); (A, A + 168)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ rw_cells asegs m1 S (iar_strm2 zal zfr ni ai ti no ao to p1 p2 A jrest)
      /\ rw_cells asegs m1 A (iar_head_2 S (iar_wrap wb) (iar_wbits wb)))
    (MS (mkR (wz IAR_MEMSET_RA14) (wz (sp + -112)) gp tp t0 t1 t2 (wz (S + 80)) (wz (S + 72)) a0 a1 a2 a3 a4 a5 a6 a7 (wz A)
             (wz S) (wz (S + 64)) (wz (A + 8)) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (Z.shiftr (S + 80) 3 + SHB)) s9
             (wz (Z.shiftr (S + 64) 3 + SHB)) (wz wb) t3 t4 t5 t6)
        F (wz IAR_MEMSET_RA14) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RG SSH SHL.
  intros until m. intros ZAF. intros WB MI HA LOW ING INA A0 A8 ALO SA CELLS GA ZSH ASH.
  unfold iar_zpair in ZAF. unfold IAR_MEMSET_RA14, IAR_IRESET_RA14, IAR_IRESET14 in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RG as (RG1 & RG2).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(S + 56, S + 64); (A, A + 168)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(S + 56, S + 64); (A, A + 168)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Sf, kf; split; [exact ING| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  unfold iar_strm1, zs_pub in CELLS. cbn [app] in CELLS.
  unfold iar_head_z, RtIinitJ14_cells.ia_cellsA14 in GA.
  assert (WBC : wb = 0 \/ wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15
             \/ wb = -15 \/ wb = -14 \/ wb = -13 \/ wb = -12 \/ wb = -11 \/ wb = -10 \/ wb = -9 \/ wb = 16
             \/ wb = 25 \/ wb = 26 \/ wb = 27 \/ wb = 28 \/ wb = 29 \/ wb = 30 \/ wb = 31 \/ wb = 32
             \/ wb = 41 \/ wb = 42 \/ wb = 43 \/ wb = 44 \/ wb = 45 \/ wb = 46 \/ wb = 47) by (unfold iar_wb_ok in WB; lia).
  clear WB.
  zhide.
  (* a0 := strm; s3 := S + 56; its shadow; strm->state = A *)
  zstep. zstep. ck3. sl. zs.
  (* A's shadow; a2 := wb; state->strm = strm *)
  ck3. sl. zstep. zs.
  (* A + 8's shadow; mode = HEAD *)
  ck3. sl. zstep. zstep. zs.
  (* inflateReset2: zalloc / zfree non-NULL (rt_zalloc / rt_zfree):         lbu shadow; bnez; ld zalloc; li s4,-2;
     beqz (not taken);         lbu shadow; bnez; ld zfree; beqz (not taken) *)
  zstep. sl. zstep. zstep. zstep. brF.
  zstep. sl. zstep. zstep. brF.
  (* where the windowBits cases join, inflateInit2_ + 0x21c: wbits in a2, wrap in a3 *)
  match goal with |- evt _ ?P (MS ?R0 ?F0 _ ?fc0 _ ?m0 _) =>
    assert (JN : forall a1' a2' a3' a4' : word, a2' = wz (iar_wbits wb) -> a3' = wz (iar_wrap wb) ->
      evt asegs P (MS (tset 12 a1' (tset 13 a2' (tset 14 a3' (tset 15 a4' R0)))) F0
                      (wz (symaddr (Symbols.Asan.s_inflateInit2_ + 0x21c)%Z)) fc0 None m0 (seg_rom asegs)))
  end.
  { intros a1' a2' a3' a4' -> ->. cbn [tset]. clear WBC.
    (* wrap (A + 16), reqwrap (A + 20), wbits (A + 68), reqbits (A + 64) *)
    zstep; ck3; sl; zs.
    zstep; ck3; sl; zs.
    zstep; ck3; sl; zs.
    zstep; ck3; sl; zs.
    (* jal inflateReset *)
    zstep.
    apply evt_done; do 27 eexists; split; [reflexivity|].
    split; [exact MU|]; split; [exact WM|]; split; [assumption|].
    split; [unfold iar_strm2, zs_pub; cbn [app]; exact CELLS
                | unfold iar_head_2, RtIinitJ14_cells.ia_cellsA14; exact GA]. }
  zstep. if_cases KN.
  - (* raw deflate: windowBits -15 .. -9 *)
    zstep. zstep. if_cases K; [exfalso; revert KN K; wb_cases WBC|]. clear K.
    do 5 zstep. if_cases K; [exfalso; revert KN K; wb_cases WBC|]. clear K.
    apply JN; apply bv_eq; revert KN; wb_cases WBC.
  - do 3 zstep. if_cases K; [exfalso; revert KN K; wb_cases WBC|]. clear K.
    do 3 zstep. if_cases KZ.
    + do 3 zstep. if_cases K; [exfalso; revert KN KZ K; wb_cases WBC|]. clear K.
      apply JN; apply bv_eq; revert KN; wb_cases WBC.
    + zstep. apply JN; apply bv_eq; revert KN KZ; wb_cases WBC.
Qed.

(** ASan 1.4: from inflateReset's return with Z_OK (       ) to inflateInit2_'s return (IA_InitT.ii_w3 at the 1.4 frame):
    mv s4,a0; beqz a0 taken (       ); li a4,0;          ; mv a0,a4; the 13 restores (s11 included); add sp,112; ret *)
Lemma ii_w3RF : forall (x1 t0 t1 t2 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (j0 : list byte) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv asegs m -> stk asegs m lo (sp + -112) ->
  rw_cells asegs m (sp + -112) (ia_saved14 j0 c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  evt asegs (fun ms => ia_ret_fc cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) fc m ms /\ stk asegs m lo sp)
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             x28 x29 x30 x31) F (ret_pc (wz IAR_IRESET_RA14)) fc None m (seg_rom asegs)).
Proof using LO LOS SPH RS.
  intros until m. intros MI ST FR. unfold IAR_IRESET_RA14. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_inflateInit2_ + 0x280)%Z)) by lia.
  unfold ia_saved14 in FR.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU112 : bv_unsigned (wz (sp + -112)) = sp + -112) by (apply unsigned_lit; lia).
  zhide.
  zstep. zstep; try brT.
  zstep. zstep. zstep.
  do 13 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. split; [unfold ia_ret_fc; do 15 eexists; reflexivity| exact ST].
Qed.

End MidF.
End IINITRF.
