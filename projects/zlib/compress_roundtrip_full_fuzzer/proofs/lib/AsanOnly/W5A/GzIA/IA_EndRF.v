(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzIA.IA_EndRF:        's IA_EndR segments (ca38f153) with the stream in the held FAKE FRAME
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      (g-residue,           ,                  ; the AX iend twin's frame re-walk).  NEW.
    The segments' stream-chunk premise (read only by IA_Kit's ia_solve_load_shz, for the stream's shadow) is
    a zsh premise in the same position, carried across the stores by ZA_kit's hooks; the Section fact RG gives way to
    SSH / SHL (the frame's shadow apart from the stream, and below lo).         's lemma names with an F suffix;
    every other proof line is        's.  The definitions stay in IA_EndR (Required). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiReset2.
(*         c13i1 (      ): the base GzI.GiEnd, not the mover's W5A copy (see IA_End) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiEnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.GzI.GiKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_End.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_EndR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz ].

Local Notation wz := (Z_to_bv 64).


Section IENDWRF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section MidF.
Variables (sp lo S As Aw nw md msgp adl : Z) (gp tp s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 jdt jrs : list byte).
Hypothesis LO : lo + 64 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= lo.
Hypothesis RA : 0 < As /\ As mod 8 = 0 /\ As + 7176 <= lo.
Hypothesis RW : 0 < Aw /\ 0 <= nw /\ Aw + nw <= lo.
Hypothesis SA : S + 112 <= As \/ As + 7176 <= S.
Hypothesis SSH : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis SHL : shad S + 14 <= lo.
Hypothesis MD : 16180 <= md <= 16211.

Lemma WR_EU : bv_unsigned (wz sp) = sp. Proof using LO LOS SPH. clear - LO LOS SPH. apply unsigned_lit. lia. Qed.
Lemma WR_EUS : bv_unsigned (wz S) = S. Proof using RS LO LOS SPH. clear - RS LO LOS SPH. apply unsigned_lit. lia. Qed.

(** entry to the check of state->window, which is not NULL: on to the window's free *)
Lemma iend_w1WRF : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (As, 7176) (rt_live RT Σ) -> zsh asegs m S 14 ->
  rw_cells asegs m S (iar_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  rw_cells asegs m As [C8 (wz S); C4 (wz md)] -> rw_cells asegs m (As + 88) [C8 (wz Aw)] ->
  evt asegs (fun ms => exists (m1 : mem) (x12 x13 : word),
      ms = MS (IR sp S gp tp s7 s8 s9 s10 s11 ra t0 t1 t2 (wz S) (wz Aw) x12 x13 a4 a5 a6 a7 (wz (S + 80)) s6 t3 t4 t5 t6)
              F (wz IAR_IEND_WIN) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -64)
      /\ rw_cells asegs m1 (sp + -64) (ia_saved s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (iar_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs)
      /\ rw_cells asegs m1 As [C8 (wz S); C4 (wz md)] /\ rw_cells asegs m1 (As + 88) [C8 (wz Aw)])
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz IA_INFLATE_END) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RA RW SA SSH SHL MD.
  intros until m. intros ST CC MI HA LOW INs ING CELLS GA GW. unfold IA_INFLATE_END, IAR_IEND_WIN, IR, ia_saved.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof WR_EU as EU. pose proof WR_EUS as EUS. pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  assert (EUW : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold iar_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in CELLS.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 9 lstep. lstep. lstep. if_false.

  lstep. lstep. clear G1. lstep.

  xsteps_to 0xa51dc. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa51f8. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa5214. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa522c. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa5248. zstep. zstep. if_false. zstep. try (rewrite (sx32_wz md) by lia).
  zstep. zstep. zstep. try (rewrite (swrap32_sub md 16180 _ eq_refl) by lia). zstep. zstep. br_false.

  zstep. zstep. if_false. zstep.
  xsteps_to 0xa5280. zstep. zstep. if_false. zstep. zstep.
  zstep. br_false.
  apply evt_done. eexists. exists (wz 0), (wz 31). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [| split; [exact GA| exact GW]].
  unfold iar_strmF, zs_pub. cbn [app]. unfold IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry. exact CELLS.
Qed.

(** entry to the check of state->window, which is NULL: on to the state's free ([iend_w1WR]'s run, the last branch
    taken; IA_End's [iend_w1L] over any mode and msg) *)
Lemma iend_w1W0RF : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (As, 7176) (rt_live RT Σ) -> zsh asegs m S 14 ->
  rw_cells asegs m S (iar_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  rw_cells asegs m As [C8 (wz S); C4 (wz md)] -> rw_cells asegs m (As + 88) [C8 (wz 0)] ->
  evt asegs (fun ms => exists (m1 : mem) (x12 x13 : word),
      ms = MS (IR sp S gp tp s7 s8 s9 s10 s11 ra t0 t1 t2 (wz S) (wz 0) x12 x13 a4 a5 a6 a7 (wz (S + 80)) s6 t3 t4 t5 t6)
              F (wz IA_IEND_ST) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -64)
      /\ rw_cells asegs m1 (sp + -64) (ia_saved s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (iar_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz IA_INFLATE_END) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RA SA SSH SHL MD.
  intros until m. intros ST CC MI HA LOW INs ING CELLS GA GW. unfold IA_INFLATE_END, IA_IEND_ST, IR, ia_saved.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof WR_EU as EU. pose proof WR_EUS as EUS. pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold iar_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in CELLS.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 9 lstep. lstep. lstep. if_false.

  lstep. lstep. clear G1. lstep.

  xsteps_to 0xa51dc. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa51f8. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa5214. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa522c. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa5248. zstep. zstep. if_false. zstep. try (rewrite (sx32_wz md) by lia).
  zstep. zstep. zstep. try (rewrite (swrap32_sub md 16180 _ eq_refl) by lia). zstep. zstep. br_false.

  zstep. zstep. if_false. zstep.
  xsteps_to 0xa5280. zstep. zstep. if_false. zstep. zstep.
  zstep. br_true.
  apply evt_done. eexists. exists (wz 0), (wz 31). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  unfold iar_strmF, zs_pub. cbn [app]. unfold IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry. exact CELLS.
Qed.

(** from the window's free block: zfree(opaque, window), that is zcfree's tail call of free; s6 := strm *)
Lemma iend_wwWRF : forall (Σ : rts RT) (x1 t0 t1 t2 x12 x13 x14 a5 a6 a7 x22 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m -> ART RT Σ m -> zsh asegs m S 14 ->
  rw_cells asegs m S (iar_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  evt asegs (fun ms =>
      ms = MS (IR sp S gp tp s7 s8 s9 s10 s11 (wz IAR_IEND_RA1) t0 t1 t2 (wz Aw) (wz Aw) (wz 0) (wz IAR_ZFREE) x14 a5 a6 a7
                  (wz (S + 80)) (wz S) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom asegs))
    (MS (IR sp S gp tp s7 s8 s9 s10 s11 x1 t0 t1 t2 (wz S) (wz Aw) x12 x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6) F (wz IAR_IEND_WIN) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RA RW SA SSH SHL.
  intros until m. intros MI HA ING CELLS. unfold IR, IAR_IEND_WIN, IAR_IEND_RA1, e_free, IAR_ZFREE, RtImageA.rta_zfree_entry.
  pose proof WR_EUS as EUS.
  assert (EUW : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
  unfold iar_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa52a4. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** from the window free's return: a0 := strm, on to the state's free block *)
Lemma iend_w2WRF : forall (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m ->
  evt asegs (fun ms =>
      ms = MS (IR sp S gp tp s7 s8 s9 s10 s11 (wz IAR_IEND_RA1) t0 t1 t2 (wz S) x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz S) t3 t4 t5 t6)
              F (wz IA_IEND_ST) fc None m (seg_rom asegs))
    (MS (IR sp S gp tp s7 s8 s9 s10 s11 (wz IAR_IEND_RA1) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz S) t3 t4 t5 t6)
        F (ret_pc (wz IAR_IEND_RA1)) fc None m (seg_rom asegs)).
Proof using As RA RS S gp lo s10 s11 s7 s8 s9 sp tp.
  intros until m. intros MI. rewrite (ret_pc_even IAR_IEND_RA1) by (unfold IAR_IEND_RA1; lia). unfold IR, IAR_IEND_RA1, IA_IEND_ST.
  zstep.
  apply evt_done. reflexivity.
Qed.

(** IA_End's [iend_w3L] over [iar_strmF]: from the state's free block, zfree(opaque, state) *)
Lemma iend_w3FRF : forall (Σ : rts RT) (x1 t0 t1 t2 x11 x12 x13 x14 a5 a6 a7 x22 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m -> ART RT Σ m -> zsh asegs m S 14 ->
  rw_cells asegs m S (iar_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  evt asegs (fun ms => exists x11' : word,
      ms = MS (IR sp S gp tp s7 s8 s9 s10 s11 (wz IA_IEND_RA2) t0 t1 t2 (wz As) (wz As) (wz IAR_ZFREE) x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom asegs) /\ x11' = x11')
    (MS (IR sp S gp tp s7 s8 s9 s10 s11 x1 t0 t1 t2 (wz S) x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6) F (wz IA_IEND_ST) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RA SA SSH SHL.
  intros until m. intros MI HA ING CELLS. unfold IR, IA_IEND_ST, IA_IEND_RA2, e_free, IAR_ZFREE, RtImageA.rta_zfree_entry.
  pose proof WR_EUS as EUS.
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  unfold iar_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa52d4. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  zstep. zstep.
  apply evt_done. exists x11. split; reflexivity.
Qed.

(** IA_End's [iend_w4L] over [iar_strmF]: from the free's return, strm->state = NULL, then Z_OK *)
Lemma iend_w4FRF : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 x22 t3 t4 t5 t6 : word) (c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv asegs m -> ART RT Σ m -> zsh asegs m S 14 -> stk asegs m lo (sp + -64) ->
  rw_cells asegs m (sp + -64) (ia_saved c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m S (iar_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  evt asegs (fun ms => exists m' : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
      /\ munch [(sp - 64, sp); (S + 56, S + 64)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp
      /\ rw_cells asegs m' S (iar_strmF ni ai ti no ao to p1 p2 msgp 0 jdt adl jrs))
    (MS (IR sp S gp tp s7 s8 s9 s10 s11 (wz IA_IEND_RA2) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6) F (ret_pc (wz IA_IEND_RA2)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RA SA SSH SHL.
  intros until m. intros MI HA ING ST FR CELLS. rewrite (ret_pc_even IA_IEND_RA2) by (unfold IA_IEND_RA2; lia).
  unfold IR, IA_IEND_RA2, ia_saved in *.
  pose proof WR_EUS as EUS. pose proof WR_EU as EU.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 64, sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold iar_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry in CELLS.
  zhide.
  zstep. zstep. if_false.
  zstep. lstep.
  zstep. do 8 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. eexists. split; [unfold ret_st; do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  unfold iar_strmF, zs_pub. cbn [app]. unfold IAR_ZALLOC, IAR_ZFREE, RtImageA.rta_zalloc_entry, RtImageA.rta_zfree_entry. exact CELLS.
Qed.

End MidF.
End IENDWRF.
