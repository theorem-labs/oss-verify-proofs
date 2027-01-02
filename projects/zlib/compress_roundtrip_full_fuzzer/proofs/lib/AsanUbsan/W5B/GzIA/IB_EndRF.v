(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5B/GzIA/IB_EndRF: IB_EndR's segments (        ) with the stream in the held FAKE FRAME (       ,           ,
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* [B14]                         DEV d1 (          s1, the B inflateEnd chain): the state's window pointer is at state + 88 at 1.4 (1.3.1: + 72), as the ASan 1.4 IA_EndRF and B RtIendJB state it. *)
                          ; the B twin of g-residue's IA_EndRF).  NEW.
    The segments' stream-chunk premise (read only by IB_Kit's ib_solve_load_shz, for the stream's shadow) is a zsh
    premise in the same position, carried across the stores by ZA_kit's hooks; the Section fact RG gives way to
    SSH / SHL (the frame's shadow apart from the stream, and below lo).  IB_EndR's lemma names with an F suffix;
    every other proof line is IB_EndR's but the destruct of RG.  The definitions stay in IB_EndR (Required). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5B.SliaPin.S_P_Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Asan.P.Z_dinit_kit Asan.P.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview Asan.A.ZG_drep
  Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dresetA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiReset2 Asan.GzI.GiEnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_End.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_EndR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (
  applier): winner P/Z_dkit.v *)
Local Notation bosegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ib_solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

(** IB_End's local branch tactics (Local there), restated *)
Local Ltac ieR_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ieR_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; ieR_br_norm; solve_cond_rec] end.
Local Ltac ieR_br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; ieR_br_norm; solve_cond_rec] end.


Section IENDWRF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section MidF.
Variables (sp lo S As Aw nw md msgp adl : Z) (gp tp s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 jdt jrs : list byte).
Hypothesis LO : lo + 64 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo.
Hypothesis RA : 0 < As /\ As mod 8 = 0 /\ As + 7176 <= lo.
Hypothesis RW : 0 < Aw /\ 0 <= nw /\ Aw + nw <= lo.
Hypothesis SA : S + 112 <= As \/ As + 7176 <= S.
Hypothesis SSH : S + 112 <= shad S \/ shad S + 14 <= S.
Hypothesis SHL : shad S + 14 <= lo.
Hypothesis MD : 16180 <= md <= 16211.

(** entry to the check of state->window, which is not NULL: on to the window's free block (IB_End's [iend_w1B] run
    over any mode, the last branch not taken, as B/Zc_iendA's [iend_w1] window arm) *)
Lemma iend_w1WRF : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word) F fc (m : mem),
  stk bosegs m lo sp -> client_consts m -> mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (As, 7176) (rt_live RT Σ) -> zsh bosegs m S 14 ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  rw_cells bosegs m As [C8 (wz S); C4 (wz md)] -> rw_cells bosegs m (As + 88) [C8 (wz Aw)] ->
  evt bosegs (fun ms => exists (m1 : mem) (x12 x13 : word) (j : list byte),
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 ra t0 t1 t2 (wz S) (wz Aw) x12 x13 a4 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz IBR_IEND_WIN) fc None m1 (seg_rom bosegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1 /\ stk bosegs m1 lo (sp + -64)
      /\ rw_cells bosegs m1 (sp + -64) (ie_saved j s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bosegs m1 S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs)
      /\ rw_cells bosegs m1 As [C8 (wz S); C4 (wz md)] /\ rw_cells bosegs m1 (As + 88) [C8 (wz Aw)])
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz IB_INFLATE_END) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA RW SA SSH SHL MD.
  intros until m. intros ST CC MI HA LOW INs ING CELLS GA GW. unfold IB_INFLATE_END, IBR_IEND_WIN, IR, ie_saved.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3).
  pose proof RW as (RW1 & RW2 & RW3).
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  assert (EUW : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bosegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  (* the frame; strm NULL; UBSan: strm aligned *)
  do 8 lstep. lstep. lstep. if_false.
  zstep. zstep; try ubrF.

  lstep. lstep. clear G1. lstep.

  (* inflateStateCheck: zalloc, zfree, state, (UBSan) the state aligned, state->strm, mode *)
  xsteps_to 0xa7a68. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7a84. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7aa0. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep; try ubrF.

  xsteps_to 0xa7ac0. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7adc. zstep. zstep. if_false. zstep. try (rewrite (ie_sx32_wz md) by lia).
  zstep. zstep. zstep. try (rewrite (ie_swrap32_sub md 16180 _ eq_refl) by lia). zstep. zstep. ieR_br_false.

  (* the state again (UBSan: non-NULL, aligned); window not NULL *)
  zstep. zstep. if_false. zstep.
  zstep. if_false. zstep. zstep; try ubrF.
  xsteps_to 0xa7b20. zstep. zstep. if_false. zstep. zstep.
  zstep. ieR_br_false.
  apply evt_done. eexists. eexists (wz 0), (wz 32), _. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [| split; [exact GA| exact GW]].
  unfold ibr_strmF, zs_pub. cbn [app]. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. exact CELLS.
Qed.

(** entry to the check of state->window, which is NULL: on to the state's free ([iend_w1WR]'s run, the last branch
    taken; IB_End's [iend_w1B] over any mode and msg) *)
Lemma iend_w1W0RF : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word) F fc (m : mem),
  stk bosegs m lo sp -> client_consts m -> mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (As, 7176) (rt_live RT Σ) -> zsh bosegs m S 14 ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  rw_cells bosegs m As [C8 (wz S); C4 (wz md)] -> rw_cells bosegs m (As + 88) [C8 (wz 0)] ->
  evt bosegs (fun ms => exists (m1 : mem) (x12 x13 : word) (j : list byte),
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 ra t0 t1 t2 (wz S) (wz 0) x12 x13 a4 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz IB_IEND_ST) fc None m1 (seg_rom bosegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1 /\ stk bosegs m1 lo (sp + -64)
      /\ rw_cells bosegs m1 (sp + -64) (ie_saved j s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bosegs m1 S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz IB_INFLATE_END) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA SA SSH SHL MD.
  intros until m. intros ST CC MI HA LOW INs ING CELLS GA GW. unfold IB_INFLATE_END, IB_IEND_ST, IR, ie_saved.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3).
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range As ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bosegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 8 lstep. lstep. lstep. if_false.
  zstep. zstep; try ubrF.

  lstep. lstep. clear G1. lstep.

  xsteps_to 0xa7a68. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7a84. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7aa0. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep; try ubrF.

  xsteps_to 0xa7ac0. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa7adc. zstep. zstep. if_false. zstep. try (rewrite (ie_sx32_wz md) by lia).
  zstep. zstep. zstep. try (rewrite (ie_swrap32_sub md 16180 _ eq_refl) by lia). zstep. zstep. ieR_br_false.

  zstep. zstep. if_false. zstep.
  zstep. if_false. zstep. zstep; try ubrF.
  xsteps_to 0xa7b20. zstep. zstep. if_false. zstep. zstep.
  zstep. ieR_br_true.
  apply evt_done. eexists. eexists (wz 0), (wz 32), _. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  unfold ibr_strmF, zs_pub. cbn [app]. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. exact CELLS.
Qed.

(** from the window's free block: zfree(opaque, window), that is rt_zfree's tail call of free (B/Zc_iendA's [iend_ww]) *)
Lemma iend_wwWRF : forall (Σ : rts RT) (x1 t0 t1 t2 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> zsh bosegs m S 14 ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  evt bosegs (fun ms =>
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IBR_IEND_RA1) t0 t1 t2 (wz Aw) (wz Aw) (wz IBR_ZFREE) x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bosegs))
    (MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 x1 t0 t1 t2 (wz S) (wz Aw) x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (wz IBR_IEND_WIN) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA RW SA SSH SHL.
  intros until m. intros MI HA ING CELLS. unfold IR, IBR_IEND_WIN, IBR_IEND_RA1, e_free, IBR_ZFREE, RtImageB.rtb_zfree_entry.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3).
  pose proof RW as (RW1 & RW2 & RW3).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUW : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa7b44. zstep. zstep. if_false.
  zstep. zstep. zstep.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** from the window free's return: at B it is the state's free block itself (B/Zc_iendA's [iend_w2]) *)
Lemma iend_w2WRF : forall (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bosegs m ->
  evt bosegs (fun ms =>
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IBR_IEND_RA1) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz IB_IEND_ST) fc None m (seg_rom bosegs))
    (MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IBR_IEND_RA1) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
        F (ret_pc (wz IBR_IEND_RA1)) fc None m (seg_rom bosegs)).
Proof using As RA RS S gp lo s10 s11 s6 s7 s8 s9 sp tp.
  intros until m. intros MI. rewrite (ret_pc_even IBR_IEND_RA1) by (unfold IBR_IEND_RA1; lia). unfold IR, IBR_IEND_RA1, IB_IEND_ST.
  apply evt_done. reflexivity.
Qed.

(** IB_End's [iend_w3B] over [ibr_strmF]: from the state's free block, zfree(opaque, state) *)
Lemma iend_w3FRF : forall (Σ : rts RT) (x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> zsh bosegs m S 14 ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  evt bosegs (fun ms => exists x11' : word,
      ms = MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IB_IEND_RA2) t0 t1 t2 (wz As) (wz As) (wz IBR_ZFREE) x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bosegs) /\ x11' = x11')
    (MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (wz IB_IEND_ST) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA SA SSH SHL.
  intros until m. intros MI HA ING CELLS. unfold IR, IB_IEND_ST, IB_IEND_RA2, e_free, IBR_ZFREE, RtImageB.rtb_zfree_entry.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa7b68. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  zstep. zstep.
  apply evt_done. exists x11. split; reflexivity.
Qed.

(** IB_End's [iend_w4B] over [ibr_strmF]: from the free's return, strm->state = NULL, then Z_OK *)
Lemma iend_w4FRF : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> zsh bosegs m S 14 -> stk bosegs m lo (sp + -64) ->
  rw_cells bosegs m (sp + -64) (ie_saved j c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bosegs m S (ibr_strmF ni ai ti no ao to p1 p2 msgp As jdt adl jrs) ->
  evt bosegs (fun ms => exists m' : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
      /\ munch [(sp - 64, sp); (S + 56, S + 64)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m' /\ stk bosegs m' lo sp
      /\ rw_cells bosegs m' S (ibr_strmF ni ai ti no ao to p1 p2 msgp 0 jdt adl jrs))
    (MS (IR sp S gp tp s6 s7 s8 s9 s10 s11 (wz IB_IEND_RA2) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (ret_pc (wz IB_IEND_RA2)) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA SA SSH SHL.
  intros until m. intros MI HA ING ST FR CELLS. rewrite (ret_pc_even IB_IEND_RA2) by (unfold IB_IEND_RA2; lia).
  unfold IR, IB_IEND_RA2, ie_saved in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 64, sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  unfold ibr_strmF, zs_pub in CELLS. cbn [app] in CELLS. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry in CELLS.
  zhide.
  zstep. zstep. if_false.
  zstep. lstep.
  zstep. do 7 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. eexists. split; [unfold ret_st; exn_15; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  unfold ibr_strmF, zs_pub. cbn [app]. unfold IBR_ZALLOC, IBR_ZFREE, RtImageB.rtb_zalloc_entry, RtImageB.rtb_zfree_entry. exact CELLS.
Qed.

End MidF.
End IENDWRF.
