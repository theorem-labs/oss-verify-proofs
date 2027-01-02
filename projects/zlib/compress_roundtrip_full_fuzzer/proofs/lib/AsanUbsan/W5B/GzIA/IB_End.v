(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              (       , RT-both carry share): W5B/GzIA/IB_End.v from live:BOBGzIB/IB_End.v, source md5                                  *)
(* [B14]                         DEV d1 (          s1, the B inflateEnd chain): the state is IB_Rep 1.4's [ib_post31] (                    ), cut as RtIinitJ14B_cells.ib_cellsA14 (window at state + 88, mode at + 8); the walks are B 1.4 inflateEnd's (       ). *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * GzIB.IB_End: inflateEnd on gzio_fuzzer's both image, for the light inflate state (B5; GzIA.IA_End's twin,
    lps-gzio-model           )

    On the paths halts reaches, inflate never runs, so gzclose_r's inflateEnd gets the stream as inflateInit2_(strm,
    31) left it: GzI.GiEnd's [gi_repG bosegs ZA_ZCALLOC ZA_ZCFREE] (no window), its state recut as
    [IB_Rep.ib_post31].  The code is compress_fuzzer-both's inflateEnd at the same address, so these are B/Zc_iendA's walks
    ([iend_w1] at window NULL, [iend_w3], [iend_w4]) restated over the light cells.  The z_stream lies in a live chunk
    (gzio's gz_state, [(Sg, ng)]), not in a fake frame: every shadow check of it reads through [ART] and that chunk
    ([IB_Kit.ib_solve_load_shz]); UBSan's alignment checks of the stream and of the state close by [ubrF]. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtIinitJ14B_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (
  applier): winner P/Z_dkit.v *)
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ib_solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

(** gzio-both's inflateEnd (B/Zc_iendA's addresses: compress-both's inflateEnd, already moved to this link) *)
Definition IB_INFLATE_END : Z := 0xa7a20.
Definition IB_IEND_ST : Z := 0xa7b58.
Definition IB_IEND_RA2 : Z := 0xa7b88.

(** inflateEnd's 64-byte frame: its first 8 bytes unused, then the 7 registers it saves *)
Definition ie_saved (j : list byte) (s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the stream's 112 bytes with the light private part (GzI.GiEnd's [gi_privG] at B's zcalloc / zcfree), its state
    pointer [A] *)
Definition ie_strm (ni ai ti no ao to : Z) (p1 p2 : list byte) (A : Z) (jdt jrs : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ gi_privG ZA_ZCALLOC ZA_ZCFREE A jdt jrs.

(** B/Zc_iendA's arithmetic lemmas and branch tactics *)
Lemma ie_sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma ie_swrap32_sub : forall x k c, c = 18446744073709551616 - k -> 0 <= k < 2^31 -> - 2^31 <= x - k < 2^31 -> bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> Hk H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in H, Hk. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Local Ltac ie_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ie_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; ie_br_norm; solve_cond_rec] end.
Local Ltac ie_br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; ie_br_norm; solve_cond_rec] end.

Section StmtL.
Variable RT : rt_sig.

(** inflateEnd(strm) on a stream holding the light state at [A] (zriB's cells), the stream inside the live chunk
    [(Sg, ng)] (gzio's gz_state); the state chunk is the runtime's live chunk at the head, [base] the rest.  The
    free of the state block (zcfree's tail call of free); Z_OK; the stream's private 64 bytes changed (state :=
    NULL), nothing else of the client's. *)
Definition inflateEnd_cpsLB : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S A Sg ng : Z) (base : list (Z * Z)) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bosegs m S (zs_pub ni ai ti no ao to p1 p2) -> gi_repG bosegs ZA_ZCALLOC ZA_ZCFREE m S A ->
  rt_live RT Σ = (A, 7176) :: base -> A mod 8 = 0 ->
  In (Sg, ng) base -> Sg <= S -> S + 112 <= Sg + ng -> S mod 8 = 0 ->
  ART RT Σ m -> mem_inv bosegs m -> stk bosegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 64 + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc IB_INFLATE_END m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112)] m m'
         /\ (exists j : list byte, rw_cells bosegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]))) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ <= rt_credit RT Σ').
End StmtL.

Section IEND.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis FREE : free_contract RT.

Section Mid.
Variables (sp lo S A Sg ng : Z) (gp tp s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 jdt jrs : list byte).
Variables (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word).
Hypothesis LO : lo + 64 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo.
Hypothesis RA : 0 < A /\ A mod 8 = 0 /\ A + 7176 <= lo.
Hypothesis SA : S + 112 <= A \/ A + 7176 <= S.
Hypothesis RG : Sg <= S /\ S + 112 <= Sg + ng.

Definition IR (x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 x18 t3 t4 t5 t6 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -64)) gp tp t0 t1 t2 (wz (S + 56)) (wz (S + 72)) x10 x11 x12 x13 x14 a5 a6 a7
      x18 (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

(** entry to the check of state->window, which is NULL: on to the state's free *)
Lemma iend_w1B : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word) F fc (m : mem),
  stk bosegs m lo sp -> client_consts m -> mem_inv bosegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (A, 7176) (rt_live RT Σ) -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells bosegs m S (ie_strm ni ai ti no ao to p1 p2 A jdt jrs) ->
  rw_cells bosegs m A (ib_post31 S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  evt bosegs (fun ms => exists (m1 : mem) (x12 x13 : word) (j : list byte),
      ms = MS (IR ra t0 t1 t2 (wz S) (wz 0) x12 x13 a4 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (wz IB_IEND_ST) fc None m1 (seg_rom bosegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono bosegs m m1 /\ mem_inv bosegs m1 /\ stk bosegs m1 lo (sp + -64)
      /\ rw_cells bosegs m1 (sp + -64) (ie_saved j s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bosegs m1 S (ie_strm ni ai ti no ao to p1 p2 A jdt jrs))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz IB_INFLATE_END) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros ST CC MI HA LOW INA ING CELLS GA. unfold IB_INFLATE_END, IB_IEND_ST, IR, ie_saved.
  unfold ib_post31, RtIinitJ14B_cells.ib_cellsA14 in GA.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3). pose proof RG as (RG1 & RG2).
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold ie_strm, gi_privG, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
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

  xsteps_to 0xa7adc. zstep. zstep. if_false. zstep. try (rewrite (ie_sx32_wz 16180) by lia).
  zstep. zstep. zstep. try (rewrite (ie_swrap32_sub 16180 16180 _ eq_refl) by lia). zstep. zstep. ie_br_false.

  (* the state again (UBSan: non-NULL, aligned); window NULL *)
  zstep. zstep. if_false. zstep.
  zstep. if_false. zstep. zstep; try ubrF.
  xsteps_to 0xa7b20. zstep. zstep. if_false. zstep. zstep.
  zstep. ie_br_true.
  apply evt_done. eexists. eexists (wz 0), (wz 32), _. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  unfold ie_strm, gi_privG, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.

(** from the state's free: zfree(opaque, state), that is zcfree's tail call of free *)
Lemma iend_w3B : forall (Σ : rts RT) (x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells bosegs m S (ie_strm ni ai ti no ao to p1 p2 A jdt jrs) ->
  evt bosegs (fun ms => exists x11' : word,
      ms = MS (IR (wz IB_IEND_RA2) t0 t1 t2 (wz A) (wz A) (wz ZA_ZCFREE) x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bosegs) /\ x11' = x11')
    (MS (IR x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (wz IB_IEND_ST) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros MI HA ING CELLS. unfold IR, IB_IEND_ST, IB_IEND_RA2, e_free, ZA_ZCFREE.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3). pose proof RG as (RG1 & RG2).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  unfold ie_strm, gi_privG, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa7b68. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  zstep. zstep.
  apply evt_done. exists x11. split; reflexivity.
Qed.

(** from the free's return: strm->state = NULL, then inflateEnd returns Z_OK *)
Lemma iend_w4B : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv bosegs m -> ART RT Σ m -> In (Sg, ng) (rt_live RT Σ) -> stk bosegs m lo (sp + -64) ->
  rw_cells bosegs m (sp + -64) (ie_saved j c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bosegs m S (ie_strm ni ai ti no ao to p1 p2 A jdt jrs) ->
  evt bosegs (fun ms => exists m' : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 s6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
      /\ munch [(sp - 64, sp); (S + 56, S + 64)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m' /\ stk bosegs m' lo sp
      /\ rw_cells bosegs m' S (ie_strm ni ai ti no ao to p1 p2 0 jdt jrs))
    (MS (IR (wz IB_IEND_RA2) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) t3 t4 t5 t6) F (ret_pc (wz IB_IEND_RA2)) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros MI HA ING ST FR CELLS. rewrite (ret_pc_even IB_IEND_RA2) by (unfold IB_IEND_RA2; lia).
  unfold IR, IB_IEND_RA2, ie_saved in *.
  pose proof RS as (RS1 & RS2 & RS3 & RS4). unfold ZA_SEGTOP in RS3. pose proof RA as (RA1 & RA2 & RA3). pose proof RG as (RG1 & RG2).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 64, sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  unfold ie_strm, gi_privG, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false.
  zstep. lstep.
  zstep. do 7 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. eexists. split; [unfold ret_st; exn_15; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  unfold ie_strm, gi_privG, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.
End Mid.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

End IEND.
