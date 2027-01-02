(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5a-carry (            ): GzIA/IA_End.v, source md5                                 , mover md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* reloc-w5rta 866f9ebd23b6e52423232376a06a4272 *)
(** * GzIA.IA_End: inflateEnd on gzio_fuzzer's ASan image, for the light inflate state (gzio P2a, the inflate side)

    On the paths halts reaches, inflate never runs (the temp file is empty), so gzclose_r's inflateEnd gets the
    stream as inflateInit2(strm, 31) left it: zriA's [GzI.GiEnd.gi_repG asegs ZA_ZCALLOC ZA_ZCFREE] (no window).
    The code is compress_fuzzer-asan's inflateEnd but for one GOT offset, so these are tier 1's A/Zc_iendA walks
    ([iend_w1] at window NULL, [iend_w3], [iend_w4]) restated over the light cells.  The z_stream lies in a live
    chunk (gzio's gz_state, [(Sg, ng)]), not in a fake frame: every shadow check reads through [ART] and a live
    chunk. *)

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
(*         c13i1 (      ): the base GzI.GiEnd, not the mover's W5A copy (its plain-image lemmas do not move; only
   its segment-generic gi_stateG / gi_repG / gi_privG are used here) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiEnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.GzI.GiKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzIA.IA_Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz ].

Local Notation wz := (Z_to_bv 64).

(** gzio-asan's inflateEnd (A/Zc_iendA's addresses, already moved to this link) *)
Definition IA_INFLATE_END : Z := 0xa5198.
Definition IA_IEND_ST : Z := 0xa52c4.
Definition IA_IEND_RA2 : Z := 0xa52f4.

Definition ia_saved (s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the stream's 112 bytes with the light private part, its state pointer [stp] *)
Definition ia_strm (ni ai ti no ao to : Z) (p1 p2 : list byte) (stp : Z) (jdt jrs : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ gi_privG ZA_ZCALLOC ZA_ZCFREE stp jdt jrs.

(** [GiKit.gi_cells_recast] over any segment list *)
Lemma ia_cells_recast : forall segs (m : mem) A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

(** [GiEnd.ireset_post31_split] over any segment list: the mode / last cell cut in two *)
Lemma ia_post31_split : forall segs (m : mem) S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  rw_cells segs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  rw_cells segs m As (ireset_post31s S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140).
Proof.
  intros segs m S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 H. eapply ia_cells_recast; [exact H| |].
  - unfold ireset_post31s. cbn [cells_wf cell_wf]. repeat split.
  - unfold ireset_post31s, ireset_post31. cbn [cells_bytes cbytes]. rewrite GiKit.gi_le8_mode_last. rewrite <- !app_assoc. reflexivity.
Qed.

(** A/Zc_iendA's two arithmetic lemmas *)
Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma swrap32_sub : forall x k c, c = 18446744073709551616 - k -> 0 <= k < 2^31 -> - 2^31 <= x - k < 2^31 -> bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> Hk H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in H, Hk. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Ltac br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_norm; solve_cond_rec] end.
Ltac br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_norm; solve_cond_rec] end.

Section StmtL.
Variable RT : rt_sig.

(** inflateEnd(strm) on a stream holding the light state at [As] (zriA's cells), the stream inside the live chunk
    [(Sg, ng)] (gzio's gz_state); the state chunk is the runtime's live chunk at the head, [base] the rest.  The
    free of the state block (zcfree's tail call of free); Z_OK; the stream's private 64 bytes changed (state :=
    NULL), nothing else of the client's. *)
Definition inflateEnd_cpsL : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S As Sg ng : Z) (base : list (Z * Z)) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2) -> gi_repG asegs ZA_ZCALLOC ZA_ZCFREE m S As ->
  rt_live RT Σ = (As, 7176) :: base -> As mod 8 = 0 ->
  In (Sg, ng) base -> Sg <= S -> S + 112 <= Sg + ng -> S mod 8 = 0 ->
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 64 + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc IA_INFLATE_END m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112)] m m'
         /\ (exists j : list byte, rw_cells asegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]))) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ <= rt_credit RT Σ').
End StmtL.

Section IEND.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis FREE : free_contract RT.

Section Mid.
Variables (sp lo S As Sg ng : Z) (gp tp s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 jdt jrs : list byte).
Variables (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word).
Hypothesis LO : lo + 64 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= lo.
Hypothesis RA : 0 < As /\ As mod 8 = 0 /\ As + 7176 <= lo.
Hypothesis SA : S + 112 <= As \/ As + 7176 <= S.
Hypothesis RG : Sg <= S /\ S + 112 <= Sg + ng.

Definition IR (x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 x18 x22 t3 t4 t5 t6 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -64)) gp tp t0 t1 t2 (wz (S + 56)) (wz (S + 72)) x10 x11 x12 x13 x14 a5 a6 a7
      x18 (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) x22 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Lemma M_EU : bv_unsigned (wz sp) = sp. Proof using LO LOS SPH. clear - LO LOS SPH. apply unsigned_lit. lia. Qed.
Lemma M_EUS : bv_unsigned (wz S) = S. Proof using RS LO LOS SPH. clear - RS LO LOS SPH. apply unsigned_lit. lia. Qed.

(** entry to the check of state->window, which is NULL: on to the state's free *)
Lemma iend_w1L : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (As, 7176) (rt_live RT Σ) -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells asegs m S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs) ->
  rw_cells asegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  evt asegs (fun ms => exists (m1 : mem) (x12 x13 : word),
      ms = MS (IR ra t0 t1 t2 (wz S) (wz 0) x12 x13 a4 a5 a6 a7 (wz (S + 80)) s6 t3 t4 t5 t6) F (wz IA_IEND_ST) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -64)
      /\ rw_cells asegs m1 (sp + -64) (ia_saved s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs)
      /\ rw_cells asegs m1 As (ireset_post31s S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz IA_INFLATE_END) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros ST CC MI HA LOW INs ING CELLS GA. unfold IA_INFLATE_END, IA_IEND_ST, IR, ia_saved.
  apply ia_post31_split in GA. unfold ireset_post31s in GA.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold ia_strm, gi_privG, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 9 lstep. lstep. lstep. if_false.

  lstep. lstep. clear G1. lstep.

  xsteps_to 0xa51dc. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa51f8. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa5214. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa522c. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0xa5248. zstep. zstep. if_false. zstep. try (rewrite (sx32_wz 16180) by lia).
  zstep. zstep. zstep. try (rewrite (swrap32_sub 16180 16180 _ eq_refl) by lia). zstep. zstep. br_false.

  zstep. zstep. if_false. zstep.
  xsteps_to 0xa5280. zstep. zstep. if_false. zstep. zstep.
  zstep. br_true.
  apply evt_done. eexists. exists (wz 0), (wz 31). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [| exact GA].
  unfold ia_strm, gi_privG, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.

(** from the state's free: zfree(opaque, state), that is zcfree's tail call of free *)
Lemma iend_w3L : forall (Σ : rts RT) (x1 t0 t1 t2 x11 x12 x13 x14 a5 a6 a7 x22 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m -> ART RT Σ m -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells asegs m S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs) ->
  evt asegs (fun ms => exists x11' : word,
      ms = MS (IR (wz IA_IEND_RA2) t0 t1 t2 (wz As) (wz As) (wz ZA_ZCFREE) x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom asegs) /\ x11' = x11')
    (MS (IR x1 t0 t1 t2 (wz S) x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6) F (wz IA_IEND_ST) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros MI HA ING CELLS. unfold IR, IA_IEND_ST, IA_IEND_RA2, e_free, ZA_ZCFREE.
  pose proof M_EUS as EUS.
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  unfold ia_strm, gi_privG, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false. xsteps_to 0xa52d4. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep.
  zstep. zstep.
  apply evt_done. exists x11. split; reflexivity.
Qed.

(** from the free's return: strm->state = NULL, then inflateEnd returns Z_OK *)
Lemma iend_w4L : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 x22 t3 t4 t5 t6 : word) (c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv asegs m -> ART RT Σ m -> In (Sg, ng) (rt_live RT Σ) -> stk asegs m lo (sp + -64) ->
  rw_cells asegs m (sp + -64) (ia_saved c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs) ->
  evt asegs (fun ms => exists m' : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 s7 s8 s9 s10 s11 (wz 0) fc m' ms
      /\ munch [(sp - 64, sp); (S + 56, S + 64)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp
      /\ rw_cells asegs m' S (ia_strm ni ai ti no ao to p1 p2 0 jdt jrs))
    (MS (IR (wz IA_IEND_RA2) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6) F (ret_pc (wz IA_IEND_RA2)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros MI HA ING ST FR CELLS. rewrite (ret_pc_even IA_IEND_RA2) by (unfold IA_IEND_RA2; lia).
  unfold IR, IA_IEND_RA2, ia_saved in *.
  pose proof M_EUS as EUS. pose proof M_EU as EU.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 64, sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold ia_strm, gi_privG, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false.
  zstep. lstep.
  zstep. do 8 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. eexists. split; [unfold ret_st; do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  unfold ia_strm, gi_privG, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.
End Mid.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem inflateEnd_proofL : inflateEnd_cpsL RT.
Proof.
  unfold inflateEnd_cpsL.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S As Sg ng base ni ai ti no ao to p1 p2 lo.
  intros FDO MST -> -> PUB ZR LV A8 ING G1 G2 S8 ART0 MI0 ST0 LOW LOR SPT SPA. intros T c Hc Hk.
  destruct ZR as ((v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & GA & GT) & (jdt & jrs & ZQ)).
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  assert (INs : In (As, 7176) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  assert (INg : In (Sg, ng) (rt_live RT Σ)) by (rewrite LV; right; exact ING).
  pose proof (af_live_range RT AF Σ m As 7176 ART0 INs) as (As0 & AsR & _).
  pose proof (af_live_range RT AF Σ m Sg ng ART0 INg) as (Sg0 & SgR & _).
  pose proof (af_live_disj RT AF Σ m As 7176 Sg ng [] base ART0 LV ING) as DJ.
  unfold RT_STACK, STACK_WIN, USTACK_TOP in *.
  assert (G_LO : lo + 64 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RSx : 0 < S /\ S mod 8 = 0 /\ S + 112 <= lo) by lia.
  assert (RAx : 0 < As /\ As mod 8 = 0 /\ As + 7176 <= lo) by lia.
  assert (SAx : S + 112 <= As \/ As + 7176 <= S) by lia.
  assert (RGx : Sg <= S /\ S + 112 <= Sg + ng) by lia.
  assert (CELLS : rw_cells asegs m S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs)).
  { unfold ia_strm. apply (rw_cells_app m S). split; [exact PUB|]. cbn [cells_size csize Nat.add zs_pub]. exact ZQ. }

  pose proof (iend_w1L sp_ lo S As Sg ng gp (wz TP_A) s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs
                v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 G_LO G_LOS G_SPH RSx RAx SAx RGx
                Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 F fc m
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs INg CELLS GA) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & x12 & x13 & -> & MU1 & WM1 & MI1 & ST1 & FRc1 & CELLS1 & GA1) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (EU64 : bv_unsigned (wz (sp_ + -64)) = sp_ + -64) by (apply unsigned_lit; lia).

  pose proof (iend_w3L sp_ lo S As Sg ng gp (wz TP_A) s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs G_LO G_LOS G_SPH RSx RAx SAx RGx
                Σ ra t0 t1 t2 (wz 0) x12 x13 a4 a5 a6 a7 s6 t3 t4 t5 t6 F fc m1 MI1 ART1 INg CELLS1) as W.
  walk_cps W c1 Hc1' Σ MST. intros c5 Hc5. clear Hc1'.
  destruct (ASTA_unpack RT Σ _ _ c5 Hc5) as (ms5 & (x11f & -> & _) & Hc5'). clear Hc5.
  eapply (cps_realizes asegs _ _ T c5).
  { apply (FREE Σ PMc (wz IA_IEND_RA2) (wz (sp_ + -64)) gp (wz TP_A) t0 t1 t2 (wz (S + 56)) (wz (S + 72)) (wz As) (wz As) (wz ZA_ZCFREE) x13 a4 a5 a6 a7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
             As 7176 lo FDO MST).
    - exact INs.
    - reflexivity.
    - reflexivity.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [unfold STACK_WIN; exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold IA_IEND_RA2; lia). unfold IA_IEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]). }
  { exact Hc5'. }
  clear Hc5'. intros c6 (Σ2 & v2 & Hc6 & LV2 & FRS2 & SP2 & _ & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m3 & RS6 & (ART3 & MI3 & ST3) & PRES3) & Hc6'). clear Hc6.
  destruct RS6 as (v0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
  rewrite EU64 in ST3, PRES3.
  rewrite LV in LV2. rewrite (live_remove_hd As 7176) in LV2 by (exact (xf_live_nodup RT AXF Σ m [] As 7176 _ ART0 LV)).
  assert (INg2 : In (Sg, ng) (rt_live RT Σ2)) by (rewrite LV2; exact ING).
  assert (FRc3 : rw_cells asegs m3 (sp_ + -64) (ia_saved s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree asegs m1 m3 _ _ FRc1). apply (agree_iv_of_pw _ m1 m3 _ _ PRES3); [lia| unfold ia_saved; cbn [cells_size csize Nat.add]; lia|].
    intros x Hx. left. unfold ia_saved in Hx. cbn [cells_size csize Nat.add] in Hx. unfold USTACK_TOP. lia. }
  assert (CELLS3 : rw_cells asegs m3 S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs)).
  { apply (rw_cells_agree asegs m1 m3 _ _ CELLS1). apply (agree_iv_of_pw _ m1 m3 _ _ PRES3); [lia| unfold ia_strm, gi_privG, zs_pub; cbn [cells_size csize Nat.add app]; lia|].
    intros x Hx. unfold ia_strm, gi_privG, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
    right; right; left. exists Sg, ng. split; [exact INg2| lia]. }

  pose proof (iend_w4L sp_ lo S As Sg ng gp (wz TP_A) s7 s8 s9 s10 s11 ni ai ti no ao to p1 p2 jdt jrs G_LO G_LOS G_SPH RSx RAx SAx RGx
                Σ2 v0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 s6 w3 w4 w5 w6 s6 s5 s4 s3 s2 s1 s0 ra F3 fc m3 MI3 ART3 INg2 ST3 FRc3 CELLS3) as W.
  walk_cps W c6 Hc6' Σ2 MST. intros c7 Hc7. clear Hc6'.

  apply Hk. exists Σ2. split; [| split; [exact LV2| split; [exact FRS2| split; [exact SP2| rewrite CR2; lia]]]].
  eapply ASTA_conseq; [exact Hc7|]. intros ms (m4 & RS4 & MU4 & WM4 & MI4 & ST4 & CELLS4).
  exists m4. split; [rewrite ESP; exact RS4|].
  split.
  { split; [| split; [exact MI4| exact ST4]].
    apply (ART_of_munch RT AF Σ2 m3 m4 [(sp_ - 64, sp_); (S + 56, S + 64)] lo ART3); [rewrite SP2; exact LOW| exact MU4| exact WM4|].
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists Sg, ng. split; [exact INg2| lia]. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _).
    pose proof (aclient_low' RT AF Σ m base (rt_frames RT Σ) sp_ lo (bv_unsigned a) ART0 LOW ltac:(intros e He; rewrite LV; right; exact He) ltac:(auto) Ha) as AL.
    rewrite (MU4 a) by (cbn [outside]; split; [lia| split; [lia| exact Logic.I]]).
    rewrite (PRES3 a) by (rewrite LV2; apply (aclient_mono base (rt_frames RT Σ) sp_); [exact Ha| auto| auto| lia]).
    apply MU1. cbn [outside]. split; [lia| exact Logic.I]. }
  unfold ia_strm in CELLS4. apply rw_cells_app in CELLS4 as [PUB4 REST4].
  destruct (rw_cells_forget asegs m4 _ _ REST4) as (j & Hj). exists j. apply rw_cells_app. split; [exact PUB4|].
  cbn [cells_size csize Nat.add app length gi_privG] in Hj |- *. exact Hj.
Qed.
End IEND.
