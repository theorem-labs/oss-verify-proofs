(* SPDX-License-Identifier: MIT *)
                                                  
(** * GzIB.IA_End: inflateEnd on gzio_fuzzer's ASan image, for the light inflate state (the inflate side)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

    On the paths halts reaches, inflate never runs (the temp file is empty), so gzclose_r's inflateEnd gets the
    stream as inflateInit2(strm, 31) left it: zriA's [GzI.GiEnd.gi_repG bsegs ZA_ZCALLOC ZA_ZCFREE] (no window).
    The code is compress_fuzzer-asan's inflateEnd but for one GOT offset, so these are compress_fuzzer's A/Zc_iendA walks
    ([iend_w1] at window NULL, [iend_w3], [iend_w4]) restated over the light cells.  The z_stream lies in a live
    chunk (gzio's gz_state, [(Sg, ng)]), not in a fake frame: every shadow check reads through [ART] and a live
    chunk. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzIB Require Import IA_Kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz ].

Local Notation wz := (Z_to_bv 64).

Definition IA_INFLATE_END : Z := 0x95608.
Definition IA_IEND_ST : Z := 0x95740.
Definition IA_IEND_RA2 : Z := 0x95770.

(** both's 64-byte frame: 8 bytes it does not write, then the 7 registers it saves (s5 at 8 .. ra at 56); s6 is
    not saved (asan's saves it at 0) *)
Definition ia_saved (j : list byte) (s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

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
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
(** a branch not taken *)
Local Ltac nt := first [ if_false | brF ].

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
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2) -> gi_repG bsegs ZA_ZCALLOC ZA_ZCFREE m S As ->
  rt_live RT Σ = (As, 7176) :: base -> As mod 8 = 0 ->
  In (Sg, ng) base -> Sg <= S -> S + 112 <= Sg + ng -> S mod 8 = 0 ->
  ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 64 + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc IA_INFLATE_END m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112)] m m'
         /\ (exists j : list byte, rw_cells bsegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]))) c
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
  stk bsegs m lo sp -> client_consts m -> mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (As, 7176) (rt_live RT Σ) -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells bsegs m S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs) ->
  rw_cells bsegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  evt bsegs (fun ms => exists (m1 : mem) (j : list byte) (x12 x13 : word),
      ms = MS (IR ra t0 t1 t2 (wz S) (wz 0) x12 x13 a4 a5 a6 a7 (wz (S + 80)) s6 t3 t4 t5 t6) F (wz IA_IEND_ST) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -64)
      /\ rw_cells bsegs m1 (sp + -64) (ia_saved j s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs)
      /\ rw_cells bsegs m1 As (ireset_post31s S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz IA_INFLATE_END) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros ST CC MI HA LOW INs ING CELLS GA. unfold IA_INFLATE_END, IA_IEND_ST, IR, ia_saved.
  apply ia_post31_split in GA. unfold ireset_post31s in GA.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold ia_strm, gi_privG, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  (* add sp,sp,-64; the 7 saves; li a1,-2; beqz a0 *)
  do 8 lstep. lstep. lstep. if_false.

  (* UBSan: strm 8-aligned *)
  zstep; try ia_al8 S. zstep; try nt.

  (* auipc; ld a2 (the shadow-offset GOT cell); ld s3 *)
  lstep. lstep. clear G1. lstep.

  (* zalloc, zfree, state non-NULL *)
  xsteps_to 0x95650. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0x9566c. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0x95688. zstep. zstep. if_false. zstep. zstep. if_false.

  (* UBSan: state 8-aligned; its shadow; state->strm == strm *)
  zstep; try ia_al8 As. zstep; try nt.
  xsteps_to 0x956a8. zstep. zstep. if_false. zstep. zstep. if_false.

  (* mode in [HEAD, HEAD + 32) *)
  xsteps_to 0x956c4. zstep. zstep. if_false. zstep. try (rewrite (sx32_wz 16180) by lia).
  zstep. zstep. zstep. try (rewrite (swrap32_sub 16180 16180 _ eq_refl) by lia). zstep. zstep. br_false.

  (* the state reloaded, non-NULL, 8-aligned (UBSan); window NULL: on to the state's free *)
  zstep. zstep. if_false. zstep.
  zstep; try nt. zstep; try ia_al8 As. zstep; try nt.
  xsteps_to 0x95708. zstep. zstep. if_false. zstep. zstep.
  zstep. br_true.
  apply evt_done. eexists. eexists. exists (wz 0), (wz 32). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [| exact GA].
  unfold ia_strm, gi_privG, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.

(** from the state's free: zfree(opaque, state), that is zcfree's tail call of free *)
Lemma iend_w3L : forall (Σ : rts RT) (x1 t0 t1 t2 x11 x12 x13 x14 a5 a6 a7 x22 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> In (Sg, ng) (rt_live RT Σ) ->
  rw_cells bsegs m S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs) ->
  evt bsegs (fun ms => exists x11' : word,
      ms = MS (IR (wz IA_IEND_RA2) t0 t1 t2 (wz As) (wz As) (wz ZA_ZCFREE) x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bsegs) /\ x11' = x11')
    (MS (IR x1 t0 t1 t2 (wz S) x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6) F (wz IA_IEND_ST) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros MI HA ING CELLS. unfold IR, IA_IEND_ST, IA_IEND_RA2, e_free, ZA_ZCFREE.
  pose proof M_EUS as EUS.
  assert (EUA : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
  unfold ia_strm, gi_privG, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  (* the shadows of zfree (s5), opaque (s2), state (s4) *)
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  (* ld zfree; ld state; ld opaque; jalr *)
  zstep. zstep. zstep. zstep.
  (* zcfree: mv a0,a1; j free's trampoline *)
  zstep. zstep.
  apply evt_done. exists x11. split; reflexivity.
Qed.

(** from the free's return: strm->state = NULL, then inflateEnd returns Z_OK *)
Lemma iend_w4L : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 x22 t3 t4 t5 t6 : word) (j : list byte) (c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> In (Sg, ng) (rt_live RT Σ) -> stk bsegs m lo (sp + -64) ->
  rw_cells bsegs m (sp + -64) (ia_saved j c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m S (ia_strm ni ai ti no ao to p1 p2 As jdt jrs) ->
  evt bsegs (fun ms => exists m' : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 x22 s7 s8 s9 s10 s11 (wz 0) fc m' ms
      /\ munch [(sp - 64, sp); (S + 56, S + 64)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp
      /\ rw_cells bsegs m' S (ia_strm ni ai ti no ao to p1 p2 0 jdt jrs))
    (MS (IR (wz IA_IEND_RA2) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) x22 t3 t4 t5 t6) F (ret_pc (wz IA_IEND_RA2)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH RS RA SA RG.
  intros until m. intros MI HA ING ST FR CELLS. rewrite (ret_pc_even IA_IEND_RA2) by (unfold IA_IEND_RA2; lia).
  unfold IR, IA_IEND_RA2, ia_saved in *.
  pose proof M_EUS as EUS. pose proof M_EU as EU.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 64, sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold ia_strm, gi_privG, zs_pub in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false.
  zstep. lstep.
  zstep. do 7 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. eexists. split; [unfold ret_st; do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  unfold ia_strm, gi_privG, zs_pub. cbn [app]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.
End Mid.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

End IEND.
