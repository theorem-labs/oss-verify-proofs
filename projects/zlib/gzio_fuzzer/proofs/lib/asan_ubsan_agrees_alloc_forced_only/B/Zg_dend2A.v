(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_dend2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 503 of its 525 lines of code are new or changed and 321 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_dend2A.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe HarnessSmall ZApiInst DeflateTaintRel ZTaint BoundPat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA Z_zrdA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.

Definition ZA_DEFLATE_END : Z := 0x9bff0.

Definition DEND_RA1 : Z := 0x9c150.
Definition DEND_RA2 : Z := 0x9c1a8.
Definition DEND_RA3 : Z := 0x9c200.
Definition DEND_RA4 : Z := 0x9c258.
Definition DEND_RA5 : Z := 0x9c288.
Definition DEND_TRAP : Z := 0x9c2e4.

Lemma state_check_cases : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

Lemma dend_rc_ok2 : forall sa x, DREL sa x -> dend_rc (dz_s x) <> Z_STREAM_ERROR ->
  deflateStateCheck sa = false /\ dend_rc (dz_s x) = (if ds_status sa =? BUSY_STATE then Z_DATA_ERROR else ZIface.Z_OK).
Proof.
  intros sa x DR RC. destruct (DREL_facts _ _ DR) as (_ & _ & _ & CL).
  assert (E : ds_status sa = ds_status (dz_s x)) by (change (ds_status (clean sa) = ds_status (clean (dz_s x))); rewrite CL; reflexivity).
  unfold dend_rc in RC |- *.
  destruct (deflateStateCheck (dz_s x)) eqn:C; [exfalso; apply RC; reflexivity|].
  split; [unfold deflateStateCheck in *; rewrite E; exact C| rewrite E; reflexivity].
Qed.

Definition dend_saved (s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma dend_live_remove_cons : forall p e l, live_remove p (e :: l) = if fst e =? p then live_remove p l else e :: live_remove p l.
Proof. intros p e l. unfold live_remove. cbn. destruct (fst e =? p); cbn; reflexivity. Qed.

Lemma dend_live_remove_id : forall p l, ~ In p (map fst l) -> live_remove p l = l.
Proof.
  induction l as [|[q k] l IH]; intros H; [reflexivity|]. rewrite dend_live_remove_cons. cbn [fst] in *.
  destruct (Z.eqb_spec q p) as [E|E]; [exfalso; apply H; left; exact E|]. rewrite IH; [reflexivity|]. intros Hin. apply H. right. exact Hin.
Qed.

Lemma live_remove_hd : forall p n l, ~ In p (map fst l) -> live_remove p ((p, n) :: l) = l.
Proof. intros p n l H. rewrite dend_live_remove_cons. cbn [fst]. rewrite Z.eqb_refl. apply dend_live_remove_id. exact H. Qed.

Section DEND.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis FREE : free_contract RT.

Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Section Mid.
Variables (sp lo S : Z) (gp tp s7 s8 s9 s10 s11 : word) (L : dlay) (sa : deflate_state) (z : zstrm).
Variables (p1 p2 p3 : list byte) (resv : word) (ni ai ti no ao to : Z).
Hypothesis LO : lo + 0x20000 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis ES : dl_S L = S.
Hypothesis SLO : S + 112 <= lo.
Hypothesis AsLO : dl_As L + 5968 <= lo.
Hypothesis STAT : ds_status sa = 42 \/ ds_status sa = 57 \/ ds_status sa = 69 \/ ds_status sa = 73 \/ ds_status sa = 91 \/ ds_status sa = 103 \/ ds_status sa = 113 \/ ds_status sa = 666.

Definition strm_cells (stp : Z) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz (msg_ptr haI (zs_msg z))); C8 (wz stp); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
                                      C4 (wz (zs_data_type z)); CB 4 p3; C8 (wz (zs_adler z)); C8 resv].

Definition DR (x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 x18 x22 t3 t4 t5 t6 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -64)) gp tp t0 t1 t2 (wz (S + 56)) (wz (S + 72)) x10 x11 x12 x13 x14 a5 a6 a7
      x18 (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) x22 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Lemma M_EU : bv_unsigned (wz sp) = sp. Proof. apply unsigned_lit. lia. Qed.

Lemma M_S8 : S mod 8 = 0. Proof. pose proof (dlayA_ranges haI L LAY) as (_ & _ & _ & _ & _ & RS). rewrite <- ES. exact (proj1 (proj2 RS)). Qed.
Lemma M_EUS : bv_unsigned (wz S) = S. Proof. pose proof (dlayA_ranges haI L LAY). apply unsigned_lit. lia. Qed.

Lemma dend_w1a : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  stk bsegs m lo sp -> client_consts m -> mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells bsegs m S (strm_cells (dl_As L)) -> zsh bsegs m S 14 ->
  rw_cells bsegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt bsegs (fun ms => exists (m1 : mem),
      ms = MS (DR ra t0 t1 t2 (wz S) (wz (-2)) (wz (ds_status sa)) (wz 0) a4 a5 a6 a7 s2 s6 t3 t4 t5 t6) F (wz 0x9c0bc) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 64, sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -64)
      /\ rw_cells bsegs m1 (sp + -64) (dend_saved s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S (strm_cells (dl_As L)) /\ zsh bsegs m1 S 14 /\ rw_cells bsegs m1 (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DEFLATE_END) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros ST CC MI HA LOW INs CELLS ZS GA. unfold ZA_DEFLATE_END, DR, dend_saved.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _). pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof M_S8 as S8. pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp - 64, sp)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. cbn [msg_ptr di_errmsg haI] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold dsA_cells in GA. rewrite ES in GA.
  carve_frame 64%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 9 lstep. lstep. lstep. if_false.

  zstep. al8 S. zstep. if_false.

  lstep. lstep. clear G1. lstep.

  xsteps_to 0x9c03c. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0x9c058. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0x9c074. zstep. zstep. if_false. zstep. zstep. if_false.

  zstep. al8 (dl_As L). zstep. if_false.

  xsteps_to 0x9c094. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0x9c0b0. zstep. zstep. if_false. zstep. rewrite (sx32_wz (ds_status sa)) by lia.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [| split; [exact ZS| unfold dsA_cells; rewrite ES; exact GA]].
  unfold strm_cells, zs_pub. cbn [app]. cbn [msg_ptr di_errmsg haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.

Lemma dend_w1j : forall (x1 t0 t1 t2 x14 a5 a6 a7 x18 x22 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms => exists x13' x14' : word,
      ms = MS (DR x1 t0 t1 t2 (wz S) (wz (-2)) (wz (ds_status sa)) x13' x14' a5 a6 a7 x18 x22 t3 t4 t5 t6) F (wz 0x9c0dc) fc None m (seg_rom bsegs))
    (MS (DR x1 t0 t1 t2 (wz S) (wz (-2)) (wz (ds_status sa)) (wz 0) x14 a5 a6 a7 x18 x22 t3 t4 t5 t6) F (wz 0x9c0bc) fc None m (seg_rom bsegs)).
Proof using STAT.
  intros until m. intros MI. unfold DR.
  destruct STAT as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; xsteps_to 0x9c0dc; apply evt_done; do 2 eexists; reflexivity.
Qed.

Lemma dend_w1b : forall (Σ : rts RT) (x1 t0 t1 t2 x13 x14 a5 a6 a7 x18 x22 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv bsegs m -> ART RT Σ m -> In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells bsegs m S (strm_cells (dl_As L)) -> zsh bsegs m S 14 -> rw_cells bsegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt bsegs (fun ms => exists x13' : word,
      ms = MS (DR (wz DEND_RA1) t0 t1 t2 (wz (dl_Ab L)) (wz (dl_Ab L)) (wz ZA_ZCFREE) x13' x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bsegs))
    (MS (DR x1 t0 t1 t2 (wz S) (wz (-2)) (wz (ds_status sa)) x13 x14 a5 a6 a7 x18 x22 t3 t4 t5 t6) F (wz 0x9c0dc) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros MI HA INs CELLS ZS GA. unfold DR, DEND_RA1, e_free, ZA_ZCFREE.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof M_EUS as EUS. assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. cbn [msg_ptr di_errmsg haI] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold dsA_cells in GA. rewrite ES in GA.
  zhide.

  zstep. zstep. if_false. zstep.
  zstep. if_false. zstep. al8 (dl_As L). zstep. if_false.

  xsteps_to 0x9c100. zstep. zstep. if_false.
  xsteps_to 0x9c114. zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_wz (ds_status sa)) by lia.
  zstep. zstep. if_false.

  zstep. zstep. if_false. xsteps_to 0x9c13c. zstep. zstep. if_false.
  zstep. zstep. zstep.

  zstep. zstep.
  apply evt_done. eexists. reflexivity.
Qed.

Definition w234_post (raN ptr : Z) (t0 t1 t2 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state -> Prop :=
  fun ms => exists x13' : word,
    ms = MS (DR (wz raN) t0 t1 t2 (wz ptr) (wz ptr) (wz ZA_ZCFREE) x13' x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) t3 t4 t5 t6)
            F (wz e_free) fc None m (seg_rom bsegs).

Local Ltac w234_tac MI HA INs CELLS ZS GA :=
  unfold DR, w234_post, DEND_RA1, DEND_RA2, DEND_RA3, DEND_RA4, e_free, ZA_ZCFREE;
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS);
  pose proof M_EUS as EUS;
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia);
  assert (EUw : bv_unsigned (wz (dl_Aw L)) = dl_Aw L) by (apply unsigned_lit; lia);
  assert (EUp : bv_unsigned (wz (dl_Ap L)) = dl_Ap L) by (apply unsigned_lit; lia);
  assert (EUh : bv_unsigned (wz (dl_Ah L)) = dl_Ah L) by (apply unsigned_lit; lia);
  unfold strm_cells, zs_pub in CELLS; cbn [app] in CELLS; cbn [msg_ptr di_errmsg haI] in CELLS; unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS;
  unfold dsA_cells in GA; rewrite ES in GA;
  zhide;

  zstep; zstep; if_false; zstep;
  zstep; if_false; zstep; al8 (dl_As L); zstep; if_false;
  zstep; zstep; zstep; zstep; zstep; if_false; zstep; zstep; if_false;

  zstep; zstep; if_false; zstep; zstep; zstep; zstep; if_false;
  zstep; zstep; zstep; zstep; zstep;
  apply evt_done; eexists; reflexivity.

Lemma dend_w2 : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv bsegs m -> ART RT Σ m -> In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells bsegs m S (strm_cells (dl_As L)) -> zsh bsegs m S 14 -> rw_cells bsegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt bsegs (w234_post DEND_RA2 (dl_Ah L) t0 t1 t2 x13 x14 a5 a6 a7 t3 t4 t5 t6 F fc m)
    (MS (DR (wz DEND_RA1) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) t3 t4 t5 t6) F (ret_pc (wz DEND_RA1)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros MI HA INs CELLS ZS GA. rewrite (ret_pc_even DEND_RA1) by (unfold DEND_RA1; lia). w234_tac MI HA INs CELLS ZS GA.
Qed.

Lemma dend_w3 : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv bsegs m -> ART RT Σ m -> In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells bsegs m S (strm_cells (dl_As L)) -> zsh bsegs m S 14 -> rw_cells bsegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt bsegs (w234_post DEND_RA3 (dl_Ap L) t0 t1 t2 x13 x14 a5 a6 a7 t3 t4 t5 t6 F fc m)
    (MS (DR (wz DEND_RA2) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) t3 t4 t5 t6) F (ret_pc (wz DEND_RA2)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros MI HA INs CELLS ZS GA. rewrite (ret_pc_even DEND_RA2) by (unfold DEND_RA2; lia). w234_tac MI HA INs CELLS ZS GA.
Qed.

Lemma dend_w4 : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv bsegs m -> ART RT Σ m -> In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells bsegs m S (strm_cells (dl_As L)) -> zsh bsegs m S 14 -> rw_cells bsegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt bsegs (w234_post DEND_RA4 (dl_Aw L) t0 t1 t2 x13 x14 a5 a6 a7 t3 t4 t5 t6 F fc m)
    (MS (DR (wz DEND_RA3) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) t3 t4 t5 t6) F (ret_pc (wz DEND_RA3)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros MI HA INs CELLS ZS GA. rewrite (ret_pc_even DEND_RA3) by (unfold DEND_RA3; lia). w234_tac MI HA INs CELLS ZS GA.
Qed.

Lemma dend_w5 : forall (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m -> rw_cells bsegs m S (strm_cells (dl_As L)) -> zsh bsegs m S 14 ->
  evt bsegs (fun ms => exists x11' : word,
      ms = MS (DR (wz DEND_RA5) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L)) (wz ZA_ZCFREE) x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom bsegs) /\ x11' = x11')
    (MS (DR (wz DEND_RA4) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) t3 t4 t5 t6) F (ret_pc (wz DEND_RA4)) fc None m (seg_rom bsegs)).
Proof using LO LOS SPH LAY ES SLO AsLO.
  intros until m. intros MI CELLS ZS. rewrite (ret_pc_even DEND_RA4) by (unfold DEND_RA4; lia).
  unfold DR, DEND_RA4, DEND_RA5, e_free, ZA_ZCFREE.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof M_EUS as EUS.
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. cbn [msg_ptr di_errmsg haI] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.

  zstep. zstep. if_false. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. exists x11. split; reflexivity.
Qed.

Lemma dend_w6 : forall (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) (c6 c5 c4 c3 c2 c1 c0 cra : word) F fc (m : mem),
  FP.frm0 fc -> mem_inv bsegs m -> stk bsegs m lo (sp + -64) ->
  rw_cells bsegs m (sp + -64) (dend_saved c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m S (strm_cells (dl_As L)) -> zsh bsegs m S 14 ->
  evt bsegs (fun ms => exists m' : mem, ret_stF cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 s7 s8 s9 s10 s11 (wint (if ds_status sa =? BUSY_STATE then Z_DATA_ERROR else Z_OK)) m' ms
      /\ munch [(sp - 64, sp); (S + 56, S + 64)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp
      /\ rw_cells bsegs m' S (strm_cells 0))
    (MS (DR (wz DEND_RA5) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) t3 t4 t5 t6) F (ret_pc (wz DEND_RA5)) fc None m (seg_rom bsegs)).
Proof using LO LOS SPH LAY ES SLO AsLO STAT.
  intros until m. intros FCZ MI ST FR CELLS ZS. rewrite (ret_pc_even DEND_RA5) by (unfold DEND_RA5; lia).
  unfold DR, DEND_RA5, dend_saved in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof M_EUS as EUS. pose proof M_EU as EU.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 64, sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. cbn [msg_ptr di_errmsg haI] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false. clear ZS.
  lstep.
  xsteps_to 0x9c2a4.
  unfold wint, BUSY_STATE, Z_DATA_ERROR, Z_OK.
  destruct (Z.eq_dec (ds_status sa) 113) as [E113|N113].
  -
    rewrite E113.
    change (Z.land ((Z.b2z (0 <? (113 + -113) mod 18446744073709551616) + -1) mod 18446744073709551616) 18446744073709551613) with 18446744073709551613.
    change ((if 113 =? 113 then -3 else 0) mod 2 ^ 64) with 18446744073709551613.
    zstep. do 8 lstep. lstep.
    release_frame FR ST sp.
    lstep.
    apply evt_done. eexists. split; [unfold ret_stF; do 15 eexists; exists (mkFc fc FCZ); reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold strm_cells, zs_pub. cbn [app]. cbn [msg_ptr di_errmsg haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
  - assert (NZ : 0 < (ds_status sa + -113) mod 18446744073709551616) by (destruct STAT as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; first [reflexivity| lia]).
    rewrite (proj2 (Z.ltb_lt _ _) NZ). cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. rewrite Z.land_0_l.
    replace (ds_status sa =? 113) with false by (symmetry; apply Z.eqb_neq; exact N113). change ((if false then -3 else 0) mod 2 ^ 64) with 0.
    zstep. do 8 lstep. lstep.
    release_frame FR ST sp.
    lstep.
    apply evt_done. eexists. split; [unfold ret_stF; do 15 eexists; exists (mkFc fc FCZ); reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold strm_cells, zs_pub. cbn [app]. cbn [msg_ptr di_errmsg haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.
End Mid.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Definition deflateEnd_cpsA2 (R : zrepsA) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F (fc : fcsr0) (m : word -> option byte) (S As Aw Ap Ah Ab : Z) (base : list (Z * Z)) (ds : DS za) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  Zlib_iface.zr_dA R m S (d_chunks As Aw Ap Ah Ab) ds -> rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ base ->
  d_end za ds <> Z_STREAM_ERROR ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateEnd m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint (d_end za ds)) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ (exists j : list byte, rw_cells bsegs m' S [CB 112 j])) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').

Local Transparent the_zapi.

Theorem deflateEnd_proofA2X : forall R : zrepsA,
  (forall m S ch ds, Zlib_iface.zr_dA R m S ch ds ->
     exists L sa, ch = dchunks L /\ dl_S L = S /\ DREPq haI bsegs m L sa (dz_z ds) /\ DREL sa ds /\ zstrm_okP (dz_z ds)) ->
  deflateEnd_cpsA2 R.
Proof.
  intros R RD. unfold deflateEnd_cpsA2.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S As Aw Ap Ah Ab base ds ni ai ti no ao to p1 p2 lo.
  intros FDO MST -> -> PUB ZR LV DE SOK ENV CRED. intros T c Hc Hk.
  destruct (RD _ _ _ _ ZR) as (L & sa & EQ & ES & DQ & DR & ZP). clear ZR.
  cbv [d_chunks dchunks z_dpend z_dhead z_dprev z_dwin z_dstate the_zapi zinst] in EQ, LV. injection EQ as EAb EAh EAp EAw EAs. subst Ab Ah Ap Aw As.
  assert (ERC' : d_end za ds = (if ds_status sa =? BUSY_STATE then Z_DATA_ERROR else ZIface.Z_OK) /\ deflateStateCheck sa = false).
  { cbv [d_end the_zapi zinst] in DE |- *. destruct (dend_rc_ok2 sa ds DR DE) as (CHK & E). split; [exact E| exact CHK]. }
  destruct ERC' as [ERC CHK].
  assert (STAT : ds_status sa = 42 \/ ds_status sa = 57 \/ ds_status sa = 69 \/ ds_status sa = 73 \/ ds_status sa = 91 \/ ds_status sa = 103 \/ ds_status sa = 113 \/ ds_status sa = 666).
  { pose proof (state_check_cases sa CHK) as CS. cbv zeta in CS. lia. }
  clear CHK DE DR RD.
  destruct DQ as ((p3 & resv & ZQ) & DSTm). destruct ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRM).
  destruct SOK as (S8 & (f & k & INf & Hf1 & Hf2) & ACC). unfold ZS_SIZEOF in Hf2, ACC. unfold ZA_STACK in LOR.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (st_lay _ _ _ _ _ _ DSTm) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FR1 & _ & _). pose proof (fs_size_nonneg k) as FSZ.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LV; cbn; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m (dl_As L) 5968 ART0 INs) as (_ & AsR & _).
  assert (G_LO : lo + 0x20000 <= sp_) by (unfold STACK_WIN in *; lia).
  assert (G_LOS : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_SPH : sp_ + 16 <= 2^47) by (unfold USTACK_TOP in SPT; lia).
  assert (G_SLO : S + 112 <= lo) by (unfold STACK_WIN in *; lia).
  assert (G_AsLO : dl_As L + 5968 <= lo) by (unfold STACK_WIN in *; lia).

  assert (CELLS : rw_cells bsegs m S (strm_cells (dz_z ds) p1 p2 p3 resv ni ai ti no ao to (dl_As L))).
  { unfold strm_cells. apply (rw_cells_app m S). split; [exact PUB|]. cbn [cells_size csize Nat.add zs_pub]. rewrite <- ES. exact ZQ. }
  assert (ZS : zsh bsegs m S 14) by (apply (zsh_of_acc m S 14 S8); [lia| lia| exact ACC]).
  destruct (st_A _ _ _ _ _ _ DSTm) as (h1 & h2 & h3 & h4 & h5 & GA).

  pose proof (dend_w1a sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 t3 t4 t5 t6 F fc m h1 h2 h3 h4 h5
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW INs CELLS ZS GA) as W.
  rewrite <- ESP in W. unfold e_deflateEnd in Hc. change 638960 with ZA_DEFLATE_END in Hc.
  walk_cps W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & ST1 & FR1' & CELLS1 & ZS1 & GA1) & Hc1'). clear Hc1.
  pose proof (dend_w1j sp_ S gp (wz TP_A) s7 s8 s9 s10 s11 sa STAT ra t0 t1 t2 a4 a5 a6 a7 s2 s6 t3 t4 t5 t6 F fc m1 MI1) as W.
  walk_cps W c1 Hc1' Σ MST. intros c2 Hc2.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (x13 & x14 & ->) & Hc2'). clear Hc2.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  pose proof (dend_w1b sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ ra t0 t1 t2 x13 x14 a5 a6 a7 s2 s6 t3 t4 t5 t6 F fc m1 h1 h2 h3 h4 h5 MI1 ART1 INs CELLS1 ZS1 GA1) as W.
  walk_cps W c2 Hc2' Σ MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (x13b & ->) & Hc3'). clear Hc3.

  set (FRC := dend_saved s6 s5 s4 s3 s2 s1 s0 ra) in FR1'.
  set (SC := strm_cells (dz_z ds) p1 p2 p3 resv ni ai ti no ao to (dl_As L)) in *.
  set (AC := dsA_cells L sa h1 h2 h3 h4 h5) in *.
  assert (EU64 : bv_unsigned (wz (sp_ + -64)) = sp_ + -64) by (apply unsigned_lit; lia).
  assert (SH14 : shad S + 14 <= shad (f + fs_size k)).
  { rewrite <- (shad_add8 S 14 S8). apply shad_mono. lia. }
  pose proof (shad_mono f S Hf1) as SHf.
  assert (KEEPT : forall live' (ma mb : mem), rt_pres live' (rt_frames RT Σ) (sp_ + -64) ma mb ->
    (rw_cells bsegs ma (sp_ + -64) FRC -> rw_cells bsegs mb (sp_ + -64) FRC)
    /\ (rw_cells bsegs ma S SC -> rw_cells bsegs mb S SC)
    /\ (zsh bsegs ma S 14 -> zsh bsegs mb S 14)
    /\ (In (dl_As L, 5968) live' -> rw_cells bsegs ma (dl_As L) AC -> rw_cells bsegs mb (dl_As L) AC)).
  { intros live' ma mb PR. split; [| split; [| split]].
    - intros H. apply (rw_cells_agree bsegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst FRC. unfold dend_saved. cbn [cells_size csize Nat.add]. lia.
      + intros x Hx. left. subst FRC. unfold dend_saved in Hx. cbn [cells_size csize Nat.add] in Hx. unfold USTACK_TOP. lia.
    - intros H. apply (rw_cells_agree bsegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst SC. unfold strm_cells, zs_pub. cbn [cells_size csize Nat.add app]. lia.
      + intros x Hx. subst SC. unfold strm_cells, zs_pub in Hx. cbn [cells_size csize Nat.add app] in Hx.
        right; right; right; left. exists f, k. split; [exact INf| lia].
    - intros H. apply (zsh_agree bsegs ma mb S 14 H). intros a Ha. apply PR. unfold wa. rewrite unsigned_lit by (unfold shad, SHB in *; lia).
      right; right; right; right. exists f, k. split; [exact INf|]. change (Z.of_nat 14) with 14 in Ha. lia.
    - intros HIN H. apply (rw_cells_agree bsegs ma mb _ _ H). apply (agree_iv_of_pw _ ma mb _ _ PR); [lia| |].
      + subst AC. unfold dsA_cells. cbn [cells_size csize Nat.add]. lia.
      + intros x Hx. subst AC. unfold dsA_cells in Hx. cbn [cells_size csize Nat.add] in Hx. right; right; left. exists (dl_As L), 5968. split; [exact HIN| lia]. }

  eapply (cps_realizes bsegs _ _ T c3).
  { apply (FREE Σ PMc (wz DEND_RA1) (wz (sp_ + -64)) gp (wz TP_A) t0 t1 t2 (wz (S + 56)) (wz (S + 72)) (wz (dl_Ab L)) (wz (dl_Ab L)) (wz ZA_ZCFREE) x13b x14 a5 a6 a7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
             (dl_Ab L) 65536 lo FDO MST).
    - rewrite LV. cbn. left. reflexivity.
    - reflexivity.
    - reflexivity.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EU64. split; [exact ST1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA1; lia). unfold DEND_RA1, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc3'. }
  clear Hc3'. intros c4 (Σ1 & v1 & Hc4 & LV1 & FRS1 & SP1 & VS1 & CR1).
  destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & (m2 & RS4 & (ART2 & MI2 & ST2) & PRES2) & Hc4'). clear Hc4.
  destruct RS4 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
  rewrite EU64 in ST2, PRES2.
  rewrite LV in LV1. rewrite (live_remove_hd (dl_Ab L) 65536) in LV1 by (exact (xf_live_nodup RT AXF Σ m [] (dl_Ab L) 65536 _ ART0 LV)).
  destruct (KEEPT _ m1 m2 PRES2) as (K1 & K2 & K3 & K4).
  pose proof (K1 FR1') as FR2. pose proof (K2 CELLS1) as CELLS2. pose proof (K3 ZS1) as ZS2.
  pose proof (K4 ltac:(rewrite LV1; cbn; do 3 right; left; reflexivity) GA1) as GA2. clear K1 K2 K3 K4 FR1' CELLS1 ZS1 GA1.
  assert (INs1 : In (dl_As L, 5968) (rt_live RT Σ1)) by (rewrite LV1; cbn; do 3 right; left; reflexivity).

  pose proof (dend_w2 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ1 u0 u1 u2 v1 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc m2 h1 h2 h3 h4 h5 MI2 ART2 INs1 CELLS2 ZS2 GA2) as W.
  walk_cps W c4 Hc4' Σ1 MST. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & (x13c & ->) & Hc5'). clear Hc5 Hc4'.
  eapply (cps_realizes bsegs _ _ T c5).
  { apply (FREE Σ1 PMc (wz DEND_RA2) (wz (sp_ + -64)) gp (wz TP_A) u0 u1 u2 (wz (S + 56)) (wz (S + 72)) (wz (dl_Ah L)) (wz (dl_Ah L)) (wz ZA_ZCFREE) x13c b4 b5 b6 b7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2
             (dl_Ah L) 65536 lo FDO MST).
    - rewrite LV1. cbn. left. reflexivity.
    - reflexivity.
    - reflexivity.
    - exact ART2.
    - exact MI2.
    - unfold call_ok. rewrite EU64, SP1. split; [exact ST2|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA2; lia). unfold DEND_RA2, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc5'. }
  clear Hc5'. intros c6 (Σ2 & v2 & Hc6 & LV2 & FRS2 & SP2 & VS2 & CR2).
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m3 & RS6 & (ART3 & MI3 & ST3) & PRES3) & Hc6'). clear Hc6.
  destruct RS6 as (v0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
  rewrite EU64 in ST3, PRES3. rewrite FRS1 in PRES3. rewrite FRS1 in FRS2. rewrite SP1 in SP2. rewrite CR1 in CR2.
  rewrite LV1 in LV2. rewrite (live_remove_hd (dl_Ah L) 65536) in LV2 by (exact (xf_live_nodup RT AXF Σ1 m2 [] (dl_Ah L) 65536 _ ART2 LV1)).
  destruct (KEEPT _ m2 m3 PRES3) as (K1 & K2 & K3 & K4).
  pose proof (K1 FR2) as FR3. pose proof (K2 CELLS2) as CELLS3. pose proof (K3 ZS2) as ZS3.
  pose proof (K4 ltac:(rewrite LV2; cbn; do 2 right; left; reflexivity) GA2) as GA3. clear K1 K2 K3 K4 FR2 CELLS2 ZS2 GA2.
  assert (INs2 : In (dl_As L, 5968) (rt_live RT Σ2)) by (rewrite LV2; cbn; do 2 right; left; reflexivity).

  pose proof (dend_w3 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ2 v0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F3 fc m3 h1 h2 h3 h4 h5 MI3 ART3 INs2 CELLS3 ZS3 GA3) as W.
  walk_cps W c6 Hc6' Σ2 MST. intros c7 Hc7.
  destruct (ASTA_unpack RT Σ2 _ _ c7 Hc7) as (ms7 & (x13d & ->) & Hc7'). clear Hc7 Hc6'.
  eapply (cps_realizes bsegs _ _ T c7).
  { apply (FREE Σ2 PMc (wz DEND_RA3) (wz (sp_ + -64)) gp (wz TP_A) v0 w1 w2 (wz (S + 56)) (wz (S + 72)) (wz (dl_Ap L)) (wz (dl_Ap L)) (wz ZA_ZCFREE) x13d d4 d5 d6 d7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 w3 w4 w5 w6 F3 fc m3
             (dl_Ap L) 65536 lo FDO MST).
    - rewrite LV2. cbn. left. reflexivity.
    - reflexivity.
    - reflexivity.
    - exact ART3.
    - exact MI3.
    - unfold call_ok. rewrite EU64, SP2. split; [exact ST3|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA3; lia). unfold DEND_RA3, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc7'. }
  clear Hc7'. intros c8 (Σ3 & v3 & Hc8 & LV3 & FRS3 & SP3 & VS3 & CR3).
  destruct (ASTA_unpack RT Σ3 _ _ c8 Hc8) as (ms8 & (m4 & RS8 & (ART4 & MI4 & ST4) & PRES4) & Hc8'). clear Hc8.
  destruct RS8 as (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F4 & ->).
  rewrite EU64 in ST4, PRES4. rewrite FRS2 in PRES4. rewrite FRS2 in FRS3. rewrite SP2 in SP3. rewrite CR2 in CR3.
  rewrite LV2 in LV3. rewrite (live_remove_hd (dl_Ap L) 65536) in LV3 by (exact (xf_live_nodup RT AXF Σ2 m3 [] (dl_Ap L) 65536 _ ART3 LV2)).
  destruct (KEEPT _ m3 m4 PRES4) as (K1 & K2 & K3 & K4).
  pose proof (K1 FR3) as FR4. pose proof (K2 CELLS3) as CELLS4. pose proof (K3 ZS3) as ZS4.
  pose proof (K4 ltac:(rewrite LV3; cbn; right; left; reflexivity) GA3) as GA4. clear K1 K2 K3 K4 FR3 CELLS3 ZS3 GA3.
  assert (INs3 : In (dl_As L, 5968) (rt_live RT Σ3)) by (rewrite LV3; cbn; right; left; reflexivity).

  pose proof (dend_w4 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                Σ3 y0 y1 y2 v3 e1 e2 e3 e4 e5 e6 e7 y3 y4 y5 y6 F4 fc m4 h1 h2 h3 h4 h5 MI4 ART4 INs3 CELLS4 ZS4 GA4) as W.
  walk_cps W c8 Hc8' Σ3 MST. intros c9 Hc9.
  destruct (ASTA_unpack RT Σ3 _ _ c9 Hc9) as (ms9 & (x13e & ->) & Hc9'). clear Hc9 Hc8'.
  eapply (cps_realizes bsegs _ _ T c9).
  { apply (FREE Σ3 PMc (wz DEND_RA4) (wz (sp_ + -64)) gp (wz TP_A) y0 y1 y2 (wz (S + 56)) (wz (S + 72)) (wz (dl_Aw L)) (wz (dl_Aw L)) (wz ZA_ZCFREE) x13e e4 e5 e6 e7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 y3 y4 y5 y6 F4 fc m4
             (dl_Aw L) 65536 lo FDO MST).
    - rewrite LV3. cbn. left. reflexivity.
    - reflexivity.
    - reflexivity.
    - exact ART4.
    - exact MI4.
    - unfold call_ok. rewrite EU64, SP3. split; [exact ST4|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA4; lia). unfold DEND_RA4, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc9'. }
  clear Hc9'. intros c10 (Σ4 & v4 & Hc10 & LV4 & FRS4 & SP4 & VS4 & CR4).
  destruct (ASTA_unpack RT Σ4 _ _ c10 Hc10) as (ms10 & (m5 & RS10 & (ART5 & MI5 & ST5) & PRES5) & Hc10'). clear Hc10.
  destruct RS10 as (z0 & z1 & z2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & z3 & z4 & z5 & z6 & F5 & ->).
  rewrite EU64 in ST5, PRES5. rewrite FRS3 in PRES5. rewrite FRS3 in FRS4. rewrite SP3 in SP4. rewrite CR3 in CR4.
  rewrite LV3 in LV4. rewrite (live_remove_hd (dl_Aw L) 65536) in LV4 by (exact (xf_live_nodup RT AXF Σ3 m4 [] (dl_Aw L) 65536 _ ART4 LV3)).
  destruct (KEEPT _ m4 m5 PRES5) as (K1 & K2 & K3 & K4).
  pose proof (K1 FR4) as FR5. pose proof (K2 CELLS4) as CELLS5. pose proof (K3 ZS4) as ZS5.
  pose proof (K4 ltac:(rewrite LV4; cbn; left; reflexivity) GA4) as GA5. clear K1 K2 K3 K4 FR4 CELLS4 ZS4 GA4.
  assert (INs4 : In (dl_As L, 5968) (rt_live RT Σ4)) by (rewrite LV4; cbn; left; reflexivity).

  pose proof (dend_w5 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO
                z0 z1 z2 v4 g1 g2 g3 g4 g5 g6 g7 z3 z4 z5 z6 F5 fc m5 MI5 CELLS5 ZS5) as W.
  walk_cps W c10 Hc10' Σ4 MST. intros c11 Hc11.
  destruct (ASTA_unpack RT Σ4 _ _ c11 Hc11) as (ms11 & (x11f & -> & _) & Hc11'). clear Hc11 Hc10'.
  eapply (cps_realizes bsegs _ _ T c11).
  { apply (FREE Σ4 PMc (wz DEND_RA5) (wz (sp_ + -64)) gp (wz TP_A) z0 z1 z2 (wz (S + 56)) (wz (S + 72)) (wz (dl_As L)) (wz (dl_As L)) (wz ZA_ZCFREE) g3 g4 g5 g6 g7
             (wz (S + 80)) (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) (wz (ds_status sa)) s7 s8 s9 s10 s11 z3 z4 z5 z6 F5 fc m5
             (dl_As L) 5968 lo FDO MST).
    - exact INs4.
    - reflexivity.
    - reflexivity.
    - exact ART5.
    - exact MI5.
    - unfold call_ok. rewrite EU64, SP4. split; [exact ST5|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia|].
      clear - SPA G_LO. Z.div_mod_to_equations. lia.
    - apply unwind_ok_ch. apply unwind_ok_low; [| rewrite EU64, unsigned_lit by lia; lia].
      rewrite unsigned_lit by (unfold DEND_RA5; lia). unfold DEND_RA5, ALLOC_RAS. cbn. repeat (first [ left; reflexivity | right ]).     }
  { exact Hc11'. }
  clear Hc11'. intros c12 (Σ5 & v5 & Hc12 & LV5 & FRS5 & SP5 & VS5 & CR5).
  destruct (ASTA_unpack RT Σ5 _ _ c12 Hc12) as (ms12 & (m6 & RS12 & (ART6 & MI6 & ST6) & PRES6) & Hc12'). clear Hc12.
  destruct RS12 as (q0 & q1 & q2 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & q3 & q4 & q5 & q6 & F6 & ->).
  rewrite EU64 in ST6, PRES6. rewrite FRS4 in PRES6. rewrite FRS4 in FRS5. rewrite SP4 in SP5. rewrite CR4 in CR5.
  rewrite LV4 in LV5. rewrite (live_remove_hd (dl_As L) 5968) in LV5 by (exact (xf_live_nodup RT AXF Σ4 m5 [] (dl_As L) 5968 _ ART5 LV4)).
  destruct (KEEPT _ m5 m6 PRES6) as (K1 & K2 & K3 & _).
  pose proof (K1 FR5) as FR6. pose proof (K2 CELLS5) as CELLS6. pose proof (K3 ZS5) as ZS6. clear K1 K2 K3 FR5 CELLS5 ZS5 GA5.

  subst FRC.
  pose proof (dend_w6 sp_ lo S gp (wz TP_A) s7 s8 s9 s10 s11 L sa (dz_z ds) p1 p2 p3 resv ni ai ti no ao to G_LO G_LOS G_SPH LAY ES G_SLO G_AsLO STAT
                q0 q1 q2 v5 i1 i2 i3 i4 i5 i6 i7 q3 q4 q5 q6 s6 s5 s4 s3 s2 s1 s0 ra F6 fc m6 (fc_ok fc) MI6 ST6 FR6 CELLS6 ZS6) as W.
  walk_cps W c12 Hc12' Σ5 MST. intros c13 Hc13. clear Hc12'.

  apply Hk. exists Σ5. split; [| split; [exact LV5| split; [exact FRS5| split; [exact SP5| rewrite CR5; unfold ZA_END_COST; lia]]]].
  eapply ASTA_conseq; [exact Hc13|]. intros ms (m7 & RS7 & MU7 & WM7 & MI7 & ST7 & CELLS7).
  exists m7. split; [rewrite ESP, ERC; exact RS7|].
  split.
  { split; [| split; [exact MI7| exact ST7]].
    apply (ART_of_munch RT AF Σ5 m6 m7 [(sp_ - 64, sp_); (S + 56, S + 64)] lo ART6); [rewrite SP5; exact LOW| exact MU7| exact WM7|].
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists f, k. rewrite FRS5. split; [exact INf| lia]. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (Ho & _). unfold ZS_SIZEOF in Ho.
    pose proof (aclient_low' RT AF Σ m base (rt_frames RT Σ) sp_ lo (bv_unsigned a) ART0 LOW ltac:(intros e He; rewrite LV; do 5 right; exact He) ltac:(auto) Ha) as AL.
    assert (HB : forall live', (forall e, In e base -> In e live') -> aclient live' (rt_frames RT Σ) (sp_ + -64) (bv_unsigned a)).
    { intros live' HL. apply (aclient_mono base (rt_frames RT Σ) sp_); [exact Ha| exact HL| auto| lia]. }
    rewrite (MU7 a) by (cbn [outside]; split; [lia| split; [lia| exact I]]).
    rewrite (PRES6 a) by (apply HB; intros e He; rewrite LV5; exact He).
    rewrite (PRES5 a) by (apply HB; intros e He; rewrite LV4; right; exact He).
    rewrite (PRES4 a) by (apply HB; intros e He; rewrite LV3; right; right; exact He).
    rewrite (PRES3 a) by (apply HB; intros e He; rewrite LV2; right; right; right; exact He).
    rewrite (PRES2 a) by (apply HB; intros e He; rewrite LV1; do 4 right; exact He).
    apply MU1. cbn [outside]. split; [lia| exact I]. }
  destruct (rw_cells_forget bsegs m7 S _ CELLS7) as (j & Hj). exists j.
  unfold strm_cells, zs_pub in Hj. cbn [cells_size csize Nat.add app length] in Hj. exact Hj.
Qed.

End DEND.

