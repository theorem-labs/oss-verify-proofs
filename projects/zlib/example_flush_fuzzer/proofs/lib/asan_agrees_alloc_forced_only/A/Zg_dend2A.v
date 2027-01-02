(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the lemma deflateEnd_proofA2X, which no proof uses, is taken out; the faster
   step tactics of Lib/WalkMem.v are loaded; comments that say nothing about the proof are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe HarnessSmall ZApiInst DeflateTaintRel ZTaint BoundPat.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA Z_zrdA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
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

Definition ZA_DEFLATE_END : Z := 0x85e3c.

Definition DEND_RA1 : Z := 0x85f88.
Definition DEND_RA2 : Z := 0x85fd8.
Definition DEND_RA3 : Z := 0x86028.
Definition DEND_RA4 : Z := 0x86078.
Definition DEND_RA5 : Z := 0x860ac.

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

Definition dend_saved (s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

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
Variables (sp lo S : Z) (gp tp s8 s9 s10 s11 : word) (L : dlay) (sa : deflate_state) (z : zstrm).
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

Definition DR (x1 t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 x18 x22 x23 t3 t4 t5 t6 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -80)) gp tp t0 t1 t2 (wz (S + 56)) (wz (S + 72)) x10 x11 x12 x13 x14 a5 a6 a7
      x18 (wz SHB) (wz (Z.shiftr (S + 56) 3 + SHB)) (wz (Z.shiftr (S + 72) 3 + SHB)) x22 x23 s8 s9 s10 s11 t3 t4 t5 t6.

Lemma M_EU : bv_unsigned (wz sp) = sp. Proof. apply unsigned_lit. lia. Qed.

Lemma M_EUS : bv_unsigned (wz S) = S. Proof. pose proof (dlayA_ranges haI L LAY). apply unsigned_lit. lia. Qed.

Lemma dend_w1a : forall (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells asegs m S (strm_cells (dl_As L)) -> zsh asegs m S 14 ->
  rw_cells asegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (m1 : mem) (j : list byte),
      ms = MS (DR ra t0 t1 t2 (wz S) (wz (-2)) (wz (ds_status sa)) (wz 0) a4 a5 a6 a7 s2 s6 s7 t3 t4 t5 t6) F (wz 0x85efc) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 80, sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -80)
      /\ rw_cells asegs m1 (sp + -80) (CB 8 j :: dend_saved s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (strm_cells (dl_As L)) /\ zsh asegs m1 S 14 /\ rw_cells asegs m1 (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DEFLATE_END) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros ST CC MI HA LOW INs CELLS ZS GA. unfold ZA_DEFLATE_END, DR, dend_saved.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _). pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof M_EU as EU. pose proof M_EUS as EUS. pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 80, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 80, sp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. cbn [msg_ptr di_errmsg haI] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold dsA_cells in GA. rewrite ES in GA.
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.

  do 10 lstep. lstep. lstep. if_false.

  lstep. lstep. clear G1. lstep.

  xsteps_to 0x85e84. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0x85ea0. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0x85ebc. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0x85ed4. zstep. zstep. if_false. zstep. zstep. if_false.

  xsteps_to 0x85ef0. zstep. zstep. if_false. zstep. rewrite (sx32_wz (ds_status sa)) by lia.
  apply evt_done. exists m0, (firstn 8 junk). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [| split; [exact ZS| unfold dsA_cells; rewrite ES; exact GA]].
  unfold strm_cells, zs_pub. cbn [app]. cbn [msg_ptr di_errmsg haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.

Lemma dend_w1j : forall (x1 t0 t1 t2 x14 a5 a6 a7 x18 x22 x23 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m ->
  evt asegs (fun ms => exists x13' x14' : word,
      ms = MS (DR x1 t0 t1 t2 (wz S) (wz (-2)) (wz (ds_status sa)) x13' x14' a5 a6 a7 x18 x22 x23 t3 t4 t5 t6) F (wz 0x85f1c) fc None m (seg_rom asegs))
    (MS (DR x1 t0 t1 t2 (wz S) (wz (-2)) (wz (ds_status sa)) (wz 0) x14 a5 a6 a7 x18 x22 x23 t3 t4 t5 t6) F (wz 0x85efc) fc None m (seg_rom asegs)).
Proof using STAT.
  intros until m. intros MI. unfold DR.
  destruct STAT as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; xsteps_to 0x85f1c; apply evt_done; do 2 eexists; reflexivity.
Qed.

Lemma dend_w1b : forall (Σ : rts RT) (x1 t0 t1 t2 x13 x14 a5 a6 a7 x18 x22 x23 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv asegs m -> ART RT Σ m -> In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells asegs m S (strm_cells (dl_As L)) -> zsh asegs m S 14 -> rw_cells asegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists x13' : word,
      ms = MS (DR (wz DEND_RA1) t0 t1 t2 (wz (dl_Ab L)) (wz (dl_Ab L)) (wz ZA_ZCFREE) x13' x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) (wz S) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom asegs))
    (MS (DR x1 t0 t1 t2 (wz S) (wz (-2)) (wz (ds_status sa)) x13 x14 a5 a6 a7 x18 x22 x23 t3 t4 t5 t6) F (wz 0x85f1c) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros MI HA INs CELLS ZS GA. unfold DR, DEND_RA1, e_free, ZA_ZCFREE.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof M_EUS as EUS. assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. cbn [msg_ptr di_errmsg haI] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold dsA_cells in GA. rewrite ES in GA.
  zhide.

  zstep. zstep. if_false. zstep.
  xsteps_to 0x85f34. zstep. zstep. if_false.
  xsteps_to 0x85f48. zstep. zstep. if_false.
  zstep. zstep. rewrite (sx32_wz (ds_status sa)) by lia.
  zstep. zstep. zstep. if_false.

  zstep. zstep. if_false. xsteps_to 0x85f74. zstep. zstep. if_false.
  zstep. zstep. zstep.

  zstep. zstep.
  apply evt_done. eexists. reflexivity.
Qed.

Definition w234_post (raN ptr : Z) (t0 t1 t2 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state -> Prop :=
  fun ms => exists x13' : word,
    ms = MS (DR (wz raN) t0 t1 t2 (wz ptr) (wz ptr) (wz ZA_ZCFREE) x13' x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) (wz S) t3 t4 t5 t6)
            F (wz e_free) fc None m (seg_rom asegs).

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

  zstep; zstep; zstep; if_false; zstep;
  zstep; zstep; zstep; zstep; zstep; if_false; zstep; zstep; if_false;

  zstep; zstep; if_false; zstep; zstep; zstep; zstep; if_false;
  zstep; zstep; zstep; zstep; zstep;
  apply evt_done; eexists; reflexivity.

Lemma dend_w2 : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv asegs m -> ART RT Σ m -> In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells asegs m S (strm_cells (dl_As L)) -> zsh asegs m S 14 -> rw_cells asegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt asegs (w234_post DEND_RA2 (dl_Ah L) t0 t1 t2 x14 a5 a6 a7 t3 t4 t5 t6 F fc m)
    (MS (DR (wz DEND_RA1) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) (wz S) t3 t4 t5 t6) F (ret_pc (wz DEND_RA1)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros MI HA INs CELLS ZS GA. rewrite (ret_pc_even DEND_RA1) by (unfold DEND_RA1; lia). w234_tac MI HA INs CELLS ZS GA.
Qed.

Lemma dend_w3 : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv asegs m -> ART RT Σ m -> In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells asegs m S (strm_cells (dl_As L)) -> zsh asegs m S 14 -> rw_cells asegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt asegs (w234_post DEND_RA3 (dl_Ap L) t0 t1 t2 x14 a5 a6 a7 t3 t4 t5 t6 F fc m)
    (MS (DR (wz DEND_RA2) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) (wz S) t3 t4 t5 t6) F (ret_pc (wz DEND_RA2)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros MI HA INs CELLS ZS GA. rewrite (ret_pc_even DEND_RA2) by (unfold DEND_RA2; lia). w234_tac MI HA INs CELLS ZS GA.
Qed.

Lemma dend_w4 : forall (Σ : rts RT) (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv asegs m -> ART RT Σ m -> In (dl_As L, 5968) (rt_live RT Σ) ->
  rw_cells asegs m S (strm_cells (dl_As L)) -> zsh asegs m S 14 -> rw_cells asegs m (dl_As L) (dsA_cells L sa h1 h2 h3 h4 h5) ->
  evt asegs (w234_post DEND_RA4 (dl_Aw L) t0 t1 t2 x14 a5 a6 a7 t3 t4 t5 t6 F fc m)
    (MS (DR (wz DEND_RA3) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) (wz S) t3 t4 t5 t6) F (ret_pc (wz DEND_RA3)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO STAT.
  intros until h5. intros MI HA INs CELLS ZS GA. rewrite (ret_pc_even DEND_RA3) by (unfold DEND_RA3; lia). w234_tac MI HA INs CELLS ZS GA.
Qed.

Lemma dend_w5 : forall (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv asegs m -> rw_cells asegs m S (strm_cells (dl_As L)) -> zsh asegs m S 14 ->
  evt asegs (fun ms => exists x11' : word,
      ms = MS (DR (wz DEND_RA5) t0 t1 t2 (wz (dl_As L)) (wz (dl_As L)) (wz ZA_ZCFREE) x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) (wz S) t3 t4 t5 t6)
              F (wz e_free) fc None m (seg_rom asegs) /\ x11' = x11')
    (MS (DR (wz DEND_RA4) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) (wz S) t3 t4 t5 t6) F (ret_pc (wz DEND_RA4)) fc None m (seg_rom asegs)).
Proof using LO LOS SPH LAY ES SLO AsLO.
  intros until m. intros MI CELLS ZS. rewrite (ret_pc_even DEND_RA4) by (unfold DEND_RA4; lia).
  unfold DR, DEND_RA4, DEND_RA5, e_free, ZA_ZCFREE.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof M_EUS as EUS.
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. cbn [msg_ptr di_errmsg haI] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. if_false. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. exists x11. split; reflexivity.
Qed.

Lemma dend_w6 : forall (t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 t3 t4 t5 t6 : word) (c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte) F fc (m : mem),
  mem_inv asegs m -> stk asegs m lo (sp + -80) ->
  rw_cells asegs m (sp + -80) (CB 8 j :: dend_saved c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m S (strm_cells (dl_As L)) -> zsh asegs m S 14 ->
  evt asegs (fun ms => exists m' : mem, ret_st cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 (wint (if ds_status sa =? BUSY_STATE then Z_DATA_ERROR else Z_OK)) m' ms
      /\ munch [(sp - 80, sp); (S + 56, S + 64)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp
      /\ rw_cells asegs m' S (strm_cells 0))
    (MS (DR (wz DEND_RA5) t0 t1 t2 x10 x11 x12 x13 x14 a5 a6 a7 (wz (S + 80)) (wz (ds_status sa)) (wz S) t3 t4 t5 t6) F (ret_pc (wz DEND_RA5)) fc None m (seg_rom asegs)).
Proof using LO LOS SPH LAY ES SLO AsLO STAT.
  intros until m. intros MI ST FR CELLS ZS. rewrite (ret_pc_even DEND_RA5) by (unfold DEND_RA5; lia).
  unfold DR, DEND_RA5, dend_saved in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof M_EUS as EUS. pose proof M_EU as EU.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 80, sp); (S + 56, S + 64)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold strm_cells, zs_pub in CELLS. cbn [app] in CELLS. cbn [msg_ptr di_errmsg haI] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  zhide.
  zstep. zstep. if_false. clear ZS.
  lstep.
  xsteps_to 0x860c8.
  unfold wint, BUSY_STATE, Z_DATA_ERROR, Z_OK.
  destruct (Z.eq_dec (ds_status sa) 113) as [E113|N113].
  -
    rewrite E113.
    change (Z.land ((Z.b2z (0 <? (113 + -113) mod 18446744073709551616) + -1) mod 18446744073709551616) 18446744073709551613) with 18446744073709551613.
    change ((if 113 =? 113 then -3 else 0) mod 2 ^ 64) with 18446744073709551613.
    zstep. do 9 lstep. lstep.
    release_frame FR ST sp.
    lstep.
    apply evt_done. eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold strm_cells, zs_pub. cbn [app]. cbn [msg_ptr di_errmsg haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
  - assert (NZ : 0 < (ds_status sa + -113) mod 18446744073709551616) by (destruct STAT as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; first [reflexivity| lia]).
    rewrite (proj2 (Z.ltb_lt _ _) NZ). cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. rewrite Z.land_0_l.
    replace (ds_status sa =? 113) with false by (symmetry; apply Z.eqb_neq; exact N113). change ((if false then -3 else 0) mod 2 ^ 64) with 0.
    zstep. do 9 lstep. lstep.
    release_frame FR ST sp.
    lstep.
    apply evt_done. eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold strm_cells, zs_pub. cbn [app]. cbn [msg_ptr di_errmsg haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. exact CELLS.
Qed.
End Mid.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Definition deflateEnd_cpsA2 (R : zrepsA) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : word -> option byte) (S As Aw Ap Ah Ab : Z) (base : list (Z * Z)) (ds : DS za) (ni ai ti no ao to : Z) (p1 p2 : list byte) (lo : Z),
  fdfs_only PMc -> mat_stable PMc ->
  a0 = wz S -> tp = wz TP_A ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2) ->
  Zlib_iface.zr_dA R m S (d_chunks As Aw Ap Ah Ab) ds -> rt_live RT Σ = d_chunks As Aw Ap Ah Ab ++ base ->
  d_end za ds <> Z_STREAM_ERROR ->
  strm_ok RT Σ m S -> za_env RT Σ m sp lo -> ZA_END_COST <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc e_deflateEnd m)))
    (fun c => exists (Σ' : rts RT),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint (d_end za ds)) m' ms
         /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m'
         /\ rt_pres_fp base (rt_frames RT Σ) (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m'
         /\ (exists j : list byte, rw_cells asegs m' S [CB 112 j])) c
       /\ rt_live RT Σ' = base /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - ZA_END_COST <= rt_credit RT Σ').

Local Transparent the_zapi.

End DEND.
