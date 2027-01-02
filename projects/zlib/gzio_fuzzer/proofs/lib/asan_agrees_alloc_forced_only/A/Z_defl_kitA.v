(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_stackmalloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 146 of its 163 lines of code are new or changed and 649 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_defl_kitA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Notation gsh a := (Z.shiftr a 3 + SHB).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Definition ZA_DEFL_EPI : Z := 0x90f88.  (* FIXED: 1.4's epilogue (ld ra,328(sp)); 0x903ac is a branch to an asan report *)
Definition ZA_DEFL_LF : Z := 0x90f7c.
Definition ZA_DEFL_OK : Z := 0x90f68.
Definition ZA_DEFL_SE : Z := 0x90fc4.
Definition ZA_DEFL_P1 : Z := 0x8e7ec.
Definition ZA_DEFL_DISP : Z := 0x8ea0c.
Definition ZA_DEFL_CHAIN : Z := 0x8ee58.
Definition ZA_DEFL_B90 : Z := 0x906c0.
Definition ZA_DEFL_B98 : Z := 0x906d8.
Definition ZA_DEFL_FIN : Z := 0x90d60.
Definition ZA_GOT_ERRMSG : Z := 0xc6dc8.
Definition ZA_ERRMSG : Z := 0xc5e80.
Definition ZA_CFG6_FUNC : Z := 0xc5e28.

Definition deflA_saved (r : sregs) : list cell :=
  [C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition spE (L : dlay) (j0 j96 j104 j112 j120 j128 j160 j168 j176 j184 j192 j200 j208 j224 : list byte) : list cell :=
  [CB 96 j0; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120; CB 32 j128; CB 8 j160; CB 8 j168; CB 8 j176; CB 8 j184; CB 8 j192; CB 8 j200;
   CB 8 j208; C8 (wz (gsh (dl_S L + 32))); CB 8 j224].

Definition spP (L : dlay) (flush : Z) (j0 j120 j128 j192 j200 j208 : list byte) : list cell :=
  [CB 96 j0; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz (gsh (dl_As L + 76))); CB 8 j120; CB 32 j128;
   C8 (wz flush); C8 (wz (gsh (dl_S L + 24))); C8 (wz (gsh (dl_As L + 8))); C8 (wz (dl_As L + 8));
   CB 8 j192; CB 8 j200; CB 8 j208; C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L))].

Definition spF (L : dlay) (flush : Z) (j0 j128 : list byte) : list cell :=
  [CB 96 j0; C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8)); C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L)); CB 32 j128;
   C8 (wz flush); C8 (wz (gsh (dl_S L + 24))); C8 (wz (gsh (dl_As L + 8))); C8 (wz (dl_As L + 8));
   C8 (wz (gsh (dl_As L + 40))); C8 (wz (dl_As L + 40)); C8 (wz (dl_S L + 32)); C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L))].

Definition deflA_W (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl := slow_W L rest0 lo (bv_unsigned (r_sp r)).

Section KIT.
Variable RT : rt_sig.

Record defl_ctxA (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkDctxA {
  dc_lo : lo + ZA_DEFL_STACK <= bv_unsigned (r_sp r);
  dc_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dc_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  dc_los : 0x7fff7f800000 <= lo;
  dc_lay : dlay_okA haI L;
  dc_bel : dlay_below L lo (bv_unsigned (r_sp r));
  dc_io : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r));
  dc_din : din asegs me L inp;
  dc_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  dc_sp0 : bv_unsigned (r_sp r) <= rt_ceil RT Σ0;
  dc_live : forall c, In c (dchunks L) -> In c (rt_live RT Σ0);
  dc_frame : shome (rt_live RT Σ0) (rt_frames RT Σ0) (dchunks L) (dl_S L);
  dc_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  dc_inch : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 (bv_unsigned (r_sp r)) (dl_NI L) (zlength inp);
  dc_outch : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0));
  dc_fl : flush = Z_NO_FLUSH \/ flush = Z_FINISH;
  dc_credit : ZA_DEFL_COST <= rt_credit RT Σ0;
  dc_tp : r_tp r = wz TP_A }.

Definition DINVA (Σ0 : rts RT) (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (Σ : rts RT) (c : Z) (X : deflate_state) (spc : list cell) (m : mem) : Prop :=
  DREP haI asegs m L X /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells asegs m (bv_unsigned (r_sp r) + -336) (spc ++ deflA_saved r)
  /\ denvA RT Σ m L (bv_unsigned (r_sp r) + -336) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m
  /\ wmono asegs me m /\ za_same RT Σ0 Σ c.

Lemma za_same_trans : forall Σ0 Σ Σ' c cost, za_same RT Σ0 Σ c -> za_same RT Σ Σ' cost -> za_same RT Σ0 Σ' (c + cost).
Proof. intros Σ0 Σ Σ' c cost (A1 & A2 & A3 & A5 & A4) (B1 & B2 & B3 & B5 & B4). unfold za_same. rewrite B1, B2, B3, B5. repeat split; try assumption. lia. Qed.

Section CTX.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : fcsr0) (me : mem).
Let fbw : word := wz (bv_unsigned (r_sp r) + -336).
Let DI := DINVA Σ0 L rest0 lo r me.

Definition DKE (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word)
         (spc : list cell) (m' : mem),
    DI Σ c X spc m' -> cells_size spc = 232%nat ->
    evt asegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 w y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 (wz (dl_S L + 56)) y24 y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFL_EPI) fc None m' (seg_rom asegs)).

Definition DK1 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y7 y8 y10 y13 y15 y19 y20 y21 y22 y25 y28 y29 y30 y31 : word)
         (j0 j96 j104 j112 j120 j128 j160 j168 j176 j184 j192 j200 j208 j224 : list byte) (m' : mem),
    DI Σ c X (spE L j0 j96 j104 j112 j120 j128 j160 j168 j176 j184 j192 j200 j208 j224) m' ->
    evt asegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) (wz (dl_S L + 8)) (wz (gsh (dl_S L + 8))) y7 y8 (wz (gsh (dl_S L + 24))) y10 (wz flush) (wz (dl_S L)) y13
                         (wz (cs_avail_in (ds_strm X))) y15 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) (wz SHB) y19 y20 y21 y22 (wz (dl_S L + 56))
                         (wz (dl_S L + 24)) y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFL_P1) fc None m' (seg_rom asegs)).

Definition DKB (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y12 y14 y15 y16 y17 y19 y20 y28 y29 y30 y31 : word)
         (j0 j120 j128 j192 j200 j208 : list byte) (m' : mem),
    DI Σ c X (spP L flush j0 j120 j128 j192 j200 j208) m' ->
    evt asegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (gsh (dl_As L + 8))) (wz flush) y12 (wz (dl_S L)) y14 y15 y16 y17 (wz SHB) y19 y20
                         (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFL_DISP) fc None m' (seg_rom asegs)).

Definition DKG (pc : Z) (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (x10 : word) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y12 y14 y15 y16 y17 y19 y20 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128) m' ->
    evt asegs Q (MS (mkR y1 fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 x10 (wz flush) y12 (wz (dl_S L)) y14 y15 y16 y17 (wz SHB) y19 y20
                         (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom asegs)).
Definition DKC Σ c Q X := DKG ZA_DEFL_CHAIN Σ c Q (wz (ds_status X)) X.
Definition DK90 Σ c Q X := forall x10, DKG ZA_DEFL_B90 Σ c Q x10 X.
Definition DK98 Σ c Q X := forall x10, DKG ZA_DEFL_B98 Σ c Q x10 X.
Definition DKF Σ c Q X := forall x10, DKG ZA_DEFL_FIN Σ c Q x10 X.

Definition defl_retA (Σ : rts RT) (c : Z) (dF : deflate_state) (w : word) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m' : mem),
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom asegs)
    /\ rt_after RT Σ (bv_unsigned (r_sp r)) lo me m'
    /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L rest0 lo r) me m'
    /\ za_same RT Σ0 Σ c
    /\ DREP haI asegs m' L dF /\ din asegs m' L inp /\ dout asegs m' L rest0 (ds_strm dF).

Hypothesis AF : art_facts RT.
Hypothesis CTX : defl_ctxA Σ0 L flush inp rest0 lo r me.

Lemma rw_cells_app_r' : forall (m : mem) a cs1 cs2, rw_cells asegs m a (cs1 ++ cs2) -> rw_cells asegs m (a + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m a cs1 cs2 [[Hw Hb] W]. rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb as [_ Hb2].
  apply cells_wf_app in Hw as [Hw1 Hw2]. rewrite cells_bytes_length in Hb2 by exact Hw1.
  split; [split; [exact Hw2 | exact Hb2]|].
  rewrite cells_size_app, Nat2Z.inj_add in W. destruct W as (W0 & W1 & W2).
  split; [lia|]. split; [lia|]. intros i Hi. replace (a + Z.of_nat (cells_size cs1) + i) with (a + (Z.of_nat (cells_size cs1) + i)) by lia.
  apply W2. lia.
Qed.

Lemma errmsgA_facts : forall Σ (m : mem), ART RT Σ m -> LIB_A m ->
  ro_cells asegs m 0xc6dc8 [C8 (wz 0xc5e80)]
  /\ ro_cells asegs m 0xc5e80 LIBC_z_errmsg /\ zsh asegs m 0xc5e80 10.
Proof using AF.
  intros Σ m HA LB. split; [exact (proj1 (af_got_lib RT AF Σ m HA))|]. split; [exact (LIB_A_z_errmsg m LB)|].
  apply (zsh_of_acc m 0xc5e80 10); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 10) with 80.
  apply (af_acc_static RT AF Σ m 0xc5e80 80 HA); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia].
Qed.

Lemma cps_of_evtK : forall Σ PMc (Qc : config -> Prop) ms, mat_stable PMc ->
  evt asegs (fun ms' => cps asegs (ASTA RT Σ PMc (eq ms')) Qc) ms -> cps asegs (ASTA RT Σ PMc (eq ms)) Qc.
Proof using AF.
  intros Σ PMc Qc ms MST W. eapply cps_seq.
  - apply (asta_evt' RT AF Σ PMc (eq ms) (fun ms' => cps asegs (ASTA RT Σ PMc (eq ms')) Qc) MST). intros ms0 <-. exact W.
  - intros T c HA Hk. destruct (ASTA_unpack RT Σ _ _ c HA) as (ms1 & Q1 & HA1). exact (Q1 T c HA1 Hk).
Qed.

End CTX.
End KIT.
