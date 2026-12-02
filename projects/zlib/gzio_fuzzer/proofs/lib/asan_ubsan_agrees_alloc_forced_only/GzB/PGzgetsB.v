(* SPDX-License-Identifier: MIT *)
(** * GzB.PGzgetsB — gzgets' machine stretches on gzio's both image (zlib 1.4)

    gzgets (0x8c61c): a 144-byte frame saving ra and s0 .. s11 (locals at 8 .. 32: UBSan's slow-path bound, len, buf,
    the shadow base); s2 holds the state.  gz_skip is a CALL here (0x8c2bc, return [GGB_SKR]); the copy loop is at
    [GGB_ML] (0x8c798), calling gz_fetch, memchr and __asan_memcpy.
    - [ggB_wnull] (file NULL), [ggB_wlen] (len <= 0), [ggB_wnotread] (mode is not GZ_READ), [ggB_wbad] (a serious
      error, no stall, nothing buffered): NULL;
    - [ggB_wnoskip] (no skip pending): to [GGB_T]; [ggB_wskip]: gz_skip(state); [ggB_wskr_fail] (its -1: NULL),
      [ggB_wskr_ok] (its 0: to T);
    - at T: [ggB_wt_one] (len = 1: to the NUL store [GGB_N] at buf), [ggB_wt_go] (left = len - 1: to ML);
    - at ML: [ggB_wml_fetch] (x.have = 0: gz_fetch(state), its return at [GGB_RF]), [ggB_wml_chr] (memchr for the
      newline in [n = min(x.have, left)] bytes, its return at [GGB_RC]);
    - at RF: [ggB_wrf_fail] (nothing in out after a failed fetch: to the end [GGB_E]), [ggB_wrf_eof] (past := 1,
      to E), [ggB_wrf_chr] (bytes in out: memchr);
    - at RC: [ggB_wchr_nf] / [ggB_wchr_f] (memcpy of the bytes into buf, its return at [GGB_RM]);
    - at RM: [ggB_wcpy_more] (ML again), [ggB_wcpy_end] (to E); x.have, x.next, x.pos and buf behind UBSan's
      overflow checks;
    - at E: [ggB_we_null] (nothing copied: NULL), [ggB_we_go] (to N); [ggB_wnul] (buf[n] = 0 behind its shadow
      check: buf).
    Each field access has its inline check; the state is a live chunk, so each check's shadow byte is 0
    ([solve_load_shz]); the NUL's check reads the caller buffer's shadow byte (0, or a partial granule covering
    it: the buffer's [acc]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB UTrapB PGzungetcB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** A branch that cannot go one way, by its condition. *)
Local Ltac kc K :=
  exfalso;
  first [ lia
        | apply mod64_int_eq_l in K; [lia | lia | lia]
        | (try rewrite !signed_wz in K by lia); lia
        | (try rewrite !unsigned_lit in K by lia); lia ].

Definition GGB : Z := 0x8c5dc.
Definition GGB_SKR : Z := 0x8c70c.     (* gz_skip's return *)
Definition GGB_T : Z := 0x8c714.       (* after the skip: left = len - 1 *)
Definition GGB_ML : Z := 0x8c758.      (* the copy loop's head *)
Definition GGB_RF : Z := 0x8c770.      (* gz_fetch's return *)
Definition GGB_RC : Z := 0x8c7b8.      (* memchr's return *)
Definition GGB_RM : Z := 0x8c7e0.      (* __asan_memcpy's return *)
Definition GGB_E : Z := 0x8c8b8.       (* the end: buf moved? *)
Definition GGB_N : Z := 0x8c8e0.       (* the NUL store *)
Definition GGB_FETCH : Z := 0x8c9e0.
Definition GGB_SKIP : Z := 0x8c27c.

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A lo usp Bf : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word) (F : bvmap 5 word) (fc : bv 32).
Variables (fd path size want inp outp direct jk start level strategy reset msg : Z) (pa pd pad1 : list byte).

Local Notation hd have nxt pos mode how ag eof past skip err :=
  (gunA_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err
           msg pa pd pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.
Hypothesis HAlo : A + 248 <= lo.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LO : lo <= usp - 144.
Hypothesis SPH : usp + 16 <= USTACK_TOP.
Hypothesis HBf0 : 0 < Bf.
Hypothesis HBfh : Bf < 2 ^ 47.

(** The saved registers at the top of the frame: s11 .. s0 and ra (40 .. 136). *)
Local Notation saved := [C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0;
                         C8 cra].

(** The frame from gzgets' sp: the five local slots raw, then the saved registers. *)
Definition ggB_frE (j0 j8 j16 j24 j32 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32] ++ saved.

(** In the copy loop: an offset at 8 (UBSan's slow-path bound), len at 16, buf at 24, the shadow base at 32. *)
Definition ggB_frM (j0 : list byte) (w8 : word) (len : Z) : list cell :=
  [CB 8 j0; C8 w8; C8 (wz len); C8 (wz Bf); C8 (wz SHB)] ++ saved.

Local Ltac frcast H :=
  let Hwf := fresh "Hwf" in let Hb := fresh "Hb" in let Hw := fresh "Hw" in
  destruct H as [[Hwf Hb] Hw]; split; [split; [| exact Hb]| exact Hw];
  cbn [cells_wf cell_wf app] in Hwf |- *; decompose [and] Hwf;
  repeat split; first [assumption | apply length_le8].

Lemma ggB_frM_frE : forall (m : mem) j0 w8 len, rw_cells bsegs m (usp + -144) (ggB_frM j0 w8 len) ->
  rw_cells bsegs m (usp + -144) (ggB_frE j0 (le8 w8) (le8 (wz len)) (le8 (wz Bf)) (le8 (wz SHB))).
Proof. intros m j0 w8 len H. unfold ggB_frM, ggB_frE in *. frcast H. Qed.

(** gzgets' return with [r]: the saved registers back, [P] of the memory, written only inside [W]. *)
Definition ggB_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz r) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
                  cs11 t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom bsegs)
    /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp /\ P m'.

(** At T (after the skip test or gz_skip's 0): s0 = len, s2 = the state, s5 = buf, s6 = the shadow base; the frame's
    locals raw. *)
Definition ggB_t (len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 : list byte),
    ms' = MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 (wz len) x1 a0 a1 a2 a3 a4 a5 a6 a7 (wz A) x3 x4 (wz Bf) (wz SHB)
                  x7 x8 x9 x10 x11 t3 t4 t5 t6)
             F (wz GGB_T) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -144) (ggB_frE j0 j8 j16 j24 j32) /\ stk bsegs m' lo (usp + -144)
    /\ P m' /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(** At gz_skip's entry: ra = SKR, a0 = the state; the s registers as T wants them back. *)
Definition ggB_sk (len : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (W : list (Z * Z)) (P : mem -> Prop) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (x1 a1 a2 : word) (m' : mem) (j0 j8 j16 j24 j32 : list byte),
    ms' = MS (mkR (wz GGB_SKR) (wz (usp + -144)) gp tp t0 t1 t2 (wz len) x1 (wz A) a1 a2 a3 a4 a5 a6 a7 (wz A) cs3 cs4
                  (wz Bf) (wz SHB) cs7 cs8 cs9 cs10 cs11 t3 t4 t5 t6)
             F (wz GGB_SKIP) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -144) (ggB_frE j0 j8 j16 j24 j32) /\ stk bsegs m' lo (usp + -144)
    /\ P m' /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(** The copy loop's register file: s0 = left, s1 / s9 / s11 = the shadow addresses of x.pos / x.have / x.next,
    s2 = the state, s3 = &x.next, s4 = &x.pos, s5 = the next byte of buf. *)
Local Notation ggB_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left :=
  (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 (wz left) (wz ((A + 16) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz A) (wz (A + 8)) (wz (A + 16)) (wz bp) x6 x7 x8 (wz (A ≫ 3 + SHB)) x10 (wz ((A + 8) ≫ 3 + SHB)) t3 t4 t5 t6).

(** At the copy loop's head (ML). *)
Definition ggB_ml (bp left len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 : list byte) (w8 : word),
    ms' = MS (ggB_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left)
             F (wz GGB_ML) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -144) (ggB_frM j0 w8 len) /\ stk bsegs m' lo (usp + -144)
    /\ P m' /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(** At the end (E): the next byte of buf at [bp] in a0. *)
Definition ggB_e (bp len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
                    (m' : mem) (j0 : list byte) (w8 : word),
    ms' = MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 x0 x1 (wz bp) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10
                  x11 t3 t4 t5 t6)
             F (wz GGB_E) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -144) (ggB_frM j0 w8 len) /\ stk bsegs m' lo (usp + -144)
    /\ P m' /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(** At the NUL store (N): the byte's address [bp] in a0, buf in s5, the shadow base in s6. *)
Definition ggB_n (bp : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
                    (m' : mem) (j0 j8 j16 j24 j32 : list byte),
    ms' = MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 x0 x1 (wz bp) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 (wz Bf) (wz SHB) x7
                  x8 x9 x10 x11 t3 t4 t5 t6)
             F (wz GGB_N) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -144) (ggB_frE j0 j8 j16 j24 j32) /\ stk bsegs m' lo (usp + -144)
    /\ P m' /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(* ------------------------------------------------------------------------- *)
(* The entry                                                                 *)
(* ------------------------------------------------------------------------- *)

Local Ltac enter ST FR :=
  carve_frame 144%nat ST;
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity];
  cbn [mk_CB_cells app] in FR.

(* UBSan's checks, as GzB/PGzungetcB closes them *)
Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Local Ltac upre K := rewrite ?gunB_land64, ?gunB_land32 in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K];
  try clear K.

(** file = NULL: NULL (the frame is pushed and popped). *)
Lemma ggB_wnull : forall (len : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  stk bsegs m lo usp -> mem_inv bsegs m ->
  evt bsegs (ggB_ret 0 [(usp - 144, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz 0) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGB m).
Proof.
  intros until m. intros ST MI.
  unfold entry_st, GGB.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. first [if_lit | if_true].
  do 15 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggB_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** len <= 0: NULL.  Only [Bf < 2 ^ 63] of the buffer (a caller's buffer of no bytes has no class to bound it). *)
Lemma ggB_wlen : forall (len : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  stk bsegs m lo usp -> - 2 ^ 31 <= len <= 0 -> Bf < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (ggB_ret 0 [(usp - 144, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGB m).
Proof.
  intros until m. intros ST Hl HB63 MI. clear HBfh.
  unfold entry_st, GGB.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. br KbA. zstep. zstep. br KbB. zstep. brf KbC; [| kc KbC].
  do 15 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggB_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** Not a read state: NULL. *)
Lemma ggB_wnotread : forall (Σ : rts RT) (len have nxt pos mode how ag eof past skip err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> client_consts m -> rw_cells bsegs m A (hd have nxt pos mode how ag eof past skip err) ->
  1 <= len < 2 ^ 31 -> - 2 ^ 31 <= mode < 2 ^ 31 -> mode <> GZ_READ -> mem_inv bsegs m ->
  evt bsegs (ggB_ret 0 [(usp - 144, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGB m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl Hm NR MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GGB, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in NR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 144, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. br KbA. zstep. zstep. br KbB. zstep. brf KbC; [kc KbC|].
  zstep. zstep. ubr Kh.
  do 9 zstep. first [if_lit | br KbD].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf KbE.
  2: (apply mod64_int_eq_l in KbE; [exfalso; exact (NR KbE)| lia| lia]).
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggB_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** A read state with a serious error, no stall and nothing buffered: NULL. *)
Lemma ggB_wbad : forall (Σ : rts RT) (len nxt pos how eof past skip err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> client_consts m -> rw_cells bsegs m A (hd 0 nxt pos GZ_READ how 0 eof past skip err) ->
  1 <= len < 2 ^ 31 -> err <> 0 -> err <> -5 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (ggB_ret 0 [(usp - 144, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGB m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl He1 He2 Her MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GGB, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 144, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. br KbA. zstep. zstep. br KbB. zstep. brf KbC; [kc KbC|].
  zstep. zstep. ubr Kh.
  do 9 zstep. first [if_lit | br KbD].
  zstep. try rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br KbE].
  do 5 zstep. first [if_lit | br KbF].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf KbG; [kc KbG|].
  zstep. brf KbH; [kc KbH|].
  do 4 zstep. first [if_lit | br KbI].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbJ].
  do 4 zstep. first [if_lit | br KbK].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbL].
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggB_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(* the entry's checks up to the err test, and the three ways on (err -5, err 0, a serious error with bytes) *)
Local Ltac go_head :=
  let KbA := fresh "KbA" in let KbB := fresh "KbB" in let KbC := fresh "KbC" in let Kh := fresh "Kh" in
  let KbD := fresh "KbD" in let KbE := fresh "KbE" in let KbF := fresh "KbF" in
  do 14 lstep; zstep; zstep; zstep; br KbA; zstep; zstep; br KbB; zstep; brf KbC; [kc KbC|];
  zstep; zstep; ubr Kh;
  do 9 zstep; first [if_lit | br KbD];
  zstep; try rewrite sx32_wz by lia;
  zstep; zstep; zstep; first [if_lit | br KbE];
  do 5 zstep; first [if_lit | br KbF].

(* from 0x8c700: the stall test (again = 0), the skip test's load *)
Local Ltac go_stall :=
  let KbM := fresh "KbM" in let KbN := fresh "KbN" in let KbO := fresh "KbO" in
  do 4 zstep; first [if_lit | br KbM];
  zstep; try rewrite sx32_wz by lia; zstep; first [if_lit | br KbN];
  do 5 zstep; first [if_lit | br KbO];
  zstep; zstep.

(** A read state that goes on (err Z_OK / Z_BUF_ERROR, or bytes buffered; no stall), no skip pending: to T. *)
Lemma ggB_wnoskip : forall (Σ : rts RT) (len have nxt pos how eof past err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> client_consts m -> rw_cells bsegs m A (hd have nxt pos GZ_READ how 0 eof past 0 err) ->
  1 <= len < 2 ^ 31 -> (err = -5 \/ err = 0 \/ have <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 ->
  mem_inv bsegs m ->
  evt bsegs (ggB_t len [(usp - 144, usp)]
               (fun m' => rw_cells bsegs m' A (hd have nxt pos GZ_READ how 0 eof past 0 err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGB m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl Herr Her Hhr MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GGB, GGB_T, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 144, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  go_head.
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [subst err|].
  - zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br KbG].
    go_stall. first [if_lit | br KbP].
    apply evt_done. unfold ggB_t. do 30 eexists. split; [reflexivity|].
    split; [unfold ggB_frE; cbn [app]; exact FR|]. split; [exact ST|].
    split; [unfold gunA_hd, GZ_READ; exact GH|].
    split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM| exact MI].
  - destruct (Z.eq_dec err 0) as [E0|N0]; [subst err|].
    + zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br KbG].
      zstep. first [if_lit | br KbH].
      go_stall. first [if_lit | br KbP].
      apply evt_done. unfold ggB_t. do 30 eexists. split; [reflexivity|].
      split; [unfold ggB_frE; cbn [app]; exact FR|]. split; [exact ST|].
      split; [unfold gunA_hd, GZ_READ; exact GH|].
      split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM| exact MI].
    + assert (Hh : have <> 0) by (destruct Herr as [E|[E|E]]; [exfalso; exact (N5 E)| exfalso; exact (N0 E)| exact E]).
      zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf KbG; [kc KbG|].
      zstep. brf KbH; [kc KbH|].
      do 4 zstep. first [if_lit | br KbI].
      zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbJ].
      do 4 zstep. first [if_lit | br KbK].
      zstep. rewrite sx32_wz by lia. zstep. brf KbL; [kc KbL|].
      go_stall. first [if_lit | br KbP].
      apply evt_done. unfold ggB_t. do 30 eexists. split; [reflexivity|].
      split; [unfold ggB_frE; cbn [app]; exact FR|]. split; [exact ST|].
      split; [unfold gunA_hd, GZ_READ; exact GH|].
      split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** A read state that goes on, a skip pending: gz_skip(state), its return at [GGB_SKR]. *)
Lemma ggB_wskip : forall (Σ : rts RT) (len have nxt pos how eof past skip err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> client_consts m -> rw_cells bsegs m A (hd have nxt pos GZ_READ how 0 eof past skip err) ->
  1 <= len < 2 ^ 31 -> (err = -5 \/ err = 0 \/ have <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 ->
  0 < skip < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (ggB_sk len t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 [(usp - 144, usp)]
               (fun m' => rw_cells bsegs m' A (hd have nxt pos GZ_READ how 0 eof past skip err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGB m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl Herr Her Hhr Hk MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GGB, GGB_SKR, GGB_SKIP, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 144, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  go_head.
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [subst err|].
  - zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br KbG].
    go_stall. brf KbP; [kc KbP|]. zstep. zstep.
    apply evt_done. unfold ggB_sk. do 9 eexists. split; [reflexivity|].
    split; [unfold ggB_frE; cbn [app]; exact FR|]. split; [exact ST|].
    split; [unfold gunA_hd, GZ_READ; exact GH|].
    split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM| exact MI].
  - destruct (Z.eq_dec err 0) as [E0|N0]; [subst err|].
    + zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br KbG].
      zstep. first [if_lit | br KbH].
      go_stall. brf KbP; [kc KbP|]. zstep. zstep.
      apply evt_done. unfold ggB_sk. do 9 eexists. split; [reflexivity|].
      split; [unfold ggB_frE; cbn [app]; exact FR|]. split; [exact ST|].
      split; [unfold gunA_hd, GZ_READ; exact GH|].
      split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM| exact MI].
    + assert (Hh : have <> 0) by (destruct Herr as [E|[E|E]]; [exfalso; exact (N5 E)| exfalso; exact (N0 E)| exact E]).
      zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf KbG; [kc KbG|].
      zstep. brf KbH; [kc KbH|].
      do 4 zstep. first [if_lit | br KbI].
      zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbJ].
      do 4 zstep. first [if_lit | br KbK].
      zstep. rewrite sx32_wz by lia. zstep. brf KbL; [kc KbL|].
      go_stall. brf KbP; [kc KbP|]. zstep. zstep.
      apply evt_done. unfold ggB_sk. do 9 eexists. split; [reflexivity|].
      split; [unfold ggB_frE; cbn [app]; exact FR|]. split; [exact ST|].
      split; [unfold gunA_hd, GZ_READ; exact GH|].
      split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_skip's return (SKR), T                                                 *)
(* ------------------------------------------------------------------------- *)

(** gz_skip returned -1: NULL. *)
Lemma ggB_wskr_fail : forall (len : Z) (j0 j8 j16 j24 j32 : list byte)
    (xra t0 t1 t2 x1 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  rw_cells bsegs m (usp + -144) (ggB_frE j0 j8 j16 j24 j32) -> stk bsegs m lo (usp + -144) -> mem_inv bsegs m ->
  evt bsegs (ggB_ret 0 [] (fun _ => True) m)
    (MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 (wz len) x1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz A) x3 x4 (wz Bf)
             (wz SHB) x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGB_SKR) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST MI.
  unfold GGB_SKR, ggB_frE in *. cbn [app] in FR.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** gz_skip returned 0: to T. *)
Lemma ggB_wskr_ok : forall (len : Z)
    (xra t0 t1 t2 x1 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' : word),
      ms' = MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 (wz len) x1 (wz 0) a1' a2 a3 a4 a5 a6 a7 (wz A) x3 x4 (wz Bf)
                    (wz SHB) x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGB_T) fc None m (seg_rom bsegs))
    (MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 (wz len) x1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz A) x3 x4 (wz Bf)
             (wz SHB) x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGB_SKR) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  unfold GGB_SKR, GGB_T.
  zstep. zstep. first [if_lit | br K0].
  apply evt_done. eexists. reflexivity.
Qed.

(** T with len = 1 (left = 0): to the NUL store, at buf. *)
Lemma ggB_wt_one : forall (P : mem -> Prop) (j0 j8 j16 j24 j32 : list byte)
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  rw_cells bsegs m (usp + -144) (ggB_frE j0 j8 j16 j24 j32) -> stk bsegs m lo (usp + -144) -> P m ->
  mem_inv bsegs m ->
  evt bsegs (ggB_n Bf [] P m)
    (MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 (wz 1) x1 a0 a1 a2 a3 a4 a5 a6 a7 (wz A) x3 x4 (wz Bf) (wz SHB)
             x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGB_T) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST HP MI.
  unfold GGB_T, GGB_N.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. try rewrite sx32_wz by lia. try rewrite gunA_swrap32 by lia. zstep. zstep.
  first [if_lit | if_true | br KbA].
  apply evt_done. unfold ggB_n. do 31 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** T with len >= 2: left = len - 1, len / the offset / the shadow base / buf into the frame; to ML at buf. *)
Lemma ggB_wt_go : forall (len : Z) (P : mem -> Prop) (j0 j8 j16 j24 j32 : list byte)
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem) (Σ : rts RT),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  rw_cells bsegs m (usp + -144) (ggB_frE j0 j8 j16 j24 j32) -> stk bsegs m lo (usp + -144) -> P m ->
  (forall m', munch [(usp - 144, usp)] m m' -> wmono bsegs m m' -> P m -> P m') ->
  2 <= len < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (ggB_ml Bf (len - 1) len [(usp - 144, usp)] P m)
    (MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 (wz len) x1 a0 a1 a2 a3 a4 a5 a6 a7 (wz A) x3 x4 (wz Bf) (wz SHB)
             x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGB_T) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Σ HA LOW FR ST HP HPk Hl MI.
  unfold GGB_T, GGB_ML, ggB_frE in *. cbn [app] in FR.
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 144, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  pose proof (keep_intro _ HP) as KP. clear HP.
  zstep. zstep. try rewrite sx32_wz by lia. try rewrite gunA_swrap32 by lia. zstep. zstep. br KbA.
  lstep. do 4 zstep. lstep. do 4 zstep. lstep. zstep. lstep.
  apply evt_done. unfold ggB_ml. do 23 eexists. split; [reflexivity|].
  split; [unfold ggB_frM; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold keep in KP; exact (HPk _ MU WM KP)|].
  split; [replace (usp - 144) with (usp + -144) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop: ML, gz_fetch's return (RF), memchr's (RC), memcpy's (RM)   *)
(* ------------------------------------------------------------------------- *)

Local Ltac live_AM HA LOW IN :=
  intros ? MU' WM'; apply (ART_of_munch RT AF _ _ _ _ lo HA LOW MU' WM');
  apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia].

(** ML with x.have = 0: to gz_fetch(state), its return at [GGB_RF]. *)
Lemma ggB_wml_fetch : forall (Σ : rts RT) (bp left nxt pos how ag eof past skip err : Z)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (ggB_mr (wz GGB_RF) t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 (wz 0) t3 t4 t5 t6 bp left)
               F (wz GGB_FETCH) fc None m (seg_rom bsegs))
    (MS (ggB_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left) F (wz GGB_ML) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH MI.
  unfold GGB_ML, GGB_RF, GGB_FETCH in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. first [if_lit | br KbA].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbB].
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(* from 0x8c7d0: n = min(x.have, left); memchr(x.next, '\n', n) *)
Local Ltac to_chr have left :=
  let KbC := fresh "KbC" in let KbD := fresh "KbD" in
  zstep; brf KbC;
  [ rewrite (Z.min_l have left) by (try rewrite !unsigned_lit in KbC by lia; lia);
    zstep; zstep; first [if_lit | br KbD];
    zstep; zstep; zstep; try rewrite gunA_shl32 by lia; zstep; zstep; zstep;
    try rewrite (Z.mod_small _ 4294967296) by lia;
    apply evt_done; reflexivity
  | rewrite (Z.min_r have left) by (try rewrite !unsigned_lit in KbC by lia; lia);
    zstep; zstep; zstep; first [if_lit | br KbD];
    zstep; zstep; zstep; try rewrite gunA_shl32 by lia; zstep; zstep; zstep;
    try rewrite (Z.mod_small _ 4294967296) by lia;
    apply evt_done; reflexivity ].

(** ML with bytes in out: n = min(x.have, left); memchr(x.next, '\n', n), its return at [GGB_RC]. *)
Lemma ggB_wml_chr : forall (Σ : rts RT) (bp left have nxt pos how ag eof past skip err : Z)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < have < 2 ^ 31 -> 0 < left < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (ggB_mr (wz GGB_RC) t0 t1 t2 (wz nxt) (wz 10) (wz (Z.min have left)) a3 a4 a5 a6 a7 x6 x7 (wz nxt)
                       (wz (Z.min have left)) t3 t4 t5 t6 bp left)
               F (wz e_memchr) fc None m (seg_rom bsegs))
    (MS (ggB_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left) F (wz GGB_ML) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hh Hl Hn MI.
  unfold GGB_ML, GGB_RC, e_memchr in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. first [if_lit | br KbA].
  zstep. rewrite sx32_wz by lia. zstep. br KbB.
  to_chr have left.
Qed.

(** RF, gz_fetch returned [r] and out has bytes: on to the copy (memchr), its return at [GGB_RC]. *)
Lemma ggB_wrf_chr : forall (Σ : rts RT) (bp left r have nxt pos how ag eof past skip err : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  - 2 ^ 31 <= r < 2 ^ 31 -> 0 < have < 2 ^ 31 -> 0 < left < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (ggB_mr (wz GGB_RC) t0 t1 t2 (wz nxt) (wz 10) (wz (Z.min have left)) a3 a4 a5 a6 a7 x6 x7 (wz nxt)
                       (wz (Z.min have left)) t3 t4 t5 t6 bp left)
               F (wz e_memchr) fc None m (seg_rom bsegs))
    (MS (ggB_mr (wz GGB_RF) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left) F (wz GGB_RF) fc
        None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hr Hh Hl Hn MI.
  unfold GGB_RF, GGB_RC, e_memchr in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia. zstep. zstep.
  destruct (Z.eq_dec r (-1)) as [->|Nr].
  - first [if_lit | br K1]. zstep. br K2.
    to_chr have left.
  - brf K1; [kc K1|]. zstep. br K2.
    to_chr have left.
Qed.

(** RF, gz_fetch failed with nothing in out: to E (what was copied stays). *)
Lemma ggB_wrf_fail : forall (Σ : rts RT) (bp left len nxt pos how ag eof past skip err : Z) (P : mem -> Prop)
    (j0 : list byte) (w8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (ggB_frM j0 w8 len) -> stk bsegs m lo (usp + -144) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> P m -> mem_inv bsegs m ->
  evt bsegs (ggB_e bp len [] P m)
    (MS (ggB_mr (wz GGB_RF) t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left)
        F (wz GGB_RF) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP MI.
  unfold GGB_RF, GGB_E in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite sx32_wz by lia. zstep. zstep. first [if_lit | br K1].
  zstep. first [if_lit | br K2].
  zstep.
  apply evt_done. unfold ggB_e. do 30 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF, gz_fetch did not fail and out is still empty (the end of the file): past := 1; to E. *)
Lemma ggB_wrf_eof : forall (Σ : rts RT) (bp left len r nxt pos how ag eof past skip err : Z)
    (j0 : list byte) (w8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (ggB_frM j0 w8 len) -> stk bsegs m lo (usp + -144) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) ->
  r <> -1 -> - 2 ^ 31 <= r < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (ggB_e bp len [(A, A + 136)]
               (fun m' => rw_cells bsegs m' A (hd 0 nxt pos GZ_READ how ag eof 1 skip err)) m)
    (MS (ggB_mr (wz GGB_RF) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left)
        F (wz GGB_RF) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hr1 Hr MI.
  unfold GGB_RF, GGB_E, ggB_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite sx32_wz by lia. zstep. zstep. brf K1; [kc K1|].
  zstep. first [if_lit | br K2].
  zstep.
  do 5 zstep. zstep. first [if_lit | br K3].
  zstep. lstep. zstep.
  apply evt_done. unfold ggB_e. do 30 eexists. split; [reflexivity|].
  split; [unfold ggB_frM; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** memchr found no newline: memcpy(buf, x.next, n), its return at [GGB_RM]. *)
Lemma ggB_wchr_nf : forall (bp left n nxt : Z) (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 x7 t3 t4 t5 t6 : word) (m : mem),
  0 < n < 2 ^ 31 ->
  evt bsegs (fun ms' =>
      ms' = MS (ggB_mr (wz GGB_RM) t0 t1 t2 (wz bp) (wz nxt) (wz n) a3 a4 a5 a6 a7 (wz 0) (wz n) (wz nxt) (wz n)
                       t3 t4 t5 t6 bp left)
               F (wz e_asan_memcpy) fc None m (seg_rom bsegs))
    (MS (ggB_mr xra t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 x6 x7 (wz nxt) (wz n) t3 t4 t5 t6 bp left)
        F (wz GGB_RC) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hn.
  unfold GGB_RC, GGB_RM, e_asan_memcpy.
  zstep. zstep. first [if_lit | if_true].
  zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep. zstep.
  try rewrite (Z.mod_small _ 4294967296) by lia.
  apply evt_done. reflexivity.
Qed.

(** memchr found the newline [i] bytes on: memcpy(buf, x.next, i + 1), its return at [GGB_RM]. *)
Lemma ggB_wchr_f : forall (bp left n nxt i : Z) (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 x7 t3 t4 t5 t6 : word) (m : mem),
  0 <= i < n -> n < 2 ^ 31 -> 0 < nxt < 2 ^ 62 ->
  evt bsegs (fun ms' =>
      ms' = MS (ggB_mr (wz GGB_RM) t0 t1 t2 (wz bp) (wz nxt) (wz (i + 1)) a3 a4 a5 a6 a7 (wz (nxt + i)) (wz (i + 1))
                       (wz nxt) (wz (i + 1)) t3 t4 t5 t6 bp left)
               F (wz e_asan_memcpy) fc None m (seg_rom bsegs))
    (MS (ggB_mr xra t0 t1 t2 (wz (nxt + i)) a1 a2 a3 a4 a5 a6 a7 x6 x7 (wz nxt) (wz n) t3 t4 t5 t6 bp left)
        F (wz GGB_RC) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hi Hn Hx.
  unfold GGB_RC, GGB_RM, e_asan_memcpy.
  zstep. zstep. br KbA.
  zstep. try rewrite sx32_wz by lia. replace (nxt + i - nxt) with i by lia.
  try rewrite gunA_swrap32 by lia. try rewrite (Z.mod_small i) by lia.
  zstep.
  zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep. zstep.
  try rewrite (Z.mod_small _ 4294967296) by lia.
  apply evt_done. reflexivity.
Qed.

(* RM: x.have -= k, x.next += k, x.pos += k behind their checks; buf += k; then the newline test (at bnez s6) *)
Local Ltac rm_upd :=
  let KbA := fresh "KbA" in let KbB := fresh "KbB" in let KbC := fresh "KbC" in let KbD := fresh "KbD" in
  let KbE := fresh "KbE" in
  zstep; zstep; first [if_lit | br KbA];
  zstep; rewrite sx32_wz by lia; zstep; try rewrite sx32_wz by lia; lstep;
  zstep; zstep; first [if_lit | br KbB];
  zstep; zstep; zstep; ubrx;
  do 4 zstep; ubrx;
  zstep; zstep; first [if_lit | br KbC];
  lstep;
  zstep; zstep; first [if_lit | br KbD];
  zstep; do 4 zstep; ubrx;
  zstep; zstep; first [if_lit | br KbE];
  zstep; lstep;
  zstep; ubrx;
  zstep; ubrx;
  zstep.

Local Ltac norm_k k nxt bp :=
  try replace (k + nxt) with (nxt + k) in * by lia; try replace (k + bp) with (bp + k) in * by lia.

(** memcpy returned, [k] bytes copied; the newline found ([res <> 0]) or no room left: x.have, x.next, x.pos
    updated, buf moved on; to E. *)
Lemma ggB_wcpy_end : forall (Σ : rts RT) (bp left len k res have nxt pos how ag eof past skip err : Z)
    (j0 : list byte) (w8 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (ggB_frM j0 w8 len) -> stk bsegs m lo (usp + -144) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < k <= have -> have < 2 ^ 31 -> k <= left < 2 ^ 31 -> 0 < nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 ->
  0 < bp < 2 ^ 62 -> 0 <= res < 2 ^ 63 -> (res <> 0 \/ left - k = 0) -> mem_inv bsegs m ->
  evt bsegs (ggB_e (bp + k) len [(A, A + 136)]
               (fun m' => rw_cells bsegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip err)) m)
    (MS (ggB_mr (wz GGB_RM) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz res) (wz k) (wz nxt) (wz k) t3 t4 t5 t6 bp left)
        F (wz GGB_RM) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hl Hn Hp Hb Hr Hend MI.
  unfold GGB_RM, GGB_E, ggB_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  rm_upd.
  try rewrite gunA_swrap32 in GH by lia.
  norm_k k nxt bp.
  destruct (Z.eq_dec res 0) as [-> | R0].
  - destruct Hend as [Hend | Hend]; [contradiction|].
    first [if_lit | if_true].
    zstep. try rewrite sx32_wz by lia. try rewrite gunA_swrap32 by lia. replace (left - k) with 0 by lia.
    zstep. zstep. first [if_lit | if_true]. zstep.
    norm_k k nxt bp.
    apply evt_done. unfold ggB_e. do 30 eexists. split; [reflexivity|].
    split; [unfold ggB_frM; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - br KbF.
    norm_k k nxt bp.
    apply evt_done. unfold ggB_e. do 30 eexists. split; [reflexivity|].
    split; [unfold ggB_frM; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** memcpy returned, [k] bytes copied, no newline, room left: the updates; ML again. *)
Lemma ggB_wcpy_more : forall (Σ : rts RT) (bp left len k have nxt pos how ag eof past skip err : Z)
    (j0 : list byte) (w8 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -144) (ggB_frM j0 w8 len) -> stk bsegs m lo (usp + -144) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < k <= have -> have < 2 ^ 31 -> k < left < 2 ^ 31 -> 0 < nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 ->
  0 < bp < 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (ggB_ml (bp + k) (left - k) len [(A, A + 136)]
               (fun m' => rw_cells bsegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip err)) m)
    (MS (ggB_mr (wz GGB_RM) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 0) (wz k) (wz nxt) (wz k) t3 t4 t5 t6 bp left)
        F (wz GGB_RM) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hl Hn Hp Hb MI.
  unfold GGB_RM, GGB_ML, ggB_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  rm_upd.
  try rewrite gunA_swrap32 in GH by lia.
  norm_k k nxt bp.
  first [if_lit | if_true].
  zstep. try rewrite sx32_wz by lia. try rewrite gunA_swrap32 by lia. zstep. zstep. br KbG.
  norm_k k nxt bp.
  apply evt_done. unfold ggB_ml. do 23 eexists. split; [reflexivity|].
  split; [unfold ggB_frM; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* The end (E) and the NUL store (N)                                         *)
(* ------------------------------------------------------------------------- *)

(** E with nothing copied (len >= 2 here): NULL. *)
Lemma ggB_we_null : forall (len : Z) (j0 : list byte)
    (w8 xra t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  rw_cells bsegs m (usp + -144) (ggB_frM j0 w8 len) -> stk bsegs m lo (usp + -144) ->
  2 <= len < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (ggB_ret 0 [] (fun _ => True) m)
    (MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 x0 x1 (wz Bf) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
             t3 t4 t5 t6) F (wz GGB_E) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST Hl MI.
  unfold GGB_E, ggB_frM in *. cbn [app] in FR.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. zstep. brf KbA; [kc KbA|].
  zstep. zstep. zstep. brf KbB; [kc KbB|].
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** E with bytes copied: to the NUL store. *)
Lemma ggB_we_go : forall (bp len : Z) (P : mem -> Prop) (j0 : list byte)
    (w8 xra t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  rw_cells bsegs m (usp + -144) (ggB_frM j0 w8 len) -> stk bsegs m lo (usp + -144) -> P m ->
  2 <= len < 2 ^ 31 -> bp <> Bf -> 0 < bp < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (ggB_n bp [] P m)
    (MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 x0 x1 (wz bp) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
             t3 t4 t5 t6) F (wz GGB_E) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST HP Hl Nb Hb MI.
  pose proof (ggB_frM_frE m _ _ _ FR) as FR0.
  unfold GGB_E, GGB_N, ggB_frM in FR |- *. cbn [app] in FR.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. zstep. brf KbA; [kc KbA|].
  zstep. zstep. zstep. brf KbB; [| kc KbB].
  apply evt_done. unfold ggB_n. do 31 eexists. split; [reflexivity|].
  split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** N: buf[bp - Bf] = 0 behind its shadow check ([bs] is buf's array in the memory); buf. *)
Lemma ggB_wnul : forall (Σ : rts RT) (bp : Z) (bs : list byte)
    (xra t0 t1 t2 x0 x1 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 : list byte) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  rw_cells bsegs m (usp + -144) (ggB_frE j0 j8 j16 j24 j32) -> stk bsegs m lo (usp + -144) ->
  u8arr bsegs m Bf bs -> Bf <= bp < Bf + Z.of_nat (length bs) -> bp < 2 ^ 63 -> (bp + 1 <= lo \/ usp <= bp) ->
  acc bsegs m bp 1 ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) lo bp -> mem_inv bsegs m ->
  evt bsegs (ggB_ret Bf [(bp, bp + 1)] (fun m' => u8arr bsegs m' Bf (upd bs (Z.to_nat (bp - Bf)) (Z_to_bv 8 0))) m)
    (MS (mkR xra (wz (usp + -144)) gp tp t0 t1 t2 x0 x1 (wz bp) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 (wz Bf) (wz SHB) x7 x8 x9
             x10 x11 t3 t4 t5 t6) F (wz GGB_N) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW FR ST U Hbp Hbp63 Hbpf HACC HCL MI.
  unfold GGB_N, ggB_frE in *. cbn [app] in FR.
  pose proof (munch_refl [(bp, bp + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(bp, bp + 1)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; replace x with bp by lia; exact HCL).
  assert (LND : Z.land bp 7 = bp mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  zstep. zstep.
  destruct (HACC 0 ltac:(lia)) as (b & HB & SB). rewrite Z.add_0_r in HB, SB.
  unfold shad in HB.
  replace (bp / 8) with (Z.shiftr bp 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
  rewrite Z.add_0_r in RD.
  cbn [firstn skipn] in RD.
  unfold sh_ok in SB.
  pose proof (Z.mod_pos_bound bp 8 ltac:(lia)) as NM.
  destruct SB as [Sb0 | (Sb1 & Sb2)].
  { assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity). subst b.
    zstep.
    zstep.
    first [if_lit | br KbB].
    gunA_sb U (bp - Bf).
    zstep.
    do 15 zstep.
    release_frame FR ST usp.
    try rewrite gunA_byte in U by lia.
    apply evt_done; unfold ggB_ret; do 15 eexists; split; [reflexivity|].
    split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [exact ST| exact U]. }
  assert (Es : sxb b = wz (bv_unsigned b))
    by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
        change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia).
  zstep.
  zstep.
  rewrite Es.
  br KbB.
  zstep.
  rewrite ?LND.
  zstep.
  brf KbC; [ | rewrite !signed_wz in KbC by lia; exfalso; lia ].
  all: gunA_sb U (bp - Bf).
  all: zstep.
  all: do 15 zstep.
  all: release_frame FR ST usp.
  all: try rewrite gunA_byte in U by lia.
  all: apply evt_done; unfold ggB_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [exact ST| exact U].
Qed.

End Walks.
