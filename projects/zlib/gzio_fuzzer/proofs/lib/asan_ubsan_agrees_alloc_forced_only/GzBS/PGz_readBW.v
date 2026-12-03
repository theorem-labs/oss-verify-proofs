(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_readBW — gz_read's machine stretches on gzio's both image (zlib 1.4)

    gz_read (0x8aa58): a 240-byte frame saving ra and s0 .. s11 at 136 .. 232; the locals at 0 .. 120 hold the
    addresses of next_out, avail_out, size, avail_in, how and eof, their shadow addresses and the partial-check
    offsets; 132 holds the request [n] (a 4-byte slot).  s0 holds the state, s1 [got], s3 [left], s11 the next byte
    of buf, s7 the shadow base.  gz_skip is a CALL here (0x8c2bc, return [GRB_SKR]).
    - [grB_wlen0] (len = 0): 0; [grB_wnoskip] (no skip pending): to the set-up [GRB_S]; [grB_wskip]: gz_skip(state);
      [grB_wskr_fail] (its -1: 0), [grB_wskr_ok] (its 0: to S);
    - [grB_ws]: S, to the copy loop's head [GRB_L];
    - at L (n = min(left, 0xffffffff) stored at 132 first): [grB_wl_tocpy] (bytes in out: n = min(x.have, left);
      __asan_memcpy, its return at [GRB_RC]); [grB_wl_head] (out empty: to [GRB_LE]);
    - at LE (the frame as L's head left it): [grB_wl_end_go] / [grB_wl_end_err] (the end of the input, gz_error's
      "unexpected end of file" in a gzip member with no error yet), [grB_wl_tofetch_look] / [grB_wl_tofetch_small]
      (gz_fetch, its return at [GRB_RF]), [grB_wl_todecomp] (avail_out := n, next_out := buf; gz_decomp, its return
      at [GRB_RD]);
    - at RF: [grB_wf_more] (L), [grB_wf_fail] (nothing in out: BRK);
    - at RC: [grB_wcpy_end] (all wanted: the return), [grB_wcpy_more] (L), [grB_wcpy_brk] (an error set: BRK);
    - at RD: [grB_wd_more] (L), [grB_wd_brk] (BRK);
    - at BRK: [grB_wbrk_ret] (eof clear), [grB_wbrk_past] (past := 1).
    Each field access has its inline check; the state is a live chunk, so each check's shadow byte is 0
    ([solve_load_shz]); UBSan's pointer and signed-overflow checks on buf, x.next and x.pos close as in
    GzB/PGzungetcB. *)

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

Definition GRB : Z := 0x8aa18.
Definition GRB_SKR : Z := 0x8aa98.     (* gz_skip's return *)
Definition GRB_S : Z := 0x8aaa0.       (* the copy loop's set-up *)
Definition GRB_RF : Z := 0x8ab78.      (* gz_fetch's return *)
Definition GRB_L : Z := 0x8ab90.       (* the copy loop's head *)
Definition GRB_LE : Z := 0x8ac94.      (* out empty: the end / fetch / decomp tests *)
Definition GRB_RC : Z := 0x8abdc.      (* __asan_memcpy's return *)
Definition GRB_RD : Z := 0x8ad54.      (* gz_decomp's return *)
Definition GRB_BRK : Z := 0x8ae40.     (* the loop left with bytes still wanted (and gz_error's return) *)
Definition GRB_FETCH : Z := 0x8c9e0.
Definition GRB_ERR : Z := 0x88d4c.
Definition GRB_DECOMP : Z := 0x8d460.
Definition GRB_SKIP : Z := 0x8c27c.
Definition GRB_EMSG : Z := 0x22d00.    (* "unexpected end of file" *)

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A lo usp : Z).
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
Hypothesis LO : lo <= usp - 240.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

(** The saved registers at the top of the frame: s11 .. s0 and ra (136 .. 232). *)
Local Notation saved := [C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0;
                         C8 cra].
Local Notation shw x := (wz (x ≫ 3 + SHB)).

(** The frame at the entry: sixteen 8-byte local slots and two 4-byte ones (128, 132) raw, then the saved
    registers. *)
Definition grB_frE (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80;
   CB 8 j88; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120; CB 4 j128; CB 4 j132] ++ saved.

(** In the copy loop: &next_out at 0 raw (only a report reads it); five partial-check offsets at 8 .. 40 (only the
    reports read them); the shadow addresses and addresses of next_out, avail_out, size, avail_in, how and eof at
    48 .. 120; 128 raw; the request [n] at 132 raw (each turn stores it before it reads it). *)
Definition grB_frM (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte) : list cell :=
  [CB 8 j56; C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 (shw (A + 160)); C8 (shw (A + 168)); C8 (wz (A + 168));
   C8 (shw (A + 40)); C8 (wz (A + 40)); C8 (shw (A + 144)); C8 (wz (A + 144)); C8 (shw (A + 72)); C8 (shw (A + 88));
   C8 (wz (A + 88)); CB 4 j0; CB 4 j8] ++ saved.

(** The copy loop's frame with the request [k] stored at 132. *)
Definition grB_frN (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte) (k : Z) : list cell :=
  [CB 8 j56; C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 (shw (A + 160)); C8 (shw (A + 168)); C8 (wz (A + 168));
   C8 (shw (A + 40)); C8 (wz (A + 40)); C8 (shw (A + 144)); C8 (wz (A + 144)); C8 (shw (A + 72)); C8 (shw (A + 88));
   C8 (wz (A + 88)); CB 4 j0; C4 (wz k)] ++ saved.

Local Ltac frcast H :=
  let Hwf := fresh "Hwf" in let Hb := fresh "Hb" in let Hw := fresh "Hw" in
  destruct H as [[Hwf Hb] Hw]; split; [split; [| exact Hb]| exact Hw];
  cbn [cells_wf cell_wf app] in Hwf |- *; decompose [and] Hwf;
  repeat split; first [assumption | apply length_le8 | apply length_le4].

Lemma grB_frN_frM : forall (m : mem) j0 w16 w24 w32 w40 w48 j56 k,
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 k) ->
  rw_cells bsegs m (usp + -240) (grB_frM j0 (le4 (wz k)) w16 w24 w32 w40 w48 j56).
Proof. intros m j0 w16 w24 w32 w40 w48 j56 k H. unfold grB_frN, grB_frM in *. frcast H. Qed.

(** gz_read's return with [r]: the saved registers back, [P] of the memory, written only inside [W]. *)
Definition grB_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz r) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
                  cs11 t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom bsegs)
    /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp /\ P m'.

(** At S (0x8aae0, after the skip): s0 = the state, s3 = len, s7 = the shadow base, s11 = buf; the frame raw. *)
Definition grB_s (Bf len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 : list byte),
    ms' = MS (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz len) x4 x5 x6
                  (wz SHB) x8 x9 x10 (wz Bf) t3 t4 t5 t6)
             F (wz GRB_S) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -240)
         (grB_frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132)
    /\ stk bsegs m' lo (usp + -240) /\ P m' /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(** At gz_skip's entry: ra = SKR, a0 = the state; s0, s3, s7, s11 as S wants them back. *)
Definition grB_sk (Bf len : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (W : list (Z * Z)) (P : mem -> Prop)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (a1 a2 x2 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 : list byte),
    ms' = MS (mkR (wz GRB_SKR) (wz (usp + -240)) gp tp t0 t1 t2 (wz A) cs1 (wz A) a1 a2 a3 a4 a5 a6 a7 x2 (wz len)
                  cs4 cs5 cs6 (wz SHB) cs8 cs9 cs10 (wz Bf) t3 t4 t5 t6)
             F (wz GRB_SKIP) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -240)
         (grB_frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132)
    /\ stk bsegs m' lo (usp + -240) /\ P m' /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(** The copy loop's register file: s0 the state, s1 [got], s2 x.have's shadow address, s3 [left], s4 = &err,
    s5 = &how, s6 = &x.next, s7 the shadow base, s8 = 0xffffffff, s9 = &x.pos, s11 [bp] the next byte of buf. *)
Local Notation grB_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got :=
  (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7 (shw A) (wz left) (wz (A + 120))
       (wz (A + 72)) (wz (A + 8)) (wz SHB) (wz 4294967295) (wz (A + 16)) x10 (wz bp) t3 t4 t5 t6).

(** At the copy loop's head (L). *)
Definition grB_l (bp left got : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte),
    ms' = MS (grB_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
             F (wz GRB_L) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -240) (grB_frM j0 j8 w16 w24 w32 w40 w48 j56) /\ stk bsegs m' lo (usp + -240)
    /\ P m' /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(** The register file at BRK: the state in s0, [got] in s1, the shadow base in s7. *)
Local Notation grB_br xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x8 x9 x10 x11 t3 t4 t5 t6 got :=
  (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 (wz SHB) x8 x9 x10
       x11 t3 t4 t5 t6).

(** At BRK: the loop left with bytes still wanted. *)
Definition grB_b (got : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte),
    ms' = MS (grB_br xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x8 x9 x10 x11 t3 t4 t5 t6 got)
             F (wz GRB_BRK) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -240) (grB_frM j0 j8 w16 w24 w32 w40 w48 j56) /\ stk bsegs m' lo (usp + -240)
    /\ P m' /\ munch W m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

Local Ltac live_AM HA LOW IN :=
  intros ? MU' WM'; apply (ART_of_munch RT AF _ _ _ _ lo HA LOW MU' WM');
  apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia].

Local Ltac stack_AM HA LOW :=
  intros m' MU' WM'; apply (ART_of_munch RT AF _ _ m' _ lo HA LOW MU' WM');
  apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia.

Local Ltac both_AM HA LOW IN :=
  intros m' MU' WM'; apply (ART_of_munch RT AF _ _ m' _ lo HA LOW MU' WM');
  apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]];
  intros x Hx; first [left; unfold USTACK_TOP in *; lia | right; right; left; exists A, 248; split; [exact IN| lia]].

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

(* ------------------------------------------------------------------------- *)
(* The entry, gz_skip's return                                               *)
(* ------------------------------------------------------------------------- *)

Local Ltac enter ST FR :=
  carve_frame 240%nat ST;
  apply (rw_cells_split_CB bsegs _ _ [] 240 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 4; 4; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
  [| reflexivity];
  cbn [mk_CB_cells app] in FR.

(** len = 0: 0 (the frame is pushed and popped). *)
Lemma grB_wlen0 : forall (t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  stk bsegs m lo usp -> mem_inv bsegs m ->
  evt bsegs (grB_ret 0 [(usp - 240, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 a0 a1 (wz 0) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11
       t3 t4 t5 t6 F fc GRB m).
Proof.
  intros until m. intros ST MI.
  unfold entry_st, GRB.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 240, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. first [if_lit | if_true].
  do 18 zstep. release_frame FR ST usp.
  apply evt_done. unfold grB_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 240) with (usp + -240) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(* the entry up to the skip test (the len test, the state's alignment trap, the shadow base, skip's check and load) *)
Local Ltac rd_head :=
  let KbA := fresh "KbA" in let Kh := fresh "Kh" in let KbB := fresh "KbB" in
  do 14 lstep; zstep; brf KbA; [kc KbA|];
  zstep; zstep; zstep; ubr Kh;
  do 9 zstep; first [if_lit | br KbB];
  zstep; zstep; zstep.

(** len <> 0, no skip pending: to S. *)
Lemma grB_wnoskip : forall (Σ : rts RT) (Bf len have nxt pos how ag eof past err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> client_consts m -> rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past 0 err) ->
  0 < len < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (grB_s Bf len [(usp - 240, usp)]
               (fun m' => rw_cells bsegs m' A (hd have nxt pos GZ_READ how ag eof past 0 err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GRB m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GRB, GRB_S, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 240, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 240, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m') by stack_AM HA LOW.
  enter ST FR.
  rd_head.
  first [if_lit | br KbC].
  apply evt_done. unfold grB_s. do 43 eexists. split; [reflexivity|].
  split; [unfold grB_frE; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [replace (usp - 240) with (usp + -240) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** len <> 0, a skip pending: gz_skip(state), its return at [GRB_SKR]. *)
Lemma grB_wskip : forall (Σ : rts RT) (Bf len have nxt pos how ag eof past skip err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> client_consts m -> rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < len < 2 ^ 31 -> 0 < skip < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (grB_sk Bf len t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 [(usp - 240, usp)]
               (fun m' => rw_cells bsegs m' A (hd have nxt pos GZ_READ how ag eof past skip err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GRB m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl Hk MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GRB, GRB_SKR, GRB_SKIP, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 240, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 240, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m') by stack_AM HA LOW.
  enter ST FR.
  rd_head.
  brf KbC; [kc KbC|]. zstep. zstep.
  apply evt_done. unfold grB_sk. do 22 eexists. split; [reflexivity|].
  split; [unfold grB_frE; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [replace (usp - 240) with (usp + -240) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** gz_skip returned -1: 0. *)
Lemma grB_wskr_fail : forall (Bf len : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 : list byte)
    (xra t0 t1 t2 x1 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6 : word) (m : mem),
  rw_cells bsegs m (usp + -240)
    (grB_frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132) ->
  stk bsegs m lo (usp + -240) -> mem_inv bsegs m ->
  evt bsegs (grB_ret 0 [] (fun _ => True) m)
    (MS (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) x1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 x2 (wz len) x4 x5 x6
             (wz SHB) x8 x9 x10 (wz Bf) t3 t4 t5 t6) F (wz GRB_SKR) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST MI.
  unfold GRB_SKR, grB_frE in *. cbn [app] in FR.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  do 18 zstep. release_frame FR ST usp.
  apply evt_done. unfold grB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** gz_skip returned 0: to S. *)
Lemma grB_wskr_ok : forall (Bf len : Z)
    (xra t0 t1 t2 x1 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6 : word) (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' : word),
      ms' = MS (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) x1 (wz 0) a1' a2 a3 a4 a5 a6 a7 x2 (wz len) x4 x5 x6
                    (wz SHB) x8 x9 x10 (wz Bf) t3 t4 t5 t6) F (wz GRB_S) fc None m (seg_rom bsegs))
    (MS (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) x1 (wz 0) a1 a2 a3 a4 a5 a6 a7 x2 (wz len) x4 x5 x6
             (wz SHB) x8 x9 x10 (wz Bf) t3 t4 t5 t6) F (wz GRB_SKR) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  unfold GRB_SKR, GRB_S.
  zstep. zstep. first [if_lit | br K0].
  apply evt_done. eexists. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The set-up (S)                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma grB_frS_frM : forall (m : mem) (w0 w16 w24 w32 w40 w48 : word) (j128 j132 : list byte),
  rw_cells bsegs m (usp + -240)
    ([C8 w0; C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 (shw (A + 160)); C8 (shw (A + 168)); C8 (wz (A + 168));
      C8 (shw (A + 40)); C8 (wz (A + 40)); C8 (shw (A + 144)); C8 (wz (A + 144)); C8 (shw (A + 72));
      C8 (shw (A + 88)); C8 (wz (A + 88)); CB 4 j128; CB 4 j132] ++ saved) ->
  rw_cells bsegs m (usp + -240) (grB_frM j128 j132 w16 w24 w32 w40 w48 (le8 w0)).
Proof. intros m w0 w16 w24 w32 w40 w48 j128 j132 H. unfold grB_frM. frcast H. Qed.

(** S: got := 0, the loop's registers and spills; to the copy loop's head. *)
Lemma grB_ws : forall (Bf len : Z) (P : mem -> Prop)
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132 : list byte) (m : mem)
    (Σ : rts RT),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  rw_cells bsegs m (usp + -240)
    (grB_frE j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j120 j128 j132) ->
  stk bsegs m lo (usp + -240) -> P m ->
  (forall m', munch [(usp - 240, usp)] m m' -> wmono bsegs m m' -> P m -> P m') ->
  mem_inv bsegs m ->
  evt bsegs (grB_l Bf len 0 [(usp - 240, usp)] P m)
    (MS (mkR xra (wz (usp + -240)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz len) x4 x5 x6
             (wz SHB) x8 x9 x10 (wz Bf) t3 t4 t5 t6) F (wz GRB_S) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Σ HA LOW FR ST HP HPk MI.
  unfold GRB_S, GRB_L, grB_frE in *. cbn [app] in FR.
  pose proof (munch_refl [(usp - 240, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 240, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m') by stack_AM HA LOW.
  pose proof (keep_intro _ HP) as KP. clear HP.
  do 13 zstep. lstep. do 3 zstep. lstep. do 4 zstep. lstep. do 2 zstep. lstep. zstep. lstep. zstep. lstep.
  do 2 zstep. lstep. do 9 (zstep; lstep). zstep.
  apply evt_done. unfold grB_l. do 26 eexists. split; [reflexivity|].
  split; [apply grB_frS_frM; exact FR|]. split; [exact ST|].
  split; [unfold keep in KP; exact (HPk _ MU WM KP)|].
  split; [replace (usp - 240) with (usp + -240) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* BRK                                                                       *)
(* ------------------------------------------------------------------------- *)

(** BRK, eof clear: the return of [got]. *)
Lemma grB_wbrk_ret : forall (Σ : rts RT) (got have nxt pos how ag past skip err : Z) (P : mem -> Prop)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag 0 past skip err) -> P m -> mem_inv bsegs m ->
  evt bsegs (grB_ret got [] P m)
    (MS (grB_br xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x8 x9 x10 x11 t3 t4 t5 t6 got)
        F (wz GRB_BRK) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP MI.
  unfold GRB_BRK, grB_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. zstep. first [if_lit | br K0].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K1].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold grB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact HP].
Qed.

(** BRK, eof set: past := 1; the return of [got]. *)
Lemma grB_wbrk_past : forall (Σ : rts RT) (got have nxt pos how ag eof past skip err : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (grB_ret got [(A, A + 136)]
               (fun m' => rw_cells bsegs m' A (hd have nxt pos GZ_READ how ag eof 1 skip err)) m)
    (MS (grB_br xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x8 x9 x10 x11 t3 t4 t5 t6 got)
        F (wz GRB_BRK) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH He Her MI.
  unfold GRB_BRK, grB_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. zstep. first [if_lit | br K0].
  zstep. zstep. rewrite sx32_wz by lia. zstep. brf K1; [kc K1|].
  do 5 zstep. first [if_lit | br K2].
  zstep. lstep.
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold grB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  unfold gunA_hd, GZ_READ. exact GH.
Qed.

(* ------------------------------------------------------------------------- *)
(* L with out empty: L's head (n stored), then the arms from LE              *)
(* ------------------------------------------------------------------------- *)

(** L with out empty: n = left stored at 132, x.have = 0; to the out-empty tests at LE (0x8acd4). *)
Lemma grB_wl_head : forall (Σ : rts RT) (bp left got nxt pos how ag eof past skip err : Z) (P : mem -> Prop)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> P m ->
  (forall m', munch [(usp - 240, usp)] m m' -> wmono bsegs m m' -> P m -> P m') ->
  0 < left < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' : word) (m' : mem),
      ms' = MS (grB_lr xra t0 t1 t2 (wz left) a1' a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
               F (wz GRB_LE) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) /\ stk bsegs m' lo (usp + -240)
      /\ P m' /\ munch [(usp - 240, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (grB_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_L) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH HP HPk Hl MI.
  unfold GRB_L, GRB_LE, grB_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(usp - 240, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 240, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m') by stack_AM HA LOW.
  pose proof (keep_intro _ HP) as KP. clear HP.
  zstep. zstep. brf KbA; [| kc KbA].
  lstep.
  zstep. zstep. first [if_lit | br KbB].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbC].
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold grB_frN; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold keep in KP; exact (HPk _ MU WM KP)|].
  split; [replace (usp - 240) with (usp + -240) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(* eof's check, load and test *)
Local Ltac l_eof :=
  let KbD := fresh "KbD" in
  zstep; zstep; zstep; first [if_lit | br KbD];
  zstep; zstep; try rewrite sx32_wz by lia; zstep.

(* avail_in's check, load and test (after eof <> 0) *)
Local Ltac l_ain :=
  let KbF := fresh "KbF" in
  zstep; zstep; zstep; first [if_lit | br KbF];
  zstep; zstep; try rewrite sx32_wz by lia; zstep.

(* how's check, load and test (eof = 0) *)
Local Ltac l_how :=
  let KbH := fresh "KbH" in
  zstep; zstep; zstep; first [if_lit | br KbH];
  zstep; try rewrite sx32_wz by lia; zstep.

(* size's check and load, n against 2 size *)
Local Ltac l_size left :=
  let KbJ := fresh "KbJ" in
  zstep; zstep; zstep; first [if_lit | br KbJ];
  zstep; zstep; try rewrite sx32_wz by lia;
  zstep; try rewrite Z.add_0_r; try rewrite (gunA_swrap32 left) by lia;
  zstep; try rewrite Z.shiftl_mul_pow2 by lia; try change (2 ^ 1) with 2; try rewrite gunA_swrap32 by lia;
  zstep.

Local Ltac lpost_fr FR ST HPk MU WM MI KP :=
  split; [unfold grB_frN; cbn [app]; exact FR|]; split; [exact ST|];
  split; [unfold keep in KP; exact (HPk _ MU WM KP)|];
  split; [replace (usp - 240) with (usp + -240) by lia; exact MU|]; split; [exact WM| exact MI].

(** LE at the end of the input (eof set, avail_in = 0), no gz_error to raise: to BRK. *)
Lemma grB_wl_end_go : forall (Σ : rts RT) (bp left got nxt pos how ag eof past skip err ni ti no ao to : Z)
    (p1 p2 : list byte) (P : mem -> Prop) (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) ->
  rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) -> P m ->
  0 < left < 2 ^ 31 -> eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  (how <> GZIP \/ err <> 0) -> mem_inv bsegs m ->
  evt bsegs (grB_b got [] P m)
    (MS (grB_lr xra t0 t1 t2 (wz left) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_LE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN FR ST GH ZS HP Hl He Her Hhr Herr Hne MI.
  pose proof (grB_frN_frM m _ _ _ _ _ _ _ _ FR) as FR0.
  unfold GRB_LE, GRB_BRK, grB_frN in FR |- *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  unfold GZIP in Hne. unfold zs_head in ZS.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  l_eof. brf KbE; [kc KbE|].
  l_ain. first [if_lit | br KbG].
  zstep. zstep. zstep. first [if_lit | br KbI].
  zstep. try rewrite sx32_wz by lia. zstep. zstep.
  destruct (Z.eq_dec how 2) as [Eh|Nh].
  - subst how. assert (Ne : err <> 0) by (destruct Hne as [N|N]; [exfalso; exact (N eq_refl)| exact N]).
    first [if_lit | br KbK].
    do 4 zstep. first [if_lit | br KbL].
    zstep. rewrite sx32_wz by lia. zstep. brf KbM; [| kc KbM].
    apply evt_done. unfold grB_b. do 34 eexists. split; [reflexivity|].
    split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
  - brf KbK; [| kc KbK].
    apply evt_done. unfold grB_b. do 34 eexists. split; [reflexivity|].
    split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** LE at the end of the input inside a gzip member with no error yet: gz_error(state, Z_BUF_ERROR,
    "unexpected end of file"), which returns to BRK. *)
Lemma grB_wl_end_err : forall (Σ : rts RT) (bp left got nxt pos ag eof past skip ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ GZIP ag eof past skip 0) ->
  rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  0 < left < 2 ^ 31 -> eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a3' a4' a5' a6' a7' : word),
      ms' = MS (grB_lr (wz GRB_BRK) t0 t1 t2 (wz A) (wz (-5)) (wz GRB_EMSG) a3' a4' a5' a6' a7' x10 t3 t4 t5 t6
                       bp left got)
               F (wz GRB_ERR) fc None m (seg_rom bsegs))
    (MS (grB_lr xra t0 t1 t2 (wz left) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_LE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN FR GH ZS Hl He Her MI.
  unfold GRB_LE, GRB_BRK, GRB_ERR, GRB_EMSG, grB_frN in *. cbn [app] in FR. unfold gunA_hd in GH.
  unfold GZ_READ, GZIP in GH. unfold zs_head in ZS.
  l_eof. brf KbE; [kc KbE|].
  l_ain. first [if_lit | br KbG].
  zstep. zstep. zstep. first [if_lit | br KbI].
  zstep. try rewrite sx32_wz by lia. zstep. zstep. first [if_lit | br KbK].
  do 4 zstep. first [if_lit | br KbL].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbM].
  do 5 zstep.
  apply evt_done. do 5 eexists. reflexivity.
Qed.

(** LE, eof clear, how = LOOK: gz_fetch(state), which returns to RF. *)
Lemma grB_wl_tofetch_look : forall (Σ : rts RT) (bp left got nxt pos ag past skip err : Z)
    (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ 0 ag 0 past skip err) ->
  0 < left < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word),
      ms' = MS (grB_lr (wz GRB_RF) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' x10 t3 t4 t5 t6 bp left got)
               F (wz GRB_FETCH) fc None m (seg_rom bsegs))
    (MS (grB_lr xra t0 t1 t2 (wz left) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_LE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN FR GH Hl MI.
  unfold GRB_LE, GRB_RF, GRB_FETCH, grB_frN in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  l_eof. first [if_lit | br KbE].
  l_how. first [if_lit | br KbI].
  zstep. zstep.
  apply evt_done. do 7 eexists. reflexivity.
Qed.

(** LE, eof clear, how <> LOOK and fewer bytes wanted than twice the buffer size: gz_fetch(state), which returns
    to RF. *)
Lemma grB_wl_tofetch_small : forall (Σ : rts RT) (bp left got nxt pos how ag past skip err : Z)
    (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ how ag 0 past skip err) ->
  0 < left < 2 ^ 31 -> how <> 0 -> - 2 ^ 31 <= how < 2 ^ 31 -> 0 <= size < 2 ^ 30 -> left < size * 2 ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word),
      ms' = MS (grB_lr (wz GRB_RF) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' x10 t3 t4 t5 t6 bp left got)
               F (wz GRB_FETCH) fc None m (seg_rom bsegs))
    (MS (grB_lr xra t0 t1 t2 (wz left) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_LE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN FR GH Hl Hh Hhr Hsz Hls MI.
  unfold GRB_LE, GRB_RF, GRB_FETCH, grB_frN in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  l_eof. first [if_lit | br KbE].
  l_how. brf KbI; [kc KbI|].
  l_size left. brf KbK; [| kc KbK].
  zstep. zstep.
  apply evt_done. do 7 eexists. reflexivity.
Qed.

(** LE, eof clear, a gzip member (how = GZIP) and at least twice the buffer size wanted: avail_out := left,
    next_out := buf; gz_decomp(state), which returns to RD. *)
Lemma grB_wl_todecomp : forall (Σ : rts RT) (bp left got nxt pos ag past skip err ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ GZIP ag 0 past skip err) ->
  rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  0 < left < 2 ^ 31 -> 0 <= size < 2 ^ 30 -> size * 2 <= left -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
      ms' = MS (grB_lr (wz GRB_RD) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' x10 t3 t4 t5 t6 bp left got)
               F (wz GRB_DECOMP) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) /\ stk bsegs m' lo (usp + -240)
      /\ rw_cells bsegs m' A (hd 0 nxt pos GZ_READ GZIP ag 0 past skip err)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni 0 ti bp left to p1 p2)
      /\ munch [(A + 136, A + 184)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (grB_lr xra t0 t1 t2 (wz left) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_LE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH ZS Hl Hsz Hls MI.
  unfold GRB_LE, GRB_RD, GRB_DECOMP, grB_frN in *. cbn [app] in FR. unfold gunA_hd in GH.
  unfold GZ_READ, GZIP in GH. unfold zs_head in ZS.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 184)] m m' -> wmono bsegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  l_eof. first [if_lit | br KbE].
  l_how. first [if_lit | (brf KbI; [kc KbI|])].
  l_size left. brf KbK; [kc KbK|].
  zstep. zstep. first [if_lit | (brf KbL; [| kc KbL])].
  zstep. zstep. zstep. first [if_lit | br KbM].
  zstep. lstep.
  zstep. zstep. zstep. first [if_lit | br KbN].
  lstep.
  zstep. zstep.
  rewrite ?(Z.mod_small left 4294967296) in ZS by lia.
  apply evt_done. do 8 eexists. split; [reflexivity|].
  split; [unfold grB_frN; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ, GZIP; exact GH|].
  split; [unfold zs_head; exact ZS|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF, gz_fetch returned 0: L again. *)
Lemma grB_wf_more : forall (bp left got : Z) (P : mem -> Prop)
    (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) -> stk bsegs m lo (usp + -240) -> P m ->
  0 < left < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (grB_l bp left got [] P m)
    (MS (grB_lr (wz GRB_RF) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_RF) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros FR ST HP Hl MI.
  pose proof (grB_frN_frM m _ _ _ _ _ _ _ _ FR) as FR0.
  unfold GRB_RF, GRB_L.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. zstep. zstep. first [if_lit | if_true | br K1].
  apply evt_done. unfold grB_l. do 26 eexists. split; [reflexivity|].
  split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF, gz_fetch failed with nothing in out: to BRK. *)
Lemma grB_wf_fail : forall (Σ : rts RT) (bp left got nxt pos how ag eof past skip err : Z) (P : mem -> Prop)
    (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> P m ->
  0 < left < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (grB_b got [] P m)
    (MS (grB_lr (wz GRB_RF) t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_RF) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP Hl MI.
  pose proof (grB_frN_frM m _ _ _ _ _ _ _ _ FR) as FR0.
  unfold GRB_RF, GRB_BRK. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K2].
  zstep.
  apply evt_done. unfold grB_b. do 34 eexists. split; [reflexivity|].
  split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* L with bytes in out: the copy                                             *)
(* ------------------------------------------------------------------------- *)

(** L with bytes in out: n = min(x.have, left) stored at 132; __asan_memcpy(buf, x.next, n), its return at
    [GRB_RC]. *)
Lemma grB_wl_tocpy : forall (Σ : rts RT) (bp left got have nxt pos how ag eof past skip err : Z) (P : mem -> Prop)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> P m ->
  (forall m', munch [(usp - 240, usp)] m m' -> wmono bsegs m m' -> P m -> P m') ->
  0 < have < 2 ^ 31 -> 0 < left < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem),
      ms' = MS (grB_lr (wz GRB_RC) t0 t1 t2 (wz bp) (wz nxt) (wz (Z.min have left)) a3 a4 a5 a6 a7 (shw (A + 8))
                       t3 t4 t5 t6 bp left got)
               F (wz e_asan_memcpy) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 (Z.min have left))
      /\ stk bsegs m' lo (usp + -240)
      /\ P m' /\ munch [(usp - 240, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (grB_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_L) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH HP HPk Hh Hl Hn MI.
  unfold GRB_L, GRB_RC, e_asan_memcpy, grB_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(usp - 240, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 240, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m') by stack_AM HA LOW.
  pose proof (keep_intro _ HP) as KP. clear HP.
  zstep. zstep. brf KbA; [| kc KbA].
  lstep.
  zstep. zstep. first [if_lit | br KbB].
  zstep. rewrite sx32_wz by lia. zstep. brf KbC; [kc KbC|].
  zstep. try rewrite Z.add_0_r. try rewrite (gunA_swrap32 left) by lia.
  zstep. brf KbD.
  - rewrite (Z.min_r have left) by (try rewrite !unsigned_lit in KbD by lia; lia).
    do 4 zstep. first [if_lit | br KbE].
    zstep. zstep. try rewrite gunA_zx32 by lia. rewrite ?(Z.mod_small left 4294967296) by lia.
    zstep. zstep.
    apply evt_done. eexists. split; [reflexivity|].
    lpost_fr FR ST HPk MU WM MI KP.
  - rewrite (Z.min_l have left) by (try rewrite !unsigned_lit in KbD by lia; lia).
    lstep.
    do 4 zstep. first [if_lit | br KbE].
    zstep. zstep. try rewrite gunA_zx32 by lia. rewrite ?(Z.mod_small have 4294967296) by lia.
    zstep. zstep.
    apply evt_done. eexists. split; [reflexivity|].
    lpost_fr FR ST HPk MU WM MI KP.
Qed.

(* T (0x8ac78): buf += k, x.pos += k behind their checks, left -= k, got += k; then the test on left *)
Local Ltac t_upd k :=
  let KbD := fresh "KbD" in let KbE := fresh "KbE" in
  zstep; try rewrite gunA_zx32 by lia; rewrite ?(Z.mod_small k 4294967296) by lia;
  zstep; zstep; ubrx;
  do 4 zstep; ubrx;
  do 4 zstep; first [if_lit | br KbD];
  do 5 zstep; ubrx;
  zstep; zstep; first [if_lit | br KbE];
  zstep; zstep; lstep;
  zstep.

(* RC: x.next += k, x.have -= k behind their checks; the error flag *)
Local Ltac rc_upd k :=
  let KbA := fresh "KbA" in let KbB := fresh "KbB" in let KbC := fresh "KbC" in
  zstep; try rewrite gunA_zx32 by lia; rewrite ?(Z.mod_small k 4294967296) by lia;
  zstep; zstep; zstep; ubrx;
  do 4 zstep; ubrx;
  zstep; zstep; first [if_lit | br KbA];
  lstep;
  zstep; zstep; first [if_lit | br KbB];
  zstep; rewrite sx32_wz by lia;
  zstep; try rewrite sx32_wz by lia; try rewrite gunA_swrap32 by lia;
  zstep; lstep;
  zstep; zstep; zstep; first [if_lit | br KbC];
  zstep; try rewrite sx32_wz by lia; zstep; zstep.

Local Ltac norm_k k nxt bp pos :=
  try replace (k + nxt) with (nxt + k) in * by lia; try replace (k + bp) with (bp + k) in * by lia;
  try replace (k + pos) with (pos + k) in * by lia.

(** RC ([k] bytes copied), all the wanted bytes delivered: x.next, x.have, x.pos stepped; the return of
    [got + k]. *)
Lemma grB_wcpy_end : forall (Σ : rts RT) (bp got k have nxt pos how ag eof past skip err : Z)
    (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 k) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < k <= have -> have < 2 ^ 31 -> 0 < nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 < bp < 2 ^ 62 ->
  0 <= got < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (grB_ret (got + k) [(A, A + 136)]
               (fun m' => rw_cells bsegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip err)) m)
    (MS (grB_lr (wz GRB_RC) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (shw (A + 8)) t3 t4 t5 t6 bp k got)
        F (wz GRB_RC) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hn Hp Hb Hg Her MI.
  unfold GRB_RC, grB_frN in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  rc_upd k.
  t_upd k.
  try rewrite gunA_swrap32 in GH by lia.
  norm_k k nxt bp pos.
  try replace (k + - k) with 0 in * by lia. try replace (k - k) with 0 in * by lia.
  first [if_lit | if_true].
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. unfold grB_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  unfold gunA_hd, GZ_READ. exact GH.
Qed.

(** RC ([k] bytes copied), bytes still wanted, no error set: the updates; L again. *)
Lemma grB_wcpy_more : forall (Σ : rts RT) (bp left got k have nxt pos how ag eof past skip : Z)
    (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 k) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip 0) ->
  0 < k <= have -> have < 2 ^ 31 -> k < left < 2 ^ 31 -> 0 < nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 ->
  0 < bp < 2 ^ 62 -> 0 <= got < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (grB_l (bp + k) (left - k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells bsegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip 0)) m)
    (MS (grB_lr (wz GRB_RC) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (shw (A + 8)) t3 t4 t5 t6 bp left got)
        F (wz GRB_RC) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hl Hn Hp Hb Hg MI.
  unfold GRB_RC, GRB_L, grB_frN in FR |- *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  rc_upd k.
  t_upd k.
  try rewrite gunA_swrap32 in GH by lia.
  norm_k k nxt bp pos.
  brf KbF; [| kc KbF].
  zstep. zstep. first [if_lit | if_true].
  norm_k k nxt bp pos.
  apply evt_done. unfold grB_l. do 26 eexists. split; [reflexivity|].
  split; [apply grB_frN_frM; unfold grB_frN; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RC ([k] bytes copied), bytes still wanted, an error set (a deferred one): the updates; to BRK. *)
Lemma grB_wcpy_brk : forall (Σ : rts RT) (bp left got k have nxt pos how ag eof past skip err : Z)
    (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 k) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < k <= have -> have < 2 ^ 31 -> k < left < 2 ^ 31 -> 0 < nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 ->
  0 < bp < 2 ^ 62 -> 0 <= got < 2 ^ 31 -> err <> 0 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (grB_b (got + k) [(A, A + 136)]
               (fun m' => rw_cells bsegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip err)) m)
    (MS (grB_lr (wz GRB_RC) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (shw (A + 8)) t3 t4 t5 t6 bp left got)
        F (wz GRB_RC) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hl Hn Hp Hb Hg Hne Her MI.
  unfold GRB_RC, GRB_BRK, grB_frN in FR |- *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  assert (Eflag : Z.b2z (err mod 18446744073709551616 <? 1) = 0).
  { destruct (Z.ltb_spec (err mod 18446744073709551616) 1) as [Lt|Lt]; [| reflexivity].
    exfalso. clear - Lt Hne Her. Z.div_mod_to_equations. lia. }
  rc_upd k.
  try rewrite Eflag. try change (0 + -1) with (-1).
  t_upd k.
  try rewrite gunA_swrap32 in GH by lia.
  norm_k k nxt bp pos.
  brf KbF; [| kc KbF].
  zstep. zstep. first [if_lit | br KbG].
  apply evt_done. unfold grB_b. do 34 eexists. split; [reflexivity|].
  split; [apply grB_frN_frM; unfold grB_frN; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* RD: gz_decomp's return                                                    *)
(* ------------------------------------------------------------------------- *)

(** RD, gz_decomp returned 0 with [h] = 0 bytes produced (x.have; the empty file), fewer than wanted: n := h, x.have := 0, x.pos
    stepped; L again. *)
Lemma grB_wd_more : forall (Σ : rts RT) (bp left got h nxt pos how ag eof past skip err : Z)
    (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd h nxt pos GZ_READ how ag eof past skip err) ->
  h = 0 -> 0 <= h < left -> left < 2 ^ 31 -> - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 <= got < 2 ^ 31 -> 0 <= bp < 2 ^ 63 ->
  mem_inv bsegs m ->
  evt bsegs (grB_l (bp + h) (left - h) (got + h) [(A, A + 136); (usp - 240, usp)]
               (fun m' => rw_cells bsegs m' A (hd 0 nxt (pos + h) GZ_READ how ag eof past skip err)) m)
    (MS (grB_lr (wz GRB_RD) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_RD) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH E0 Hh Hl Hp Hg Hb MI.
  unfold GRB_RD, GRB_L, grB_frN in FR |- *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136); (usp - 240, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136); (usp - 240, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by both_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia. lstep. lstep.
  zstep.
  t_upd h.
  norm_k h nxt bp pos.
  brf KbF; [| kc KbF].
  zstep. zstep. first [if_lit | if_true].
  norm_k h nxt bp pos.
  apply evt_done. unfold grB_l. do 26 eexists. split; [reflexivity|].
  split; [apply grB_frN_frM; unfold grB_frN; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RD, gz_decomp failed with [h] = 0 bytes produced (the empty file), fewer than wanted: n := h, x.have := 0, x.pos stepped; to BRK. *)
Lemma grB_wd_brk : forall (Σ : rts RT) (bp left got h nxt pos how ag eof past skip err : Z)
    (j0 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -240) (grB_frN j0 w16 w24 w32 w40 w48 j56 left) -> stk bsegs m lo (usp + -240) ->
  rw_cells bsegs m A (hd h nxt pos GZ_READ how ag eof past skip err) ->
  h = 0 -> 0 <= h < left -> left < 2 ^ 31 -> - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 <= got < 2 ^ 31 -> 0 <= bp < 2 ^ 63 ->
  mem_inv bsegs m ->
  evt bsegs (grB_b (got + h) [(A, A + 136); (usp - 240, usp)]
               (fun m' => rw_cells bsegs m' A (hd 0 nxt (pos + h) GZ_READ how ag eof past skip err)) m)
    (MS (grB_lr (wz GRB_RD) t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 x10 t3 t4 t5 t6 bp left got)
        F (wz GRB_RD) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH E0 Hh Hl Hp Hg Hb MI.
  unfold GRB_RD, GRB_BRK, grB_frN in FR |- *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136); (usp - 240, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136); (usp - 240, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by both_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia. lstep. lstep.
  zstep.
  t_upd h.
  norm_k h nxt bp pos.
  brf KbF; [| kc KbF].
  zstep. zstep. first [if_lit | br KbG].
  apply evt_done. unfold grB_b. do 34 eexists. split; [reflexivity|].
  split; [apply grB_frN_frM; unfold grB_frN; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

End Walks.
