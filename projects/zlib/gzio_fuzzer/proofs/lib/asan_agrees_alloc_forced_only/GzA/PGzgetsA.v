(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA PGzungetcA.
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

Definition GGA : Z := 0xa48c4.
Definition GGA_L : Z := 0xa4a5c.       (* the skip loop's head *)
Definition GGA_RF1 : Z := 0xa4b00.     (* return from gz_fetch, in the skip loop *)
Definition GGA_PAST : Z := 0xa4bb8.    (* return from gz_error, at the end of the input *)
Definition GGA_M0 : Z := 0xa4be0.      (* the copy loop's set-up: left = len - 1 *)
Definition GGA_ML : Z := 0xa4c20.      (* the copy loop's head *)
Definition GGA_RF2 : Z := 0xa4c38.     (* return from gz_fetch, in the copy loop *)
Definition GGA_RC : Z := 0xa4c80.      (* return from memchr *)
Definition GGA_RM : Z := 0xa4ca8.      (* return from __asan_memcpy *)
Definition GGA_E : Z := 0xa4d40.       (* the end: len == 1, or buf moved? *)
Definition GGA_N : Z := 0xa4d60.       (* the NUL store *)
Definition GGA_FETCH : Z := 0xa4ee8.
Definition GGA_ERR : Z := 0x889f8.
Definition GGA_EMSG : Z := 0x23e40.    (* "unexpected end of file" *)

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
Hypothesis LO : lo <= usp - 176.
Hypothesis SPH : usp + 16 <= USTACK_TOP.
Hypothesis HBf0 : 0 < Bf.
Hypothesis HBfh : Bf < 2 ^ 47.

(** The saved registers at the top of the frame: s11 .. s0 and ra (72 .. 168). *)
Local Notation saved := [C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0;
                         C8 cra].

(** The frame from gzgets' sp at the entry: the nine local slots raw, then the saved registers. *)
Definition ggA_frE (j0 j8 j16 j24 j32 j40 j48 j56 j64 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64] ++ saved.

(** len at 48, buf at 56 and the shadow base at 64 written; the slots below raw (the copy loop's set-up and the
    end read only these three). *)
Definition ggA_frS (j0 j8 j16 j24 j32 j40 : list byte) (len : Z) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; C8 (wz len); C8 (wz Bf); C8 (wz SHB)] ++ saved.

(** In the skip loop: the three shadow-check offsets at 8 / 16 / 24, err's shadow address at 32 and &err at 40. *)
Definition ggA_frL (j0 : list byte) (w8 w16 w24 : word) (len : Z) : list cell :=
  [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 (wz ((A + 120) ≫ 3 + SHB)); C8 (wz (A + 120)); C8 (wz len); C8 (wz Bf);
   C8 (wz SHB)] ++ saved.

(** In the copy loop: an offset at 40. *)
Definition ggA_frM (j0 j8 j16 j24 j32 : list byte) (w40 : word) (len : Z) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; C8 w40; C8 (wz len); C8 (wz Bf); C8 (wz SHB)] ++ saved.

Local Ltac frcast H :=
  let Hwf := fresh "Hwf" in let Hb := fresh "Hb" in let Hw := fresh "Hw" in
  destruct H as [[Hwf Hb] Hw]; split; [split; [| exact Hb]| exact Hw];
  cbn [cells_wf cell_wf app] in Hwf |- *; decompose [and] Hwf;
  repeat split; first [assumption | apply length_le8].

Lemma ggA_frL_frS : forall (m : mem) j0 w8 w16 w24 len, rw_cells asegs m (usp + -176) (ggA_frL j0 w8 w16 w24 len) ->
  rw_cells asegs m (usp + -176)
    (ggA_frS j0 (le8 w8) (le8 w16) (le8 w24) (le8 (wz ((A + 120) ≫ 3 + SHB))) (le8 (wz (A + 120))) len).
Proof. intros m j0 w8 w16 w24 len H. unfold ggA_frL, ggA_frS in *. frcast H. Qed.

Lemma ggA_frM_frS : forall (m : mem) j0 j8 j16 j24 j32 w40 len,
  rw_cells asegs m (usp + -176) (ggA_frM j0 j8 j16 j24 j32 w40 len) ->
  rw_cells asegs m (usp + -176) (ggA_frS j0 j8 j16 j24 j32 (le8 w40) len).
Proof. intros m j0 j8 j16 j24 j32 w40 len H. unfold ggA_frM, ggA_frS in *. frcast H. Qed.

(** gzgets' return with [r]: the saved registers back, [P] of the memory, written only inside [W]. *)
Definition ggA_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz r) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
                  cs11 t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom asegs)
    /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo usp /\ P m'.

(** At the copy loop's set-up (M0): s2 = the state, s3 = &x.next, s4 = &x.pos; len, buf and the shadow base in
    the frame. *)
Definition ggA_m0 (len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 j40 : list byte),
    ms' = MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 (wz A) (wz (A + 8)) (wz (A + 16))
                  x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6)
             F (wz GGA_M0) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -176) (ggA_frS j0 j8 j16 j24 j32 j40 len) /\ stk asegs m' lo (usp + -176)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** The skip loop's register file: the field addresses in s3, s4, s6, s7, s8, their shadow addresses in s0, s1, s5,
    s9, s10, s11. *)
Local Notation ggA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 8) ≫ 3 + SHB)) (wz ((A + 88) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz A) (wz (A + 8)) (wz (A + 16)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112)) (wz (A + 88)) (wz (A + 144))
       (wz (A ≫ 3 + SHB)) (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 112) ≫ 3 + SHB)) t3 t4 t5 t6).

(** At the skip loop's head (L). *)
Definition ggA_l (len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (j0 : list byte)
                    (w8 w16 w24 : word),
    ms' = MS (ggA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -176) (ggA_frL j0 w8 w16 w24 len) /\ stk asegs m' lo (usp + -176)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(* ------------------------------------------------------------------------- *)
(* The entry                                                                 *)
(* ------------------------------------------------------------------------- *)

Local Ltac enter ST FR :=
  carve_frame 176%nat ST;
  apply (rw_cells_split_CB asegs _ _ [] 176 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity];
  cbn [mk_CB_cells app] in FR.

(** file = NULL: NULL (the frame is pushed and popped). *)
Lemma ggA_wnull : forall (len : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  stk asegs m lo usp -> mem_inv asegs m ->
  evt asegs (ggA_ret 0 [(usp - 176, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz 0) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGA m).
Proof.
  intros until m. intros ST MI.
  unfold entry_st, GGA.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. first [if_lit | if_true].
  do 15 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggA_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** len <= 0: NULL.  Only [Bf < 2 ^ 63] of the buffer (a caller's buffer of no bytes has no class to bound it). *)
Lemma ggA_wlen : forall (len : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  stk asegs m lo usp -> - 2 ^ 31 <= len <= 0 -> Bf < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (ggA_ret 0 [(usp - 176, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGA m).
Proof.
  intros until m. intros ST Hl HB63 MI. clear HBfh.
  unfold entry_st, GGA.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. br KbA. zstep. br KbB. zstep. brf KbC; [| kc KbC].
  do 15 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggA_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** Not a read state: NULL. *)
Lemma ggA_wnotread : forall (Σ : rts RT) (len have nxt pos mode how ag eof past skip err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> client_consts m -> rw_cells asegs m A (hd have nxt pos mode how ag eof past skip err) ->
  1 <= len < 2 ^ 31 -> - 2 ^ 31 <= mode < 2 ^ 31 -> mode <> GZ_READ -> mem_inv asegs m ->
  evt asegs (ggA_ret 0 [(usp - 176, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl Hm NR MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GGA, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in NR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. br KbA. zstep. br KbB. zstep. brf KbC; [kc KbC|].
  do 9 zstep. first [if_lit | br KbD].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf KbE.
  2: (apply mod64_int_eq_l in KbE; [exfalso; exact (NR KbE)| lia| lia]).
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggA_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** A read state with a serious error, no stall and nothing buffered: NULL. *)
Lemma ggA_wbad : forall (Σ : rts RT) (len nxt pos how eof past skip err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> client_consts m -> rw_cells asegs m A (hd 0 nxt pos GZ_READ how 0 eof past skip err) ->
  1 <= len < 2 ^ 31 -> err <> 0 -> err <> -5 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (ggA_ret 0 [(usp - 176, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl He1 He2 Her MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GGA, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. br KbA. zstep. br KbB. zstep. brf KbC; [kc KbC|].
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
  apply evt_done. unfold ggA_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** A read state that goes on (err Z_OK / Z_BUF_ERROR, or bytes buffered; no stall), no skip pending: the frame's
    slots 32 .. 64 written; to the copy loop's set-up. *)
Lemma ggA_wnoskip : forall (Σ : rts RT) (len have nxt pos how eof past err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> client_consts m -> rw_cells asegs m A (hd have nxt pos GZ_READ how 0 eof past 0 err) ->
  1 <= len < 2 ^ 31 -> (err = -5 \/ err = 0 \/ have <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 ->
  mem_inv asegs m ->
  evt asegs (ggA_m0 len [(usp - 176, usp)]
               (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how 0 eof past 0 err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl Herr Her Hhr MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GGA, GGA_M0, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. br KbA. zstep. br KbB. zstep. brf KbC; [kc KbC|].
  do 9 zstep. first [if_lit | br KbD].
  zstep. try rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br KbE].
  do 5 zstep. first [if_lit | br KbF].
  (* err: -5, 0, or a serious error with bytes buffered *)
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [subst err|].
  - zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br KbG].
    do 4 zstep. first [if_lit | br KbM].
    lstep. lstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbN].
    lstep. lstep. zstep. zstep. lstep. zstep. zstep. zstep. first [if_lit | br KbO].
    zstep. zstep. zstep. zstep. first [if_lit | br KbP].
    apply evt_done. unfold ggA_m0. do 32 eexists. split; [reflexivity|].
    split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|].
    split; [unfold gunA_hd, GZ_READ; exact GH|].
    split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM| exact MI].
  - destruct (Z.eq_dec err 0) as [E0|N0]; [subst err|].
    + zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br KbG].
      zstep. first [if_lit | br KbH].
      do 4 zstep. first [if_lit | br KbM].
      lstep. lstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbN].
      lstep. lstep. zstep. zstep. lstep. zstep. zstep. zstep. first [if_lit | br KbO].
      zstep. zstep. zstep. zstep. first [if_lit | br KbP].
      apply evt_done. unfold ggA_m0. do 32 eexists. split; [reflexivity|].
      split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|].
      split; [unfold gunA_hd, GZ_READ; exact GH|].
      split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM| exact MI].
    + assert (Hh : have <> 0) by (destruct Herr as [E|[E|E]]; [exfalso; exact (N5 E)| exfalso; exact (N0 E)| exact E]).
      zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf KbG; [kc KbG|].
      zstep. brf KbH; [kc KbH|].
      do 4 zstep. first [if_lit | br KbI].
      zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbJ].
      do 4 zstep. first [if_lit | br KbK].
      zstep. rewrite sx32_wz by lia. zstep. brf KbL; [kc KbL|].
      do 4 zstep. first [if_lit | br KbM].
      lstep. lstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbN].
      lstep. lstep. zstep. zstep. lstep. zstep. zstep. zstep. first [if_lit | br KbO].
      zstep. zstep. zstep. zstep. first [if_lit | br KbP].
      apply evt_done. unfold ggA_m0. do 32 eexists. split; [reflexivity|].
      split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|].
      split; [unfold gunA_hd, GZ_READ; exact GH|].
      split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** From 0xa49fc with a skip pending: the frame's slots, the loop's registers and spills; to L. *)
Local Ltac skip_tail FR ST GH MU WM MI :=
  let KbM := fresh "KbM" in let KbN := fresh "KbN" in let KbO := fresh "KbO" in let KbP := fresh "KbP" in
  do 4 zstep; first [if_lit | br KbM];
  lstep; lstep; zstep; try rewrite sx32_wz by lia; zstep; first [if_lit | br KbN];
  lstep; lstep; zstep; zstep; lstep; zstep; zstep; zstep; first [if_lit | br KbO];
  zstep; zstep; zstep; zstep; brf KbP; [kc KbP|];
  do 9 zstep; lstep; do 7 zstep; lstep; do 2 zstep; lstep; do 2 zstep;
  apply evt_done; unfold ggA_l; do 21 eexists; split; [reflexivity|];
  split; [unfold ggA_frL; cbn [app]; exact FR|]; split; [exact ST|];
  split; [unfold gunA_hd, GZ_READ; exact GH|];
  split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]; split; [exact WM| exact MI].

(** A read state that goes on, a skip pending: to the skip loop. *)
Lemma ggA_wskip : forall (Σ : rts RT) (len have nxt pos how eof past skip err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> client_consts m -> rw_cells asegs m A (hd have nxt pos GZ_READ how 0 eof past skip err) ->
  1 <= len < 2 ^ 31 -> (err = -5 \/ err = 0 \/ have <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 ->
  0 < skip < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (ggA_l len [(usp - 176, usp)]
               (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how 0 eof past skip err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GGA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl Herr Her Hhr Hk MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GGA, GGA_L, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. zstep. zstep. br KbA. zstep. br KbB. zstep. brf KbC; [kc KbC|].
  do 9 zstep. first [if_lit | br KbD].
  zstep. try rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br KbE].
  do 5 zstep. first [if_lit | br KbF].
  destruct (Z.eq_dec err (-5)) as [E5|N5]; [subst err|].
  - zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br KbG].
    skip_tail FR ST GH MU WM MI.
  - destruct (Z.eq_dec err 0) as [E0|N0]; [subst err|].
    + zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep. first [if_lit | br KbG].
      zstep. first [if_lit | br KbH].
      skip_tail FR ST GH MU WM MI.
    + assert (Hh : have <> 0) by (destruct Herr as [E|[E|E]]; [exfalso; exact (N5 E)| exfalso; exact (N0 E)| exact E]).
      zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf KbG; [kc KbG|].
      zstep. brf KbH; [kc KbH|].
      do 4 zstep. first [if_lit | br KbI].
      zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbJ].
      do 4 zstep. first [if_lit | br KbK].
      zstep. rewrite sx32_wz by lia. zstep. brf KbL; [kc KbL|].
      skip_tail FR ST GH MU WM MI.
Qed.

(* ------------------------------------------------------------------------- *)
(* The skip loop (L), gz_fetch's return (RF1), the end of the input           *)
(* ------------------------------------------------------------------------- *)

Local Ltac live_AM HA LOW IN :=
  intros ? MU' WM'; apply (ART_of_munch RT AF _ _ _ _ lo HA LOW MU' WM');
  apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia].

(** L, fewer bytes to skip than x.have: skip them; nothing left: to M0. *)
Lemma ggA_wl_part : forall (Σ : rts RT) (len have nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frL j0 w8 w16 w24 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < skip < have -> have < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (ggA_m0 len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd (have - skip) (nxt + skip) (pos + skip) GZ_READ how ag eof past 0 err)) m)
    (MS (ggA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hl Hh MI.
  unfold GGA_L, GGA_M0, ggA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. br K1.
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. brf K3; [| kc K3].
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. lstep.
  zstep. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br K7].
  zstep. lstep.
  zstep. zstep. br K8.
  rewrite gunA_swrap32 in GH by lia. rewrite (Z.mod_small skip 4294967296) in GH by lia.
  replace (skip + - skip) with 0 in GH by lia.
  apply evt_done. unfold ggA_m0. do 32 eexists. split; [reflexivity|].
  split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, exactly x.have bytes to skip: skip them all; nothing left: to M0. *)
Lemma ggA_wl_done : forall (Σ : rts RT) (len have nxt pos how ag eof past err : Z) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frL j0 w8 w16 w24 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past have err) ->
  0 < have < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (ggA_m0 len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 (nxt + have) (pos + have) GZ_READ how ag eof past 0 err)) m)
    (MS (ggA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hh MI.
  unfold GGA_L, GGA_M0, ggA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. br K1.
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. brf K3; [kc K3|].
  zstep.
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. lstep.
  zstep. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br K7].
  zstep. lstep.
  zstep. zstep. br K8.
  rewrite gunA_swrap32 in GH by lia. rewrite (Z.mod_small have 4294967296) in GH by lia.
  replace (have - have) with 0 in GH by lia. replace (have + - have) with 0 in GH by lia.
  apply evt_done. unfold ggA_m0. do 32 eexists. split; [reflexivity|].
  split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, more bytes to skip than x.have: skip all x.have bytes; some left: L again. *)
Lemma ggA_wl_more : forall (Σ : rts RT) (len have nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frL j0 w8 w16 w24 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < have < skip -> have < 2 ^ 31 -> skip < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (ggA_l len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 (nxt + have) (pos + have) GZ_READ how ag eof past (skip - have) err)) m)
    (MS (ggA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hl Hh Hs MI.
  unfold GGA_L, ggA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia.
  zstep. br K1.
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. brf K3; [kc K3|].
  zstep.
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. lstep.
  zstep. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br K7].
  zstep. lstep.
  zstep. zstep. brf K8; [kc K8 |].
  rewrite gunA_swrap32 in GH by lia. rewrite (Z.mod_small have 4294967296) in GH by lia.
  replace (have - have) with 0 in GH by lia. replace (skip + - have) with (skip - have) in GH by lia.
  apply evt_done. unfold ggA_l. do 21 eexists. split; [reflexivity|].
  split; [unfold ggA_frL; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, nothing pending (x.have = 0), eof not set: gz_fetch(state), which returns to RF1. *)
Lemma ggA_wl_tofetch : forall (Σ : rts RT) (nxt pos how ag past skip err : Z)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag 0 past skip err) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word),
      ms' = MS (ggA_lr (wz GGA_RF1) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' t3 t4 t5 t6)
               F (wz GGA_FETCH) fc None m (seg_rom asegs))
    (MS (ggA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH MI.
  unfold GGA_L, GGA_RF1, GGA_FETCH in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K3].
  zstep. zstep.
  apply evt_done. do 7 eexists. reflexivity.
Qed.

(** From 0xa4c18 on: skip := 0, past := 1; to M0. *)
Local Ltac past_tail :=
  let K10 := fresh "K10" in let K11 := fresh "K11" in
  zstep; zstep; first [if_lit | br K10];
  lstep;
  zstep; zstep; zstep; zstep; zstep; first [if_lit | br K11];
  zstep; lstep.

(** L, nothing pending at the end of the input (eof set, avail_in = 0), no gz_error to raise (not a gzip member
    or an error set): skip := 0, past := 1, to M0. *)
Lemma ggA_wl_eof_go : forall (Σ : rts RT) (len nxt pos how ag eof past skip err ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frL j0 w8 w16 w24 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  (how <> GZIP \/ err <> 0) -> mem_inv asegs m ->
  evt asegs (ggA_m0 len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 nxt pos GZ_READ how ag eof 1 0 err)
                          /\ rw_cells asegs m' (A + 136) (zs_head ni 0 ti no ao to p1 p2)) m)
    (MS (ggA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH ZS He Her Hhr Herr Hne MI.
  unfold GGA_L, GGA_M0, ggA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  unfold GZIP in Hne.
  pose proof ZS as ZS0. unfold zs_head in ZS.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia. zstep. brf K3; [kc K3 |].
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
  do 6 zstep. first [if_lit | br K6].
  destruct (Z.eq_dec how 2) as [Eh|Nh].
  - (* a gzip member: an error is set *)
    subst how. assert (Ne : err <> 0) by (destruct Hne as [N|N]; [exfalso; exact (N eq_refl)| exact N]).
    zstep. try rewrite sx32_wz by lia. zstep. zstep. first [if_lit | br K7].
    zstep. zstep. zstep. first [if_lit | br K8].
    zstep. zstep. rewrite sx32_wz by lia. zstep. brf K9; [| kc K9].
    past_tail.
    apply evt_done. unfold ggA_m0. do 32 eexists. split; [reflexivity|].
    split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|].
    split; [split; [unfold gunA_hd, GZ_READ; exact GH| exact ZS0]|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - zstep. rewrite sx32_wz by lia. zstep. zstep. brf K7; [| kc K7].
    past_tail.
    apply evt_done. unfold ggA_m0. do 32 eexists. split; [reflexivity|].
    split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|].
    split; [split; [unfold gunA_hd, GZ_READ; exact GH| exact ZS0]|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The register file at gz_error's call and at its return (PAST): s0 holds the shadow base again. *)
Local Notation ggA_pr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 (wz SHB) (wz ((A + 88) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz A) (wz (A + 8)) (wz (A + 16)) (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 112)) (wz (A + 88)) (wz (A + 144))
       (wz (A ≫ 3 + SHB)) (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 112) ≫ 3 + SHB)) t3 t4 t5 t6).

(** L, nothing pending at the end of the input inside a gzip member with no error yet: gz_error(state,
    Z_BUF_ERROR, "unexpected end of file"), which returns to PAST. *)
Lemma ggA_wl_eof_err : forall (Σ : rts RT) (len nxt pos ag eof past skip ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 : list byte)
    (w8 w16 w24 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frL j0 w8 w16 w24 len) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ GZIP ag eof past skip 0) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' a5' a6' a7' : word),
      ms' = MS (ggA_pr (wz GGA_PAST) t0 t1 t2 (wz A) (wz (-5)) (wz GGA_EMSG) a3' a4' a5' a6' a7' t3 t4 t5 t6)
               F (wz GGA_ERR) fc None m (seg_rom asegs))
    (MS (ggA_lr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR GH ZS He Her MI.
  unfold GGA_L, GGA_PAST, GGA_ERR, GGA_EMSG, ggA_frL in *. cbn [app] in FR. unfold gunA_hd in GH.
  unfold GZ_READ, GZIP in GH. unfold zs_head in ZS.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. rewrite sx32_wz by lia. zstep. brf K3; [kc K3 |].
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
  do 6 zstep. first [if_lit | br K6].
  zstep. try rewrite sx32_wz by lia. zstep. zstep. first [if_lit | br K7].
  zstep. zstep. zstep. first [if_lit | br K8].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K9].
  do 5 zstep.
  apply evt_done. do 5 eexists. reflexivity.
Qed.

(** PAST (gz_error returned): skip := 0, past := 1, to M0. *)
Lemma ggA_wpast : forall (Σ : rts RT) (len have nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frL j0 w8 w16 w24 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> mem_inv asegs m ->
  evt asegs (ggA_m0 len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof 1 0 err)) m)
    (MS (ggA_pr (wz GGA_PAST) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_PAST) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH MI.
  unfold GGA_PAST, GGA_M0, ggA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  past_tail.
  apply evt_done. unfold ggA_m0. do 32 eexists. split; [reflexivity|].
  split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF1, gz_fetch failed with nothing pending: NULL. *)
Lemma ggA_wf1_fail : forall (Σ : rts RT) (len nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frL j0 w8 w16 w24 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> mem_inv asegs m ->
  evt asegs (ggA_ret 0 [] (fun _ => True) m)
    (MS (ggA_lr (wz GGA_RF1) t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_RF1) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH MI.
  unfold GGA_RF1, ggA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K2].
  do 15 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** RF1, gz_fetch did not fail with nothing pending, skip left: L again. *)
Lemma ggA_wf1_more : forall (Σ : rts RT) (len r have nxt pos how ag eof past skip err : Z) (j0 : list byte)
    (w8 w16 w24 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (P : mem -> Prop) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frL j0 w8 w16 w24 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> P m ->
  ~ (r = -1 /\ have = 0) -> - 2 ^ 31 <= r < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 -> 0 < skip < 2 ^ 63 ->
  mem_inv asegs m ->
  evt asegs (ggA_l len [] P m)
    (MS (ggA_lr (wz GGA_RF1) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GGA_RF1) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP Hnf Hr Hh Hs MI.
  unfold GGA_RF1, GGA_L, ggA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. destruct (Z.eq_dec r (-1)) as [Er|Nr].
  - subst r. assert (Nh : have <> 0) by (intros E; exact (Hnf (conj eq_refl E))).
    first [if_lit | br K0].
    zstep. zstep. first [if_lit | br K1].
    zstep. rewrite sx32_wz by lia. zstep. brf K2; [kc K2 |].
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. zstep. brf K4; [kc K4 |].
    apply evt_done. unfold ggA_l. do 21 eexists. split; [reflexivity|].
    split; [unfold ggA_frL; cbn [app]; exact FR|]. split; [exact ST|]. split; [exact HP|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - brf K0; [| kc K0].
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. zstep. brf K4; [kc K4 |].
    apply evt_done. unfold ggA_l. do 21 eexists. split; [reflexivity|].
    split; [unfold ggA_frL; cbn [app]; exact FR|]. split; [exact ST|]. split; [exact HP|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* The copy loop's set-up (M0) and head (ML)                                 *)
(* ------------------------------------------------------------------------- *)

(** The copy loop's register file: the next byte of buf at [bp] in s5, [left] bytes of room in s11, &x.next and
    &x.pos in s3 / s4, the shadow addresses of x.have, x.next and x.pos in s9, s1, s0. *)
Local Notation ggA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left :=
  (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 8) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz A) (wz (A + 8)) (wz (A + 16)) (wz bp) x6 x7 x8 (wz (A ≫ 3 + SHB)) x10 (wz left) t3 t4 t5 t6).

(** At the copy loop's head (ML). *)
Definition ggA_ml (bp left len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 : list byte) (w40 : word),
    ms' = MS (ggA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left)
             F (wz GGA_ML) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -176) (ggA_frM j0 j8 j16 j24 j32 w40 len) /\ stk asegs m' lo (usp + -176)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** At the end (E): the next byte of buf at [bp] in s5. *)
Definition ggA_e (bp len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
                    (m' : mem) (j0 j8 j16 j24 j32 j40 : list byte),
    ms' = MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 (wz bp) x6 x7 x8 x9 x10
                  x11 t3 t4 t5 t6)
             F (wz GGA_E) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -176) (ggA_frS j0 j8 j16 j24 j32 j40 len) /\ stk asegs m' lo (usp + -176)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** At the NUL store (N): the byte's address [bp] in s5, buf in a2. *)
Definition ggA_n (bp len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x0 x1 a0 a1 a3 a4 a5 a6 a7 x2 x3 x4 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
                    (m' : mem) (j0 j8 j16 j24 j32 j40 : list byte),
    ms' = MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 (wz Bf) a3 a4 a5 a6 a7 x2 x3 x4 (wz bp) x6 x7 x8 x9
                  x10 x11 t3 t4 t5 t6)
             F (wz GGA_N) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -176) (ggA_frS j0 j8 j16 j24 j32 j40 len) /\ stk asegs m' lo (usp + -176)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** M0 with len = 1 (left = 0): to the NUL store, at buf. *)
Lemma ggA_wm0_one : forall (P : mem -> Prop)
    (xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 : list byte) (m : mem),
  rw_cells asegs m (usp + -176) (ggA_frS j0 j8 j16 j24 j32 j40 1) -> stk asegs m lo (usp + -176) -> P m ->
  mem_inv asegs m ->
  evt asegs (ggA_n Bf 1 [] P m)
    (MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 (wz A) (wz (A + 8)) (wz (A + 16))
             x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGA_M0) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST HP MI.
  pose proof FR as FR0.
  unfold GGA_M0, GGA_N, ggA_frS in FR |- *. cbn [app] in FR.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. try rewrite sx32_wz by lia. try rewrite gunA_swrap32 by lia. zstep. zstep. zstep.
  first [if_lit | if_true | br KbA].
  apply evt_done. unfold ggA_n. do 33 eexists. split; [reflexivity|].
  split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** M0 with len >= 2: left = len - 1, buf at Bf; to ML. *)
Lemma ggA_wm0 : forall (len : Z) (P : mem -> Prop)
    (xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 : list byte) (m : mem) (Σ : rts RT),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  rw_cells asegs m (usp + -176) (ggA_frS j0 j8 j16 j24 j32 j40 len) -> stk asegs m lo (usp + -176) -> P m ->
  (forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> P m -> P m') ->
  2 <= len < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (ggA_ml Bf (len - 1) len [(usp - 176, usp)] P m)
    (MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 (wz A) (wz (A + 8)) (wz (A + 16))
             x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) F (wz GGA_M0) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Σ HA LOW FR ST HP HPk Hl MI.
  unfold GGA_M0, GGA_ML, ggA_frS in *. cbn [app] in FR.
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(usp - 176, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  pose proof (keep_intro _ HP) as KP. clear HP.
  zstep. zstep. try rewrite sx32_wz by lia. try rewrite gunA_swrap32 by lia. zstep. zstep. zstep. br KbA.
  do 7 zstep. lstep.
  do 3 zstep.
  apply evt_done. unfold ggA_ml. do 27 eexists. split; [reflexivity|].
  split; [unfold ggA_frM; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold keep in KP; exact (HPk _ MU WM KP)|].
  split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** ML with x.have = 0: to gz_fetch(state), its return at [GGA_RF2]. *)
Lemma ggA_wml_fetch : forall (Σ : rts RT) (bp left nxt pos how ag eof past skip err : Z)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> mem_inv asegs m ->
  evt asegs (fun ms' =>
      ms' = MS (ggA_mr (wz GGA_RF2) t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 (wz 0) t3 t4 t5 t6 bp left)
               F (wz GGA_FETCH) fc None m (seg_rom asegs))
    (MS (ggA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left) F (wz GGA_ML) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH MI.
  unfold GGA_ML, GGA_RF2, GGA_FETCH in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. first [if_lit | br KbA].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbB].
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** RF2, gz_fetch failed with nothing in out: to E (what was copied stays). *)
Lemma ggA_wf2_fail : forall (Σ : rts RT) (bp left len nxt pos how ag eof past skip err : Z) (P : mem -> Prop)
    (j0 j8 j16 j24 j32 : list byte) (w40 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frM j0 j8 j16 j24 j32 w40 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> P m -> mem_inv asegs m ->
  evt asegs (ggA_e bp len [] P m)
    (MS (ggA_mr (wz GGA_RF2) t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left)
        F (wz GGA_RF2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP MI.
  pose proof (ggA_frM_frS m _ _ _ _ _ _ _ FR) as FRS.
  unfold GGA_RF2, GGA_E in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite sx32_wz by lia. zstep. zstep. first [if_lit | br K1].
  zstep. first [if_lit | br K2].
  apply evt_done. unfold ggA_e. do 34 eexists. split; [reflexivity|].
  split; [exact FRS|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF2, gz_fetch did not fail and out is still empty (the end of the file): past := 1; to E. *)
Lemma ggA_wf2_eof : forall (Σ : rts RT) (bp left len r nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 : list byte) (w40 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frM j0 j8 j16 j24 j32 w40 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) ->
  r <> -1 -> - 2 ^ 31 <= r < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (ggA_e bp len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 nxt pos GZ_READ how ag eof 1 skip err)) m)
    (MS (ggA_mr (wz GGA_RF2) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left)
        F (wz GGA_RF2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hr1 Hr MI.
  unfold GGA_RF2, GGA_E, ggA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite sx32_wz by lia. zstep. zstep. brf K1; [kc K1|].
  zstep. first [if_lit | br K2].
  zstep.
  do 5 zstep. zstep. first [if_lit | br K3].
  zstep. lstep.
  apply evt_done. unfold ggA_e. do 34 eexists. split; [reflexivity|].
  split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** ML with bytes in out: n = min(x.have, left); memchr(x.next, '\n', n), its return at [GGA_RC]. *)
Lemma ggA_wml_chr : forall (Σ : rts RT) (bp left have nxt pos how ag eof past skip err : Z)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < have < 2 ^ 31 -> 0 < left < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> mem_inv asegs m ->
  evt asegs (fun ms' =>
      ms' = MS (ggA_mr (wz GGA_RC) t0 t1 t2 (wz nxt) (wz 10) (wz (Z.min have left)) a3 a4 a5 a6 a7 x6 x7 (wz nxt)
                       (wz (Z.min have left)) t3 t4 t5 t6 bp left)
               F (wz e_memchr) fc None m (seg_rom asegs))
    (MS (ggA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x10 t3 t4 t5 t6 bp left) F (wz GGA_ML) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN GH Hh Hl Hn MI.
  unfold GGA_ML, GGA_RC, e_memchr in *. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. first [if_lit | br KbA].
  zstep. rewrite sx32_wz by lia. zstep. br KbB.
  zstep. brf KbC.
  - rewrite (Z.min_l have left) by (try rewrite !unsigned_lit in KbC by lia; lia).
    zstep. zstep. first [if_lit | br KbD].
    zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep.
    try rewrite (Z.mod_small _ 4294967296) by lia.
    apply evt_done. reflexivity.
  - rewrite (Z.min_r have left) by (try rewrite !unsigned_lit in KbC by lia; lia).
    zstep. zstep. zstep. first [if_lit | br KbD].
    zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep.
    try rewrite (Z.mod_small _ 4294967296) by lia.
    apply evt_done. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* memchr's return, memcpy's return                                          *)
(* ------------------------------------------------------------------------- *)

(** memchr found no newline: memcpy(buf, x.next, n), its return at [GGA_RM]. *)
Lemma ggA_wchr_nf : forall (bp left n nxt : Z) (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 x7 t3 t4 t5 t6 : word) (m : mem),
  0 < n < 2 ^ 31 ->
  evt asegs (fun ms' =>
      ms' = MS (ggA_mr (wz GGA_RM) t0 t1 t2 (wz bp) (wz nxt) (wz n) a3 a4 a5 a6 a7 (wz 0) (wz n) (wz nxt) (wz n)
                       t3 t4 t5 t6 bp left)
               F (wz e_asan_memcpy) fc None m (seg_rom asegs))
    (MS (ggA_mr xra t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 x6 x7 (wz nxt) (wz n) t3 t4 t5 t6 bp left)
        F (wz GGA_RC) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hn.
  unfold GGA_RC, GGA_RM, e_asan_memcpy.
  zstep. zstep. first [if_lit | if_true].
  zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep. zstep.
  try rewrite (Z.mod_small _ 4294967296) by lia.
  apply evt_done. reflexivity.
Qed.

(** memchr found the newline [i] bytes on: memcpy(buf, x.next, i + 1), its return at [GGA_RM]. *)
Lemma ggA_wchr_f : forall (bp left n nxt i : Z) (xra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x6 x7 t3 t4 t5 t6 : word) (m : mem),
  0 <= i < n -> n < 2 ^ 31 -> 0 < nxt < 2 ^ 62 ->
  evt asegs (fun ms' =>
      ms' = MS (ggA_mr (wz GGA_RM) t0 t1 t2 (wz bp) (wz nxt) (wz (i + 1)) a3 a4 a5 a6 a7 (wz (nxt + i)) (wz (i + 1))
                       (wz nxt) (wz (i + 1)) t3 t4 t5 t6 bp left)
               F (wz e_asan_memcpy) fc None m (seg_rom asegs))
    (MS (ggA_mr xra t0 t1 t2 (wz (nxt + i)) a1 a2 a3 a4 a5 a6 a7 x6 x7 (wz nxt) (wz n) t3 t4 t5 t6 bp left)
        F (wz GGA_RC) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hi Hn Hx.
  unfold GGA_RC, GGA_RM, e_asan_memcpy.
  zstep. zstep. br KbA.
  zstep. try rewrite sx32_wz by lia. replace (nxt + i - nxt) with i by lia.
  try rewrite gunA_swrap32 by lia. try rewrite (Z.mod_small i) by lia.
  zstep.
  zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep. zstep.
  try rewrite (Z.mod_small _ 4294967296) by lia.
  apply evt_done. reflexivity.
Qed.

(** memcpy returned, [k] bytes copied; the newline found ([res <> 0]) or no room left: x.have, x.next, x.pos
    updated, buf moved on; to E. *)
Lemma ggA_wcpy_end : forall (Σ : rts RT) (bp left len k res have nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 : list byte) (w40 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frM j0 j8 j16 j24 j32 w40 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < k <= have -> have < 2 ^ 31 -> k <= left < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 ->
  0 <= bp < 2 ^ 62 -> 0 <= res < 2 ^ 63 -> (res <> 0 \/ left - k = 0) -> mem_inv asegs m ->
  evt asegs (ggA_e (bp + k) len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip err)) m)
    (MS (ggA_mr (wz GGA_RM) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz res) (wz k) (wz nxt) (wz k) t3 t4 t5 t6 bp left)
        F (wz GGA_RM) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hl Hn Hp Hb Hr Hend MI.
  unfold GGA_RM, GGA_E, ggA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br KbA].
  zstep. rewrite sx32_wz by lia. zstep. try rewrite sx32_wz by lia. lstep.
  zstep. zstep. first [if_lit | br KbB].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br KbC].
  zstep. zstep. lstep.
  zstep.
  try rewrite gunA_swrap32 in GH by lia.
  destruct (Z.eq_dec res 0) as [-> | R0].
  - destruct Hend as [Hend | Hend]; [contradiction|].
    zstep. first [if_lit | if_true].
    zstep. try rewrite sx32_wz by lia. try rewrite gunA_swrap32 by lia. replace (left - k) with 0 by lia.
    zstep. first [if_lit | if_true]. zstep.
    apply evt_done. unfold ggA_e. do 34 eexists. split; [reflexivity|].
    split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - zstep. br KbD.
    apply evt_done. unfold ggA_e. do 34 eexists. split; [reflexivity|].
    split; [unfold ggA_frS; cbn [app]; frcast FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** memcpy returned, [k] bytes copied, no newline, room left: the updates; ML again. *)
Lemma ggA_wcpy_more : forall (Σ : rts RT) (bp left len k have nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 : list byte) (w40 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (ggA_frM j0 j8 j16 j24 j32 w40 len) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < k <= have -> have < 2 ^ 31 -> k < left < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 ->
  0 <= bp < 2 ^ 62 -> mem_inv asegs m ->
  evt asegs (ggA_ml (bp + k) (left - k) len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip err)) m)
    (MS (ggA_mr (wz GGA_RM) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 0) (wz k) (wz nxt) (wz k) t3 t4 t5 t6 bp left)
        F (wz GGA_RM) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hl Hn Hp Hb MI.
  unfold GGA_RM, GGA_ML, ggA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br KbA].
  zstep. rewrite sx32_wz by lia. zstep. try rewrite sx32_wz by lia. lstep.
  zstep. zstep. first [if_lit | br KbB].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br KbC].
  zstep. zstep. lstep.
  zstep.
  try rewrite gunA_swrap32 in GH by lia.
  zstep. first [if_lit | if_true].
  zstep. try rewrite sx32_wz by lia. try rewrite gunA_swrap32 by lia. zstep. br KbD.
  apply evt_done. unfold ggA_ml. do 27 eexists. split; [reflexivity|].
  split; [unfold ggA_frM; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* The end (E) and the NUL store (N)                                         *)
(* ------------------------------------------------------------------------- *)

(** E with nothing copied and len <> 1: NULL. *)
Lemma ggA_we_null : forall (len : Z)
    (xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 : list byte) (m : mem),
  rw_cells asegs m (usp + -176) (ggA_frS j0 j8 j16 j24 j32 j40 len) -> stk asegs m lo (usp + -176) ->
  2 <= len < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (ggA_ret 0 [] (fun _ => True) m)
    (MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 (wz Bf) x6 x7 x8 x9 x10
             x11 t3 t4 t5 t6) F (wz GGA_E) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST Hl MI.
  unfold GGA_E, ggA_frS in *. cbn [app] in FR.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. zstep. brf KbA; [kc KbA|].
  zstep. zstep. brf KbB; [kc KbB|].
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. unfold ggA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** E with len = 1, or bytes copied: to the NUL store. *)
Lemma ggA_we_go : forall (bp len : Z) (P : mem -> Prop)
    (xra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 : list byte) (m : mem),
  rw_cells asegs m (usp + -176) (ggA_frS j0 j8 j16 j24 j32 j40 len) -> stk asegs m lo (usp + -176) -> P m ->
  1 <= len < 2 ^ 31 -> (len = 1 \/ bp <> Bf) -> 0 <= bp < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (ggA_n bp len [] P m)
    (MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 (wz bp) x6 x7 x8 x9 x10
             x11 t3 t4 t5 t6) F (wz GGA_E) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST HP Hl Hgo Hb MI.
  pose proof FR as FR0.
  unfold GGA_E, GGA_N, ggA_frS in FR |- *. cbn [app] in FR.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. zstep.
  destruct (Z.eq_dec len 1) as [E1|N1].
  - subst len. first [if_lit | br KbA].
    zstep.
    apply evt_done. unfold ggA_n. do 33 eexists. split; [reflexivity|].
    split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
  - assert (Nb : bp <> Bf) by (destruct Hgo as [E|N]; [exfalso; exact (N1 E)| exact N]).
    brf KbA; [kc KbA|].
    zstep. zstep. brf KbB; [| kc KbB].
    apply evt_done. unfold ggA_n. do 33 eexists. split; [reflexivity|].
    split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** N: buf[bp - Bf] = 0 behind its shadow check ([bs] is buf's array in the memory); buf. *)
Lemma ggA_wnul : forall (Σ : rts RT) (bp len : Z) (bs : list byte)
    (xra t0 t1 t2 x0 x1 a0 a1 a3 a4 a5 a6 a7 x2 x3 x4 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 : list byte) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  rw_cells asegs m (usp + -176) (ggA_frS j0 j8 j16 j24 j32 j40 len) -> stk asegs m lo (usp + -176) ->
  u8arr asegs m Bf bs -> Bf <= bp < Bf + Z.of_nat (length bs) -> bp < 2 ^ 63 -> (bp + 1 <= lo \/ usp <= bp) ->
  acc asegs m bp 1 ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) lo bp -> mem_inv asegs m ->
  evt asegs (ggA_ret Bf [(bp, bp + 1)] (fun m' => u8arr asegs m' Bf (upd bs (Z.to_nat (bp - Bf)) (Z_to_bv 8 0))) m)
    (MS (mkR xra (wz (usp + -176)) gp tp t0 t1 t2 x0 x1 a0 a1 (wz Bf) a3 a4 a5 a6 a7 x2 x3 x4 (wz bp) x6 x7 x8 x9 x10
             x11 t3 t4 t5 t6) F (wz GGA_N) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW FR ST U Hbp Hbp63 Hbpf HACC HCL MI.
  unfold GGA_N, ggA_frS in *. cbn [app] in FR.
  pose proof (munch_refl [(bp, bp + 1)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(bp, bp + 1)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; replace x with bp by lia; exact HCL).
  assert (LND : Z.land bp 7 = bp mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  zstep. zstep. zstep.
  destruct (HACC 0 ltac:(lia)) as (b & HB & SB). rewrite Z.add_0_r in HB, SB.
  unfold shad in HB.
  replace (bp / 8) with (Z.shiftr bp 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read asegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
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
    apply evt_done; unfold ggA_ret; do 15 eexists; split; [reflexivity|].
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
  all: apply evt_done; unfold ggA_ret; do 15 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|]; split; [exact ST| exact U].
Qed.

End Walks.
