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

Definition GRDA : Z := 0xa27bc.        (* gz_read *)
Definition GRDA_L : Z := 0xa28c0.      (* the skip loop's head *)
Definition GRDA_RF1 : Z := 0xa2970.    (* return from gz_fetch, in the skip loop *)
Definition GRDA_PAST : Z := 0xa2a30.   (* return from gz_error, at the end of the input in the skip loop *)
Definition GRDA_S : Z := 0xa2a58.      (* the copy loop's set-up *)
Definition GRDA_M : Z := 0xa2b0c.      (* the copy loop's head *)
Definition GRDA_RC : Z := 0xa2b64.     (* return from __asan_memcpy *)
Definition GRDA_RF2 : Z := 0xa2c54.    (* return from gz_fetch, in the copy loop *)
Definition GRDA_RD : Z := 0xa2d48.     (* return from gz_decomp *)
Definition GRDA_BRK : Z := 0xa2f10.    (* the loop left with bytes still wanted (and gz_error's return in the copy loop) *)
Definition GRDA_FETCH : Z := 0xa4ee8.
Definition GRDA_ERR : Z := 0x889f8.
Definition GRDA_DECOMP : Z := 0xa5800.
Definition GRDA_EMSG : Z := 0x23e40.   (* "unexpected end of file" *)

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
Hypothesis LO : lo <= usp - 272.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

(** The saved registers at the top of the frame: s11 .. s0 and ra (168 .. 264). *)
Local Notation saved := [C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0;
                         C8 cra].

(** The shadow address of a field. *)
Local Notation shw x := (wz (x ≫ 3 + SHB)).

(** At the copy loop's set-up: the entry's spills (112: the state's offset in its granule, never read back as a
    value; 120: the state's granule number; 128: &how; 144: &eof; 152: &avail_in; 160: &x.next); the rest raw. *)
Definition grA_frS (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word)
    (j136 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80;
   CB 8 j88; CB 8 j96; CB 8 j104; C8 w112; C8 (wz (A ≫ 3)); C8 (wz (A + 72)); CB 8 j136; C8 (wz (A + 88));
   C8 (wz (A + 144)); C8 (wz (A + 8))] ++ saved.

(** In the skip loop: three partial-check offsets at 96, 104 and 136 as well. *)
Definition grA_frL (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte) (w96 w104 w112 w136 : word)
    : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80;
   CB 8 j88; C8 w96; C8 w104; C8 w112; C8 (wz (A ≫ 3)); C8 (wz (A + 72)); C8 w136; C8 (wz (A + 88));
   C8 (wz (A + 144)); C8 (wz (A + 8))] ++ saved.

Local Ltac frcast H :=
  let Hwf := fresh "Hwf" in let Hb := fresh "Hb" in let Hw := fresh "Hw" in
  destruct H as [[Hwf Hb] Hw]; split; [split; [| exact Hb]| exact Hw];
  cbn [cells_wf cell_wf app] in Hwf |- *; decompose [and] Hwf;
  repeat split; first [assumption | apply length_le8].

Lemma grA_frL_frS : forall (m : mem) j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136,
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  rw_cells asegs m (usp + -272)
    (grA_frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 (le8 w96) (le8 w104) w112 (le8 w136)).
Proof. intros until w136. intros H. unfold grA_frL, grA_frS in *. frcast H. Qed.

(** gz_read's return with [r]: the saved registers back, [P] of the memory, written only inside [W]. *)
Definition grA_ret (r : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz r) a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
                  cs11 t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom asegs)
    /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo usp /\ P m'.

(** At the copy loop's set-up (S): s0 = the state, s3 = buf, s5 = len, s7 = &x.pos, s10 the shadow base. *)
Definition grA_s (len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word)
                    (j136 : list byte),
    ms' = MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len) x6
                  (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6)
             F (wz GRDA_S) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -272) (grA_frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136)
    /\ stk asegs m' lo (usp + -272)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** The skip loop's register file: the state in s0, buf and len in s3 / s5, &x.pos and &skip in s7 / s8, the shadow
    addresses of x.have, skip, x.next, eof, avail_in and x.pos in s2, s4, s6, s9, s1, s11. *)
Local Notation grA_lr len xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) (shw (A + 144)) a0 a1 a2 a3 a4 a5 a6 a7
       (shw A) (wz Bf) (shw (A + 112)) (wz len) (shw (A + 8)) (wz (A + 16)) (wz (A + 112)) (shw (A + 88)) (wz SHB)
       (shw (A + 16)) t3 t4 t5 t6).

(** At the skip loop's head (L). *)
Definition grA_l (len : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte) (w96 w104 w112 w136 : word),
    ms' = MS (grA_lr len xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136)
    /\ stk asegs m' lo (usp + -272)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(* ------------------------------------------------------------------------- *)
(* The entry                                                                 *)
(* ------------------------------------------------------------------------- *)

Local Ltac enter ST FR :=
  carve_frame 272%nat ST;
  apply (rw_cells_split_CB asegs _ _ [] 272 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat)
    in FR; [| reflexivity];
  cbn [mk_CB_cells app] in FR.

(** len = 0: 0 (the frame is pushed and popped). *)
Lemma grA_wlen0 : forall (t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  stk asegs m lo usp -> mem_inv asegs m ->
  evt asegs (grA_ret 0 [(usp - 272, usp)] (fun _ => True) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 a0 a1 (wz 0) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GRDA m).
Proof.
  intros until m. intros ST MI.
  unfold entry_st, GRDA.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 272, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. first [if_lit | if_true].
  do 18 zstep. release_frame FR ST usp.
  apply evt_done. unfold grA_ret. do 15 eexists. split; [reflexivity|].
  split; [replace (usp - 272) with (usp + -272) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ST| exact I].
Qed.

(** len <> 0, no skip pending: the field addresses spilled; to the copy loop's set-up. *)
Lemma grA_wnoskip : forall (Σ : rts RT) (len have nxt pos how ag eof past err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> client_consts m -> rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past 0 err) ->
  0 < len < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (grA_s len [(usp - 272, usp)]
               (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof past 0 err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GRDA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GRDA, GRDA_S, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 272, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 272, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. brf KbA; [kc KbA|].
  do 9 zstep. first [if_lit | br KbB].
  zstep. zstep. zstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. zstep. lstep. zstep. lstep.
  zstep. first [if_lit | br KbC].
  apply evt_done. unfold grA_s. do 40 eexists. split; [reflexivity|].
  split; [unfold grA_frS; cbn [app]; frcast FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [replace (usp - 272) with (usp + -272) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** len <> 0, a skip pending: the loop's registers and spills; to the skip loop. *)
Lemma grA_wskip : forall (Σ : rts RT) (len have nxt pos how ag eof past skip err : Z)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk asegs m lo usp -> client_consts m -> rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < len < 2 ^ 31 -> 0 < skip < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (grA_l len [(usp - 272, usp)]
               (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof past skip err)) m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz A) (wz Bf) (wz len) a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8
       cs9 cs10 cs11 t3 t4 t5 t6 F fc GRDA m).
Proof.
  intros until m. intros HA LOW IN ST CC GH Hl Hk MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GRDA, GRDA_L, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 272, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 272, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  enter ST FR.
  do 14 lstep. zstep. brf KbA; [kc KbA|].
  do 9 zstep. first [if_lit | br KbB].
  zstep. zstep. zstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. zstep. lstep. zstep. lstep.
  zstep. brf KbC; [kc KbC|].
  do 4 zstep. lstep. do 11 zstep. lstep. zstep. zstep. lstep. zstep. zstep. zstep.
  apply evt_done. unfold grA_l. do 33 eexists. split; [reflexivity|].
  split; [unfold grA_frL; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [replace (usp - 272) with (usp + -272) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* The skip loop (L), gz_fetch's return (RF1), the end of the input           *)
(* ------------------------------------------------------------------------- *)

Local Ltac live_AM HA LOW IN :=
  intros ? MU' WM'; apply (ART_of_munch RT AF _ _ _ _ lo HA LOW MU' WM');
  apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia].

(** L, fewer bytes to skip than x.have: skip them; nothing left: to S. *)
Lemma grA_wl_part : forall (Σ : rts RT) (len have nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < skip < have -> have < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (grA_s len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd (have - skip) (nxt + skip) (pos + skip) GZ_READ how ag eof past 0 err)) m)
    (MS (grA_lr len xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hl Hh MI.
  unfold GRDA_L, GRDA_S, grA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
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
  zstep. zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br K7].
  zstep. lstep.
  zstep. zstep. br K8.
  rewrite gunA_swrap32 in GH by lia. rewrite (Z.mod_small skip 4294967296) in GH by lia.
  replace (skip + - skip) with 0 in GH by lia.
  apply evt_done. unfold grA_s. do 40 eexists. split; [reflexivity|].
  split; [unfold grA_frS; cbn [app]; frcast FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, exactly x.have bytes to skip: skip them all; nothing left: to S. *)
Lemma grA_wl_done : forall (Σ : rts RT) (len have nxt pos how ag eof past err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past have err) ->
  0 < have < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (grA_s len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 (nxt + have) (pos + have) GZ_READ how ag eof past 0 err)) m)
    (MS (grA_lr len xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hh MI.
  unfold GRDA_L, GRDA_S, grA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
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
  zstep. zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br K7].
  zstep. lstep.
  zstep. zstep. br K8.
  rewrite gunA_swrap32 in GH by lia. rewrite (Z.mod_small have 4294967296) in GH by lia.
  replace (have - have) with 0 in GH by lia. replace (have + - have) with 0 in GH by lia.
  apply evt_done. unfold grA_s. do 40 eexists. split; [reflexivity|].
  split; [unfold grA_frS; cbn [app]; frcast FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, more bytes to skip than x.have: skip all x.have bytes; some left: L again. *)
Lemma grA_wl_more : forall (Σ : rts RT) (len have nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < have < skip -> have < 2 ^ 31 -> skip < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (grA_l len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 (nxt + have) (pos + have) GZ_READ how ag eof past (skip - have) err)) m)
    (MS (grA_lr len xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hl Hh Hs MI.
  unfold GRDA_L, grA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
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
  zstep. zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. lstep.
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br K7].
  zstep. lstep.
  zstep. zstep. brf K8; [kc K8|].
  rewrite gunA_swrap32 in GH by lia. rewrite (Z.mod_small have 4294967296) in GH by lia.
  replace (have - have) with 0 in GH by lia. replace (skip + - have) with (skip - have) in GH by lia.
  apply evt_done. unfold grA_l. do 33 eexists. split; [reflexivity|].
  split; [unfold grA_frL; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, nothing pending (x.have = 0), eof not set: gz_fetch(state), which returns to RF1. *)
Lemma grA_wl_tofetch : forall (Σ : rts RT) (len nxt pos how ag past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag 0 past skip err) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word),
      ms' = MS (grA_lr len (wz GRDA_RF1) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' t3 t4 t5 t6)
               F (wz GRDA_FETCH) fc None m (seg_rom asegs))
    (MS (grA_lr len xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR GH MI.
  unfold GRDA_L, GRDA_RF1, GRDA_FETCH, grA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K3].
  zstep. zstep.
  apply evt_done. do 7 eexists. reflexivity.
Qed.

(** From 0xa2a90 on: skip := 0, past := 1; to S. *)
Local Ltac past_tail :=
  let K10 := fresh "K10" in let K11 := fresh "K11" in
  zstep; zstep; first [if_lit | br K10];
  lstep;
  zstep; zstep; zstep; zstep; zstep; first [if_lit | br K11];
  zstep; lstep.

(** L, nothing pending at the end of the input (eof set, avail_in = 0), no gz_error to raise (not a gzip member
    or an error set): skip := 0, past := 1, to S. *)
Lemma grA_wl_eof_go : forall (Σ : rts RT) (len nxt pos how ag eof past skip err ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  (how <> GZIP \/ err <> 0) -> mem_inv asegs m ->
  evt asegs (grA_s len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 nxt pos GZ_READ how ag eof 1 0 err)
                          /\ rw_cells asegs m' (A + 136) (zs_head ni 0 ti no ao to p1 p2)) m)
    (MS (grA_lr len xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH ZS He Her Hhr Herr Hne MI.
  unfold GRDA_L, GRDA_S, grA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  unfold GZIP in Hne.
  pose proof ZS as ZS0. unfold zs_head in ZS.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. rewrite sx32_wz by lia. zstep. brf K3; [kc K3|].
  zstep. zstep. first [if_lit | br K4].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
  do 5 zstep. first [if_lit | br K6].
  destruct (Z.eq_dec how 2) as [Eh|Nh].
  - (* a gzip member: an error is set *)
    subst how. assert (Ne : err <> 0) by (destruct Hne as [N|N]; [exfalso; exact (N eq_refl)| exact N]).
    zstep. try rewrite sx32_wz by lia. zstep. zstep. first [if_lit | br K7].
    do 5 zstep. first [if_lit | br K8].
    zstep. rewrite sx32_wz by lia. zstep. brf K9; [| kc K9].
    past_tail.
    apply evt_done. unfold grA_s. do 40 eexists. split; [reflexivity|].
    split; [unfold grA_frS; cbn [app]; frcast FR|]. split; [exact ST|].
    split; [split; [unfold gunA_hd, GZ_READ; exact GH| exact ZS0]|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - zstep. rewrite sx32_wz by lia. zstep. zstep. brf K7; [| kc K7].
    past_tail.
    apply evt_done. unfold grA_s. do 40 eexists. split; [reflexivity|].
    split; [unfold grA_frS; cbn [app]; frcast FR|]. split; [exact ST|].
    split; [split; [unfold gunA_hd, GZ_READ; exact GH| exact ZS0]|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** L, nothing pending at the end of the input inside a gzip member with no error yet: gz_error(state,
    Z_BUF_ERROR, "unexpected end of file"), which returns to PAST. *)
Lemma grA_wl_eof_err : forall (Σ : rts RT) (len nxt pos ag eof past skip ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ GZIP ag eof past skip 0) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' a5' a6' a7' : word),
      ms' = MS (grA_lr len (wz GRDA_PAST) t0 t1 t2 (wz A) (wz (-5)) (wz GRDA_EMSG) a3' a4' a5' a6' a7' t3 t4 t5 t6)
               F (wz GRDA_ERR) fc None m (seg_rom asegs))
    (MS (grA_lr len xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_L) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR GH ZS He Her MI.
  unfold GRDA_L, GRDA_PAST, GRDA_ERR, GRDA_EMSG, grA_frL in *. cbn [app] in FR. unfold gunA_hd in GH.
  unfold GZ_READ, GZIP in GH. unfold zs_head in ZS.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite gunA_zx32 by lia. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep. rewrite sx32_wz by lia. zstep. brf K3; [kc K3|].
  zstep. zstep. first [if_lit | br K4].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K5].
  do 5 zstep. first [if_lit | br K6].
  zstep. try rewrite sx32_wz by lia. zstep. zstep. first [if_lit | br K7].
  do 5 zstep. first [if_lit | br K8].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K9].
  do 5 zstep.
  apply evt_done. do 5 eexists. reflexivity.
Qed.

(** PAST (gz_error returned): skip := 0, past := 1, to S. *)
Lemma grA_wpast : forall (Σ : rts RT) (len have nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> mem_inv asegs m ->
  evt asegs (grA_s len [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof 1 0 err)) m)
    (MS (grA_lr len (wz GRDA_PAST) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_PAST) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH MI.
  unfold GRDA_PAST, GRDA_S, grA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  past_tail.
  apply evt_done. unfold grA_s. do 40 eexists. split; [reflexivity|].
  split; [unfold grA_frS; cbn [app]; frcast FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF1, gz_fetch failed with nothing pending: 0. *)
Lemma grA_wf1_fail : forall (Σ : rts RT) (len nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> mem_inv asegs m ->
  evt asegs (grA_ret 0 [] (fun _ => True) m)
    (MS (grA_lr len (wz GRDA_RF1) t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_RF1) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH MI.
  unfold GRDA_RF1, grA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K2].
  do 18 zstep. release_frame FR ST usp.
  apply evt_done. unfold grA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact I].
Qed.

(** RF1, gz_fetch did not fail with nothing pending, skip left: L again. *)
Lemma grA_wf1_more : forall (Σ : rts RT) (len r have nxt pos how ag eof past skip err : Z)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (w96 w104 w112 w136 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (P : mem -> Prop) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frL j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 w96 w104 w112 w136) ->
  stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) -> P m ->
  ~ (r = -1 /\ have = 0) -> - 2 ^ 31 <= r < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 -> 0 < skip < 2 ^ 63 ->
  mem_inv asegs m ->
  evt asegs (grA_l len [] P m)
    (MS (grA_lr len (wz GRDA_RF1) t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GRDA_RF1) fc None m
        (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP Hnf Hr Hh Hs MI.
  unfold GRDA_RF1, GRDA_L, grA_frL in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. destruct (Z.eq_dec r (-1)) as [Er|Nr].
  - subst r. assert (Nh : have <> 0) by (intros E; exact (Hnf (conj eq_refl E))).
    first [if_lit | br K0].
    zstep. zstep. first [if_lit | br K1].
    zstep. rewrite sx32_wz by lia. zstep. brf K2; [kc K2 |].
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. zstep. brf K4; [kc K4 |].
    apply evt_done. unfold grA_l. do 33 eexists. split; [reflexivity|].
    split; [unfold grA_frL; cbn [app]; exact FR|]. split; [exact ST|]. split; [exact HP|].
    split; [exact MU|]. split; [exact WM| exact MI].
  - brf K0; [| kc K0].
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. zstep. brf K4; [kc K4 |].
    apply evt_done. unfold grA_l. do 33 eexists. split; [reflexivity|].
    split; [unfold grA_frL; cbn [app]; exact FR|]. split; [exact ST|]. split; [exact HP|].
    split; [exact MU|]. split; [exact WM| exact MI].
Qed.

End Walks.
