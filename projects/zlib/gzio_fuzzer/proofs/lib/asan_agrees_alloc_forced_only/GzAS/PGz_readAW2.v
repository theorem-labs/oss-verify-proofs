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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import PGz_readAW1.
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
Hypothesis LO : lo <= usp - 272.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

Local Notation saved := [C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0;
                         C8 cra].
Local Notation shw x := (wz (x ≫ 3 + SHB)).
Local Notation frS := (grA_frS A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11).
Local Notation gret := (grA_ret lo usp cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp F fc).

(** In the copy loop: five partial-check offsets at 16 .. 48; &next_out at 64; again's shadow address and address
    at 72 / 80; size's at 88 / 96; &avail_out at 104; how's and eof's shadow addresses at 112 / 120; &how, &err,
    &eof, &avail_in and &x.next at 128 .. 160; 0, 8 and 56 raw (the direct read's slots). *)
Definition grA_frM (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; CB 8 j56; C8 (wz (A + 160)); C8 (shw (A + 76));
   C8 (wz (A + 76)); C8 (shw (A + 40)); C8 (wz (A + 40)); C8 (wz (A + 168)); C8 (shw (A + 72)); C8 (shw (A + 88));
   C8 (wz (A + 72)); C8 (wz (A + 120)); C8 (wz (A + 88)); C8 (wz (A + 144)); C8 (wz (A + 8))] ++ saved.

(** The copy loop's register file: [bp] the next byte of buf, [left] bytes still wanted, [got] delivered. *)
Local Notation grA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got :=
  (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) (wz 4294967295) a0 a1 a2 a3 a4 a5 a6 a7
       x2 (wz bp) x4 (wz left) (shw A) (wz (A + 16)) (wz got) x9 (wz SHB) (wz (A + 28)) t3 t4 t5 t6).

(** At the copy loop's head (M). *)
Definition grA_m (bp left got : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte),
    ms' = MS (grA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
             F (wz GRDA_M) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) /\ stk asegs m' lo (usp + -272)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** The register file at BRK: the state in s0, [got] in s8, the shadow base in s10. *)
Local Notation grA_br xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 got :=
  (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7
       x2 x3 x4 x5 x6 x7 (wz got) x9 (wz SHB) x11 t3 t4 t5 t6).

(** At BRK: the loop left with bytes still wanted. *)
Definition grA_b (got : Z) (W : list (Z * Z)) (P : mem -> Prop) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte),
    ms' = MS (grA_br xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 got)
             F (wz GRDA_BRK) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) /\ stk asegs m' lo (usp + -272)
    /\ P m' /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

Local Ltac live_AM HA LOW IN :=
  intros ? MU' WM'; apply (ART_of_munch RT AF _ _ _ _ lo HA LOW MU' WM');
  apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia].

(* ------------------------------------------------------------------------- *)
(* The set-up                                                                *)
(* ------------------------------------------------------------------------- *)

(** S: got := 0, the loop's spills and registers; to the copy loop's head. *)
Lemma grA_wms : forall (Bf len : Z) (P : mem -> Prop)
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x6 x8 x9 x11 t3 t4 t5 t6 : word)
    (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 : list byte) (w112 : word) (j136 : list byte) (m : mem)
    (Σ : rts RT),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  rw_cells asegs m (usp + -272) (frS j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 w112 j136) ->
  stk asegs m lo (usp + -272) -> P m ->
  (forall m', munch [(usp - 272, usp)] m m' -> wmono asegs m m' -> P m -> P m') ->
  mem_inv asegs m ->
  evt asegs (grA_m Bf len 0 [(usp - 272, usp)] P m)
    (MS (mkR xra (wz (usp + -272)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz Bf) x4 (wz len) x6
             (wz (A + 16)) x8 x9 (wz SHB) x11 t3 t4 t5 t6) F (wz GRDA_S) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Σ HA LOW FR ST HP HPk MI.
  unfold GRDA_S, GRDA_M, grA_frS in *. cbn [app] in FR.
  pose proof (munch_refl [(usp - 272, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(usp - 272, usp)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  pose proof (keep_intro _ HP) as KP. clear HP.
  zstep. zstep. lstep.
  zstep. zstep. lstep.
  zstep. lstep.
  do 7 zstep. lstep.
  do 8 zstep. lstep.
  zstep. lstep.
  zstep. lstep.
  zstep. lstep.
  zstep. lstep.
  zstep. zstep. lstep.
  zstep. zstep. lstep.
  zstep. lstep.
  zstep. lstep.
  zstep. lstep.
  apply evt_done. unfold grA_m. do 28 eexists. split; [reflexivity|].
  split; [unfold grA_frM; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold keep in KP; exact (HPk _ MU WM KP)|].
  split; [replace (usp - 272) with (usp + -272) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* BRK                                                                       *)
(* ------------------------------------------------------------------------- *)

(** BRK, eof clear: the return of [got]. *)
Lemma grA_wbrk_ret : forall (Σ : rts RT) (got have nxt pos how ag past skip err : Z) (P : mem -> Prop)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag 0 past skip err) -> P m -> mem_inv asegs m ->
  evt asegs (gret got [] P m)
    (MS (grA_br xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 got)
        F (wz GRDA_BRK) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP MI.
  unfold GRDA_BRK, grA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. zstep. first [if_lit | br K0].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br K1].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold grA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact HP].
Qed.

(** BRK, eof set: past := 1; the return of [got]. *)
Lemma grA_wbrk_past : forall (Σ : rts RT) (got have nxt pos how ag eof past skip err : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gret got [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd have nxt pos GZ_READ how ag eof 1 skip err)) m)
    (MS (grA_br xra t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x9 x11 t3 t4 t5 t6 got)
        F (wz GRDA_BRK) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH He Her MI.
  unfold GRDA_BRK, grA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. zstep. first [if_lit | br K0].
  zstep. zstep. rewrite sx32_wz by lia. zstep. brf K1; [kc K1|].
  do 5 zstep. first [if_lit | br K2].
  zstep. lstep.
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold grA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  unfold gunA_hd, GZ_READ. exact GH.
Qed.

(* ------------------------------------------------------------------------- *)
(* M with out empty                                                          *)
(* ------------------------------------------------------------------------- *)

(** M, out empty at the end of the input (eof set, avail_in = 0), no gz_error to raise: to BRK. *)
Lemma grA_wm_end_go : forall (Σ : rts RT) (bp left got nxt pos how ag eof past skip err ni ti no ao to : Z)
    (p1 p2 : list byte) (P : mem -> Prop) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) -> P m ->
  0 < left < 2 ^ 31 -> eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> - 2 ^ 31 <= how < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  (how <> GZIP \/ err <> 0) -> mem_inv asegs m ->
  evt asegs (grA_b got [] P m)
    (MS (grA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_M) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH ZS HP Hl He Her Hhr Herr Hne MI.
  pose proof FR as FR0.
  unfold GRDA_M, GRDA_BRK, grA_frM in FR |- *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  unfold GZIP in Hne. unfold zs_head in ZS.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. brf KbA; [| kc KbA].
  zstep. zstep. zstep. first [if_lit | br KbB].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbC].
  zstep. zstep. zstep. first [if_lit | br KbD].
  zstep. zstep. rewrite sx32_wz by lia. zstep. brf KbE; [kc KbE|].
  zstep. zstep. zstep. zstep. first [if_lit | br KbF].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbG].
  zstep. zstep. zstep. first [if_lit | br KbH].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. zstep.
  destruct (Z.eq_dec how 2) as [Eh|Nh].
  - subst how. assert (Ne : err <> 0) by (destruct Hne as [N|N]; [exfalso; exact (N eq_refl)| exact N]).
    zstep. first [if_lit | br KbI].
    do 4 zstep. first [if_lit | br KbJ].
    zstep. rewrite sx32_wz by lia. zstep. brf KbK; [| kc KbK].
    apply evt_done. unfold grA_b. do 34 eexists. split; [reflexivity|].
    split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
  - zstep. brf KbI; [| kc KbI].
    apply evt_done. unfold grA_b. do 34 eexists. split; [reflexivity|].
    split; [exact FR0|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** M, out empty at the end of the input inside a gzip member with no error yet: gz_error(state, Z_BUF_ERROR,
    "unexpected end of file"), which returns to BRK. *)
Lemma grA_wm_end_err : forall (Σ : rts RT) (bp left got nxt pos ag eof past skip ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ GZIP ag eof past skip 0) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  0 < left < 2 ^ 31 -> eof <> 0 -> - 2 ^ 31 <= eof < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' a5' a6' a7' : word),
      ms' = MS (grA_mr (wz GRDA_BRK) t0 t1 t2 (wz A) (wz (-5)) (wz GRDA_EMSG) a3' a4' a5' a6' a7' (wz left) x4 (wz 0)
                       t3 t4 t5 t6 bp left got)
               F (wz GRDA_ERR) fc None m (seg_rom asegs))
    (MS (grA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_M) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR GH ZS Hl He Her MI.
  unfold GRDA_M, GRDA_BRK, GRDA_ERR, GRDA_EMSG, grA_frM in *. cbn [app] in FR. unfold gunA_hd in GH.
  unfold GZ_READ, GZIP in GH. unfold zs_head in ZS.
  zstep. zstep. brf KbA; [| kc KbA].
  zstep. zstep. zstep. first [if_lit | br KbB].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbC].
  zstep. zstep. zstep. first [if_lit | br KbD].
  zstep. zstep. rewrite sx32_wz by lia. zstep. brf KbE; [kc KbE|].
  zstep. zstep. zstep. zstep. first [if_lit | br KbF].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbG].
  zstep. zstep. zstep. first [if_lit | br KbH].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. zstep.
  zstep. first [if_lit | br KbI].
  do 4 zstep. first [if_lit | br KbJ].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbK].
  do 5 zstep.
  apply evt_done. do 5 eexists. reflexivity.
Qed.

(** M, out empty, eof clear, how = LOOK: gz_fetch(state), which returns to RF2. *)
Lemma grA_wm_tofetch_look : forall (Σ : rts RT) (bp left got nxt pos ag past skip err : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ 0 ag 0 past skip err) ->
  0 < left < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' x4' : word),
      ms' = MS (grA_mr (wz GRDA_RF2) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' (wz left) x4' (wz 0)
                       t3 t4 t5 t6 bp left got)
               F (wz GRDA_FETCH) fc None m (seg_rom asegs))
    (MS (grA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_M) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR GH Hl MI.
  unfold GRDA_M, GRDA_RF2, GRDA_FETCH, grA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. brf KbA; [| kc KbA].
  zstep. zstep. zstep. first [if_lit | br KbB].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbC].
  zstep. zstep. zstep. first [if_lit | br KbD].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbE].
  zstep. zstep. zstep. first [if_lit | br KbF].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. zstep. first [if_lit | br KbG].
  zstep. zstep.
  apply evt_done. do 8 eexists. reflexivity.
Qed.

(** M, out empty, eof clear, how <> LOOK and fewer bytes wanted than the output buffer holds: gz_fetch(state),
    which returns to RF2. *)
Lemma grA_wm_tofetch_small : forall (Σ : rts RT) (bp left got nxt pos how ag past skip err : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag 0 past skip err) ->
  0 < left < 2 ^ 31 -> how <> 0 -> - 2 ^ 31 <= how < 2 ^ 31 -> 0 <= size < 2 ^ 30 -> left < size * 2 ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' x4' : word),
      ms' = MS (grA_mr (wz GRDA_RF2) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' (wz left) x4' (wz 0)
                       t3 t4 t5 t6 bp left got)
               F (wz GRDA_FETCH) fc None m (seg_rom asegs))
    (MS (grA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_M) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR GH Hl Hh Hhr Hsz Hls MI.
  unfold GRDA_M, GRDA_RF2, GRDA_FETCH, grA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. brf KbA; [| kc KbA].
  zstep. zstep. zstep. first [if_lit | br KbB].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbC].
  zstep. zstep. zstep. first [if_lit | br KbD].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbE].
  zstep. zstep. zstep. first [if_lit | br KbF].
  zstep. zstep. rewrite sx32_wz by lia. zstep. zstep. brf KbG; [kc KbG|].
  zstep. zstep. zstep. first [if_lit | br KbH].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. zstep.
  rewrite Z.add_0_r. rewrite (gunA_swrap32 left) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. rewrite gunA_swrap32 by lia.
  zstep. brf KbI; [kc KbI|].
  zstep. zstep.
  apply evt_done. do 8 eexists. reflexivity.
Qed.

(** M, out empty, eof clear, a gzip member (how = GZIP) and at least a whole output buffer wanted: avail_out :=
    left, next_out := buf; gz_decomp(state), which returns to RD. *)
Lemma grA_wm_todecomp : forall (Σ : rts RT) (bp left got nxt pos ag past skip err ni ti no ao to : Z)
    (p1 p2 : list byte) (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ GZIP ag 0 past skip err) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  0 < left < 2 ^ 31 -> 0 <= size < 2 ^ 30 -> size * 2 <= left -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
      ms' = MS (grA_mr (wz GRDA_RD) t0 t1 t2 (wz A) a1' a2' a3' a4' a5' a6' a7' (wz left) (wz left) (wz 0)
                       t3 t4 t5 t6 bp left got)
               F (wz GRDA_DECOMP) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) /\ stk asegs m' lo (usp + -272)
      /\ rw_cells asegs m' A (hd 0 nxt pos GZ_READ GZIP ag 0 past skip err)
      /\ rw_cells asegs m' (A + 136) (zs_head ni 0 ti bp left to p1 p2)
      /\ munch [(A + 136, A + 184)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (grA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_M) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH ZS Hl Hsz Hls MI.
  pose proof FR as FR0.
  unfold GRDA_M, GRDA_RD, GRDA_DECOMP, grA_frM in FR |- *. cbn [app] in FR. unfold gunA_hd in GH.
  unfold GZ_READ, GZIP in GH. unfold zs_head in ZS.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 184)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. brf KbA; [| kc KbA].
  zstep. zstep. zstep. first [if_lit | br KbB].
  zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbC].
  zstep. zstep. zstep. first [if_lit | br KbD].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. first [if_lit | br KbE].
  zstep. zstep. zstep. first [if_lit | br KbF].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. zstep. first [if_lit | br KbG].
  zstep. zstep. zstep. first [if_lit | br KbH].
  zstep. zstep. try rewrite sx32_wz by lia. zstep. zstep.
  rewrite Z.add_0_r. rewrite (gunA_swrap32 left) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. rewrite gunA_swrap32 by lia.
  zstep. brf KbI; [| kc KbI].
  zstep. zstep. first [if_lit | br KbJ].
  do 4 zstep. first [if_lit | br KbK].
  lstep.
  do 5 zstep. first [if_lit | br KbL].
  lstep.
  zstep. zstep.
  rewrite ?(Z.mod_small left 4294967296) in ZS by lia.
  apply evt_done. do 8 eexists. split; [reflexivity|].
  split; [unfold grA_frM; cbn [app]; exact FR|]. split; [exact ST|].
  split; [unfold gunA_hd, GZ_READ, GZIP; exact GH|].
  split; [unfold zs_head; exact ZS|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF2, gz_fetch returned 0: M again. *)
Lemma grA_wmf_more : forall (bp left got : Z) (P : mem -> Prop)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) -> P m ->
  0 < left < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (grA_m bp left got [] P m)
    (MS (grA_mr (wz GRDA_RF2) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_RF2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR ST HP Hl MI.
  unfold GRDA_RF2, GRDA_M.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep.
  zstep. brf K1; [kc K1|].
  zstep. first [if_lit | if_true | br K2].
  apply evt_done. unfold grA_m. do 28 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RF2, gz_fetch failed with nothing in out: to BRK. *)
Lemma grA_wmf_fail : forall (Σ : rts RT) (bp left got nxt pos how ag eof past skip err : Z) (P : mem -> Prop)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ how ag eof past skip err) -> P m ->
  0 < left < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (grA_b got [] P m)
    (MS (grA_mr (wz GRDA_RF2) t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_RF2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR ST GH HP Hl MI.
  unfold GRDA_RF2, GRDA_BRK. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia. zstep. zstep. zstep.
  zstep. brf K2; [kc K2|].
  zstep. first [if_lit | br K3].
  zstep.
  apply evt_done. unfold grA_b. do 34 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [exact HP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RD, gz_decomp returned 0 with [h] bytes produced (x.have), fewer than wanted: x.have := 0, x.pos stepped; M
    again. *)
Lemma grA_wmd_more : forall (Σ : rts RT) (bp left got h nxt pos how ag eof past skip err : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd h nxt pos GZ_READ how ag eof past skip err) ->
  0 <= h < left -> left < 2 ^ 31 -> - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 <= got < 2 ^ 31 ->
  mem_inv asegs m ->
  evt asegs (grA_m (bp + h) (left - h) (got + h) [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 nxt (pos + h) GZ_READ how ag eof past skip err)) m)
    (MS (grA_mr (wz GRDA_RD) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_RD) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hh Hl Hp Hg MI.
  pose proof FR as FR0.
  unfold GRDA_RD, GRDA_M, grA_frM in FR |- *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia. lstep.
  zstep.
  do 4 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep. zstep. lstep.
  rewrite ?(Z.mod_small h 4294967296) by lia. rewrite ?(Z.mod_small h 4294967296) in GH by lia.
  zstep. brf K2; [kc K2|].
  zstep. first [if_lit | if_true | br K3].
  apply evt_done. unfold grA_m. do 28 eexists. split; [reflexivity|].
  split; [unfold grA_frM; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RD, gz_decomp failed with [h] bytes produced, fewer than wanted: x.have := 0, x.pos stepped; to BRK. *)
Lemma grA_wmd_brk : forall (Σ : rts RT) (bp left got h nxt pos how ag eof past skip err : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd h nxt pos GZ_READ how ag eof past skip err) ->
  0 <= h < left -> left < 2 ^ 31 -> - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 <= got < 2 ^ 31 ->
  mem_inv asegs m ->
  evt asegs (grA_b (got + h) [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd 0 nxt (pos + h) GZ_READ how ag eof past skip err)) m)
    (MS (grA_mr (wz GRDA_RD) t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_RD) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hh Hl Hp Hg MI.
  pose proof FR as FR0.
  unfold GRDA_RD, GRDA_BRK, grA_frM in FR |- *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia. lstep.
  zstep.
  do 4 zstep. first [if_lit | br K1].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep. zstep. lstep.
  rewrite ?(Z.mod_small h 4294967296) by lia. rewrite ?(Z.mod_small h 4294967296) in GH by lia.
  zstep. brf K2; [kc K2|].
  zstep. first [if_lit | br K3].
  zstep.
  apply evt_done. unfold grA_b. do 34 eexists. split; [reflexivity|].
  split; [unfold grA_frM; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(* ------------------------------------------------------------------------- *)
(* M with bytes in out: the copy                                             *)
(* ------------------------------------------------------------------------- *)

(** M with bytes in out: n = min(x.have, left); __asan_memcpy(buf, x.next, n), its return at [GRDA_RC]. *)
Lemma grA_wm_tocpy : forall (Σ : rts RT) (bp left got have nxt pos how ag eof past skip err : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < have < 2 ^ 31 -> 0 < left < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists (a3' a4' a5' a6' a7' : word),
      ms' = MS (grA_mr (wz GRDA_RC) t0 t1 t2 (wz bp) (wz nxt) (wz (Z.min have left)) a3' a4' a5' a6' a7' (wz left)
                       (wz (Z.min have left)) (wz (Z.min have left)) t3 t4 t5 t6 bp left got)
               F (wz e_asan_memcpy) fc None m (seg_rom asegs))
    (MS (grA_mr xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x9 t3 t4 t5 t6 bp left got)
        F (wz GRDA_M) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA IN FR GH Hh Hl Hn MI.
  unfold GRDA_M, GRDA_RC, e_asan_memcpy, grA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  zstep. zstep. brf KbA; [| kc KbA].
  zstep. zstep. zstep. first [if_lit | br KbB].
  zstep. rewrite sx32_wz by lia. zstep. brf KbC; [kc KbC|].
  zstep. rewrite Z.add_0_r. rewrite (gunA_swrap32 left) by lia.
  zstep. brf KbD.
  - rewrite (Z.min_l have left) by (try rewrite !unsigned_lit in KbD by lia; lia).
    do 5 zstep. first [if_lit | br KbE].
    zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep.
    rewrite ?(Z.mod_small have 4294967296) by lia.
    apply evt_done. do 5 eexists. reflexivity.
  - rewrite (Z.min_r have left) by (try rewrite !unsigned_lit in KbD by lia; lia).
    zstep.
    do 5 zstep. first [if_lit | br KbE].
    zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep.
    rewrite ?(Z.mod_small left 4294967296) by lia.
    apply evt_done. do 5 eexists. reflexivity.
Qed.

(** RC ([k] bytes copied), all the wanted bytes delivered: x.next, x.have, x.pos stepped; the return of
    [got + k]. *)
Lemma grA_wcpy_end : forall (Σ : rts RT) (bp got k have nxt pos how ag eof past skip err : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < k <= have -> have < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 -> 0 <= bp < 2 ^ 62 ->
  0 <= got < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (gret (got + k) [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip err)) m)
    (MS (grA_mr (wz GRDA_RC) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz k) (wz k) t3 t4 t5 t6 bp k got)
        F (wz GRDA_RC) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hn Hp Hb Hg Her MI.
  unfold GRDA_RC, grA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br KbA].
  zstep. rewrite sx32_wz by lia. zstep. try rewrite sx32_wz by lia. lstep.
  do 5 zstep. first [if_lit | br KbB].
  zstep. try rewrite sx32_wz by lia. zstep. zstep.
  do 4 zstep. first [if_lit | br KbC].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep. zstep. lstep.
  rewrite ?(Z.mod_small k 4294967296) by lia. rewrite ?(Z.mod_small k 4294967296) in GH by lia.
  try rewrite gunA_swrap32 in GH by lia.
  replace (k + - k) with 0 by lia.
  zstep. first [if_lit | if_true].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. unfold grA_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
  unfold gunA_hd, GZ_READ. exact GH.
Qed.

(** RC ([k] bytes copied), bytes still wanted, no error set: the updates; M again. *)
Lemma grA_wcpy_more : forall (Σ : rts RT) (bp left got k have nxt pos how ag eof past skip : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip 0) ->
  0 < k <= have -> have < 2 ^ 31 -> k < left < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 ->
  0 <= bp < 2 ^ 62 -> 0 <= got < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (grA_m (bp + k) (left - k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip 0)) m)
    (MS (grA_mr (wz GRDA_RC) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz k) (wz k) t3 t4 t5 t6 bp left got)
        F (wz GRDA_RC) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hl Hn Hp Hb Hg MI.
  unfold GRDA_RC, GRDA_M, grA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br KbA].
  zstep. rewrite sx32_wz by lia. zstep. try rewrite sx32_wz by lia. lstep.
  do 5 zstep. first [if_lit | br KbB].
  zstep. try rewrite sx32_wz by lia. zstep. zstep.
  do 4 zstep. first [if_lit | br KbC].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep. zstep. lstep.
  rewrite ?(Z.mod_small k 4294967296) by lia. rewrite ?(Z.mod_small k 4294967296) in GH by lia.
  try rewrite gunA_swrap32 in GH by lia.
  zstep. brf KbD; [kc KbD|].
  zstep. first [if_lit | if_true].
  apply evt_done. unfold grA_m. do 28 eexists. split; [reflexivity|].
  split; [unfold grA_frM; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** RC ([k] bytes copied), bytes still wanted, an error set (a deferred one): the updates; to BRK. *)
Lemma grA_wcpy_brk : forall (Σ : rts RT) (bp left got k have nxt pos how ag eof past skip err : Z)
    (j0 j8 : list byte) (w16 w24 w32 w40 w48 : word) (j56 : list byte)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -272) (grA_frM j0 j8 w16 w24 w32 w40 w48 j56) -> stk asegs m lo (usp + -272) ->
  rw_cells asegs m A (hd have nxt pos GZ_READ how ag eof past skip err) ->
  0 < k <= have -> have < 2 ^ 31 -> k < left < 2 ^ 31 -> 0 <= nxt < 2 ^ 62 -> - 2 ^ 62 <= pos <= 2 ^ 62 ->
  0 <= bp < 2 ^ 62 -> 0 <= got < 2 ^ 31 -> err <> 0 -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv asegs m ->
  evt asegs (grA_b (got + k) [(A, A + 136)]
               (fun m' => rw_cells asegs m' A (hd (have - k) (nxt + k) (pos + k) GZ_READ how ag eof past skip err)) m)
    (MS (grA_mr (wz GRDA_RC) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz k) (wz k) t3 t4 t5 t6 bp left got)
        F (wz GRDA_RC) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST GH Hk Hh Hl Hn Hp Hb Hg Hne Her MI.
  unfold GRDA_RC, GRDA_BRK, grA_frM in *. cbn [app] in FR. unfold gunA_hd in GH. unfold GZ_READ in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m') by live_AM HA LOW IN.
  assert (Eflag : Z.b2z (err mod 18446744073709551616 <? 1) = 0).
  { destruct (Z.ltb_spec (err mod 18446744073709551616) 1) as [L|L]; [| reflexivity].
    exfalso. clear - L Hne Her. Z.div_mod_to_equations. lia. }
  zstep. zstep. lstep.
  zstep. zstep. first [if_lit | br KbA].
  zstep. rewrite sx32_wz by lia. zstep. try rewrite sx32_wz by lia. lstep.
  do 5 zstep. first [if_lit | br KbB].
  zstep. try rewrite sx32_wz by lia. zstep. zstep.
  rewrite Eflag. change (0 + -1) with (-1).
  do 4 zstep. first [if_lit | br KbC].
  zstep. zstep. zstep. try rewrite gunA_shl32 by lia. zstep. zstep. zstep. zstep. lstep.
  rewrite ?(Z.mod_small k 4294967296) by lia. rewrite ?(Z.mod_small k 4294967296) in GH by lia.
  try rewrite gunA_swrap32 in GH by lia.
  zstep. brf KbD; [kc KbD|].
  zstep. first [if_lit | if_true].
  zstep.
  apply evt_done. unfold grA_b. do 34 eexists. split; [reflexivity|].
  split; [unfold grA_frM; cbn [app]; exact FR|]. split; [exact ST|]. split; [unfold gunA_hd, GZ_READ; exact GH|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

End Walks.
