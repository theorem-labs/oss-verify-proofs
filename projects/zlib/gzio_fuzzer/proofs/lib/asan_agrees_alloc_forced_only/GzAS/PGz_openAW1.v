(* SPDX-License-Identifier: MIT *)
(** * GzAS.PGz_openAW1 — gz_open's machine stretches on gzio's ASan image, part 1

    gzopen (ASan 0x87614) is gz_open(path, -1, mode) (two moves and a jump to 0x87620).  gz_open at 1.4: a 176-byte
    frame saving ra and s0-s11 at 72 .. 168 (the 1.3.1 code's 160-byte frame spilled the fd; 1.4 keeps it in s3);
    path in s4, mode in s5, the shadow base in s8 (from the GOT cell).  This file:
    - [goA_w0]: from gzopen's entry to malloc(248)'s call (0x87680, back at 0x87684): path and mode non-NULL;
    - [goA_w1]: from malloc's return to the mode string's first check (0x87760): the state's fields size, want, err,
      msg, mode, level, strategy and direct set, each store behind its shadow check (a fresh live chunk: 0); the
      spills 40 / 64 hold err's address and its shadow address, 56 / 48 msg's.
    Never [if_lit] on a symbolic test (vm_compute through Z_to_bv does not end): [br]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA.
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

(** A shadow check's branch: its loaded byte is a literal (0), so [if_lit] decides it; or [zstep] already did. *)
Local Ltac chk K := first [if_lit | br K | idtac].

Definition GOA : Z := 0x875b4.          (* gzopen *)
Definition GOA_M1 : Z := 0x87624.       (* return from malloc(248) *)
Definition GOA_C1 : Z := 0x87700.       (* the mode string's first check *)
Definition GOA_MALLOC : Z := 0x5886c.   (* the malloc trampoline *)

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (lo usp P Mo A : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word).

Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LO : lo <= usp - 176.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

(** gz_open's frame at malloc(248)'s call: spills 0 .. 64 raw, then s11 .. s0 and ra. *)
Definition goA_fr0 (j0 j8 j16 j24 j32 j40 j48 j56 j64 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; C8 cs11; C8 cs10; C8 cs9;
   C8 cs8; C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra].

(** After the state's set-up: err's address at 40, msg's shadow address at 48, msg's address at 56, err's shadow
    address at 64. *)
Definition goA_fr1 (j0 j8 j16 j24 j32 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; C8 (wz (A + 120)); C8 (wz ((A + 128) ≫ 3 + SHB));
   C8 (wz (A + 128)); C8 (wz ((A + 120) ≫ 3 + SHB)); C8 cs11; C8 cs10; C8 cs9; C8 cs8; C8 cs7; C8 cs6; C8 cs5;
   C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra].

(** The state block as gz_open's mode loop sees it (zlib 1.4's gz_state): mode at 24, size 0 at 40, want 8192 at
    44, direct at 64, level at 96, strategy at 100, err 0 at 120, msg NULL at 128. *)
Definition goA_cells (md dr lvl strat : Z) (j0 j1 j2 j3 j4 j4b j5 : list byte) : list cell :=
  [CB 24 j0; C4 (wz md); CB 12 j1; C4 (wz 0); C4 (wz 8192); CB 16 j2; C4 (wz dr);
   CB 28 j3; C4 (wz lvl); C4 (wz strat); CB 16 j4; C4 (wz 0); CB 4 j4b; C8 (wz 0); CB 112 j5].

(** At malloc(248)'s entry: s3 = -1 (the fd), s4 = path, s5 = mode, s8 = the shadow base, a0 = 248, ra = 0x87684. *)
Definition goA_m0 (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem)
                    (j0 j8 j16 j24 j32 j40 j48 j56 j64 : list byte),
    ms' = MS (mkR (wz GOA_M1) (wz (usp + -176)) gp tp t0 t1 t2 cs0 cs1 (wz 248) a1 a2 a3 a4 a5 a6 a7 cs2 (wz (-1))
                  (wz P) (wz Mo) cs6 cs7 (wz SHB) cs9 cs10 cs11 t3 t4 t5 t6)
             F (wz GOA_MALLOC) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -176) (goA_fr0 j0 j8 j16 j24 j32 j40 j48 j56 j64)
    /\ stk asegs m' lo (usp + -176) /\ munch [(usp - 176, usp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'.

(** gzopen's entry to malloc(248)'s call. *)
Lemma goA_w0 : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk asegs m lo usp -> client_consts m -> 0 < P < 2 ^ 63 -> 0 < Mo < 2 ^ 63 -> mem_inv asegs m ->
  evt asegs (goA_m0 F fc m)
    (entry_st cra (wz usp) gp tp t0 t1 t2 cs0 cs1 (wz P) (wz Mo) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9
       cs10 cs11 t3 t4 t5 t6 F fc GOA m).
Proof.
  intros until m. intros ST CC HP HM MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GOA, GOA_M1, GOA_MALLOC, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 176, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  (* gzopen: a2 := mode, a1 := -1, the jump *)
  zstep. zstep. zstep.
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 176 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  (* the frame: sp -= 176, then ra and s0 .. s11 *)
  do 14 lstep.
  (* s4 := path; path <> NULL *)
  zstep. zstep. zstep. br K0.
  (* s5 := mode; mode <> NULL *)
  zstep. zstep. br K1.
  (* s3 := -1; the shadow base; a0 := 248; the call *)
  do 6 zstep.
  apply evt_done. unfold goA_m0. do 24 eexists. split; [reflexivity|].
  split; [unfold goA_fr0; exact FR|]. split; [exact ST|].
  split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** At the mode string's first check (0x87760): a0 = the state; a2, a3, s6, s2 the level, strategy, direct and mode
    fields' addresses; a6, a7, a5, s11 their shadow addresses. *)
Definition goA_i1 (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a4 t3 t4 t5 t6 : word) (m' : mem) (j0 j8 j16 j24 j32 : list byte)
                    (b0 b1 b2 b3 b4 b5 b6 : list byte),
    ms' = MS (mkR (wz GOA_M1) (wz (usp + -176)) gp tp t0 t1 t2 cs0 cs1 (wz A) a1 (wz (A + 96)) (wz (A + 100)) a4
                  (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 96) ≫ 3 + SHB)) (wz ((A + 100) ≫ 3 + SHB)) (wz (A + 24))
                  (wz (-1)) (wz P) (wz Mo) (wz (A + 64)) cs7 (wz SHB) cs9 cs10 (wz ((A + 24) ≫ 3 + SHB)) t3 t4 t5 t6)
             F (wz GOA_C1) fc None m' (seg_rom asegs)
    /\ rw_cells asegs m' (usp + -176) (goA_fr1 j0 j8 j16 j24 j32)
    /\ rw_cells asegs m' A (goA_cells 0 0 (-1) 0 b0 b1 b2 b3 b4 b5 b6)
    /\ stk asegs m' lo (usp + -176) /\ munch [(usp - 176, usp); (A, A + 248)] m m' /\ wmono asegs m m'
    /\ mem_inv asegs m'.

(** malloc's return to the mode string's first check. *)
Lemma goA_w1 : forall (Σ : rts RT) (bs j0 j8 j16 j24 j32 j40 j48 j56 j64 : list byte)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m (usp + -176) (goA_fr0 j0 j8 j16 j24 j32 j40 j48 j56 j64) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A [CB 248 bs] -> 0 < A -> A + 248 <= lo -> A mod 16 = 0 -> mem_inv asegs m ->
  evt asegs (goA_i1 F fc m)
    (MS (mkR (wz GOA_M1) (wz (usp + -176)) gp tp t0 t1 t2 cs0 cs1 (wz A) a1 a2 a3 a4 a5 a6 a7 cs2 (wz (-1)) (wz P)
             (wz Mo) cs6 cs7 (wz SHB) cs9 cs10 cs11 t3 t4 t5 t6)
        F (wz GOA_M1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HA LOW IN FR ST HB HA0 HAlo HA16 MI.
  unfold GOA_M1, GOA_C1, goA_fr0 in *.
  pose proof (munch_refl [(usp - 176, usp); (A, A + 248)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(usp - 176, usp); (A, A + 248)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]; intros x Hx;
        [left; unfold USTACK_TOP in *; lia| right; right; left; exists A, 248; split; [exact IN| lia]]).
  apply (rw_cells_split_CB asegs _ _ [] 248 _ [] [24; 4; 12; 4; 4; 16; 4; 28; 4; 4; 16; 4; 4; 8; 112]%nat) in HB;
    [| reflexivity].
  cbn [mk_CB_cells app] in HB.
  assert (EA : bv_unsigned (wz A) = A) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (HA8 : A mod 8 = 0) by lia.
  assert (HAh : A + 248 < 2 ^ 47) by (unfold USTACK_TOP in *; lia).
  (* the state <> NULL *)
  zstep. br K0; try (rewrite ?EA in K0; lia).
  (* size := 0 *)
  do 5 zstep. chk K1. lstep.
  (* want := 8192; 40(sp) := &err; err := 0 *)
  do 5 zstep. chk K2. zstep. zstep. lstep. lstep. do 4 zstep. chk K3. lstep.
  (* msg := NULL (an 8-byte store: its shadow byte loaded unsigned) *)
  do 5 zstep. chk K4. lstep.
  (* mode := 0 *)
  do 5 zstep. chk K5. lstep.
  (* level's check; 48 / 56 / 64(sp) := msg's shadow address, msg's address, err's shadow address; level := -1 *)
  do 5 zstep. chk K6. lstep. lstep. lstep. zstep. zstep. lstep.
  (* strategy := 0 *)
  do 4 zstep. chk K7. lstep.
  (* direct := 0 *)
  do 5 zstep. chk K8. lstep.
  apply evt_done. unfold goA_i1. do 22 eexists. split; [reflexivity|].
  split; [unfold goA_fr1; eassumption|]. split; [unfold goA_cells; eassumption|]. split; [exact ST|].
  split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

End Walks.
