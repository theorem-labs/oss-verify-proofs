(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBW4 — gz_open's machine stretches on gzio's ASan image, part 4

    The mode loop's exit at 1.4 (0x87980): open's base flag word in s1 (O_LARGEFILE | O_CREAT | O_WRONLY, with O_EXCL
    for 'x': 0x8041 / 0x80c1), then the mode checks (0x879b8): GZ_NONE, GZ_READ with direct 1, or a writing mode
    with direct -1 ('G'), free the state (0x87ccc); GZ_READ with direct 0 sets direct to 1 (auto-detect); every
    other mode goes on to strlen(path) (0x87a18, s6 := the state).
    - [goA_exit]: from the exit to the free or to strlen's call. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzLib GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import PGz_openBW1 PGz_openBW2 PGz_openBW3.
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

Definition GOA_STRLEN : Z := 0x87d38.    (* strlen(path)'s call *)

(** The modes gz_open rejects (GzLib.gz_open at 1.4). *)
Definition goA_rej (p : gzmode) : bool :=
  (pm_mode p =? GZ_NONE) || ((pm_mode p =? GZ_READ) && (pm_direct p =? 1))
  || (negb (pm_mode p =? GZ_READ) && (pm_direct p =? -1)).

(** open's base flag word as gz_open keeps it in s1: O_LARGEFILE | O_CREAT | O_WRONLY (0x8041), with O_EXCL (0x80). *)
Definition goA_s1 (p : gzmode) : Z := if pm_excl p then 0x80c1 else 0x8041.

(** The direct field after the mode checks: reading with direct 0 auto-detects (1). *)
Definition goA_dir (p : gzmode) : Z :=
  if (pm_mode p =? GZ_READ) && (pm_direct p =? 0) then 1 else pm_direct p.

(** The modes the loop can leave in the state. *)
Definition goA_pm_ok (p : gzmode) : Prop :=
  (pm_mode p = GZ_NONE \/ pm_mode p = GZ_READ \/ pm_mode p = GZ_WRITE \/ pm_mode p = GZ_APPEND)
  /\ (pm_direct p = 0 \/ pm_direct p = 1 \/ pm_direct p = -1).

Lemma goA_pm_ok_step : forall c p p', goA_pm_step c p = Some p' -> goA_pm_ok p -> goA_pm_ok p'.
Proof.
  intros c p p' E [Hm Hd]. unfold goA_pm_step in E.
  repeat match type of E with
         | (if ?b then _ else _) = _ => destruct b
         end; try discriminate; injection E as <-; unfold goA_pm_ok; cbn; auto 8.
Qed.

Lemma goA_parse_ok : forall l p p', parse_mode l p = Some p' -> goA_pm_ok p -> goA_pm_ok p'.
Proof.
  induction l as [|c l IH]; intros p p' E H; [cbn in E; injection E as <-; exact H|].
  rewrite goA_parse_cons in E. destruct (goA_pm_step c p) as [p1|] eqn:E1; [| discriminate].
  exact (IH p1 p' E (goA_pm_ok_step c p p1 E1 H)).
Qed.

Section Exit. Local Ltac chk K := first [if_lit | br K | idtac].
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (lo usp P Mo A : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word).
Variables (F : bvmap 5 word) (fc : bv 32).

Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LO : lo <= usp - 176.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

Local Notation fr1 := (goA_fr1 A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11).
Local Notation lms := (goA_lms usp P A gp tp F fc).
Local Notation fq := (goA_fq lo usp A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp F fc).

(** At strlen(path)'s call (B 0x87d78): a0 = s4 = the path, s6 = the state, s9 / s1 open's flag bits and base word
, s2 the mode field's address, s3 the fd (-1), s8 the shadow base,
    s0 the mode field's shadow address (A: s11); the state block with the mode checks' direct. *)
Definition goA_sq (j0 : list byte) (p : gzmode) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s7 s10 s11 t3 t4 t5 t6 : word) (m' : mem)
                    (k8 k16 k24 k32 b0 b1 b2 b3 b4 b4b b5 : list byte),
    ms' = MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) (wz (goA_s1 p)) (wz P) a1 a2 a3 a4
                  a5 a6 a7 (wz (A + 24)) (wz (-1)) (wz P) s5 (wz A) s7 (wz SHB) (wz (goA_flags p)) s10 s11 t3 t4 t5
                  t6)
             F (wz GOA_STRLEN) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' (usp + -176) (fr1 j0 k8 k16 k24 k32)
    /\ rw_cells bsegs m' A (goA_cells (pm_mode p) (goA_dir p) (pm_level p) (pm_strategy p) b0 b1 b2 b3 b4 b4b b5)
    /\ stk bsegs m' lo (usp + -176) /\ munch [(usp - 176, usp); (A, A + 248)] m m' /\ wmono bsegs m m'
    /\ mem_inv bsegs m'. Local Ltac finq usp p ST MU WM MI := apply evt_done; unfold goA_fq; do 43 eexists; split; [unfold GOA_PLUS; reflexivity|]; split; [apply goA3_s0; unfold USTACK_TOP in *; lia|]; split; [unfold goA_fr1 in *; eassumption|]; split; [eassumption|]; split; [exact ST|]; split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]; split; [exact WM| exact MI]. Local Ltac finsq usp p ST MU WM MI EX M D := apply evt_done; unfold goA_sq, goA_s1, goA_dir; rewrite ?EX, ?M, ?D; cbn [Z.eqb andb orb Pos.eqb]; do 31 eexists; split; [unfold GOA_STRLEN; reflexivity|]; split; [unfold goA_fr1 in *; eassumption|]; split; [cbn; eassumption|]; split; [exact ST|]; split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]; split; [exact WM| exact MI].

(** The loop's exit to the free (a rejected mode) or to strlen's call. *)
Lemma goA_exit : forall (Σ : rts RT) (p : gzmode) (a : Z) (vra va1 vs6 : word) (m : mem)
    (j0 k8 k16 k24 k32 b0 b1 b2 b3 b4 b4b b5 : list byte),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo ->
  rw_cells bsegs m (usp + -176) (fr1 j0 k8 k16 k24 k32) -> stk bsegs m lo (usp + -176) ->
  rw_cells bsegs m A (goA_lcells p b0 b1 b2 b3 b4 b4b b5) -> goA_pm_ok p -> mem_inv bsegs m ->
  evt bsegs (fun ms' => if goA_rej p then fq j0 m ms' else goA_sq j0 p m ms')
    (lms GOA_LX p a vra va1 vs6 (wz 0) m).
Proof using AF LOS LO SPH.
  intros until b5. intros HA LOW IN HA0 HA16 HAlo HF ST HB PO MI.
  unfold GOA_LX, goA_lms, goA_lcells, goA_cells, goA_s1, goA_dir, goA_rej in *.
  pose proof (munch_refl [(usp - 176, usp); (A, A + 248)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp - 176, usp); (A, A + 248)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]; intros x Hx;
        [left; unfold USTACK_TOP in *; lia| right; right; left; exists A, 248; split; [exact IN| lia]]).
  assert (EA : bv_unsigned (wz A) = A) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (HA8 : A mod 8 = 0) by lia.
  assert (HAh : A + 248 < 2 ^ 47) by (unfold USTACK_TOP in *; lia).
  destruct PO as [HM HD].
  destruct HM as [M|[M|[M|M]]]; unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND in M;
  destruct HD as [D|[D|D]]; rewrite M in HB |- *; rewrite D in HB |- *;
  destruct (pm_excl p) eqn:EX; unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND in *; cbn [goA_b2z orb andb negb Z.eqb Pos.eqb];
  zstep; zstep; chk K0; zstep; zstep; zstep; chk K1; zstep; zstep; zstep; zstep; chk K2.
all: repeat first [ finq usp p ST MU WM MI | finsq usp p ST MU WM MI EX M D |  zstep | if_lit ].
Qed.

End Exit.
