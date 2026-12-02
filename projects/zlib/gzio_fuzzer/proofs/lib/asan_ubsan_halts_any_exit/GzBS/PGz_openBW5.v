(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBW5 — gz_open's machine stretches on gzio's ASan image, part 5

    From strlen(path)'s return to open's call, the state block in GzBS/PGz_openKit's [goA_full] layout (1.4):
    - [goA_w5a]: strlen's return (0x87a1c, a0 = len) to malloc(len + 1)'s entry (s7 = len + 1);
    - [goA_w5b]: malloc's return (0x87a28, a0 = q, never NULL on ASan) to snprintf(q, len + 1, "%s", path)'s entry
      (0x471bc, back at 0x87a5c): s5 := the state, s6 := its path field (state + 32), s9 := that field's shadow
      address, the path field set to q behind its shadow check;
    - [goA_w5c]: snprintf's return (0x87a5c) to open(path, flags, 0666)'s entry (musl's open, 0xb5c50, back at
      0x87b40): s3 = -1 (gzopen's fd) sends gz_open to its open (0x87a60); the flags from the mode field, s1 (the base
      word) and s0 (O_CLOEXEC / O_NONBLOCK), as [GzLib.gz_oflag] gives them. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import PGz_openBW1 PGz_openBW2 PGz_openBW4 PGz_openKit.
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

Local Ltac chk K := first [if_lit | br K | idtac].

Definition GOA_RS : Z := 0x87d3c.       (* strlen's return *)
Definition GOA_RM2 : Z := 0x87d48.      (* malloc(len + 1)'s return *)
Definition GOA_RP : Z := 0x87d7c.       (* snprintf's return *)
Definition GOA_RO : Z := 0x87e60.       (* open's return *)
Definition GOA_SNP : Z := 0x473c8.      (* the snprintf trampoline *)
Definition GOA_OPEN : Z := 0xb84e8.     (* musl's open *)
Definition GOA_STR5 : Z := 0x21280.     (* "%s" *)

(** The path field set to [q]. *)
Definition goA_set32 (J : goA_junk) (w : word) : goA_junk :=
  mkGA (ga0 J) (ga4 J) (ga8 J) (ga16 J) (ga28 J) w (ga48 J) (ga56 J) (ga68 J) (ga72 J) (ga76 J) (ga80 J) (ga88 J)
       (ga92 J) (ga104 J) (ga108 J) (ga112 J) (ga124 J) (ga136 J) (ga144 J) (ga148 J) (ga152 J) (ga160 J)
       (ga168 J) (ga172 J) (ga176 J) (ga184 J).

(** Steps to a literal pc [pc], deciding each literal branch; stores by [lstep]. *)
Local Ltac goA_runto pc :=
  repeat lazymatch goal with
         | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
         | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => if_lit
         | _ => first [zstep | lstep]
         end.

Section W5.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (lo usp P A : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word).
Variables (F : bvmap 5 word) (fc : bv 32).

Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LO : lo <= usp - 176.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

(** strlen's return to malloc(len + 1)'s entry. *)
Lemma goA_w5a : forall (len : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) (m : mem),
  evt bsegs (eq (entry_st (wz GOA_RM2) (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz (len + 1)) a1 a2 a3 a4 a5 a6
                   a7 s2 s3 s4 s5 s6 (wz (len + 1)) s8 s9 s10 s11 t3 t4 t5 t6 F fc GOA_MALLOC m))
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz len) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GOA_RS) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold GOA_RS, GOA_RM2, GOA_MALLOC, entry_st.
  zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** malloc(len + 1)'s return to snprintf's entry: the path field := q. *)
Lemma goA_w5b : forall (Σ : rts RT) (len q md dir lvl strat : Z) (J : goA_junk)
    (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo -> 0 < q < 2 ^ 63 ->
  rw_cells bsegs m A (goA_full md dir lvl strat J) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists m', ms' = entry_st (wz GOA_RP) (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz q)
                                       (wz (len + 1)) (wz GOA_STR5) (wz P) a4 a5 a6 a7 s2 s3 (wz P) (wz A) (wz (A + 32))
                                       (wz (len + 1)) (wz SHB) s9 (wz ((A + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6 F fc
                                       GOA_SNP m'
                         /\ rw_cells bsegs m' A (goA_full md dir lvl strat (goA_set32 J (wz q)))
                         /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz q) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz P) s5 (wz A)
             (wz (len + 1)) (wz SHB) s9 s10 s11 t3 t4 t5 t6)
        F (wz GOA_RM2) fc None m (seg_rom bsegs)).
Proof.
  intros Σ len q md dir lvl strat J ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6 m
    HA LOW IN HA0 HA16 HAlo Hq HB MI.
  unfold GOA_RM2, GOA_RP, GOA_SNP, GOA_STR5, entry_st, goA_full in *.
  pose proof (munch_refl [(A, A + 248)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 248)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248;
        split; [exact IN| lia]).
  assert (EA : bv_unsigned (wz A) = A) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (Eq : bv_unsigned (wz q) = q) by (apply unsigned_lit; lia).
  assert (HA8 : A mod 8 = 0) by lia.
  assert (HAh : A + 248 < 2 ^ 47) by (unfold USTACK_TOP in *; lia).
  (* s5 := state; s6 := state + 32; s10 := its shadow address; the check; path := q;
     q <> NULL *)
  do 6 zstep. chk K1. lstep. zstep. br K2; try (rewrite ?Eq in K2; lia).
  (* "%s", len + 1, path; the call *)
  do 5 zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [unfold goA_set32; cbn [ga0 ga4 ga8 ga16 ga28 ga32 ga48 ga56 ga68 ga72 ga76 ga80 ga88 ga92 ga104 ga108
                                  ga112 ga124 ga136 ga144 ga148 ga152 ga160 ga168 ga172 ga176 ga184]; eassumption|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** snprintf's return to open's entry, the flags from the mode (a mode gz_open opens with). *)
Lemma goA_w5c : forall (Σ : rts RT) (p : gzmode) (lvl strat : Z) (J : goA_junk)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo ->
  goA_pm_ok p -> goA_rej p = false ->
  rw_cells bsegs m A (goA_full (pm_mode p) (goA_dir p) lvl strat J) -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (wz GOA_RO) (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) (wz (goA_s1 p))
                   (wz P) (wz (gz_oflag (pm_mode p) (pm_cloexec p) (pm_excl p) (pm_nonblock p))) (wz 438) (wz 7247)
                   a4 a5 a6 a7 (wz (A + 24)) (wz (-1)) (wz P) s5 s6 s7 (wz SHB) (wz (goA_flags p)) s10 s11 t3 t4 t5
                   t6 F fc GOA_OPEN m))
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) (wz (goA_s1 p)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (A + 24)) (wz (-1)) (wz P) s5 s6 s7 (wz SHB) (wz (goA_flags p)) s10 s11 t3 t4 t5 t6)
        F (wz GOA_RP) fc None m (seg_rom bsegs)).
Proof using AF LOS LO SPH.
  intros Σ p lvl strat J ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s10 s11 t3 t4 t5 t6 m
    HA LOW IN HA0 HA16 HAlo [Hm Hd] Hrej HB MI.
  unfold GOA_RP, GOA_RO, GOA_OPEN, entry_st, goA_full, goA_s1, goA_flags, goA_dir, goA_rej in *.
  pose proof (munch_refl [(A, A + 248)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 248)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248;
        split; [exact IN| lia]).
  assert (EA : bv_unsigned (wz A) = A) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (HA8 : A mod 8 = 0) by lia.
  assert (HAh : A + 248 < 2 ^ 47) by (unfold USTACK_TOP in *; lia).
  destruct (pm_excl p), (pm_cloexec p), (pm_nonblock p).
  all: destruct Hm as [Em|[Em|[Em|Em]]]; rewrite Em in *.
  all: destruct Hd as [Ed|[Ed|Ed]]; rewrite Ed in *.
  all: unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND in *; cbn [Z.eqb Pos.eqb negb andb orb gz_oflag] in *.
  all: try discriminate.
  all: goA_runto 0xb84e8.
  all: apply evt_done; reflexivity.
Qed.

End W5.
