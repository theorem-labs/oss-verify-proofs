(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBW6 — gz_open's machine stretches on gzio's both (ASan + UBSan) image, part 6

    From open's return (B 0x87ea0) to gz_open's return (or to the frees), the state block in GzBS/PGz_openKit's
    layout.  B keeps ONE gz_reset (0x87fb8), which tests the mode at run time and loads err's shadow address, msg's
    address and msg's shadow address from the frame (56 / 48 / 40) itself; A had the write and read resets inline.
    s0 is the mode field's shadow address throughout.
    - [goA_w6f]: open failed (a0 = -1): s3 := -1, the fd field := -1, then free(state->path)'s entry (back at
      0x87f28, s0 = the state);
    - [goA_w6k]: open gave [fd]: s3 := fd, the fd field := fd; then GZ_READ: lseek(fd, 0, SEEK_CUR)'s entry (back
      at 0x87f90, s1 = the state); GZ_APPEND: lseek(fd, 0, SEEK_END)'s entry (back at 0x87ef8); GZ_WRITE: on to
      gz_reset (0x87fbc, a0 = the state);
    - [goA_w6e]: GZ_APPEND's lseek return to 0x87fbc, the mode := GZ_WRITE;
    - [goA_w6t]: from 0x87fbc (a write handle): gz_reset's stores (have, past, reset, again, skip as 8 bytes), its
      gz_error(Z_OK, NULL) (msg is NULL: no free; err := 0), pos and avail_in := 0, then gz_open's epilogue
      returning the state;
    - [goA_w6r]: GZ_READ's lseek return: start := its offset (or 0 for -1), then gz_reset: have, past, eof, how
      (LOOK), junk (-1), again, skip, the gz_error inline, pos and avail_in, the epilogue. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import PGz_openBW1 PGz_openKit PGz_openBW5 PGz_openBW7.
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

(** A store of the zero register reaches the stepper as literal bytes; restate them as a cell's (PGz_errorB's). *)
Local Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

(** Steps to a literal pc [pc], deciding each literal branch; stores by [lstep]. *)
Local Ltac goA_runto pc :=
  repeat lazymatch goal with
         | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
         | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => if_lit
         | _ => first [zstep; zfix | lstep]
         end.

Local Ltac goA_runto2 pc1 pc2 :=
  repeat lazymatch goal with
         | |- evt _ _ (MS _ _ (Z_to_bv 64 pc1) _ _ _ _) => fail
         | |- evt _ _ (MS _ _ (Z_to_bv 64 pc2) _ _ _ _) => fail
         | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => if_lit
         | _ => first [zstep; zfix | lstep]
         end.

Definition GOA_RLS_E : Z := 0x87eb8.    (* lseek(SEEK_END)'s return *)
Definition GOA_RLS_C : Z := 0x87f50.    (* lseek(SEEK_CUR)'s return *)
Definition GOA_WT : Z := 0x87f7c.       (* gz_reset's tail, a write handle *)
Definition GOA_LSEEK : Z := 0xc7214.    (* musl's lseek *)

(** The state block after open: the fd field [fdw], the path field [q]. *)
Definition goA_mid (md dir lvl strat : Z) (fdw : word) (q : Z) (J : goA_junk) : list cell :=
  [C4 (ga0 J); CB 4 (ga4 J); C8 (ga8 J); C8 (ga16 J); C4 (wz md); C4 fdw; C8 (wz q);
   C4 (wz 0); C4 (wz 8192); C8 (ga48 J); C8 (ga56 J); C4 (wz dir); C4 (ga68 J);
   C4 (ga72 J); C4 (ga76 J); C8 (ga80 J); C4 (ga88 J); C4 (ga92 J); C4 (wz lvl); C4 (wz strat);
   C4 (ga104 J); CB 4 (ga108 J); C8 (ga112 J); C4 (wz 0); CB 4 (ga124 J); C8 (wz 0); C8 (ga136 J);
   C4 (ga144 J); CB 4 (ga148 J); C8 (ga152 J); C8 (ga160 J); C4 (ga168 J); CB 4 (ga172 J); C8 (ga176 J);
   CB 64 (ga184 J)].

(** The state block gz_open returns: have, pos, again, past, skip, err, msg and avail_in cleared; junk / how /
    start / eof and reset as given (zlib 1.4's gz_reset). *)
Definition goA_fin (md fd dir lvl strat q : Z) (w68 w72 w80 w88 w104 : word) (J : goA_junk) : list cell :=
  [C4 (wz 0); CB 4 (ga4 J); C8 (ga8 J); C8 (wz 0); C4 (wz md); C4 (wz fd); C8 (wz q);
   C4 (wz 0); C4 (wz 8192); C8 (ga48 J); C8 (ga56 J); C4 (wz dir); C4 w68;
   C4 w72; C4 (wz 0); C8 w80; C4 w88; C4 (wz 0); C4 (wz lvl); C4 (wz strat);
   C4 w104; CB 4 (ga108 J); C8 (wz 0); C4 (wz 0); CB 4 (ga124 J); C8 (wz 0); C8 (ga136 J);
   C4 (wz 0); CB 4 (ga148 J); C8 (ga152 J); C8 (ga160 J); C4 (ga168 J); CB 4 (ga172 J); C8 (ga176 J);
   CB 64 (ga184 J)].

(** [start = lseek(...)], -1 read as 0 (0x87d44 .. 0x87d50). *)
Lemma goA_start_word : forall (r : Z + Z) (h0 : word),
  match r with inl o => h0 = wz o /\ 0 <= o < 2 ^ 63 | inr _ => h0 = wz (-1) end ->
  wz (Z.land ((Z.b2z ((bv_unsigned h0 + 1) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
             (bv_unsigned h0))
  = wz (match r with inl o => o | inr _ => 0 end).
Proof.
  intros [o|e] h0 H; cbv beta iota in H |- *.
  - destruct H as [-> Ho]. rewrite unsigned_lit by lia. rewrite (Z.mod_small (o + 1)) by lia.
    replace (o + 1 <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
    change ((Z.b2z false + -1) mod 18446744073709551616) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity.
  - subst h0. apply bv_eq. vm_compute. reflexivity.
Qed.

Section W6.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (lo usp P A : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word).
Variables (F : bvmap 5 word) (fc : bv 32).

Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LO : lo <= usp - 176.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

Local Notation fr1 := (goA_fr1 A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11).

Local Ltac pre :=
  lazymatch goal with
  | HA : ART RT ?Σ ?m, LOW : rt_sp0 RT ?Σ - STACK_WIN <= lo, IN : In (A, 248) (rt_live RT ?Σ) |- _ =>
      pose proof (munch_refl [(A, A + 248)] m) as MU; pose proof (wmono_refl bsegs m) as WM;
      assert (AM : forall m', munch [(A, A + 248)] m m' -> wmono bsegs m m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
            apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248;
            split; [exact IN| lia])
  end;
  assert (EA : bv_unsigned (wz A) = A) by (apply unsigned_lit; unfold USTACK_TOP in *; lia);
  assert (HA8 : A mod 8 = 0) by lia;
  assert (HAh : A + 248 < 2 ^ 47) by (unfold USTACK_TOP in *; lia).

Local Ltac fin_mem :=
  split; [eassumption|]; split; [eassumption|]; split; eassumption.

(** open failed: the fd field := -1, free(state->path)'s entry. *)
Lemma goA_w6f : forall (Σ : rts RT) (md dir lvl strat q : Z) (J : goA_junk)
    (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s9 s11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo ->
  rw_cells bsegs m A (goA_full md dir lvl strat (goA_set32 J (wz q))) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a2' a3' : word) (m' : mem),
               ms' = entry_st (wz GOA_FREE_RQ) (wz (usp + -176)) gp tp t0 t1 t2 (wz A) s1 (wz q) (wz q) a2' a3' a4
                       a5 a6 a7 s2 (wz (-1)) s4 (wz A) s6 s7 (wz SHB) s9 (wz ((A + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6
                       F fc GOA_FREEF m'
               /\ rw_cells bsegs m' A (goA_mid md dir lvl strat (wz (-1)) q J)
               /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz A) s6 s7 (wz SHB)
             s9 (wz ((A + 32) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
        F (wz GOA_RO) fc None m (seg_rom bsegs)).
Proof using AF LOS LO SPH.
  intros Σ md dir lvl strat q J ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s9 s11 t3 t4 t5 t6 m
    HA LOW IN HA0 HA16 HAlo HB MI.
  unfold GOA_RO, GOA_FREE_RQ, GOA_FREEF, entry_st, goA_full, goA_set32 in *.
  cbn [ga0 ga4 ga8 ga16 ga28 ga32 ga48 ga56 ga68 ga72 ga76 ga80 ga88 ga92 ga104 ga108 ga112 ga124 ga136 ga144 ga148
       ga152 ga160 ga168 ga172 ga176 ga184] in HB.
  pre.
  goA_runto 0x58a6c.
  apply evt_done. do 3 eexists. split; [reflexivity|]. unfold goA_mid. fin_mem.
Qed.

(** Where open's success leads, by the mode. *)
Definition goA_w6k_post (md fd q dir lvl strat : Z) (J : goA_junk) (ra t0 t1 t2 s1 a5 a6 a7 s4 s6 s7 s9 s10 s11 t3 t4
    t5 t6 : word) (m : mem) : machine_state -> Prop :=
  fun ms' =>
    if md =? GZ_READ then
      exists (a3' a4' : word) (m' : mem),
        ms' = entry_st (wz GOA_RLS_C) (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) (wz A) (wz fd)
                (wz 0) (wz 1) a3' a4' a5 a6 a7 (wz (A + 24)) (wz fd) s4 (wz A) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6
                F fc GOA_LSEEK m'
        /\ rw_cells bsegs m' A (goA_mid md dir lvl strat (wz fd) q J)
        /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    else if md =? GZ_APPEND then
      exists (a3' a4' : word) (m' : mem),
        ms' = entry_st (wz GOA_RLS_E) (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) s1 (wz fd) (wz 0)
                (wz 2) a3' a4' a5 a6 a7 (wz (A + 24)) (wz fd) s4 (wz A) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6
                F fc GOA_LSEEK m'
        /\ rw_cells bsegs m' A (goA_mid md dir lvl strat (wz fd) q J)
        /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    else
      exists (a1' a2' a3' a4' : word) (m' : mem),
        ms' = MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) s1 (wz A) a1' a2' a3' a4' a5 a6
                      a7 (wz (A + 24)) (wz fd) s4 (wz A) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
                F (wz GOA_WT) fc None m' (seg_rom bsegs)
        /\ rw_cells bsegs m' A (goA_mid md dir lvl strat (wz fd) q J)
        /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(** open gave [fd]: the fd field := fd, then by the mode. *)
Lemma goA_w6k : forall (Σ : rts RT) (md dir lvl strat q fd : Z) (J : goA_junk) (j0 k8 k16 k24 k32 : list byte)
    (ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo -> 0 <= fd < 2 ^ 31 ->
  md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  rw_cells bsegs m (usp + -176) (fr1 j0 k8 k16 k24 k32) ->
  rw_cells bsegs m A (goA_full md dir lvl strat (goA_set32 J (wz q))) -> mem_inv bsegs m ->
  evt bsegs (goA_w6k_post md fd q dir lvl strat J ra t0 t1 t2 s1 a5 a6 a7 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 m)
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) s1 (wz fd) a1 a2 a3 a4 a5 a6 a7
             (wz (A + 24)) s3 s4 (wz A) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
        F (wz GOA_RO) fc None m (seg_rom bsegs)).
Proof using AF LOS LO SPH.
  intros Σ md dir lvl strat q fd J j0 k8 k16 k24 k32 ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10 s11 t3 t4
    t5 t6 m HA LOW IN HA0 HA16 HAlo Hfd Hmd FR HB MI.
  unfold GOA_RO, GOA_RLS_C, GOA_RLS_E, GOA_WT, GOA_LSEEK, entry_st, goA_full, goA_set32, goA_w6k_post, goA_fr1 in *.
  cbn [ga0 ga4 ga8 ga16 ga28 ga32 ga48 ga56 ga68 ga72 ga76 ga80 ga88 ga92 ga104 ga108 ga112 ga124 ga136 ga144 ga148
       ga152 ga160 ga168 ga172 ga176 ga184] in HB.
  pre.
  assert (Efd : bv_unsigned (wz fd) = fd) by (apply unsigned_lit; lia).
  (* s3 := fd; a0 := state; the fd field's check and store; fd <> -1 *)
  do 7 zstep. chk K1. zstep. lstep. zstep.
  br K2; try (rewrite ?Efd in K2; vm_compute in K2; lia).
  destruct Hmd as [Em|[Em|Em]]; subst md; unfold GZ_READ, GZ_WRITE, GZ_APPEND in *; cbn [Z.eqb Pos.eqb].
  all: goA_runto2 0xc7214 0x87f7c.
  all: rewrite ?sx32_wz by lia.
  all: apply evt_done; cbv beta iota.
  all: first [ do 3 eexists; split; [reflexivity|]; unfold goA_mid; fin_mem
             | do 5 eexists; split; [reflexivity|]; unfold goA_mid; fin_mem ].
Qed.

(** GZ_APPEND's lseek return to gz_reset's tail: the mode := GZ_WRITE. *)
Lemma goA_w6e : forall (Σ : rts RT) (fd dir lvl strat q : Z) (J : goA_junk)
    (ra t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo ->
  rw_cells bsegs m A (goA_mid GZ_APPEND dir lvl strat (wz fd) q J) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a1' : word) (m' : mem),
               ms' = MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) s1 (wz A) a1' a2 a3 a4 a5
                             a6 a7 (wz (A + 24)) s3 s4 (wz A) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
                       F (wz GOA_WT) fc None m' (seg_rom bsegs)
               /\ rw_cells bsegs m' A (goA_mid GZ_WRITE dir lvl strat (wz fd) q J)
               /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 24))
             s3 s4 (wz A) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
        F (wz GOA_RLS_E) fc None m (seg_rom bsegs)).
Proof using AF LOS LO SPH.
  intros Σ fd dir lvl strat q J ra t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 m
    HA LOW IN HA0 HA16 HAlo HB MI.
  unfold GOA_RLS_E, GOA_WT, goA_mid, GZ_APPEND, GZ_WRITE in *.
  pre.
  goA_runto 0x87f7c.
  apply evt_done. do 2 eexists. split; [reflexivity|]. fin_mem.
Qed.

(** At gz_open's return with [a0v]: the entry's ra, sp and saved registers back, the state block [cs]. *)
Definition goA_ret (a0v : word) (m : mem) (cs : list cell) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 a0v a1 a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10
                  cs11 t3 t4 t5 t6)
             F (ret_pc cra) fc None m' (seg_rom bsegs)
    /\ rw_cells bsegs m' A cs /\ munch [(A, A + 248)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'.

(** gz_reset (0x87fbc) for a write handle, then gz_open's epilogue. *)
Lemma goA_w6t : forall (Σ : rts RT) (fd dir lvl strat q : Z) (J : goA_junk) (j0 k8 k16 k24 k32 : list byte)
    (ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo ->
  rw_cells bsegs m (usp + -176) (fr1 j0 k8 k16 k24 k32) ->
  rw_cells bsegs m A (goA_mid GZ_WRITE dir lvl strat (wz fd) q J) -> mem_inv bsegs m ->
  evt bsegs (goA_ret (wz A) m (goA_fin GZ_WRITE fd dir lvl strat q (ga68 J) (ga72 J) (ga80 J) (ga88 J) (wz 0) J))
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) s1 (wz A) a1 a2 a3 a4 a5 a6 a7
             (wz (A + 24)) s3 s4 s5 s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
        F (wz GOA_WT) fc None m (seg_rom bsegs)).
Proof using AF LOS LO SPH.
  intros Σ fd dir lvl strat q J j0 k8 k16 k24 k32 ra t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4
    t5 t6 m HA LOW IN HA0 HA16 HAlo FR HB MI.
  unfold GOA_WT, goA_mid, goA_fr1, GZ_WRITE in *.
  pre.
  goA_runto 0.
  try (replace (usp + -176 + 176) with usp by lia).
  apply evt_done; unfold goA_ret; do 15 eexists; split; [reflexivity|]; unfold goA_fin; fin_mem.
Qed.

(** GZ_READ's lseek return ([h0]: the offset, or -1): start := it (or 0), gz_reset's read stores, the tail. *)
Lemma goA_w6r : forall (Σ : rts RT) (fd dir lvl strat q : Z) (r : Z + Z) (h0 : word) (J : goA_junk)
    (j0 k8 k16 k24 k32 : list byte)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo ->
  match r with inl o => h0 = wz o /\ 0 <= o < 2 ^ 63 | inr _ => h0 = wz (-1) end ->
  rw_cells bsegs m (usp + -176) (fr1 j0 k8 k16 k24 k32) ->
  rw_cells bsegs m A (goA_mid GZ_READ dir lvl strat (wz fd) q J) -> mem_inv bsegs m ->
  evt bsegs (goA_ret (wz A) m (goA_fin GZ_READ fd dir lvl strat q (wz (-1)) (wz LOOK)
                                (wz (match r with inl o => o | inr _ => 0 end)) (wz 0) (ga104 J) J))
    (MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) (wz A) h0 a1 a2 a3 a4 a5 a6 a7
             (wz (A + 24)) s3 s4 (wz A) s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6)
        F (wz GOA_RLS_C) fc None m (seg_rom bsegs)).
Proof using AF LOS LO SPH.
  intros Σ fd dir lvl strat q r h0 J j0 k8 k16 k24 k32 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s9 s10 s11 t3 t4
    t5 t6 m HA LOW IN HA0 HA16 HAlo Hr FR HB MI.
  unfold GOA_RLS_C, goA_mid, goA_fr1, GZ_READ, LOOK in *.
  pre.
  (* start := the offset, or 0 for -1 *)
  do 5 zstep. chk K1. do 4 zstep. lstep.
  match goal with H : rw_cells bsegs _ A _ |- _ => rewrite (goA_start_word r h0 Hr) in H end.
  goA_runto 0.
  try (replace (usp + -176 + 176) with usp by lia).
  apply evt_done; unfold goA_ret; do 15 eexists; split; [reflexivity|]; unfold goA_fin; fin_mem.
Qed.

End W6.
