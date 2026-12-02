(* SPDX-License-Identifier: MIT *)
(* re-threaded to errno statements (gzdirect_stmtA / gz_look_stmtA
   write ERRNO_IV and carry errno's cell), the same edits as A re-thread of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzA/PGzdirectA.v ( ->
   ): law_errno_cellA (GzB/GzErrno14B), errno's cell at every env of this caller, frames widened [] -> ERRNO_IV *)
(** * GzB.PGzdirectB — gzdirect's contract on gzio's both (ASan + UBSan) image (the B twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzA/PGzdirectA.v)

    The B code (gzdirect 0x8cddc, 142 instructions): a 48-byte frame saving ra, s0, s1, s2 and s3 at 40 .. 8 (the
    word at 0 is never written; [gdr_frame]); NULL returns 0; the UBSan handle arm [and s2,a0,7; bnez s2 -> unimp]
    (closed by [A mod 8 = 0], UTrapB's [ubr]); s1 the shadow base, read through the GOT cell; s3 the shadow byte
    address of x.have; three inline checks (mode at +24, how at +72, x.have at +0), gz_look(state) when the handle is
    a fresh read handle (mode GZ_READ, how LOOK, nothing pending), then 1.4's gz_skip_have inline (x.have / x.next /
    x.pos / skip at +0 / +8 / +16 / +112) with its UBSan overflow checks (next + k: bltu and the p / p + k xor;
    pos + k: the slt / slti test; skip - k: the sgtz / slt test; with k = 0 none traps) and the shadow bytes read
    again before the next / pos stores, then the check on direct (+64) and [direct == 1] ([gdr_seqz]).
    The ASan text (ASan 0xa54e0, a 32-byte frame saving ra, s0, s1 and s2) is the source of this walk.
    - The walks: [gdr_wnull], [gdr_wnolook] (entry to return), [gdr_wtolook] (entry to gz_look's entry),
      [gdr_wafter] (gz_look's return, the skip_have stores, gzdirect's return).
    - [gzdirect_okA]: [GzReadContractsB.gzdirect_stmtA], by NULL, a handle that is not a fresh read handle, and a
      fresh read handle (gz_look by [GzReadContractsB.gz_look_stmtA]; x.have stays 0 ([same_pos]), so
      [gz_skip_have] is the identity ([gd_skip_have0]) and the handle is re-established at the stored head
      ([GzReadKitB.pr_rel_hdA]); then [direct == 1] of the handle after). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzKeepB GzReadKitB WalkB KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A read handle back as a read handle: its potential does not grow (GzPotA's [pot_keep]). *)
Lemma gd_pot_rd : forall {ptr DS IS : Type} (g g' : gzst ptr DS IS), g_mode g = GZ_READ -> g_mode g' = GZ_READ ->
  pot_keep (Some g) (Some g').
Proof.
  intros ptr DS IS g g' Hm Hm' ga gb E1 E2. injection E1 as <-. injection E2 as <-.
  split; [congruence|]. intros Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. lia.
Qed.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Definition GDR : Z := 0x8cd9c.
Definition GDR_RA : Z := 0x8ce2c.
Definition GZ_LOOK_A : Z := 0x8bb40.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** The frame's cells. *)
Definition gdr_frame (j : list byte) (s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** NULL: 0, through the pushed frame. *)
Lemma gdr_wnull : forall (usp lo : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 48 -> usp < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists m' : mem,
      ms' = MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch [(usp - 48, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp)
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GDR m).
Proof.
  intros until m. intros ST LO SPH MI.
  unfold entry_st, GDR.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 48, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 48%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 6 lstep. zstep. first [if_lit | if_true].
  do 7 zstep.
  release_frame FR ST usp.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (usp - 48) with (usp + -48) by lia; exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

(** 1.4 returns [state->direct == 1]: [addi a0,a0,-1; seqz a0,a0] over the sign-extended [direct]. *)
Lemma gdr_seqz : forall d, - 2 ^ 31 <= d < 2 ^ 31 ->
  Z.b2z ((d + -1) mod 18446744073709551616 <? 1) = (if d =? 1 then 1 else 0).
Proof.
  intros d Hd. destruct (Z.eqb_spec d 1) as [->|NE]; [reflexivity|].
  destruct (Z.ltb_spec ((d + -1) mod 18446744073709551616) 1) as [L|L]; [exfalso|reflexivity].
  Z.div_mod_to_equations. lia.
Qed.

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (nxt pos fd path size want inp outp start eof past level strategy reset skip seek err msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation hd have mode direct how :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg pad0 pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** Not a fresh read handle (mode not GZ_READ, or how not LOOK, or a byte pending): [direct == 1]. *)
Lemma gdr_wnolook : forall (Σ : rts RT) (usp lo have mode direct how : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 48 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo -> client_consts m ->
  rw_cells bsegs m A (hd have mode direct how) -> - 2 ^ 31 <= mode < 2 ^ 31 ->
  (mode = GZ_READ -> - 2 ^ 31 <= how < 2 ^ 31) ->
  - 2 ^ 31 <= have < 2 ^ 31 -> - 2 ^ 31 <= direct < 2 ^ 31 -> ~ (mode = GZ_READ /\ how = LOOK /\ have = 0) ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a1' a2' : word),
      ms' = MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz (if direct =? 1 then 1 else 0)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4
                    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch [(usp - 48, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp)
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GDR m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH Hm Hh Hv Hd HN MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GDR, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold GZ_READ, LOOK in HN. unfold GZ_READ in Hh.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 48, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 48, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 48%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 6 lstep. zstep. br K0. zstep. zstep. ubr KA.
  (* the shadow base, then mode's shadow byte and mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  - (* mode is not GZ_READ: the direct block, [direct == 1], the epilogue *)
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
    zstep. rewrite sx32_wz by lia.
    zstep. zstep. do 7 zstep. release_frame FR ST usp.
    rewrite gdr_seqz by lia.
    apply evt_done. do 3 eexists. split; [reflexivity|].
    split; [replace (usp - 48) with (usp + -48) by lia; exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
  - apply mod64_int_eq_l in K2; [|lia|lia]. specialize (Hh K2).
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K4.
    + (* how is not LOOK *)
      zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
      zstep. rewrite sx32_wz by lia.
      zstep. zstep. do 7 zstep. release_frame FR ST usp.
      rewrite gdr_seqz by lia.
      apply evt_done. do 3 eexists. split; [reflexivity|].
      split; [replace (usp - 48) with (usp + -48) by lia; exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
    + apply mod64_int_eq_l in K4; [|lia|lia].
      zstep. zstep. zstep. zstep. first [if_lit | br K5].
      zstep. rewrite sx32_wz by lia.
      zstep. brf K6.
      * (* a byte pending *)
        zstep. zstep. zstep. zstep. zstep. first [if_lit | br K7].
        zstep. rewrite sx32_wz by lia.
        zstep. zstep. do 7 zstep. release_frame FR ST usp.
        rewrite gdr_seqz by lia.
        apply evt_done. do 3 eexists. split; [reflexivity|].
        split; [replace (usp - 48) with (usp + -48) by lia; exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
      * apply mod64_int_eq_l in K6; [|lia|lia]. exfalso. apply HN. split; [exact K2| split; [exact K4| exact K6]].
Qed.

(** A fresh read handle: the frame pushed, to gz_look(state), state in s0, the shadow base in s1, the alignment
    test's result in s2 and x.have's shadow byte address in s3. *)
Lemma gdr_wtolook : forall (Σ : rts RT) (usp lo direct : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 48 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (hd 0 GZ_READ direct LOOK) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a1' a2' s2' : word) (j : list byte),
      ms' = MS (mkR (wz GDR_RA) (wz (usp + -48)) gp tp t0 t1 t2 (wz A) (wz SHB) (wz A) a1' a2' a3 a4 a5 a6 a7
                    s2' (wz (Z.shiftr A 3 + SHB)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GZ_LOOK_A) fc None m'
               (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -48) (gdr_frame j s3 s2 s1 s0 ra) /\ stk bsegs m' lo (usp + -48)
      /\ rw_cells bsegs m' A (hd 0 GZ_READ direct LOOK)
      /\ munch [(usp - 48, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GDR m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GDR, GDR_RA, GZ_LOOK_A, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH. unfold GZ_READ, LOOK in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 48, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 48, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 48%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  (* the frame, NULL, the shadow base, mode = GZ_READ, how = LOOK, have = 0 (s2: have's shadow byte) *)
  do 6 lstep. zstep. br K0. zstep. zstep. ubr KA.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. zstep. first [if_lit | br K4].
  zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [unfold gdr_frame; exact FR|]. split; [exact ST|]. split; [unfold gz_head, GZ_READ, LOOK; exact GH|].
  split; [replace (usp - 48) with (usp + -48) by lia; exact MU|]. split; [exact WM| exact MI].
Qed.

(** gz_look returned with nothing pending: 1.4's gz_skip_have (k = min(skip, 0) = 0, so the four stores write the
    head's own values back), [direct == 1] of the handle after, the saved registers, the return. *)
Lemma gdr_wafter : forall (Σ : rts RT) (usp lo mode direct how : Z)
    (cra cs0 cs1 cs2 cs3 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (j : list byte) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -48) (gdr_frame j cs3 cs2 cs1 cs0 cra) -> stk bsegs m lo (usp + -48) -> lo <= usp - 48 ->
  usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo -> client_consts m ->
  rw_cells bsegs m A (hd 0 mode direct how) -> 0 <= skip < 2 ^ 63 -> - 2 ^ 31 <= direct < 2 ^ 31 ->
  - 2 ^ 62 <= pos <= 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a1' a2' a3' a4' a5' a6' a7' t0' t1' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2 cs0 cs1 (wz (if direct =? 1 then 1 else 0)) a1' a2' a3' a4' a5' a6'
                    a7' cs2 cs3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom bsegs)
      /\ munch [(A, A + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp
      /\ ART RT Σ m' /\ rw_cells bsegs m' A (hd 0 mode direct how))
    (MS (mkR (wz GDR_RA) (wz (usp + -48)) gp tp t0 t1 t2 (wz A) (wz SHB) a0 a1 a2 a3 a4 a5 a6 a7 x2
             (wz (Z.shiftr A 3 + SHB)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GDR_RA) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo CC GH Hsk Hd Hpos MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold GDR_RA, gdr_frame, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *. unfold gz_head in GH.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  (* the head stores stay inside the live chunk [(A, 248)]: the runtime holds after them *)
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248;
        split; [exact IN| lia]).
  assert (Z0 : bv_unsigned (zx32 (wz 0)) = 0) by (vm_compute; reflexivity).
  (* the shadow of have (its address in s3), then of skip *)
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  (* k = min(skip, have) = 0 *)
  zstep. zstep. zstep. zstep. zstep. br K2.
  zstep.
  (* have -= k *)
  zstep. zstep. first [if_lit | br K3].
  zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. first [if_lit | br K4].
  zstep. zstep. zstep. zstep. zstep. ubr KB1.
  zstep. zstep. zstep. zstep. ubr KB2.
  zstep. zstep. first [if_lit | br K4b].
  zstep.
  (* pos += k: the shadow byte, the signed-overflow check, the shadow byte again *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. zstep. zstep. zstep. zstep. ubr KC.
  zstep. zstep. first [if_lit | br K5b].
  (* skip -= k (its overflow check after pos's store), then skip's shadow byte and store *)
  zstep. zstep. zstep. zstep. zstep. ubr KD.
  zstep. zstep. first [if_lit | br K6].
  zstep.
  (* k = 0: the four stores wrote the head's own values back *)
  rewrite ?Z0 in GH. change (0 mod 4294967296) with 0 in GH. try change (bv_swrap 32 (0 - 0)) with 0 in GH.
  change (- 0) with 0 in GH. rewrite ?Z.add_0_r, ?Z.add_0_l, ?Z.sub_0_r in GH.
  (* the direct block, [direct == 1], the epilogue *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K7].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. do 7 zstep. release_frame FR ST usp.
  rewrite gdr_seqz by lia.
  apply evt_done. do 10 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|]. split; [exact (AM _ MU WM)|].
  unfold gz_head. exact GH.
Qed.

End Walks.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGzdirect = GDR.
Hypothesis Hpcl : pc_of FGz_look = GZ_LOOK_A.
(* the B frame is 48 bytes (A: 32), so gzdirect's stack budget covers 48 bytes above its callees'. *)
Hypothesis Hstk : 48 + RT_STACK <= stack_of FGzdirect /\ 48 + stack_of FGz_look <= stack_of FGzdirect.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** gz_look's fake frames, credits and live chunks are gzdirect's (gzdirect takes none of its own). *)
Hypothesis Hres : (fk_of FGz_look <= fk_of FGzdirect)%nat /\ 0 <= cr_of FGzdirect /\ cr_of FGz_look <= cr_of FGzdirect
                  /\ (lv_of FGz_look <= lv_of FGzdirect)%nat.
(** The instance laws, as in PGzgetcOkB: 8-aligned owned blocks, the owned blocks below the stack. *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
(** errno's cell at every env (GzB/GzErrno14B; the instance proves it once). *)
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis LOOKA :
  gz_look_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof RT nstep
    fk_of cr_of lv_of.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation rapi := (res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** The model when the handle is not a fresh read handle: [ret (Some g, direct == 1)]. *)
Lemma gdr_model_no : forall (g : G) s (Q : option G * Z -> St -> config -> Prop) c,
  ~ (g_mode g = GZ_READ /\ g_how g = LOOK /\ x_have (g_x g) = 0) ->
  implMA bsegs node nstep obsF (mret (Some g, if g_direct g =? 1 then 1 else 0)) s Q c ->
  implMA bsegs node nstep obsF (gzdirect gops gfuel (Some g)) s Q c.
Proof.
  intros g s Q c Hn H. unfold gzdirect.
  destruct ((g_mode g =? GZ_READ) && (g_how g =? LOOK) && (x_have (g_x g) =? 0)) eqn:E.
  - exfalso. apply Hn. apply andb_true_iff in E. destruct E as [E E3]. apply andb_true_iff in E. destruct E as [E1 E2].
    apply Z.eqb_eq in E1, E2, E3. tauto.
  - rewrite gbind_mbind, gret_mret.
    eapply implMA_bind with (Q1 := fun g0 s' c' => g0 = g /\ s' = s /\ c' = c).
    all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs | idtac ].
    + apply implMA_ret; try (intros mo; split; reflexivity). split; [reflexivity| split; reflexivity].
    + intros a s' c' (-> & -> & ->). cbv beta. rewrite gret_mret. exact H.
Qed.

(** The model on a fresh read handle: gz_look, gz_skip_have, then [ret (Some g', direct' == 1)] of the handle after. *)
Lemma gdr_model_look : forall (g : G) s (Q : option G * Z -> St -> config -> Prop) c,
  g_mode g = GZ_READ -> g_how g = LOOK -> x_have (g_x g) = 0 ->
  implMA bsegs node nstep obsF (gz_look gops gfuel g) s
    (fun r s' c' => implMA bsegs node nstep obsF
       (mret (Some (gz_skip_have (fst r)), if g_direct (gz_skip_have (fst r)) =? 1 then 1 else 0)) s' Q c') c ->
  implMA bsegs node nstep obsF (gzdirect gops gfuel (Some g)) s Q c.
Proof.
  intros g s Q c Hm Hh Hx H. unfold gzdirect. rewrite Hm, Hh, Hx.
  replace ((GZ_READ =? GZ_READ) && (LOOK =? LOOK) && (0 =? 0)) with true by reflexivity. cbv beta iota.
  rewrite gbind_mbind. rewrite gbind_mbind.
  eapply implMA_bind
    with (Q1 := fun g0 s' c' => implMA bsegs node nstep obsF (gret gops (Some g0, if g_direct g0 =? 1 then 1 else 0)) s'
                                  Q c').
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs | idtac ].
  - eapply implMA_bind
      with (Q1 := fun r s' c' => implMA bsegs node nstep obsF
                    (mret (Some (gz_skip_have (fst r)), if g_direct (gz_skip_have (fst r)) =? 1 then 1 else 0)) s' Q c').
    all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs | idtac ].
    + exact H.
    + intros [ga ra] s' c' Hk. cbv beta iota. rewrite gret_mret.
      apply implMA_ret; try (intros mo; split; reflexivity). cbv beta. rewrite gret_mret. exact Hk.
  - intros a s' c' Ha. exact Ha.
Qed.

(** 1.4's gz_skip_have does nothing when nothing is pending (GzR.PFetch's [pf_skip_have0]). *)
Lemma gd_skip_have0 : forall g : G, x_have (g_x g) = 0 -> 0 <= g_skip g ->
  g_seek g = (if g_skip g =? 0 then 0 else 1) -> gz_skip_have g = g.
Proof.
  intros g Hh Hs Hk. unfold gz_skip_have. rewrite Hh.
  replace (0 >? g_skip g) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  destruct g as [self [xh xn xp] mode fd path size want inb out direct junk how again start eof past level strategy
                 reset skip seek err msg strm].
  cbn in Hh, Hs, Hk |- *. subst xh. unfold set_skip14. cbn. rewrite Z.sub_0_r, !Z.add_0_r, <- Hk. reflexivity.
Qed.

(** The stream relations framed by writes that miss them, from the keep laws. *)
Lemma gd_zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Proof.
  intros b W m m' S d H MU WM D1 D2. apply (Hzrd b m m' S d H). apply (disj_all_keeps bsegs W _ m m' MU WM).
  unfold disj_all. constructor; [| exact D2]. cbn [fst snd].
  replace (S + ZSTREAM_SIZE - (S + ZSTREAM_PUB)) with (ZSTREAM_SIZE - ZSTREAM_PUB) by lia. exact D1.
Qed.

Lemma gd_zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Proof.
  intros W m m' S i H MU WM D1 D2. apply (Hzri m m' S i H). apply (disj_all_keeps bsegs W _ m m' MU WM).
  unfold disj_all. constructor; [| exact D2]. cbn [fst snd].
  replace (S + ZSTREAM_SIZE - (S + ZSTREAM_PUB)) with (ZSTREAM_SIZE - ZSTREAM_PUB) by lia. exact D1.
Qed.

Theorem gzdirect_okA : gzdirect_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                         env frame cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzdirect_stmtA, gz_contract_A, call_contract_A. intros f file Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Hrok & _).
  rewrite Hpc in HA.
  pose proof (api_er f Hapi) as Her.
  pose proof Hstk as [Hstk1 Hstk2]. pose proof Hres as (Hfk1 & Hcr0 & Hcr1 & Hlv1).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf).
  (* errno's cell at any env of this caller (law_errno_cellA) *)
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; lia).
    rewrite ETP0 in Er0. exact Er0. }
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  set (usp := bv_unsigned sp) in *.
  assert (EUSP : bv_unsigned sp = usp) by reflexivity.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.
  assert (LO48 : lo <= usp - 48) by ul.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  (* the frame push's writes: the runtime, the env and the owned blocks after them *)
  assert (AM : forall m', munch [(usp - 48, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HART LOW MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. ul. }
  assert (ENV : forall m', munch [(usp - 48, usp)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
                  env c s m' (owned f) sp tp lo /\ frame c s s m m' sp []).
  { intros m' MU' WM' MI'. apply (Lown c s m m' (owned f) sp tp lo Henv0); [| exact WM'| exact MI'].
    eapply munch_weaken; [| exact MU']. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  assert (KEEP : forall m', munch [(usp - 48, usp)] m m' -> wmono bsegs m m' -> keeps bsegs (fp_of addr (owned f)) m m').
  { intros m' MU' WM'. apply (disj_all_keeps bsegs _ _ m m' MU' WM'). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  destruct f as [g|].
  2:{ (* NULL: 0 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzdirect. rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. exact (gdr_wnull usp lo ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6 F fc m ST0 LO48 ltac:(ul) MI). }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (m' & -> & MU' & WM' & MI' & ST').
    destruct (ENV m' MU' WM' MI') as [Henv' Hfr'].
    split.
    - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| exact Hcf]]]]|].
      split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr' (Z.le_refl _) (fun _ _ => I))|]. split; [apply keeps_nil|].
      split; [| split; [intros g' E; discriminate E| split; [exact (pot_keep_refl _)| exact (ECA _ _ _ _ _ _ Henv')]]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [lia|]. split; [exact (gz_step_same None 0 ltac:(lia))| intros g' E; discriminate E].
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  (* a handle: its head cells, its block live, 8-aligned and below the stack *)
  pose proof Hf as Hf'. destruct Hf' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file a0.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'. unfold in_int in *.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (_ & _ & _ & Hfrd & _).
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (af_live_range RT AF Σ m _ _ HART INA) as (HAp0 & HAe & _).
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  unfold GZ_STATE_SIZE in HAlo, Hhi.
  assert (HAh : addr (g_self g) + 248 < 2 ^ 47) by ul.
  pose proof (af_client_consts RT AF Σ m HART) as CC.
  (* 1.4: a read handle may be at GZIP ([gz_er]); gzdirect looks only at LOOK *)
  assert (Hdec : (g_mode g = GZ_READ /\ g_how g = LOOK /\ x_have (g_x g) = 0)
                 \/ ~ (g_mode g = GZ_READ /\ g_how g = LOOK /\ x_have (g_x g) = 0)).
  { destruct (Z.eq_dec (g_mode g) GZ_READ); destruct (Z.eq_dec (g_how g) LOOK);
      destruct (Z.eq_dec (x_have (g_x g)) 0); tauto. }
  destruct Hdec as [(Hmd & Ehow & Hx)|Hn].
  2:{ (* not a fresh read handle: [direct == 1] *)
    apply gdr_model_no; [exact Hn|].
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-.
      exact (gdr_wnolook RT AF (addr (g_self g)) nxt (x_pos (g_x g)) (g_fd g) (addr (fst (g_path g))) (g_size g)
               (g_want g) inp outp start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g)
               (msg_addr addr g) (pad0_14 g pad0) pad1 HAp0 HA8 HAh Σ usp lo (x_have (g_x g)) (g_mode g) (g_direct g) how
               ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               HART LOW INA ST0 LO48 USPH LOS HAlo CC Hhead ltac:(lia)
               ltac:(intros Hm; destruct (Hfrd Hm) as (_ & Ehw & _); rewrite Ehw; lia)
               ltac:(lia) ltac:(lia)
               ltac:(intros (Hm & Hhw & Hh0); apply Hn; destruct (Hfrd Hm) as (_ & Ehw & _);
                     split; [exact Hm| split; [rewrite <- Ehw; exact Hhw| exact Hh0]])
               MI). }
    intros c' HA'. exists Σ.
    split; [| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|
      exact (live_keep_refl _ _ _)]]]]]].
    destruct (asta_unpin RT Σ PMc mo0 _ c' HA') as [HA'' _].
    apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA'')).
    intros ms (m' & b1 & b2 & -> & MU' & WM' & MI' & ST').
    destruct (ENV m' MU' WM' MI') as [Henv' Hfr'].
    pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' _ g Hf
                  (proj1 (Hapi g eq_refl)) (KEEP m' MU' WM')) as Hfm.
    split.
    - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
      split; [split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| exact Hcf]]]]|].
      split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr' (Z.le_refl _) (fun _ _ => I))|]. split; [apply keeps_nil|].
      split; [| split; [exact Hrok| split; [exact (pot_keep_refl _)| exact (ECA _ _ _ _ _ _ Henv')]]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact Hfm]|].
      split; [destruct (g_direct g =? 1); lia|].
      split; [exact (gz_step_same (Some g) 0 ltac:(lia))| exact Hapi].
    - cbn [ms_mem]. split; [exact (AM m' MU' WM')| split; [exact MI'| exact ST']]. }
  (* a fresh read handle: the frame pushed, gz_look(state), gz_skip_have (nothing pending: no change), then
     [direct == 1] of the handle after *)
  destruct (Hfrd Hmd) as (_ & Ehw & _ & _).
  assert (Ehw' : how = LOOK) by (rewrite Ehw; exact Ehow).
  pose proof Hhead as GH0. rewrite Hx, Hmd, Ehw' in GH0.
  apply gdr_model_look; [exact Hmd| exact Ehow| exact Hx|].
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
  { intros ms <-.
    exact (gdr_wtolook RT AF (addr (g_self g)) nxt (x_pos (g_x g)) (g_fd g) (addr (fst (g_path g))) (g_size g)
             (g_want g) inp outp start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g)
             (msg_addr addr g) (pad0_14 g pad0) pad1 HAp0 HA8 HAh Σ usp lo (g_direct g)
             ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             HART LOW INA ST0 LO48 USPH LOS HAlo CC GH0 MI). }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1x)
    as (ms1 & (m1 & a1' & a2' & s2' & j1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1) & HA1).
  clear HA1x.
  pose proof (AM m1 MU1 WM1) as ART1.
  assert (ESP1 : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; ul).
  assert (Henv1 : env_A addr env cl_live cl_frames RT Σ c s m1 (owned (Some g)) (wz (usp + -48)) tp lo).
  { split; [| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| exact Hcf]]]].
    apply (Lpush c s m m1 (owned (Some g)) sp (wz (usp + -48)) tp lo Henv0); [rewrite ESP1; lia| | exact WM1| exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf
                (proj1 (Hapi g eq_refl)) (KEEP m1 MU1 WM1)) as Hf1.
  pose proof (LOOKA g (addr (g_self g)) Hx) as LK. unfold gz_contract_A, call_contract_A in LK.
  rewrite Hpcl in LK.
  eapply implMA_mono.
  { eapply LK.
    - exact Henv1.
    - cbv beta. split; [split; [split; [exact Hf1| reflexivity]|]; split; [exact Hmd|]; split; [exact Her| exact Hrok]|].
      exact (ECA _ _ _ _ _ _ (proj1 Henv1)).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 Hms).
    - exact ART1.
    - unfold call_ok. rewrite ESP1. split; [exact STK1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
      clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1. lia.
    - lia.
    - lia.
    - lia.
    - exact HA1. }
  intros [ga ra'] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst].
  destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hmga & Hgfa & Hera & Hroka) [Hposa _]] _].
  cbn [fst snd] in Ee0, Hr, Hmga, Hgfa, Hera, Hroka, Hposa.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GDR_RA; lia).
  pose proof Hgfa as Hgfa0. destruct Hgfa as [[Hfa Hrela] Hoka]. destruct (Hoka ga eq_refl) as [Hgoka _].
  pose proof Hgoka as Hgoka'. gz_ok_parts Hgoka'. unfold in_int in *.
  destruct Hrela as (nx & ip & op & st & sk & ni' & no' & ti' & to' & hw & eo & pa & rs & ao' & q0 & q1 & r1 & r2 &
                     Hh2 & Hzs2 & Hfl2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2).
  assert (INA2 : In (addr (g_self g), 248) (rt_live RT Σ2)) by (rewrite Hfa; inversion Hlive2; assumption).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  pose proof (af_client_consts RT AF Σ2 m2 ART2) as CC2.
  (* gz_look keeps x.have = 0 (same_pos): 1.4's gz_skip_have is the identity there, and its stores write the head's
     own values back *)
  assert (Ehva : x_have (g_x ga) = 0) by (destruct Hposa as (_ & _ & _ & P4 & _); rewrite P4; exact Hx).
  pose proof Hgoka as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Oks & Okk & _).
  pose proof Hfl2 as (_ & _ & _ & _ & _ & Esk & _).
  rewrite (gd_skip_have0 ga Ehva ltac:(lia) Okk).
  destruct (Hera ga eq_refl Hmga) as (_ & _ & Eaina & _).
  pose proof Hh2 as Hh2'. rewrite Ehva in Hh2'.
  (* gzdirect's frame: gz_look left it (law_frame_above) *)
  assert (FR2 : rw_cells bsegs m2 (usp + -48) (gdr_frame j1 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR1). intros yq Hyq.
    apply (Labove c s s' m1 m2 (wz (usp + -48)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia|].
    unfold ERRNO_IV. cbn [outside]. split; [| exact I]. destruct Hyq as [Hyq _]. unfold TP_A. ul. }
  (* gz_look's return carries no model predicate: re-pin there *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
            (asta_pin RT Σ2 _ _ cf' HC')).
  { intros ms <-.
    exact (gdr_wafter RT AF (addr (g_self g)) nx (x_pos (g_x ga)) (g_fd ga) (addr (fst (g_path ga))) (g_size ga)
             (g_want ga) ip op st eo pa (g_level ga) (g_strategy ga) rs sk (g_seek ga) (g_err ga)
             (msg_addr addr ga) (pad0_14 ga q0) q1 HAp0 HA8 HAh Σ2 usp lo (g_mode ga) (g_direct ga) hw
             ra s0 s1 s2 s3 gp tp v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 s2' s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 j1 F2 fc2 m2
             ART2 LOW2 INA2 FR2 STK2 LO48 USPH LOS HAlo CC2 Hh2' ltac:(lia) ltac:(lia)
             ltac:(unfold POS_MAX in *; lia) MI2). }
  intros c6 HA6. exists Σ2.
  destruct (asta_unpin RT Σ2 (fun _ => True) (cfg_model cf') _ c6 HA6) as [HA6' _].
  split; [| split; [exact FRS2| split; [lia| split; [exact SP2| split; [exact VS2| split; [lia| exact LK2]]]]]].
  apply (asta_mono RT Σ2 (fun _ => True) _ _ c6 HA6').
  intros ms (m3 & a1x & a2x & a3x & a4x & a5x & a6x & a7x & t0x & t1x & -> & MU3 & WM3 & MI3 & STK6 & ART3 & GH3).
  (* the env back at sp, the head stores (inside the handle's own block), and the call's frame *)
  assert (STKf : stk bsegs m2 (usp + -48) usp).
  { pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as S. unfold gdr_frame in S. cbn [cells_size csize Nat.add] in S.
    replace (usp + -48 + Z.of_nat 48) with usp in S by lia. exact S. }
  pose proof (Lpop c s' m2 (owned (Some ga)) sp (wz (usp + -48)) tp lo s m (owned (Some g)) Henv2a Henv0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some ga))) m2 m3).
  { eapply munch_weaken; [| exact MU3]. intros xq Hxq. cbn [outside fp_of map owned gz_allocs fst snd] in Hxq |- *.
    destruct Hxq as [_ [Hxq _]]. rewrite <- Hfa in Hxq. unfold GZ_STATE_SIZE in Hxq. split; [lia| exact I]. }
  destruct (Lown c s' m2 m3 (owned (Some ga)) sp tp lo Henv6 MU3' WM3 MI3) as [Henv7 Hfr7].
  pose proof (Lloc c s m m1 sp [] (usp - 48) MU1 WM1 ltac:(do 3 eexists; split; [exact Henv0| lia])) as Fr1.
  pose proof (Lmono c s s' m1 m2 sp (wz (usp + -48)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  assert (Hgf3 : gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s' m3 (addr (g_self g)) (Some ga)).
  { exact (pr_rel_hdA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks gd_zrd_frame gd_zri_frame
             s' m2 m3 ga ga (addr (g_self g)) nx nx ip op st sk ni' no' ti' to' hw eo pa pa rs ao' q0 q1 r1 r2
             Hfa Hgoka HAp0 ltac:(unfold GZ_STATE_SIZE; ul) Eaina Hzs2 Hfl2 Hmem2 Hz2 Hdisj2 Hrng2 MU3 WM3
             ltac:(rewrite Ehva; exact GH3) Hfl2 Eaina eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
             eq_refl). }
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc2|].
    split; [split; [exact Henv7| split; [exact Htp2| split; [exact Hlive2| split; [exact Hcl2| exact Hcf2]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _
                     (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Fr1 (Z.le_refl _) (fun _ _ => I)) Fr2)
                     (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr7 (Z.le_refl _) (fun _ _ => I)))|].
    split; [apply keeps_nil|].
    split; [| split; [exact Hroka| split; [exact (gd_pot_rd g ga Hmd Hmga)| exact (ECA _ _ _ _ _ _ Henv7)]]].
    unfold res_api, res_file. cbn [fst snd].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hgf3]|].
    split; [destruct (g_direct ga =? 1); lia|]. split; [|exact (pf_api_read ga Hera Hmga)].
    split; [intros E; discriminate E|]. intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hmga; exact (eq_sym Hmd)|]. split; [exact (same_pos_fd g ga Hposa)|].
    rewrite (same_pos_used g ga Hposa), (proj1 Hposa). lia.
  - cbn [ms_mem]. split; [exact ART3| split; [exact MI3| exact STK6]].
Qed.

End Main.
