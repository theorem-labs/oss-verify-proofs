(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require RLook.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require PFetch.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB GzErrno14B.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzReadContractsB GzKeepB GzReadKitB WalkB KitB GzLookKitB UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require PGzlookB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require KitBW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Definition GF : Z := 0x8c9e0.
Definition GF_LK : Z := 0x8cb9c.       (* return from gz_look *)
Definition GF_GLK : Z := 0x8bb40.      (* gz_look *)

(** gz_fetch's frame on the both image (192 bytes) from its sp: seven spills at 0 .. 48 (the slow shadow paths and a
    report only), &size at 56, its shadow address at 64, the shadow address of out at 72, &out at 80, then s11 down
    to s0, and ra. *)
Definition gf_frame (b0 b8 b16 b24 b32 b40 b48 f56 f64 f72 f80 : word)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [C8 b0; C8 b8; C8 b16; C8 b24; C8 b32; C8 b40; C8 b48; C8 f56; C8 f64; C8 f72; C8 f80;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have nxt pos mode fd path size want inp outp direct start eof past level strategy reset skip seek err
           msg : Z).
Variables (pad0 pad1 : list byte).

(** The head with [how = LOOK]. *)
Local Notation head :=
  (gz_head have nxt pos mode fd path size want inp outp direct LOOK start eof past level strategy reset skip seek err msg
           pad0 pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(* ------------------------------------------------------------------------- *)
(* gz_fetch's walks on the both image    *)
(* (0x8ca20, 239 instructions, a 192-byte frame), cut as ASan's: the entry   *)
(* (UBSan's alignment check on the handle first), the loop head's two arms,  *)
(* the returns of gz_look and gz_decomp, the loop test.  The result goes     *)
(* through a1 to a0 at 0x8cd14; no saved register keeps it.                  *)
(* ------------------------------------------------------------------------- *)

Definition GF_HEAD : Z := 0x8cb24.     (* the loop head: switch (state->how) *)
Definition GF_DC : Z := 0x8cb88.       (* return from gz_decomp *)
Definition GF_TEST : Z := 0x8cbb4.     (* while (x.have == 0 && (!eof || avail_in)) *)
Definition GF_GDC : Z := 0x8d460.      (* gz_decomp *)

Variables (ag : Z) (pa pd : list byte) (ti to : Z) (zp1 zp2 : list byte).

(** The head as [RLook.glk_hd] (junk and again as word cells), at any have / junk / how / eof. *)
Local Notation ghd hv jk hw ef :=
  (RLook.glk_hd hv nxt pos mode fd path size want inp outp direct jk hw ag start ef past level strategy reset skip err
                msg pa pd pad1).
Local Notation zpub ni ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

(** gz_fetch's frame once the loop's addresses are spilled: 56 = &size, 64 its shadow address, 72 the shadow address
    of out (+56), 80 = &out; the seven spills at 0 .. 48 serve the slow shadow paths and a report only. *)
Local Notation gf_fr b0 b8 b16 b24 b32 b40 b48 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra :=
  (gf_frame b0 b8 b16 b24 b32 b40 b48 (wz (A + 40)) (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB))
            (wz (A + 56)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra).

(** The registers in the loop: s0 = state; s3, s4, s6, s7 = &how, &avail_out, &eof, &avail_in; the shadow addresses
    of avail_in, avail_out, eof, x.have, how and next_out in s1, s2, s5, s8, s10, s11; s9 = the shadow base. *)
Local Notation HD ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -192)) gp tp t0 t1 t2 (wz A) (wz ((A + 144) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz ((A + 168) ≫ 3 + SHB)) (wz (A + 72)) (wz (A + 168)) (wz ((A + 88) ≫ 3 + SHB)) (wz (A + 88)) (wz (A + 144))
       (wz (A ≫ 3 + SHB)) (wz SHB) (wz ((A + 72) ≫ 3 + SHB)) (wz ((A + 160) ≫ 3 + SHB)) t3 t4 t5 t6).

(* 0x8cab0 .. 0x8cb60: the field and shadow addresses, eleven spills; to the loop head *)
Local Ltac gf14_setup :=
  do 9 zstep; lstep; do 8 zstep; lstep; do 3 zstep; lstep; zstep; lstep; do 3 zstep; lstep; do 2 zstep; lstep;
  do 2 zstep; lstep; zstep; lstep; zstep; lstep; do 2 zstep; lstep; zstep; lstep; zstep.

(** A serious error and no stall: -1 at once (the frame pushed and popped). *)
Lemma gf14_entry_m1 : forall (Σ : rts RT) (usp lo hv jk hw ef : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (ghd hv jk hw ef) -> mem_inv bsegs m ->
  err <> -5 -> err <> 0 -> ag = 0 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR ra (wz usp) gp tp t0' t1' t2' s0 s1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                    s11 t3' t4' t5' t6')
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ stk bsegs m' lo usp /\ rw_cells bsegs m' A (ghd hv jk hw ef)
      /\ munch [(usp - 192, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GF m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH MI Hm5 Hm0 Hag Herr.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GF, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold RLook.glk_hd in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 192%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 192 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  (* the handle's alignment (UBSan) *)
  zstep. zstep. ubr Kh.
  (* mv s0; the shadow base; the check on err passes; err *)
  do 9 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  (* li a2,-5; beq a0,a2: err is not Z_BUF_ERROR *)
  zstep. zstep. brf K5.
  { exfalso. apply Hm5.
    first [ (clear - K5 Herr; Z.div_mod_to_equations; lia) | (lazymatch type of K5 with ?T => fail 2 "K5TYPE" T end) ]. }
  (* beqz a0: err is not Z_OK *)
  zstep. brf K6.
  { exfalso. apply Hm0.
    first [ (apply (mod64_int_eq_l _ _ K6); lia) | (clear - K6 Herr; Z.div_mod_to_equations; lia)
          | (lazymatch type of K6 with ?T => fail 2 "K6TYPE" T end) ]. }
  (* the check on again passes; again = 0: to 0x8cd10 *)
  do 5 zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia.
  zstep. brf K7.
  2: { exfalso.
       first [ (apply K7; rewrite Hag; reflexivity) | (lazymatch type of K7 with ?T => fail 2 "K7TYPE" T end) ]. }
  (* li a1,-1; mv a0,a1; the epilogue *)
  do 17 zstep. release_frame FR ST usp.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact ST|]. split; [unfold RLook.glk_hd; exact GH|].
  split; [first [exact MU | replace (usp - 192) with (usp + -192) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** Z_OK, Z_BUF_ERROR or a stall: the frame pushed, the addresses spilled, to the loop head. *)
Lemma gf14_entry_go : forall (Σ : rts RT) (usp lo hv jk hw ef : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (ghd hv jk hw ef) -> mem_inv bsegs m ->
  (err = -5 \/ err = 0 \/ ag <> 0) -> - 2 ^ 31 <= err < 2 ^ 31 -> - 2 ^ 31 <= ag < 2 ^ 31 ->
  evt bsegs (fun ms' => exists (m' : mem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                               (b0 b8 b16 b24 b32 b40 b48 : word),
      ms' = MS (HD ra usp gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6') F (wz GF_HEAD) fc None m'
               (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -192)
           (gf_fr b0 b8 b16 b24 b32 b40 b48 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -192) /\ rw_cells bsegs m' A (ghd hv jk hw ef)
      /\ munch [(usp - 192, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc GF m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH MI Hgo Herr Hagr.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, GF, GF_HEAD, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold RLook.glk_hd in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 192, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 192, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 192%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 192 _ []
           [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  zstep. zstep. ubr Kh.
  do 9 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. brf K5.
  { (* Z_BUF_ERROR *)
    gf14_setup.
    apply evt_done. do 23 eexists. split; [reflexivity|].
    split; [unfold gf_frame; exact FR|]. split; [exact ST|]. split; [unfold RLook.glk_hd; exact GH|].
    split; [first [exact MU | replace (usp - 192) with (usp + -192) by lia; exact MU]|]. split; [exact WM| exact MI]. }
  zstep. brf K6.
  { (* Z_OK *)
    gf14_setup.
    apply evt_done. do 23 eexists. split; [reflexivity|].
    split; [unfold gf_frame; exact FR|]. split; [exact ST|]. split; [unfold RLook.glk_hd; exact GH|].
    split; [first [exact MU | replace (usp - 192) with (usp + -192) by lia; exact MU]|]. split; [exact WM| exact MI]. }
  (* an error: the check on again passes; again *)
  do 5 zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia.
  zstep. brf K7.
  { (* again = 0 with a serious error: excluded *)
    exfalso.
    assert (N5 : err <> -5)
      by first [ (intros E; apply K5; rewrite E; reflexivity) | (lazymatch type of K5 with ?T => fail 2 "K5TYPE" T end) ].
    assert (N0 : err <> 0)
      by first [ (intros E; apply K6; rewrite E; reflexivity) | (lazymatch type of K6 with ?T => fail 2 "K6TYPE" T end) ].
    assert (E7 : ag = 0)
      by first [ (apply (mod64_int_eq_l _ _ K7); lia) | (clear - K7 Hagr; Z.div_mod_to_equations; lia)
               | (lazymatch type of K7 with ?T => fail 2 "K7TYPE" T end) ].
    destruct Hgo as [E|[E|E]]; [exact (N5 E)| exact (N0 E)| exact (E E7)]. }
  (* a stall *)
  gf14_setup.
  apply evt_done. do 23 eexists. split; [reflexivity|].
  split; [unfold gf_frame; exact FR|]. split; [exact ST|]. split; [unfold RLook.glk_hd; exact GH|].
  split; [first [exact MU | replace (usp - 192) with (usp + -192) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** The head at LOOK: gz_look(state). *)
Lemma gf14_head_look : forall (Σ : rts RT) (usp lo hv jk ef : Z)
    (ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (ghd hv jk 0 ef) -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (HD (wz GF_LK) usp gp tp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_GLK) fc None m
               (seg_rom bsegs))
    (MS (HD ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_HEAD) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN LO SPH LOS HAlo GH MI.
  unfold GF_HEAD, GF_LK, GF_GLK in *. unfold RLook.glk_hd in GH.
  (* the check on how passes; how = LOOK: to 0x8cbd4 *)
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K1].
  (* mv a0,s0; jal gz_look *)
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** gz_look returned -1: the saved registers back, -1.  (Two lemmas, not one with a disjunction: the -1 case names no
    head, so a caller leaves no field of it open.) *)
Lemma gf14_look_m1 : forall (Σ : rts RT) (usp lo : Z)
    (b0 b8 b16 b24 b32 b40 b48 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -192)
    (gf_fr b0 b8 b16 b24 b32 b40 b48 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -192) -> lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (HD (wz GF_LK) usp gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_LK) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo MI.
  unfold GF_LK, gf_frame in *.
  (* li a1,-1; beq a0,a1: taken; mv a0,a1; the epilogue *)
  zstep. zstep. first [if_lit | br K0].
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
Qed.

(** gz_look returned 0 with how still LOOK: the saved registers back, 0. *)
Lemma gf14_look_0 : forall (Σ : rts RT) (usp lo hv jk ef : Z)
    (b0 b8 b16 b24 b32 b40 b48 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -192)
    (gf_fr b0 b8 b16 b24 b32 b40 b48 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -192) -> lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (ghd hv jk 0 ef) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (HD (wz GF_LK) usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_LK) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH MI.
  unfold GF_LK, gf_frame in *. unfold RLook.glk_hd in GH.
  (* li a1,-1; beq: not taken; the check on how passes; how = LOOK: li a1,0; j; mv a0,a1; the epilogue *)
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K2].
  zstep. zstep.
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
Qed.

(** gz_look returned 0 and how is no longer LOOK (a 'G' handle, now GZIP): to the loop test. *)
Lemma gf14_look_go : forall (Σ : rts RT) (usp lo hv jk hw ef : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (ghd hv jk hw ef) -> hw <> 0 -> - 2 ^ 31 <= hw < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' : word,
      ms' = MS (HD (wz GF_LK) usp gp tp t0 t1 t2 a0' (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_TEST) fc None m
               (seg_rom bsegs))
    (MS (HD (wz GF_LK) usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_LK) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN LO SPH LOS HAlo GH Hhw Hhwr MI.
  unfold GF_LK, GF_TEST in *. unfold RLook.glk_hd in GH.
  zstep. zstep. first [if_lit | br K0].
  zstep. zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia.
  zstep. brf K2.
  { exfalso. apply Hhw.
    first [ (apply (mod64_int_eq_l _ _ K2); lia) | (clear - K2 Hhwr; Z.div_mod_to_equations; lia)
          | (lazymatch type of K2 with ?T => fail 2 "K2TYPE" T end) ]. }
  apply evt_done. eexists. reflexivity.
Qed.

(** The head at GZIP: avail_out = size << 1, next_out = out, gz_decomp(state). *)
Lemma gf14_head_gzip : forall (Σ : rts RT) (usp lo hv jk ef ni ain no ao : Z)
    (b0 b8 b16 b24 b32 b40 b48 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -192)
    (gf_fr b0 b8 b16 b24 b32 b40 b48 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -192) -> lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (ghd hv jk 2 ef) -> rw_cells bsegs m (A + 136) (zpub ni ain no ao) ->
  0 <= size < 2 ^ 30 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a1' : word),
      ms' = MS (HD (wz GF_DC) usp gp tp t0 t1 t2 (wz A) a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_GDC) fc None m'
               (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -192)
           (gf_fr b0 b8 b16 b24 b32 b40 b48 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ stk bsegs m' lo (usp + -192)
      /\ rw_cells bsegs m' A (ghd hv jk 2 ef) /\ rw_cells bsegs m' (A + 136) (zpub ni ain outp (size * 2))
      /\ munch [(A + 136, A + 184)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (HD ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_HEAD) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hsz MI.
  unfold GF_HEAD, GF_DC, GF_GDC, gf_frame in *. unfold RLook.glk_hd in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 184)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  (* the check on how passes; how = GZIP: neither LOOK nor (li a1,2; bne) another *)
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  (* the check on size passes (its shadow address from the frame) *)
  zstep. zstep. zstep. first [if_lit | br K3].
  (* the shadow of avail_out; size (its address from the frame); the check on avail_out passes *)
  zstep. zstep. zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K4].
  (* avail_out = size << 1 *)
  zstep.
  ls.
  (* the checks on out (its shadow address from the frame) and next_out pass; next_out = out *)
  zstep. zstep. zstep. first [if_lit | br K5].
  zstep. zstep. first [if_lit | br K6].
  zstep. zstep.
  ls.
  (* mv a0,s0; jal gz_decomp *)
  zstep. zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact ST|]. split; [unfold RLook.glk_hd; exact GH|].
  split; [unfold zs_head; first [exact ZP | rewrite Z.shiftl_mul_pow2 in ZP by lia; exact ZP]|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** gz_decomp returned -1: the saved registers back, -1. *)
Lemma gf14_dc_m1 : forall (Σ : rts RT) (usp lo : Z) (b0 b8 b16 b24 b32 b40 b48 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -192)
    (gf_fr b0 b8 b16 b24 b32 b40 b48 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -192) -> lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (HD (wz GF_DC) usp gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_DC) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo MI.
  unfold GF_DC, gf_frame in *.
  (* li a1,-1; bne a0,a1: not taken; j; mv a0,a1; the epilogue *)
  zstep. zstep. first [if_lit | br K0].
  zstep.
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
Qed.

(** gz_decomp returned 0: to the loop test. *)
Lemma gf14_dc_go : forall (usp : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (HD (wz GF_DC) usp gp tp t0 t1 t2 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_TEST) fc None m
               (seg_rom bsegs))
    (MS (HD (wz GF_DC) usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_DC) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  unfold GF_DC, GF_TEST in *.
  zstep. zstep. first [if_lit | br K0].
  apply evt_done. reflexivity.
Qed.

(** The loop test with nothing in out, eof set and no input left: 0, the saved registers back. *)
Lemma gf14_test_ret : forall (Σ : rts RT) (usp lo jk hw ef ni no ao : Z)
    (b0 b8 b16 b24 b32 b40 b48 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -192)
    (gf_fr b0 b8 b16 b24 b32 b40 b48 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -192) -> lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (ghd 0 jk hw ef) -> rw_cells bsegs m (A + 136) (zpub ni 0 no ao) ->
  ef <> 0 -> - 2 ^ 31 <= ef < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz 0) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7
                    cs8 cs9 cs10 cs11 t3' t4' t5' t6')
               F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp)
    (MS (HD ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_TEST) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH ZP Hef Hefr MI.
  unfold GF_TEST, gf_frame in *. unfold RLook.glk_hd in GH. unfold zs_head in ZP.
  (* the check on x.have passes; x.have = 0 *)
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K1].
  (* the check on eof passes; eof is set *)
  zstep. zstep. first [if_lit | br K2].
  zstep. try rewrite sx32_wz by lia.
  zstep. brf K3.
  { exfalso. apply Hef.
    first [ (apply (mod64_int_eq_l _ _ K3); lia) | (clear - K3 Hefr; Z.div_mod_to_equations; lia)
          | (lazymatch type of K3 with ?T => fail 2 "K3TYPE" T end) ]. }
  (* the check on avail_in passes; avail_in = 0: j; li a1,0; j; mv a0,a1; the epilogue *)
  zstep. zstep. first [if_lit | br K4].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K5].
  zstep.
  zstep. zstep.
  do 16 zstep. release_frame FR ST usp.
  apply evt_done. do 14 eexists. split; [reflexivity| exact ST].
Qed.

(** The loop test with nothing in out and eof not set: back to the loop head. *)
Lemma gf14_test_loop : forall (Σ : rts RT) (usp lo jk hw : Z)
    (b0 b8 b16 b24 b32 b40 b48 : word)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -192)
    (gf_fr b0 b8 b16 b24 b32 b40 b48 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  stk bsegs m lo (usp + -192) -> lo <= usp - 192 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (ghd 0 jk hw 0) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' : word,
      ms' = MS (HD ra' usp gp tp t0 t1 t2 a0' a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_HEAD) fc None m
               (seg_rom bsegs))
    (MS (HD ra' usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_TEST) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR ST LO SPH LOS HAlo GH MI.
  unfold GF_TEST, GF_HEAD, gf_frame in *. unfold RLook.glk_hd in GH.
  zstep. zstep. first [if_lit | br K0].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  zstep. try rewrite sx32_wz by lia.
  zstep. first [if_lit | br K3].
  apply evt_done. eexists. reflexivity.
Qed.


End Walks.

(** The z_stream head's next_out / avail_out words (plain GzR/PAvail's [pa_zs_outP] at [bsegs]): what gz_decomp's
    contract asks of its caller. *)
Lemma gfA_zs_out : forall (m : mem) Sa ni ai ti no ao to (q1 q2 : list byte),
  rw_cells bsegs m Sa (zs_head ni ai ti no ao to q1 q2) -> rw_cells bsegs m (Sa + 24) [C8 (wz no); C4 (wz ao)].
Proof.
  intros m Sa ni ai ti no ao to q1 q2 [[Hwf Hb] Hw].
  change (zs_head ni ai ti no ao to q1 q2)
    with ([C8 (wz ni); C4 (wz ai); CB 4 q1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 q2; C8 (wz to)])
    in Hwf, Hb, Hw.
  assert (E48 : Z.of_nat (cells_size ([C8 (wz ni); C4 (wz ai); CB 4 q1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)]
                                       ++ [CB 4 q2; C8 (wz to)])) = 48) by reflexivity.
  rewrite E48 in Hw.
  apply cells_wf_app in Hwf. destruct Hwf as [Hw1 Hwf]. apply cells_wf_app in Hwf. destruct Hwf as [Hw2 _].
  rewrite !cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb]. apply bytes_at_app in Hb.
  destruct Hb as [Hb _]. rewrite cells_bytes_length in Hb by exact Hw1.
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 q1; C8 (wz ti)])) with 24 in Hb.
  split; [split; [exact Hw2| exact Hb]|].
  destruct Hw as (Ha & Hl & Hw3). change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12.
  split; [lia|]. split; [lia|]. intros i Hi.
  replace (Sa + 24 + i) with (Sa + (24 + i)) by lia. apply Hw3. lia.
Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpc : pc_of FGz_fetch = GF.
Hypothesis Hpcl : pc_of FGz_look = GF_GLK.
(* gz_fetch's GZIP arm calls gz_decomp (0xa50e8), reachable (gz_er allows
   GZIP at 1.4); one call per gz_fetch on the empty file (it leaves eof set and avail_in 0, which ends the loop).
   The COPY arm (gz_load inlined: __errno_location / read / strerror / gz_error at 0xa51f8 .. 0xa53b0) and the "state
   corrupt" gz_error (0xa52c8) are unreachable: gz_er's how is LOOK or GZIP. *)
Hypothesis Hpcd : pc_of FGz_decomp = 0x8d460.
Hypothesis Hstk : 192 + RT_STACK <= stack_of FGz_fetch /\ 192 + stack_of FGz_look <= stack_of FGz_fetch
                  /\ 192 + stack_of FGz_decomp <= stack_of FGz_fetch.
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
(** gz_look's fake frames, credits and live chunks are gz_fetch's (gz_fetch takes none of its own). *)
(* 1.4: gz_look, then (a 'G' handle turned GZIP by it) gz_decomp, each at most once. *)
Hypothesis Hres : (fk_of FGz_look <= fk_of FGz_fetch)%nat /\ (fk_of FGz_decomp <= fk_of FGz_fetch)%nat
                  /\ 0 <= cr_of FGz_fetch /\ 0 <= cr_of FGz_look /\ 0 <= cr_of FGz_decomp
                  /\ cr_of FGz_look + cr_of FGz_decomp <= cr_of FGz_fetch
                  /\ (lv_of FGz_look + lv_of FGz_decomp <= lv_of FGz_fetch)%nat.
(** The instance laws, as in PGzdirectB: 8-aligned owned blocks, the owned blocks below the stack. *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.
Hypothesis LOOKA :
  gz_look_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis DECOMPA :
  gz_decomp_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation implMA := (implMA bsegs node nstep obsF).
Local Notation rpos := (GzReadContracts.rd_pos bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rlive := (GzReadContracts.rd_live bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma gfA_model_look : forall n (g : G) s (Q : G * Z -> St -> config -> Prop) c,
  g_how g = LOOK ->
  implMA (gz_look gops gfuel g) s
    (fun z s' c' =>
       (snd z = 0 \/ snd z = -1)
       /\ (snd z = -1 -> implMA (mret (fst z, -1)) s' Q c')
       /\ (snd z = 0 -> g_how (fst z) = LOOK -> implMA (mret (fst z, 0)) s' Q c')
       /\ (snd z = 0 -> g_how (fst z) <> LOOK ->
             if (x_have (g_x (fst z)) =? 0) && ((g_eof (fst z) =? 0) || negb (s_ain (g_strm (fst z)) =? 0))
             then implMA (gz_fetch_loop gops gfuel n (fst z)) s' Q c'
             else implMA (mret (fst z, 0)) s' Q c')) c ->
  implMA (gz_fetch_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Ehow H. cbn [gz_fetch_loop]. apply (gk_gbind gops gbind_mbind nstep Hnobs).
  rewrite Ehow, Z.eqb_refl. cbv beta iota.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H|].
  intros [ga ra] s' c' (Hr & Hm1 & Hl & Hg). cbn [fst snd] in Hr, Hm1, Hl, Hg. cbv beta iota.
  destruct Hr as [-> | ->].
  - change (0 =? -1) with false. cbv beta iota.
    destruct (Z.eq_dec (g_how ga) LOOK) as [E|E].
    + rewrite E, Z.eqb_refl. cbv beta iota. apply (gk_gret gops gret_mret nstep). cbv beta iota.
      rewrite gret_mret. exact (Hl eq_refl E).
    + replace (g_how ga =? LOOK) with false by (symmetry; apply Z.eqb_neq; exact E). cbv beta iota.
      apply (gk_gret gops gret_mret nstep). cbv beta iota.
      specialize (Hg eq_refl E).
      destruct ((x_have (g_x ga) =? 0) && ((g_eof ga =? 0) || negb (s_ain (g_strm ga) =? 0)));
        [exact Hg| rewrite gret_mret; exact Hg].
  - change (-1 =? -1) with true. cbv beta iota. apply (gk_gret gops gret_mret nstep). cbv beta iota.
    rewrite gret_mret. exact (Hm1 eq_refl).
Qed.

Lemma gfA_model_gzip : forall n (g : G) s (Q : G * Z -> St -> config -> Prop) c,
  g_how g = GZIP ->
  implMA (gz_decomp gops gfuel (set_nout 0 (set_aout (g_size g * 2) g)) false) s
    (fun z s' c' =>
       (snd z = -1 -> implMA (mret (fst (fst z), -1)) s' Q c')
       /\ (snd z <> -1 ->
             (x_have (g_x (fst (fst z))) =? 0)
             && ((g_eof (fst (fst z)) =? 0) || negb (s_ain (g_strm (fst (fst z))) =? 0)) = false
             /\ implMA (mret (fst (fst z), 0)) s' Q c')) c ->
  implMA (gz_fetch_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Ehow H. cbn [gz_fetch_loop]. apply (gk_gbind gops gbind_mbind nstep Hnobs). rewrite Ehow.
  change (GZIP =? LOOK) with false. change (GZIP =? COPY) with false. change (GZIP =? GZIP) with true.
  cbv beta iota zeta.
  apply (gk_gbind gops gbind_mbind nstep Hnobs). eapply implMA_mono; [exact H|].
  intros [[gb acc] rb] s' c' (Hm1 & Hgo). cbn [fst snd] in Hm1, Hgo. cbv beta iota.
  destruct (Z.eq_dec rb (-1)) as [->|N].
  - change (-1 =? -1) with true. cbv beta iota. apply (gk_gret gops gret_mret nstep). cbv beta iota.
    rewrite gret_mret. exact (Hm1 eq_refl).
  - replace (rb =? -1) with false by (symmetry; apply Z.eqb_neq; exact N). cbv beta iota.
    apply (gk_gret gops gret_mret nstep). cbv beta iota. destruct (Hgo N) as [Et Hev]. rewrite Et. cbv beta iota.
    rewrite gret_mret. exact Hev.
Qed.

(* ------------------------------------------------------------------------- *)
(* Facts of the model alone                                                  *)
(* ------------------------------------------------------------------------- *)

(** Every completed model path of [act], from any state, ends in a value [P] holds of.  A fact of the model alone:
    [implMA]'s post names the model path the machine run refines, so such a fact joins a contract's post
    ([implMA_allp]). *)
Definition allp {X : Type} (act : @M St X) (P : X -> Prop) : Prop :=
  forall s mo tr a s' mo', tpath nstep (act s) mo tr (Ok (a, s')) mo' -> P a.

Lemma implMA_allp : forall {X : Type} (act : @M St X) s (Q : X -> St -> config -> Prop) (P : X -> Prop) cf,
  implMA act s Q cf -> allp act P -> implMA act s (fun a s' c' => Q a s' c' /\ P a) cf.
Proof.
  intros X act s Q P cf H HP. unfold ImplMA.implMA in H |- *. intros Hu.
  eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp & Ho & Hq). exists a, s', mo1. split; [exact Hp|]. split; [exact Ho|].
  split; [exact Hq| exact (HP _ _ _ _ _ _ Hp)].
Qed.

Lemma allp_ret : forall {X : Type} (a : X) (P : X -> Prop), P a -> allp (mret a) P.
Proof.
  intros X a P HP s mo tr a' s' mo' Hp. unfold mret in Hp. cbn in Hp. destruct Hp as (E & _).
  inversion E. subst. exact HP.
Qed.

Lemma allp_unr : forall {X : Type} (P : X -> Prop), allp (@munr St X) P.
Proof.
  intros X P s mo tr a s' mo' Hp. unfold munr in Hp. cbn in Hp. destruct Hp as (E & _). discriminate E.
Qed.

Lemma allp_bind : forall {X Y : Type} (m : @M St X) (f : X -> @M St Y) (P1 : X -> Prop) (P : Y -> Prop),
  allp m P1 -> (forall a, P1 a -> allp (f a) P) -> allp (mbind m f) P.
Proof.
  intros X Y m f P1 P Hm Hf s mo tr b s' mo' Hp. unfold mbind in Hp. cbv beta in Hp.
  apply ITree.tpath_ebind in Hp. destruct Hp as [[_ E]|(tr1 & [a s1] & mo1 & tr2 & H1 & H2 & _)]; [discriminate E|].
  cbn [fst snd] in H2. exact (Hf a (Hm _ _ _ _ _ _ H1) _ _ _ _ _ _ H2).
Qed.

Lemma allp_any : forall {X : Type} (m : @M St X), allp m (fun _ => True).
Proof. intros X m s mo tr a s' mo' _. exact I. Qed.

Lemma allp_gbind : forall {X Y : Type} (m : @M St X) (f : X -> @M St Y) (P1 : X -> Prop) (P : Y -> Prop),
  allp m P1 -> (forall a, P1 a -> allp (f a) P) -> allp (gbind gops m f) P.
Proof. intros X Y m f P1 P Hm Hf. rewrite gbind_mbind. exact (allp_bind m f P1 P Hm Hf). Qed.

Lemma allp_gret : forall {X : Type} (a : X) (P : X -> Prop), P a -> allp (gret gops a) P.
Proof. intros X a P HP. rewrite gret_mret. exact (allp_ret a P HP). Qed.

Local Ltac allp_if := match goal with |- allp (if ?b then _ else _) _ => destruct b end; cbv beta iota.
Local Ltac allp_ifE E := match goal with |- allp (if ?b then _ else _) _ => destruct b eqn:E end; cbv beta iota.

(** gz_error, gz_load and gz_avail leave [how] alone. *)
Lemma allp_gz_error : forall (g0 : G) (e : Z) (msg : option (list Z)),
  allp (gz_error gops g0 e msg) (fun g' => g_how g' = g_how g0).
Proof.
  intros g0 e msg. unfold gz_error.
  apply allp_gbind with (P1 := fun g1 : G => g_how g1 = g_how g0).
  - destruct (g_msg g0) as [[p l]|]; cbv beta iota.
    + apply allp_gbind with (P1 := fun _ : unit => True); [apply allp_any|].
      intros u _. apply allp_gret. reflexivity.
    + apply allp_gret. reflexivity.
  - intros g1 E. cbv beta zeta. destruct msg as [ms|]; cbv beta iota.
    + allp_if.
      * apply allp_gret. exact E.
      * apply allp_gbind with (P1 := fun _ : option ptr => True); [apply allp_any|].
        intros [q|] _; cbv beta iota; apply allp_gret; exact E.
    + apply allp_gret. exact E.
Qed.

Lemma allp_gz_load_loop : forall (n : nat) (g0 : G) (len : Z) (acc : list Z),
  allp (gz_load_loop gops n g0 len acc) (fun z => g_how (fst (fst z)) = g_how g0).
Proof.
  induction n as [|n IH]; intros g0 len acc; cbn [gz_load_loop].
  - rewrite gunr_munr. apply allp_unr.
  - cbv zeta.
    apply allp_gbind with (P1 := fun _ : (Z * list Z) + Z => True); [apply allp_any|].
    intros [[k bs]|e] _; cbv beta iota.
    + destruct k as [|k|k]; cbv beta iota zeta.
      * apply allp_gret. reflexivity.
      * allp_if; [apply IH| apply allp_gret; reflexivity].
      * allp_if; [apply IH| apply allp_gret; reflexivity].
    + destruct (blocked e); cbv beta iota zeta.
      * allp_if; [apply allp_gret; reflexivity|].
        eapply allp_gbind; [apply allp_gz_error|]. intros g' E. apply allp_gret. exact E.
      * allp_if; [apply allp_gret; reflexivity|].
        eapply allp_gbind; [apply allp_gz_error|]. intros g' E. apply allp_gret. exact E.
Qed.

Lemma allp_gz_avail : forall (g0 : G), allp (gz_avail gops gfuel g0) (fun z => g_how (fst z) = g_how g0).
Proof.
  intros g0. unfold gz_avail.
  allp_if; [apply allp_gret; reflexivity|].
  allp_if; [apply allp_gret; reflexivity|].
  cbv zeta.
  destruct (negb (s_ain (g_strm g0) =? 0)); cbv beta iota;
    (eapply allp_gbind; [unfold gz_load; apply allp_gz_load_loop|];
     intros [[g2 got] r] E; cbn [fst] in E; cbv beta iota;
     allp_if; apply allp_gret; exact E).
Qed.

(** What gz_look leaves of [how] on a handle with the buffers allocated that is not a 'G' handle (direct <> -1): it
    is as it was, unless input was loaded (avail_in <> 0: to GZIP) or copied (to COPY).  On the empty file neither
    happens ([gz_er] has avail_in = 0 and how LOOK or GZIP), so such a handle at LOOK stays at LOOK: gz_fetch's 2A
    form needs no gz_decomp. *)
Definition gfA_PK (g0 ga : G) : Prop :=
  g_how ga = g_how g0 \/ s_ain (g_strm ga) <> 0 \/ g_how ga = COPY.

Lemma allp_gz_look : forall (g0 : G), g_size g0 <> 0 -> g_direct g0 <> -1 ->
  allp (gz_look gops gfuel g0) (fun z => gfA_PK g0 (fst z)).
Proof.
  intros g0 Hsz Hdir. unfold gz_look.
  replace (g_size g0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
  cbv beta iota.
  apply allp_gbind with (P1 := fun z : G * Z => z = (g0, 0)); [apply allp_gret; reflexivity|].
  intros z Ez. cbv beta in Ez. subst z. cbv beta iota.
  change (0 =? -1) with false. cbv beta iota.
  replace (g_direct g0 =? -1) with false by (symmetry; apply Z.eqb_neq; exact Hdir).
  cbn [orb].
  destruct (g_junk g0 =? 0) eqn:Ej; cbv beta iota.
  - (* a member after the first: gz_avail when no input is left, then GZIP unless none came *)
    apply allp_gbind with (P1 := fun t : G * Z * bool =>
        (snd t = true -> g_how (fst (fst t)) = g_how g0) /\ (snd t = false -> s_ain (g_strm (fst (fst t))) <> 0)).
    + cbn [andb]. destruct (s_ain (g_strm g0) =? 0) eqn:Ea; cbv beta iota.
      * eapply allp_gbind; [apply allp_gz_avail|]. intros [ga ra] E. cbn [fst] in E. cbv beta iota.
        allp_if; [apply allp_gret; cbn [fst snd]; split; [intros _; exact E| intros D; discriminate D]|].
        allp_ifE Eb.
        -- apply allp_gret. cbn [fst snd]. split; [intros _; exact E| intros D; discriminate D].
        -- apply allp_gret. cbn [fst snd]. split; [intros D; discriminate D| intros _; apply Z.eqb_neq; exact Eb].
      * apply allp_gret. cbn [fst snd]. split; [intros D; discriminate D| intros _; apply Z.eqb_neq; exact Ea].
    + intros [[g2 r2] stop] HH. cbn [fst snd] in HH. destruct HH as [H1 H2]. cbv beta iota.
      destruct stop; cbv beta iota.
      * apply allp_gret. cbv beta. unfold gfA_PK. cbn [fst]. left. exact (H1 eq_refl).
      * destruct (s_z (g_strm g2)); cbv beta iota;
          first [ (rewrite gunr_munr; apply allp_unr)
                | (apply allp_gret; cbv beta; unfold gfA_PK; cbn [fst]; right; left; exact (H2 eq_refl)) ].
  - (* the first member with auto-detect: gz_avail, then nothing (no input), GZIP or COPY *)
    eapply allp_gbind; [apply allp_gz_avail|]. intros [g2 r2] E. cbn [fst] in E. cbv beta iota zeta.
    allp_if; [apply allp_gret; cbv beta; unfold gfA_PK; cbn [fst]; left; exact E|].
    allp_ifE Et; [apply allp_gret; cbv beta; unfold gfA_PK; cbn [fst]; left; exact E|].
    assert (Hn : s_ain (g_strm g2) <> 0)
      by (apply orb_false_iff in Et; destruct Et as [Et _]; apply Z.eqb_neq; exact Et).
    allp_if.
    + destruct (s_z (g_strm g2)); cbv beta iota;
        first [ (rewrite gunr_munr; apply allp_unr)
              | (apply allp_gret; cbv beta; unfold gfA_PK; cbn [fst]; right; left; exact Hn) ].
    + apply allp_gret. cbv beta. unfold gfA_PK. cbn [fst]. right; right. reflexivity.
Qed.

Lemma gfA_no_gzip : forall (g0 : G), g_how g0 = LOOK ->
  (g_how g0 = GZIP \/ exists ga, gfA_PK g0 ga /\ s_ain (g_strm ga) = 0 /\ g_how ga = GZIP) -> False.
Proof.
  intros g0 Hh [E|(ga & [E|[E|E]] & Ea & Eh)].
  - rewrite Hh in E. unfold LOOK, GZIP in E. lia.
  - rewrite E, Hh in Eh. unfold LOOK, GZIP in Eh. lia.
  - exact (E Ea).
  - rewrite E in Eh. unfold COPY, GZIP in Eh. lia.
Qed.

Lemma allp_gz_load_loop_eof : forall (n : nat) (g0 : G) (len : Z) (acc : list Z), 0 < len ->
  allp (gz_load_loop gops n g0 len acc) (fun z => snd z <> -1 -> g_eof (fst (fst z)) = 1 \/ snd (fst z) <> []).
Proof.
  induction n as [|n IH]; intros g0 len acc Hlen; cbn [gz_load_loop].
  - rewrite gunr_munr. apply allp_unr.
  - cbv zeta.
    apply allp_gbind with (P1 := fun _ : (Z * list Z) + Z => True); [apply allp_any|].
    intros [[k bs]|e] _; cbv beta iota.
    + destruct k as [|k|k]; cbv beta iota zeta.
      * apply allp_gret. cbv beta. cbn [fst snd]. intros _. left. reflexivity.
      * allp_ifE Eb; [apply IH; exact Hlen|]. apply allp_gret. cbv beta. cbn [fst snd]. intros _. right. intros En.
        rewrite En in Eb. unfold zlen in Eb. cbn [length] in Eb. apply Z.ltb_ge in Eb. lia.
      * allp_ifE Eb; [apply IH; exact Hlen|]. apply allp_gret. cbv beta. cbn [fst snd]. intros _. right. intros En.
        rewrite En in Eb. unfold zlen in Eb. cbn [length] in Eb. apply Z.ltb_ge in Eb. lia.
    + destruct (blocked e); cbv beta iota zeta.
      * allp_ifE Eb.
        -- apply allp_gret. cbv beta. cbn [fst snd]. intros _. right. intros En. rewrite En in Eb.
           cbn in Eb. discriminate Eb.
        -- eapply allp_gbind; [apply allp_any|]. intros g' _. apply allp_gret. cbv beta. cbn [fst snd].
           intros D. exfalso. apply D. reflexivity.
      * allp_ifE Eb; [cbn [andb] in Eb; discriminate Eb|].
        eapply allp_gbind; [apply allp_any|]. intros g' _. apply allp_gret. cbv beta. cbn [fst snd].
        intros D. exfalso. apply D. reflexivity.
Qed.

Lemma allp_gz_avail_eof : forall (g0 : G), 0 < g_size g0 -> s_ain (g_strm g0) = 0 ->
  allp (gz_avail gops gfuel g0) (fun z => snd z <> -1 -> g_eof (fst z) <> 0 \/ s_ain (g_strm (fst z)) <> 0).
Proof.
  intros g0 Hsz Ha. unfold gz_avail.
  allp_if; [apply allp_gret; cbv beta; cbn [fst snd]; intros D; exfalso; apply D; reflexivity|].
  allp_ifE Ee.
  { apply allp_gret. cbv beta. cbn [fst snd]. intros _. left. apply negb_true_iff, Z.eqb_neq in Ee. exact Ee. }
  cbv zeta.
  replace (negb (s_ain (g_strm g0) =? 0)) with false by (rewrite Ha; reflexivity).
  cbv beta iota.
  eapply allp_gbind; [unfold gz_load; apply allp_gz_load_loop_eof; lia|].
  intros [[g2 got] r] E. cbn [fst snd] in E. cbv beta iota.
  allp_ifE Er; [apply allp_gret; cbv beta; cbn [fst snd]; intros D; exfalso; apply D; reflexivity|].
  apply allp_gret. cbv beta. cbn [fst snd]. intros _. apply Z.eqb_neq in Er.
  destruct (E Er) as [E1|E1].
  - left. change (g_eof g2 <> 0). rewrite E1. lia.
  - right. change (s_ain (g_strm g0) + zlen got <> 0). rewrite Ha. unfold zlen.
    destruct got as [|x got]; [exfalso; apply E1; reflexivity| cbn [length]; lia].
Qed.

Lemma allp_gz_look_eof : forall (g0 : G), s_ain (g_strm g0) = 0 -> 0 < g_want g0 ->
  (g_size g0 = 0 \/ g_size g0 = g_want g0) ->
  allp (gz_look gops gfuel g0)
    (fun z => snd z = 0 -> g_how (fst z) = LOOK -> g_eof (fst z) <> 0 \/ s_ain (g_strm (fst z)) <> 0).
Proof.
  intros g0 Ha Hw Hsz. unfold gz_look.
  apply allp_gbind with (P1 := fun z : G * Z => snd z <> -1 -> s_ain (g_strm (fst z)) = 0 /\ 0 < g_size (fst z)).
  - (* the buffers: allocated here (size = want, avail_in = 0), or there already *)
    allp_ifE Es.
    + eapply allp_gbind; [apply allp_any|]. intros pi _.
      eapply allp_gbind; [apply allp_any|]. intros po _.
      destruct pi as [i|], po as [o|]; cbv beta iota;
        try (repeat (eapply allp_gbind; [apply allp_any|]; intros ? _; cbv beta iota);
             apply allp_gret; cbv beta; cbn [fst snd]; intros D; exfalso; apply D; reflexivity).
      eapply allp_gbind; [apply allp_any|]. intros inb _.
      eapply allp_gbind; [apply allp_any|]. intros outb _. cbv zeta.
      eapply allp_gbind; [apply allp_any|]. intros [ist|e] _; cbv beta iota.
      * apply allp_gret. cbv beta. cbn [fst snd]. intros _. split; [reflexivity| exact Hw].
      * repeat (eapply allp_gbind; [apply allp_any|]; intros ? _; cbv beta iota).
        apply allp_gret. cbv beta. cbn [fst snd]. intros D. exfalso. apply D. reflexivity.
    + apply allp_gret. cbv beta. cbn [fst snd]. intros _. apply Z.eqb_neq in Es. split; [exact Ha| lia].
  - intros [g1 r1] HP. cbn [fst snd] in HP. cbv beta iota.
    allp_ifE E1; [apply allp_gret; cbv beta; cbn [fst snd]; intros D; discriminate D|].
    apply Z.eqb_neq in E1. destruct (HP E1) as [Ha1 Hs1].
    allp_if.
    + (* a 'G' handle or a member after the first: its 0 at LOOK is gz_avail's with no input *)
      apply allp_gbind with (P1 := fun t : G * Z * bool =>
          snd t = true -> snd (fst t) = 0 -> g_eof (fst (fst t)) <> 0 \/ s_ain (g_strm (fst (fst t))) <> 0).
      * allp_if.
        -- eapply allp_gbind; [exact (allp_gz_avail_eof g1 Hs1 Ha1)|]. intros [ga ra] E. cbn [fst snd] in E.
           cbv beta iota.
           allp_ifE Er.
           ++ (* gz_avail's -1 *)
              apply allp_gret. cbv beta. cbn [fst snd]. intros _ D. discriminate D.
           ++ apply Z.eqb_neq in Er. allp_if.
              ** apply allp_gret. cbv beta. cbn [fst snd]. intros _ _. exact (E Er).
              ** apply allp_gret. cbv beta. cbn [fst snd]. intros D. discriminate D.
        -- apply allp_gret. cbv beta. cbn [fst snd]. intros D. discriminate D.
      * intros [[g2 r2] stop] HH. cbn [fst snd] in HH. cbv beta iota.
        destruct stop; cbv beta iota.
        -- apply allp_gret. cbv beta. cbn [fst snd]. intros E0 _. exact (HH eq_refl E0).
        -- destruct (s_z (g_strm g2)); cbv beta iota;
             first [ (rewrite gunr_munr; apply allp_unr)
                   | (apply allp_gret; cbv beta; cbn [fst snd]; intros _ D; change (GZIP = LOOK) in D;
                      unfold GZIP, LOOK in D; discriminate D) ].
    + (* the first member with auto-detect: its 0 at LOOK is gz_avail's *)
      eapply allp_gbind; [exact (allp_gz_avail_eof g1 Hs1 Ha1)|]. intros [g2 r2] E. cbn [fst snd] in E.
      cbv beta iota zeta.
      allp_ifE Er; [apply allp_gret; cbv beta; cbn [fst snd]; intros D; discriminate D|].
      apply Z.eqb_neq in Er.
      allp_if; [apply allp_gret; cbv beta; cbn [fst snd]; intros _ _; exact (E Er)|].
      allp_if.
      * destruct (s_z (g_strm g2)); cbv beta iota;
          first [ (rewrite gunr_munr; apply allp_unr)
                | (apply allp_gret; cbv beta; cbn [fst snd]; intros _ D; change (GZIP = LOOK) in D;
                   unfold GZIP, LOOK in D; discriminate D) ].
      * apply allp_gret. cbv beta. cbn [fst snd]. intros _ D. change (COPY = LOOK) in D.
        unfold COPY, LOOK in D. discriminate D.
Qed.

Definition gz_fetch_stmtAE : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_fetch) (stack_of FGz_fetch) (fk_of FGz_fetch)
    (cr_of FGz_fetch) (lv_of FGz_fetch)
    (owned (Some g)) (gz_fetch gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rlive g file s m a0 /\ errno_cellA m) (fun _ _ _ _ => [])
    (fun r s' m' a0' => rpos g file r s' m' a0' /\ (snd r = 0 -> g_eof (fst r) = 1) /\ errno_cellA m').

Definition gz_fetch_stmt2AE : Prop :=
  forall (g : G) (file : Z),
  x_have (g_x g) = 0 -> g_size g <> 0 -> g_how g = LOOK -> g_direct g <> -1 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_fetch) (stack_of FGz_fetch) (fk_of FGz_fetch) 0 0
    (owned (Some g)) (gz_fetch gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rlive g file s m a0 /\ errno_cellA m) (fun _ _ _ _ => [])
    (fun r s' m' a0' => rpos g file r s' m' a0' /\ (snd r = 0 -> g_eof (fst r) = 1) /\ errno_cellA m').

(* ------------------------------------------------------------------------- *)
(* gz_fetch                                                                  *)
(* ------------------------------------------------------------------------- *)

Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Variable Σ : rts RT.
(** The budgets of gz_look ([crL], [lvL]), of gz_decomp ([crD], [lvD]) and of gz_fetch ([crF], [lvF]); the handles
    [PL] gz_look's contract is for; what the model says of gz_look's handle ([PK]). *)
Variables (crL crD crF : Z) (lvL lvD lvF : nat).
Variable PL : G -> Prop.
Variable PK : G -> Prop.
Hypothesis LKb : forall (g1 : G) (file : Z), x_have (g_x g1) = 0 -> PL g1 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_look) (stack_of FGz_look) (fk_of FGz_look)
    crL lvL (owned (Some g1)) (gz_look gops gfuel g1) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rlive g1 file s m a0 /\ errno_cellA m) (fun _ _ _ _ => [])
    (fun r s' m' a0' => rpos g1 file r s' m' a0' /\ errno_cellA m').

(** gz_decomp's contract at its budget ([GzReadContractsB.gz_decomp_stmtA]'s text at [user = false]). *)
Definition gfA_DC : Prop :=
  forall (g1 : G) (file Bo : Z),
  g_how g1 = GZIP -> x_have (g_x g1) = 0 -> s_aout (g_strm g1) < 2 ^ 31 -> 0 <= Bo < 2 ^ 63 ->
  call_contract_A addr env frame cl_live cl_frames RT nstep (pc_of FGz_decomp) (stack_of FGz_decomp) (fk_of FGz_decomp)
    crD lvD (owned (Some g1)) (gz_decomp gops gfuel g1 false) ERRNO_IV [] (fun r => owned (Some (fst (fst r))))
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       rlive g1 file s m a0 /\ rw_cells bsegs m (file + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz (s_aout (g_strm g1)))]
       /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => rpos g1 file (fst (fst r), snd r) s' m' a0' /\ (snd r = 0 -> g_eof (fst (fst r)) = 1)
                        /\ snd (fst r) = [] /\ errno_cellA m').

(** It is asked for only where a round at GZIP can happen: the handle is at GZIP at the entry, or gz_look left a
    handle at GZIP with no input ([PK] may exclude that). *)
Hypothesis DCb : (g_how g = GZIP \/ exists ga, PK ga /\ s_ain (g_strm ga) = 0 /\ g_how ga = GZIP) -> gfA_DC.

Local Notation A := (addr (g_self g)).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : bv_unsigned sp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_fetch.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGz_fetch <= FRAMES_MAX)%nat.
Hypothesis HcrE : crF <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lvF <= LIVE_MAX.
Hypothesis HbN : 0 <= crL /\ 0 <= crD /\ crL + crD <= crF /\ (lvL + lvD <= lvF)%nat.
Hypothesis HgfE : gzh sE mE A (Some g).
Hypothesis Hmode : g_mode g = GZ_READ.
Hypothesis Her : gz_er (Some g).
Hypothesis Hrok : rd_ok rd_eof (Some g) sE.
Hypothesis Hhave : x_have (g_x g) = 0.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HPL : PL g.
Hypothesis LKp : allp (gz_look gops gfuel g) (fun z => PK (fst z)).

(** gz_fetch's contract's post at this call. *)
Definition gfA_Q (r : G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (Some (fst r)))
                    (fun r s' m' a0' => rpos g A r s' m' a0' /\ errno_cellA m') r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - crF <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvF)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

(** ... with what the empty file adds (a 0 comes with eof set): beside the post ([gfA_QE], what the paths give), and
    inside the contract's result ([gfA_QD], [gz_fetch_stmtAE]'s post at this call). *)
Definition gfA_QE (r : G * Z) (s' : St) (cf' : config) : Prop :=
  gfA_Q r s' cf' /\ (snd r = 0 -> g_eof (fst r) = 1).

Definition gfA_QD (r : G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo ERRNO_IV [] (fun r => owned (Some (fst r)))
                    (fun r s' m' a0' => rpos g A r s' m' a0' /\ (snd r = 0 -> g_eof (fst r) = 1) /\ errno_cellA m')
                    r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - crF <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lvF)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

Lemma gfA_QE_D : forall (r : G * Z) (s' : St) (cf' : config), gfA_QE r s' cf' -> gfA_QD r s' cf'.
Proof.
  intros r s' cf' [(Σ' & HC & Rest) HE]. exists Σ'. split; [| exact Rest].
  apply (asta_mono RT Σ' (fun _ => True) _ _ cf' HC).
  intros ms [Hp Haf]. split; [| exact Haf].
  unfold gz_post in Hp |- *.
  destruct Hp as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                  Ems & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  exists v0, v1, v2, e0, e1, e2, e3, e4, e5, e6, e7, v3, v4, v5, v6, F2, fc2, m2.
  split; [exact Ems|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact Hk2|].
  split; [exact (proj1 Hres2)| split; [exact HE| exact (proj2 Hres2)]].
Qed.

Lemma gfA_facts : 0 < A /\ A + 248 < 2 ^ 47 /\ 0x7fff7f800000 <= lo /\ lo <= bv_unsigned sp - 192
                  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp - 192.
Proof.
  pose proof HgfE as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA0 & _). pose proof HAlo as HAlo'.
  unfold GZ_STATE_SIZE in HAlo'.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _ & _).
  split; [exact HA0|]. split; [ul|]. split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|].
  split; [exact LOW| lia].
Qed.

(** 1.4: errno's cell at any env of this caller (law_errno_cellA at tp = TP_A). *)
Lemma gfA_eca : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0.
Proof using HenvE law_errno_cellA.
  intros c0 s0' m0 O0 sp0 lo0 E0. pose proof HenvE as (_ & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ E0 HtpE) as ([e0 Er0] & _). exists e0.
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Er0. exact Er0.
Qed.

(** 1.4: a cell at or above lo (gz_fetch's frame) is outside errno's cell (below lo, errno_cell_lawA). *)
Lemma gfA_out_errno : forall y, lo <= y -> outside ERRNO_IV y.
Proof using HenvE law_errno_cellA.
  intros y Hy. pose proof HenvE as (HenvE0 & HtpE & _).
  destruct (law_errno_cellA _ _ _ _ _ _ _ HenvE0 HtpE) as (_ & _ & Hlo & _).
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite HtpE; apply unsigned_lit; unfold TP_A; clear; lia).
  rewrite ETP0 in Hlo. unfold ERRNO_IV. cbn [outside]. split; [clear - Hy Hlo; lia| exact I].
Qed.

Local Ltac gfA_pre :=
  pose proof gfA_facts as (HA0 & HAh & LOS & LO208 & USPH & USP16 & LOW & LRT);
  pose proof Hstk as (Hs1 & Hs2 & Hs3);
  pose proof Hres as (Hfk1 & Hfk2 & Hc0 & Hc1 & Hc2 & Hc3 & Hl3);
  pose proof HbN as (HbL & HbD & HbS & HbV);
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw);
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).

(** The handle's head and z_stream head in the walks' form, and the rest of the relation (plain PFetch's [pf_rel]). *)
Lemma gfA_rel : forall (s : St) (m : mem) (g1 : G), gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) ->
  exists nxt inp outp start skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells bsegs m A (RLook.glk_hd (x_have (g_x g1)) nxt (x_pos (g_x g1)) (g_mode g1) (g_fd g1)
                          (addr (fst (g_path g1))) (g_size g1) (g_want g1) inp outp (g_direct g1) (g_junk g1)
                          (g_how g1) (g_again g1) start (g_eof g1) (g_past g1) (g_level g1) (g_strategy g1) rst skip
                          (g_err g1) (msg_addr addr g1) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1)
    /\ rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2)
    /\ rw_cells bsegs m A (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) (g_mode g1) (g_fd g1)
                             (addr (fst (g_path g1))) (g_size g1) (g_want g1) inp outp (g_direct g1) (g_how g1) start
                             (g_eof g1) (g_past g1) (g_level g1) (g_strategy g1) rst skip (g_seek g1) (g_err g1)
                             (msg_addr addr g1) (pad0_14 g1 pad0) pad1)
    /\ gz_fields addr g1 inp outp nxt start skip ni no (g_how g1) (g_eof g1) (g_past g1) rst ao
    /\ gz_mem bsegs addr dblocks iblocks m g1 inp outp ni
    /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g1 ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g1)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g1)
    /\ A = addr (g_self g1) /\ gz_ok g1 /\ 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63
    /\ (16 <= length pad0)%nat.
Proof.
  intros s m g1 [[Hfile Hrel] Hok] Hm Her1. destruct (Hok g1 eq_refl) as (Hgok & H0 & H1).
  destruct (Her1 g1 eq_refl Hm) as (_ & _ & Eain & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps). subst how eof past.
  rewrite Eain in Hzs.
  exists nxt, inp, outp, start, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [eapply PGzlookB.glk_hd_ofA; [exact Hm| exact Hhead]|].
  split; [exact Hzs|]. split; [exact Hhead|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H0|]. split; [exact H1|]. eapply head_cells_pad0_len; exact Hhead.
Qed.

(** After the frame's own stores (below the entry's sp): the world at the lower sp, the handle as it was. *)
Lemma gfA_push : forall (m1 : mem),
  munch [(bv_unsigned sp - 192, bv_unsigned sp)] mE m1 -> wmono bsegs mE m1 -> mem_inv bsegs m1 ->
  envA Σ c sE m1 (owned (Some g)) (wz (bv_unsigned sp + -192)) tp lo /\ ART RT Σ m1 /\ frame c sE sE mE m1 sp []
  /\ gzh sE m1 A (Some g).
Proof.
  intros m1 MU1 WM1 MI1. gfA_pre.
  pose proof (Lssep _ _ _ _ _ _ _ HenvE0) as Hssep.
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -192)) = usp + -192) by (apply unsigned_lit; ul).
  split.
  { split; [| split; [exact HtpE| split; [exact HliveE| split; [exact HclE| split; [exact HcfE| exact HbdE]]]]].
    apply (Lpush c sE mE m1 (owned (Some g)) sp (wz (usp + -192)) tp lo HenvE0);
      [rewrite ESP1; lia| | exact WM1| exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  split.
  { apply (ART_of_munch RT AF Σ mE m1 _ lo HartE LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. left. ul. }
  split.
  { exact (Lloc c sE mE m1 sp [] (usp - 192) MU1 WM1 ltac:(do 3 eexists; split; [exact HenvE0| lia])). }
  assert (KEEP : keeps bsegs (fp_of addr (owned (Some g))) mE m1).
  { apply (disj_all_keeps bsegs _ _ mE m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [xa ya] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri sE sE mE m1 _ g HgfE
           (proj1 (pf_api_read g Her Hmode g eq_refl)) KEEP).
Qed.

(** gz_fetch's return: the post from a config at its return pc with [r] in a0, the frame popped, the handle [g1] at
    [A] in the world at the lower sp. *)
Lemma gfA_fin : forall (Σa : rts RT) (g1 : G) (s : St) (m : mem) (r : Z) (F : bvmap 5 word) (fc : bv 32) (c6 : config),
  ASTA RT Σa (fun _ => True)
    (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word,
       ms' = MS (mkR ra (wz (bv_unsigned sp)) gp tp t0' t1' t2' s0 s1 (wz r) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6
                     s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m (seg_rom bsegs)
       /\ stk bsegs m lo (bv_unsigned sp)) c6 ->
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -192)) tp lo -> ART RT Σa m -> mem_inv bsegs m ->
  frame c sE s mE m sp ERRNO_IV ->
  gzh s m A (Some g1) -> g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s ->
  same_pos g g1 -> look_res (g1, r) -> (r = 0 \/ r = -1) -> frm0 fc ->
  rt_frames RT Σa = rt_frames RT Σ -> rt_sp0 RT Σa = rt_sp0 RT Σ -> rt_vsh RT Σa = rt_vsh RT Σ ->
  rt_credit RT Σ - crF <= rt_credit RT Σa ->
  (length (rt_live RT Σa) <= length (rt_live RT Σ) + lvF)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)) ->
  gfA_Q (g1, r) s c6.
Proof.
  intros Σa g1 s m r F fc c6 HA6 Henv HART MI Hfr Hgf Hm1 Her1 Hrok1 Hpos1 Hlr Hr Hfc FRSa SPa VSa CRa LVa LKa.
  gfA_pre.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -192)) = usp + -192) by (apply unsigned_lit; ul).
  unfold gfA_Q. exists Σa.
  split; [| split; [exact FRSa| split; [exact CRa| split; [exact SPa| split; [exact VSa| split; [exact LVa|
    exact LKa]]]]]].
  apply (asta_mono RT Σa (fun _ => True) _ _ c6 HA6).
  intros ms (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK6).
  destruct (stk_split bsegs m lo (usp + -192) usp STK6 ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s m (owned (Some g1)) sp (wz (usp + -192)) tp lo sE mE (owned (Some g)) Henv0 HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv6.
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [split; [exact Henv6| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf|
      exact Hbd]]]]]|].
    split; [exact Hfr|]. split; [apply keeps_nil|].
    split; [| exact (gfA_eca _ _ _ _ _ _ Henv6)].
    unfold rd_pos. split; [| split; [exact Hpos1| exact Hlr]].
    unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite gzw_wz; reflexivity|].
    split; [exact Hr|]. split; [exact Hm1|]. split; [exact Hgf| split; [exact Her1| exact Hrok1]].
  - cbn [ms_mem]. split; [exact HART| split; [exact MI| exact STK6]].
Qed.

(** The registers in the loop (the walks' [HD]). *)
Local Notation HDR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :=
  (mkR ra' (wz (bv_unsigned sp + -192)) gp tp t0 t1 t2 (wz A) (wz ((A + 144) ≫ 3 + SHB)) a0 a1 a2 a3 a4 a5 a6 a7
       (wz ((A + 168) ≫ 3 + SHB)) (wz (A + 72)) (wz (A + 168)) (wz ((A + 88) ≫ 3 + SHB)) (wz (A + 88)) (wz (A + 144))
       (wz (A ≫ 3 + SHB)) (wz SHB) (wz ((A + 72) ≫ 3 + SHB)) (wz ((A + 160) ≫ 3 + SHB)) t3 t4 t5 t6).

(** Inside gz_fetch's frame at the runtime state [Σa], with the handle [g1] at [A]. *)
Definition gfA_inv (Σa : rts RT) (g1 : G) (s : St) (m : mem) (b0 b8 b16 b24 b32 b40 b48 : word)
    : Prop :=
  envA Σa c s m (owned (Some g1)) (wz (bv_unsigned sp + -192)) tp lo /\ ART RT Σa m /\ frame c sE s mE m sp ERRNO_IV
  /\ rw_cells bsegs m (bv_unsigned sp + -192)
       (gf_frame b0 b8 b16 b24 b32 b40 b48 (wz (A + 40)) (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB))
                 (wz (A + 56)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
  /\ gzh s m A (Some g1) /\ g_mode g1 = GZ_READ /\ gz_er (Some g1) /\ rd_ok rd_eof (Some g1) s /\ same_pos g g1
  /\ rt_frames RT Σa = rt_frames RT Σ /\ rt_sp0 RT Σa = rt_sp0 RT Σ /\ rt_vsh RT Σa = rt_vsh RT Σ
  /\ live_keep addr (rt_live RT Σ) (rt_live RT Σa) (owned (Some g)) (owned (Some g1)).

(** A round at GZIP from the loop head: next_out / avail_out, gz_decomp by its contract; its -1 is passed on, and its
    0 (at eof, nothing produced) ends the loop with 0. *)
Lemma gfA_gzip : forall n (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (b0 b8 b16 b24 b32 b40 b48 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    : word) (cf : config),
  gfA_DC -> fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (HDR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_HEAD) fc None m
                         (seg_rom bsegs))) cf ->
  gfA_inv Σa g1 s m b0 b8 b16 b24 b32 b40 b48 ->
  g_how g1 = GZIP -> frm0 fc ->
  rt_credit RT Σ - (crF - crD) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvD <= length (rt_live RT Σ) + lvF)%nat ->
  implMA (gz_fetch_loop gops gfuel n g1) s gfA_QE cf.
Proof.
  intros n Σa PMa g1 s m F fc b0 b8 b16 b24 b32 b40 b48 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 cf
         DC Hfd Hms HA INV Ehow Hfc CRa LVa.
  destruct n as [|n]; [cbn [gz_fetch_loop]; rewrite gunr_munr; apply implMA_unr|].
  pose proof INV as (Henv & HART & Hfr & FRm & Hgz & Hm & Her1 & Hrok1 & Hpos & FRSa & SPa & VSa & LKa).
  gfA_pre.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  destruct (gfA_rel s m g1 Hgz Hm Her1) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 &
    pad1 & p1 & p2 & GH & ZP & Hhead & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA0' & HA63 & L16).
  destruct (Her1 g1 eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd0 & Herr & Hz0 & Hz1 & Hmok &
                                    Hob & Hjk & Hbuf).
  assert (Hsz : g_size g1 <> 0).
  { destruct EL as [E|(_ & _ & Sz)]; [| exact Sz]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  assert (Hsz30 : 0 <= g_size g1 < 2 ^ 30) by lia.
  assert (Hhvg : x_have (g_x g1) = 0).
  { destruct Hpos as (_ & _ & _ & P4 & _). rewrite P4. exact Hhave. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po & Epo & Eoutp).
  assert (Hout_o : In (outp, outp + zlen (b_data (g_out g1))) (gz_fp addr dblocks iblocks g1)).
  { apply in_gzfp_owned. rewrite Eoutp. apply (in_fp addr _ (po, zlen (b_data (g_out g1)))).
    apply in_owned_out; [exact Hsz| exact Epo]. }
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hout_o) as Horng. cbn [fst snd] in Horng. unfold zlen in Horng.
  assert (INA : In (A, 248) (rt_live RT Σa)) by (rewrite Hfile; inversion Hlive; assumption).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -192)) = usp + -192) by (apply unsigned_lit; ul).
  rewrite ESP1 in STK.
  apply gfA_model_gzip; [exact Ehow|].
  rewrite Ehow in GH.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σa PMa _ cf HA) as HAp. fold mo0 in HAp.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σa PMa mo0 _ _ cf Hms HAp).
  { intros ms <-. eapply gf14_head_gzip;
      first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact HART | (rewrite SPa; exact LOW) | exact INA
            | exact FRm | exact STK | exact USPH | exact LOS | exact HAlo | exact GH | exact ZP | exact Hsz30
            | exact MI | lia ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σa _ _ c1 HA1x) as (ms1 & (m' & a1' & -> & FR' & ST' & GH' & ZP' & MU & WM & MI') & HA1).
  clear HA1x.
  (* the stores are the handle's own *)
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -192))) :: fp_of addr (owned (Some g1))) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [| exact I]. change (fp_of addr (owned (Some g1))) with (gz_fp addr dblocks iblocks g1) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g1)) as Hn. rewrite <- Hfile in Hn.
    unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (Lown c s m m' _ _ tp lo Henv0 MUo WM MI') as [Henv0' Hfr'].
  assert (Henv' : envA Σa c s m' (owned (Some g1)) (wz (usp + -192)) tp lo).
  { split; [exact Henv0'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]. }
  assert (ART' : ART RT Σa m').
  { apply (ART_of_munch RT AF Σa m m' _ lo HART ltac:(rewrite SPa; exact LOW) MU WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right. right. left. exists A, 248.
    split; [exact INA| lia]. }
  (* the handle gz_decomp gets *)
  assert (GH2 : rw_cells bsegs m' A
                  (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1)))
                     (g_size g1) (g_want g1) inp outp (g_direct g1) (g_how g1) start (g_eof g1) (g_past g1)
                     (g_level g1) (g_strategy g1) rst skip (g_seek g1) (g_err g1) (msg_addr addr g1)
                     (pad0_14 g1 pad0) pad1)).
  { apply (rw_cells_agree_nw bsegs m m' _ _ Hhead). intros x Hx. cbv beta in Hx. rewrite gz_head_size in Hx.
    apply MU. cbn [outside]. split; [lia| exact I]. }
  assert (ZP2 : rw_cells bsegs m' (addr (g_self g1) + GZ_OFF_STRM)
                  (zs_head ni (s_ain (g_strm (PFetch.pf_gz g1))) ti outp (g_size g1 * 2) to p1 p2)).
  { rewrite <- Hfile. change (s_ain (g_strm (PFetch.pf_gz g1))) with (s_ain (g_strm g1)). rewrite Eain. exact ZP'. }
  pose proof (gfA_zs_out m' _ _ _ _ _ _ _ _ _ ZP') as Hcz.
  rewrite Hfile in GH2, Hz.
  assert (Hrel2 : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g1))
                    (PFetch.pf_gz g1)).
  { refine (gz_rel_hz bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
              (KitBW.zrd_frame_of_keep addr zrd dblocks Hzrd) (KitBW.zri_frame_of_keep addr zri iblocks Hzri)
              m m' g1 (PFetch.pf_gz g1) nxt inp outp start skip ni ni outp ti to (g_how g1) (g_eof g1) (g_past g1) rst
              (g_size g1 * 2) pad0 pad1 p1 p2 nxt start skip no (g_how g1) (g_eof g1) (g_past g1) rst ao Hfields Hmem
              Hz Hdisj Hrng _ WM GH2 ZP2 _ Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
              eq_refl eq_refl).
    - eapply munch_weaken; [| exact MU]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
      cbn [outside] in Hx |- *. destruct Hx as [Hx _]. rewrite <- Hfile in Hx. split; [lia| exact I].
    - eapply PFetch.pf_fields_gz; [exact Hfields| exact Hm]. }
  assert (Hgza : gzh s m' A (Some (PFetch.pf_gz g1))).
  { split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|].
    intros gx E. injection E as <-. split; [apply PFetch.pf_ok_gz; [exact Hgok| lia]| split; assumption]. }
  pose proof (DC (PFetch.pf_gz g1) A outp Ehow Hhvg ltac:(change (g_size g1 * 2 < 2 ^ 31); lia) ltac:(lia)) as DCc.
  unfold call_contract_A in DCc. rewrite Hpcd in DCc.
  eapply implMA_mono.
  { eapply DCc.
    - exact Henv'.
    - cbv beta. split; [| split; [exact Hcz| exact (gfA_eca _ _ _ _ _ _ Henv0')]].
      split; [split; [exact Hgza| reflexivity]|]. split; [exact Hm|].
      split; [intros gx E Hmx; injection E as <-; exact (Her1 g1 eq_refl Hmx)|].
      intros gx E Hmx. injection E as <-. exact (Hrok1 g1 eq_refl Hmx).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMa mo0 Hfd).
    - exact (pin_mat_stable PMa mo0 Hms).
    - exact ART'.
    - unfold call_ok. rewrite ESP1. split; [exact ST'|]. split; [rewrite SPa; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σa VSa). lia.
    - rewrite FRSa. lia.
    - lia.
    - lia.
    - exact HA1. }
  intros [[gb acc] rb] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta. cbn [fst snd].
  destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (((Ee0 & Hr & Hmb & Hgfb & Herb & Hrokb) & Hposb & Hlrb) & Heofb & Hacc & _).
  cbn [fst snd] in Ee0, Hr, Hmb, Hgfb, Herb, Hrokb, Hposb, Hlrb, Heofb, Hacc.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GF_DC; lia).
  rewrite gzw_wz in Ee0. subst e0.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  destruct (gfA_rel s' m2 gb Hgfb Hmb Herb) as (nxt' & inp' & outp' & start' & skip' & ni' & no' & ti' & to' & rst' &
    ao' & pad0' & pad1' & p1' & p2' & GHb & ZPb & _ & _ & _ & _ & _ & _ & Hfb & _).
  assert (INA2 : In (A, 248) (rt_live RT Σ2)) by (rewrite Hfb; inversion Hlive2; assumption).
  assert (FR2 : rw_cells bsegs m2 (usp + -192)
                  (gf_frame b0 b8 b16 b24 b32 b40 b48 (wz (A + 40)) (wz ((A + 40) ≫ 3 + SHB))
                     (wz ((A + 56) ≫ 3 + SHB)) (wz (A + 56)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m' m2 _ _ FR'). intros yq Hyq.
    apply (Labove c s s' m' m2 (wz (usp + -192)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia| apply gfA_out_errno; lia]. }
  pose proof (Lmono c s s m m' sp (wz (usp + -192)) [] ERRNO_IV Hfr' ltac:(rewrite ESP1; lia) (fun _ _ => I)) as FrP.
  pose proof (Lmono c s s' m' m2 sp (wz (usp + -192)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr FrP) Fr2) as FrT.
  pose proof (same_pos_trans g (PFetch.pf_gz g1) gb Hpos Hposb) as PosT.
  assert (FRSx : rt_frames RT Σ2 = rt_frames RT Σ) by (rewrite FRS2; exact FRSa).
  assert (SPx : rt_sp0 RT Σ2 = rt_sp0 RT Σ) by (rewrite SP2; exact SPa).
  assert (VSx : rt_vsh RT Σ2 = rt_vsh RT Σ) by (rewrite VS2; exact VSa).
  assert (CRx : rt_credit RT Σ - crF <= rt_credit RT Σ2) by lia.
  assert (LVx : (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lvF)%nat) by lia.
  pose proof (live_keep_trans _ _ _ _ _ _ _ LKa LK2) as LKx.
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SPx; exact LOW).
  split.
  - (* gz_decomp's -1 *)
    intros Erm. subst rb.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ2 _ _ cf' HC')).
    { intros ms <-. eapply gf14_dc_m1;
        first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact FR2
              | exact STK2 | exact USPH | exact LOS | exact HAlo | exact MI2 | lia ]. }
    intros c6 HA6.
    split; [| cbn [fst snd]; intros D; discriminate D].
    exact (gfA_fin Σ2 gb s' m2 (-1) F2 fc2 c6 (asta_true RT Σ2 _ _ c6 HA6) Henv2 ART2 MI2 FrT Hgfb Hmb Herb Hrokb
             PosT Hlrb (or_intror eq_refl) Hfc2 FRSx SPx VSx CRx LVx LKx).
  - (* its 0: at eof with nothing produced, so the loop test returns 0 *)
    intros Nrm. destruct Hr as [Er0|Er1]; [subst rb| exfalso; exact (Nrm Er1)].
    specialize (Heofb eq_refl).
    destruct (Herb gb eq_refl Hmb) as (_ & _ & Eainb & _).
    assert (Ehvb : x_have (g_x gb) = 0).
    { destruct Hposb as (_ & _ & _ & P4 & _). rewrite P4. exact Hhvg. }
    split; [rewrite Ehvb, Heofb, Eainb; reflexivity|].
    rewrite Ehvb in GHb.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ2 _ _ cf' HC')).
    { intros ms <-. eapply evt_cut.
      { eapply gf14_dc_go; first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact MI2 | lia ]. }
      intros ms ->.
      eapply gf14_test_ret;
        first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact FR2
              | exact STK2 | exact USPH | exact LOS | exact HAlo | exact GHb | exact ZPb | exact MI2
              | (rewrite Heofb; lia) | lia ]. }
    intros c6 HA6.
    split; [| cbn [fst snd]; intros _; exact Heofb].
    exact (gfA_fin Σ2 gb s' m2 0 F2 fc2 c6 (asta_true RT Σ2 _ _ c6 HA6) Henv2 ART2 MI2 FrT Hgfb Hmb Herb Hrokb
             PosT Hlrb (or_introl eq_refl) Hfc2 FRSx SPx VSx CRx LVx LKx).
Qed.

(** A round at LOOK from the loop head: gz_look by its contract, with what the model says of its handle; -1 is passed
    on, LOOK returns 0, and a handle now at GZIP goes to the loop test: at eof 0, else a round at GZIP. *)
Lemma gfA_look : forall n (Σa : rts RT) (PMa : Model -> Prop) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (b0 b8 b16 b24 b32 b40 b48 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    : word) (cf : config),
  fdfs_only PMa -> mat_stable PMa ->
  ASTA RT Σa PMa (eq (MS (HDR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) F (wz GF_HEAD) fc None m
                         (seg_rom bsegs))) cf ->
  gfA_inv Σa g1 s m b0 b8 b16 b24 b32 b40 b48 ->
  g_how g1 = LOOK -> PL g1 -> allp (gz_look gops gfuel g1) (fun z => PK (fst z)) -> frm0 fc ->
  rt_credit RT Σ - (crF - crL - crD) <= rt_credit RT Σa ->
  (length (rt_live RT Σa) + lvL + lvD <= length (rt_live RT Σ) + lvF)%nat ->
  implMA (gz_fetch_loop gops gfuel n g1) s gfA_QE cf.
Proof.
  intros n Σa PMa g1 s m F fc b0 b8 b16 b24 b32 b40 b48 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 cf
         Hfd Hms HA INV Ehow HPL1 HPK Hfc CRa LVa.
  destruct n as [|n]; [cbn [gz_fetch_loop]; rewrite gunr_munr; apply implMA_unr|].
  pose proof INV as (Henv & HART & Hfr & FRm & Hgz & Hm & Her1 & Hrok1 & Hpos & FRSa & SPa & VSa & LKa).
  gfA_pre.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  destruct (gfA_rel s m g1 Hgz Hm Her1) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 &
    pad1 & p1 & p2 & GH & ZP & _ & _ & _ & _ & _ & _ & Hfile & _).
  assert (Hhvg : x_have (g_x g1) = 0).
  { destruct Hpos as (_ & _ & _ & P4 & _). rewrite P4. exact Hhave. }
  assert (INA : In (A, 248) (rt_live RT Σa)) by (rewrite Hfile; inversion Hlive; assumption).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -192)) = usp + -192) by (apply unsigned_lit; ul).
  rewrite ESP1 in STK.
  apply gfA_model_look; [exact Ehow|].
  rewrite Ehow in GH.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σa PMa _ cf HA) as HAp. fold mo0 in HAp.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σa PMa mo0 _ _ cf Hms HAp).
  { intros ms <-. eapply gf14_head_look;
      first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact HART | (rewrite SPa; exact LOW) | exact INA
            | exact USPH | exact LOS | exact HAlo | exact GH | exact MI | lia ]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σa _ _ c1 HA1x) as (ms1 & -> & HA1). clear HA1x.
  (* gz_look *)
  pose proof (LKb g1 A Hhvg HPL1) as LK. unfold call_contract_A in LK. rewrite Hpcl in LK.
  (* what the model says of gz_look's 0 at LOOK: eof, or input *)
  assert (HPE : allp (gz_look gops gfuel g1)
                  (fun z => snd z = 0 -> g_how (fst z) = LOOK -> g_eof (fst z) <> 0 \/ s_ain (g_strm (fst z)) <> 0)).
  { destruct (Her1 g1 eq_refl Hm) as (_ & _ & Eain1 & _ & _ & Hsize1 & Hwant1 & _).
    exact (allp_gz_look_eof g1 Eain1 (proj1 Hwant1) Hsize1). }
  eapply implMA_mono.
  { eapply implMA_allp; [| exact HPE]. eapply implMA_allp; [| exact HPK]. eapply LK.
    - exact Henv.
    - cbv beta. split; [split; [split; [exact Hgz| reflexivity]|]; split; [exact Hm|]; split; [exact Her1| exact Hrok1]|].
      exact (gfA_eca _ _ _ _ _ _ Henv0).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMa mo0 Hfd).
    - exact (pin_mat_stable PMa mo0 Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SPa; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σa VSa). lia.
    - rewrite FRSa. lia.
    - lia.
    - lia.
    - exact HA1. }
  intros [ga ra2] s' cf' (((Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2) & PKa) & PEa). cbv beta.
  cbn [fst snd] in PKa, PEa |- *.
  destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as [[(Ee0 & Hr & Hma & Hgfa & Hera & Hroka) [Hposa Hlra]] _].
  cbn [fst snd] in Ee0, Hr, Hma, Hgfa, Hera, Hroka, Hposa, Hlra.
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GF_LK; lia).
  rewrite gzw_wz in Ee0. subst e0.
  pose proof Henv2 as (Henv2a & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
  destruct (gfA_rel s' m2 ga Hgfa Hma Hera) as (nxt' & inp' & outp' & start' & skip' & ni' & no' & ti' & to' & rst' &
    ao' & pad0' & pad1' & p1' & p2' & GHa & ZPa & _ & _ & _ & _ & _ & _ & Hfa & _).
  assert (INA2 : In (A, 248) (rt_live RT Σ2)) by (rewrite Hfa; inversion Hlive2; assumption).
  assert (FR2 : rw_cells bsegs m2 (usp + -192)
                  (gf_frame b0 b8 b16 b24 b32 b40 b48 (wz (A + 40)) (wz ((A + 40) ≫ 3 + SHB))
                     (wz ((A + 56) ≫ 3 + SHB)) (wz (A + 56)) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FRm). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -192)) ERRNO_IV yq Hfr2); [rewrite ESP1; lia| apply gfA_out_errno; lia]. }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -192)) ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) as FrT.
  pose proof (same_pos_trans g g1 ga Hpos Hposa) as PosT.
  assert (FRSx : rt_frames RT Σ2 = rt_frames RT Σ) by (rewrite FRS2; exact FRSa).
  assert (SPx : rt_sp0 RT Σ2 = rt_sp0 RT Σ) by (rewrite SP2; exact SPa).
  assert (VSx : rt_vsh RT Σ2 = rt_vsh RT Σ) by (rewrite VS2; exact VSa).
  assert (CRx : rt_credit RT Σ - crF <= rt_credit RT Σ2) by lia.
  assert (LVx : (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lvF)%nat) by lia.
  pose proof (live_keep_trans _ _ _ _ _ _ _ LKa LK2) as LKx.
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SPx; exact LOW).
  destruct (Hera ga eq_refl Hma) as (ELa & _ & Eaina & Heofa & _).
  assert (Hefr : - 2 ^ 31 <= g_eof ga < 2 ^ 31) by (destruct Heofa as [E|E]; rewrite E; lia).
  assert (Ehva : x_have (g_x ga) = 0).
  { destruct Hposa as (_ & _ & _ & P4 & _). rewrite P4. exact Hhvg. }
  split; [exact Hr|]. split; [| split].
  - (* -1 *)
    intros Erm. subst ra2.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ2 _ _ cf' HC')).
    { intros ms <-. eapply gf14_look_m1;
        first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact FR2
              | exact STK2 | exact USPH | exact LOS | exact HAlo | exact MI2 | lia ]. }
    intros c6 HA6.
    split; [| cbn [fst snd]; intros D; discriminate D].
    exact (gfA_fin Σ2 ga s' m2 (-1) F2 fc2 c6 (asta_true RT Σ2 _ _ c6 HA6) Henv2 ART2 MI2 FrT Hgfa Hma Hera Hroka
             PosT Hlra (or_intror eq_refl) Hfc2 FRSx SPx VSx CRx LVx LKx).
  - (* still LOOK: 0, at the end of the file *)
    intros E0 Eh. subst ra2.
    assert (Eofa : g_eof ga = 1).
    { destruct (PEa eq_refl Eh) as [E|E]; [| exfalso; exact (E Eaina)].
      destruct Heofa as [E'|E']; [exfalso; exact (E E')| exact E']. }
    rewrite Eh in GHa.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
              (asta_pin RT Σ2 _ _ cf' HC')).
    { intros ms <-. eapply gf14_look_0;
        first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact FR2
              | exact STK2 | exact USPH | exact LOS | exact HAlo | exact GHa | exact MI2 | lia ]. }
    intros c6 HA6.
    split; [| cbn [fst snd]; intros _; exact Eofa].
    exact (gfA_fin Σ2 ga s' m2 0 F2 fc2 c6 (asta_true RT Σ2 _ _ c6 HA6) Henv2 ART2 MI2 FrT Hgfa Hma Hera Hroka
             PosT Hlra (or_introl eq_refl) Hfc2 FRSx SPx VSx CRx LVx LKx).
  - (* a handle now at GZIP: the loop test *)
    intros E0 Eh. subst ra2.
    assert (Ehg : g_how ga = GZIP) by (destruct ELa as [E|(E & _)]; [contradiction| exact E]).
    assert (Hhw0 : g_how ga <> 0) by (rewrite Ehg; unfold GZIP; lia).
    assert (Hhwr : - 2 ^ 31 <= g_how ga < 2 ^ 31) by (rewrite Ehg; unfold GZIP; lia).
    rewrite Ehva, Eaina. rewrite Ehva in GHa.
    destruct (Z.eq_dec (g_eof ga) 0) as [Ef|Ef].
    + (* no eof yet: decompress *)
      rewrite Ef. change ((0 =? 0) && ((0 =? 0) || negb (0 =? 0))) with true. cbv beta iota.
      pose proof (DCb (or_intror (ex_intro _ ga (conj PKa (conj Eaina Ehg))))) as DC.
      pose proof GHa as GHa0. rewrite Ef in GHa0.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                (asta_pin RT Σ2 _ _ cf' HC')).
      { intros ms <-. eapply evt_cut.
        { eapply gf14_look_go;
            first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact USPH
                  | exact LOS | exact HAlo | exact GHa | exact Hhw0 | exact Hhwr | exact MI2 | lia ]. }
        intros ms (a0'' & ->).
        eapply gf14_test_loop;
          first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact FR2
                | exact STK2 | exact USPH | exact LOS | exact HAlo | exact GHa0 | exact MI2 | lia ]. }
      intros c2 HA2x.
      destruct (ASTA_unpack RT Σ2 _ _ c2 HA2x) as (ms2 & (a0''' & ->) & HA2). clear HA2x.
      assert (INV2 : gfA_inv Σ2 ga s' m2 b0 b8 b16 b24 b32 b40 b48).
      { unfold gfA_inv. split; [exact Henv2|]. split; [exact ART2|]. split; [exact FrT|]. split; [exact FR2|].
        split; [exact Hgfa|]. split; [exact Hma|]. split; [exact Hera|]. split; [exact Hroka|]. split; [exact PosT|].
        split; [exact FRSx|]. split; [exact SPx|]. split; [exact VSx| exact LKx]. }
      refine (gfA_gzip n Σ2 (pin (fun _ => True) (cfg_model cf')) ga s' m2 F2 fc2 b0 b8 b16 b24 b32 b40 b48
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c2 DC (pin_fdfs_only _ _ fdfs_only_true)
                (pin_mat_stable _ _ mat_stable_true) HA2 INV2 Ehg Hfc2 _ _); lia.
    + (* eof: 0 *)
      replace (g_eof ga =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ef).
      change ((0 =? 0) && (false || negb (0 =? 0))) with false. cbv beta iota.
      eapply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                (asta_pin RT Σ2 _ _ cf' HC')).
      { intros ms <-. eapply evt_cut.
        { eapply gf14_look_go;
            first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact USPH
                  | exact LOS | exact HAlo | exact GHa | exact Hhw0 | exact Hhwr | exact MI2 | lia ]. }
        intros ms (a0'' & ->).
        eapply gf14_test_ret;
          first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact ART2 | exact LOW2 | exact INA2 | exact FR2
                | exact STK2 | exact USPH | exact LOS | exact HAlo | exact GHa | exact ZPa | exact Ef | exact Hefr
                | exact MI2 | lia ]. }
      intros c6 HA6.
      split; [| cbn [fst snd]; intros _; destruct Heofa as [E'|E']; [exfalso; exact (Ef E')| exact E']].
      exact (gfA_fin Σ2 ga s' m2 0 F2 fc2 c6 (asta_true RT Σ2 _ _ c6 HA6) Henv2 ART2 MI2 FrT Hgfa Hma Hera Hroka
               PosT Hlra (or_introl eq_refl) Hfc2 FRSx SPx VSx CRx LVx LKx).
Qed.

(** gz_fetch from its entry. *)
Lemma gfA_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GF mE)) cf ->
  implMA (gz_fetch gops gfuel g) sE gfA_QE cf.
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA.
  gfA_pre.
  pose proof (Lmi _ _ _ _ _ _ _ HenvE0) as MI0. pose proof HcallE as (ST0 & _).
  destruct (gfA_rel sE mE g HgfE Hmode Her) as (nxt & inp & outp & start & skip & ni & no & ti & to & rst & ao & pad0 &
    pad1 & p1 & p2 & GH & ZP & _).
  destruct (Her g eq_refl Hmode) as (EL & _ & Eain & _ & _ & _ & _ & _ & Herr & _ & _ & _ & _ & _ & _ & Hag).
  assert (INA : In (A, 248) (rt_live RT Σ)) by (inversion HliveE; assumption).
  assert (Herr31 : - 2 ^ 31 <= g_err g < 2 ^ 31)
    by (unfold Z_OK, Z_MEM_ERROR, Z_DATA_ERROR, Z_BUF_ERROR in Herr; lia).
  assert (CR0 : rt_credit RT Σ - (crF - crL - crD) <= rt_credit RT Σ) by lia.
  assert (LV0 : (length (rt_live RT Σ) + lvL + lvD <= length (rt_live RT Σ) + lvF)%nat) by lia.
  assert (CR1 : rt_credit RT Σ - (crF - crD) <= rt_credit RT Σ) by lia.
  assert (LV1 : (length (rt_live RT Σ) + lvD <= length (rt_live RT Σ) + lvF)%nat) by lia.
  assert (CR2 : rt_credit RT Σ - crF <= rt_credit RT Σ) by lia.
  assert (LV2 : (length (rt_live RT Σ) <= length (rt_live RT Σ) + lvF)%nat) by lia.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  unfold gz_fetch.
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) && (g_again g =? 0)) eqn:Ent.
  - (* a serious error, no stall: -1 at once *)
    apply andb_true_iff in Ent. destruct Ent as [E1 E2]. apply negb_true_iff, orb_false_iff in E1.
    destruct E1 as [Eo Eb]. apply Z.eqb_neq in Eo, Eb. apply Z.eqb_eq in E2.
    rewrite gret_mret.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply gf14_entry_m1;
        first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact HartE | exact LOW | exact INA | exact ST0
              | exact USPH | exact LOS | exact HAlo | exact (af_client_consts RT AF Σ mE HartE) | exact GH | exact MI0
              | exact E2 | (unfold Z_BUF_ERROR in Eb; exact Eb) | (unfold Z_OK in Eo; exact Eo) | exact Herr31
              | lia ]. }
    intros c6 HA6x.
    destruct (ASTA_unpack RT Σ _ _ c6 HA6x)
      as (ms6 & (m1 & u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK1 & GH1 & MU1 &
                 WM1 & MI1) & HA6).
    clear HA6x.
    destruct (gfA_push m1 MU1 WM1 MI1) as (Henv1 & ART1 & Fr1 & Hgf1).
    split; [| cbn [fst snd]; intros D; discriminate D].
    apply (gfA_fin Σ g sE m1 (-1) F fc c6);
      [ | exact Henv1 | exact ART1 | exact MI1 | exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Fr1 (Z.le_refl _) (fun _ _ => I))
        | exact Hgf1 | exact Hmode | exact Her | exact Hrok
        | exact (same_pos_refl g) | | right; reflexivity | exact Hfc | reflexivity | reflexivity | reflexivity
        | exact CR2 | exact LV2 | apply live_keep_refl ].
    + apply (asta_mono RT Σ _ _ _ c6 (asta_true RT Σ _ _ c6 HA6)). intros ms <-. do 14 eexists.
      split; [reflexivity| exact STK1].
    + unfold look_res. cbn [fst snd]. split; [intros E; discriminate E| intros _; split; assumption].
  - (* the loop *)
    assert (Hgo : g_err g = -5 \/ g_err g = 0 \/ g_again g <> 0).
    { apply andb_false_iff in Ent. destruct Ent as [E|E].
      - apply negb_false_iff, orb_true_iff in E. destruct E as [E|E]; apply Z.eqb_eq in E;
          [right; left; exact E| left; exact E].
      - right; right. apply Z.eqb_neq in E. exact E. }
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc mo0 _ _ cf Hms HAp).
    { intros ms <-. eapply gf14_entry_go;
        first [ exact AF | exact HA0 | exact HA8 | exact HAh | exact HartE | exact LOW | exact INA | exact ST0
              | exact USPH | exact LOS | exact HAlo | exact (af_client_consts RT AF Σ mE HartE) | exact GH | exact MI0
              | exact Hgo | exact Herr31 | (rewrite Hag; lia) | lia ]. }
    intros c1 HA1x.
    destruct (ASTA_unpack RT Σ _ _ c1 HA1x)
      as (ms1 & (m1 & u0 & u1 & u2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & b0 & b8 & b16 & b24 &
                 b32 & b40 & b48 & -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1) & HA1).
    clear HA1x.
    destruct (gfA_push m1 MU1 WM1 MI1) as (Henv1 & ART1 & Fr1 & Hgf1).
    assert (INV1 : gfA_inv Σ g sE m1 b0 b8 b16 b24 b32 b40 b48).
    { unfold gfA_inv. split; [exact Henv1|]. split; [exact ART1|].
      split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Fr1 (Z.le_refl _) (fun _ _ => I))|]. split; [exact FR1|].
      split; [exact Hgf1|]. split; [exact Hmode|]. split; [exact Her|]. split; [exact Hrok|].
      split; [exact (same_pos_refl g)|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      apply live_keep_refl. }
    destruct EL as [Ehow|(Ehow & _ & _)].
    + exact (gfA_look gfuel Σ (pin PMc mo0) g sE m1 F fc b0 b8 b16 b24 b32 b40 b48
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c1 (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) HA1 INV1
               Ehow HPL LKp Hfc CR0 LV0).
    + exact (gfA_gzip gfuel Σ (pin PMc mo0) g sE m1 F fc b0 b8 b16 b24 b32 b40 b48
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c1 (DCb (or_introl Ehow)) (pin_fdfs_only PMc mo0 Hfd)
               (pin_mat_stable PMc mo0 Hms) HA1 INV1 Ehow Hfc CR1 LV1).
Qed.

End Paths.

(** zlib 1.4, the full budget: gz_look and gz_decomp by their contracts at the table's entries. *)
Theorem gz_fetch_okA :
  gz_fetch_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Proof.
  unfold gz_fetch_stmtA, gz_contract_A, call_contract_A. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  pose proof Hres as (_ & _ & _ & Hc1 & Hc2 & Hc3 & Hl3).
  eapply implMA_mono.
  { eapply (gfA_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ (cr_of FGz_look)
              (cr_of FGz_decomp) (cr_of FGz_fetch) (lv_of FGz_look) (lv_of FGz_decomp) (lv_of FGz_fetch)
              (fun _ => True) (fun _ => True));
      first [ exact (fun g1 file1 H1 _ => LOOKA g1 file1 H1)
            | exact (fun _ g1 file1 Bo E1 E2 E3 E4 => DECOMPA g1 file1 Bo false E1 E2 E3 E4)
            | exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact (conj Hc1 (conj Hc2 (conj Hc3 Hl3)))
            | exact Hf0 | exact Hmode | exact Her | exact Hrok | exact Hhave | exact HA8 | exact HAlo | exact I
            | exact (allp_any _) | exact Hfd | exact Hms | exact Hfc | exact HA ]. }
  intros r s' c' [HQ _]. exact HQ.
Qed.

(** The same, with the end-of-file fact ([gz_fetch_stmtAE]). *)
Theorem gz_fetch_okAE : gz_fetch_stmtAE.
Proof.
  unfold gz_fetch_stmtAE, call_contract_A. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  pose proof Hres as (_ & _ & _ & Hc1 & Hc2 & Hc3 & Hl3).
  eapply implMA_mono.
  { eapply (gfA_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ (cr_of FGz_look)
              (cr_of FGz_decomp) (cr_of FGz_fetch) (lv_of FGz_look) (lv_of FGz_decomp) (lv_of FGz_fetch)
              (fun _ => True) (fun _ => True));
      first [ exact (fun g1 file1 H1 _ => LOOKA g1 file1 H1)
            | exact (fun _ g1 file1 Bo E1 E2 E3 E4 => DECOMPA g1 file1 Bo false E1 E2 E3 E4)
            | exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact (conj Hc1 (conj Hc2 (conj Hc3 Hl3)))
            | exact Hf0 | exact Hmode | exact Her | exact Hrok | exact Hhave | exact HA8 | exact HAlo | exact I
            | exact (allp_any _) | exact Hfd | exact Hms | exact Hfc | exact HA ]. }
  intros r s' c' HQ.
  exact (gfA_QE_D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ (cr_of FGz_fetch) (lv_of FGz_fetch)
           r s' c' HQ).
Qed.

Hypothesis LOOK2A :
  gz_look_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of.

(** zlib 1.4, the "2A" form (budget 0): a handle at LOOK with the buffers allocated that is not a 'G' handle.  gz_look
    by its 2A contract; the model alone says its handle stays at LOOK on the empty file ([allp_gz_look] with the
    post's [gz_er]), so no round at GZIP follows and gz_decomp's contract is not used. *)
Theorem gz_fetch_ok2A :
  gz_fetch_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live
    cl_frames rd_eof RT nstep fk_of.
Proof.
  unfold gz_fetch_stmt2A, call_contract_A. intros g file Hhave Hnz Hhow Hdir.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  eapply implMA_mono.
  { eapply (gfA_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ 0 0 0 O O O
              (fun g1 : G => g_size g1 <> 0) (gfA_PK g));
      first [ exact LOOK2A
            | exact (fun H => False_ind _ (gfA_no_gzip g Hhow H))
            | exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact Hf0 | exact Hmode | exact Her | exact Hrok | exact Hhave | exact HA8 | exact HAlo | exact Hnz
            | exact (allp_gz_look g Hnz Hdir) | exact Hfd | exact Hms | exact Hfc | exact HA
            | (split; [lia| split; [lia| split; lia]]) ]. }
  intros r s' c' [HQ _]. exact HQ.
Qed.

(** The same, with the end-of-file fact ([gz_fetch_stmt2AE]). *)
Theorem gz_fetch_ok2AE : gz_fetch_stmt2AE.
Proof.
  unfold gz_fetch_stmt2AE, call_contract_A. intros g file Hhave Hnz Hhow Hdir.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & _).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  eapply implMA_mono.
  { eapply (gfA_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ 0 0 0 O O O
              (fun g1 : G => g_size g1 <> 0) (gfA_PK g));
      first [ exact LOOK2A
            | exact (fun H => False_ind _ (gfA_no_gzip g Hhow H))
            | exact Henv | exact HART | exact Hcall | exact Hceil | exact Hlo | exact Hfk | exact Hcr | exact Hlvr
            | exact Hf0 | exact Hmode | exact Her | exact Hrok | exact Hhave | exact HA8 | exact HAlo | exact Hnz
            | exact (allp_gz_look g Hnz Hdir) | exact Hfd | exact Hms | exact Hfc | exact HA
            | (split; [lia| split; [lia| split; lia]]) ]. }
  intros r s' c' HQ.
  exact (gfA_QE_D ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ 0 O r s' c' HQ).
Qed.

End Main.
