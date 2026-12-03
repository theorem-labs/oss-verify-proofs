(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGzseekB — gzseek64 and gzseek on gzio's both image (ASan + UBSan), zlib 1.4

    [gzseek64_okA : GzLibContractsB.gzseek64_stmtA] and [gzseek_okA] (one jump to gzseek64), over gzrewind's contract
    ([gzrewind_x_stmtA], a section hypothesis, as on projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzSeekP.v).

    gzseek64 (both image 0x8887c, 324 instructions): an 80-byte frame (ra, s0 .. s7; the word at sp is never written
    and s8 is never touched) is pushed first, and every path leaves through the epilogue at 0x88c2c with the result
    in a3.
    - [sk14_null]: NULL: -1.
    - [sk14_entry]: UBSan's alignment check on the handle; the mode, error and whence tests: -1, or to the range
      tests, SEEK_CUR at 0x88990 with pos0 in a2 (x.pos, plus skip while past is 0, behind UBSan's overflow check),
      SEEK_SET at 0x889a4 with 0 in a2.
    - [sk14_range]: PR #1361's test (SEEK_CUR only, pos0 > 0); before the start; pos = pos0 + offset; from a negative
      x.pos the displacement must fit (UBSan's checks on -pos0 and on the sum are closed by the tests passed): -1,
      or to the mode test at 0x889f8 with pos in s4.
    - [sk14_mode]: writing backward -1; forward to the tail at 0x88b38; reading backward (how is not COPY):
      gzrewind with the handle in s2.  [sk14_after]: gzrewind returned.
    - [sk14_tail]: reading drains what out holds (x.have, x.next, x.pos, each behind UBSan's checks); what is left of
      the way is stored as skip (1.4 stores it even when 0); pos is returned.
    - [sk14_exit]: the epilogue.
    The COPY arm (0x88a24 .. 0x88b10: lseek, an inlined gz_error) is unreachable: [er_api] has how LOOK or GZIP.
    The model pieces are [GzSeekKitB]'s ([skm_range] / [skm_wb] / [skm_wf] / [skm_rf] / [skm_rb]); gzrewind's contract
    speaks of [gzrewind (Some g)], so the theorem reaches it through [implMA_bind_ret_inv] twice. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ZBridge StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS GzSeekKitB GzPotKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA GzPotA GzSzA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Ltac kz := solve [ lia | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ].

Local Ltac at_pc p tac :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 p) _ _ _ _) => tac
  | _ => idtac
  end.

(** Print the goal with the branch facts reverted, and fail: a probe's way to see where a walk stopped. *)
Local Ltac stuck :=
  repeat match goal with K : ?T |- _ =>
    lazymatch T with
    | context [Z.modulo _ _] => revert K
    | context [bv_signed _] => revert K
    | context [Z.b2z _] => revert K
    | context [bv_lts _ _] => revert K
    end
  end;
  lazymatch goal with |- ?G => fail 9 "STUCK" G end.

Lemma wz_eqm : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 -> wz a = wz b.
Proof. intros a b E. apply bv_eq. rewrite !unsigned_lit_wrap. exact E. Qed.

Lemma sk_signed_wz : forall o, - 2 ^ 63 <= o < 2 ^ 63 -> bv_signed (wz o) = o.
Proof.
  intros o Ho. rewrite Z_to_bv_signed, bv_swrap_small; [reflexivity|].
  unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). lia.
Qed.

Lemma sk_neg_w : forall p, wz (0 + - (p mod 18446744073709551616)) = wz (- p).
Proof.
  intros p. apply wz_eqm. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma sk_sub_w : forall a b, wz (a + - (b mod 18446744073709551616)) = wz (a - b).
Proof.
  intros a b. apply wz_eqm. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma sk_zx32 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma sk_swrap : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite (Z.mod_small (x + 2 ^ 31)) by lia. lia.
Qed.

(** The branch facts in the forms lia reads: a signed word view of an in-range value, a subtraction's word. *)
Local Ltac knorm :=
  repeat match goal with
  | K : context [Z_to_bv 64 (0 + - (?b mod 18446744073709551616))] |- _ => rewrite (sk_neg_w b) in K
  | K : context [Z_to_bv 64 (?a + - (?b mod 18446744073709551616))] |- _ => rewrite (sk_sub_w a b) in K
  | K : context [bv_signed (Z_to_bv 64 ?x)] |- _ => rewrite (sk_signed_wz x) in K by kz
  end.

Definition SK : Z := 0x8883c.
Definition SK_RNG : Z := 0x88950.    (* SEEK_CUR's range tests: pos0 in a2 *)
Definition SK_RNG0 : Z := 0x88964.   (* SEEK_SET's: pos0 = 0 in a2, PR #1361's test skipped *)
Definition SK_MD : Z := 0x889b8.     (* the mode test: pos in s4, x.pos in a2 *)
Definition SK_TL : Z := 0x88af8.     (* the tail: the drain, the skip store *)
Definition SK_EX : Z := 0x88bec.     (* the epilogue: the result in a3 *)
Definition SK_RW : Z := 0x88ae8.     (* return from gzrewind *)
Definition SK_GRW : Z := 0x884a4.    (* gzrewind *)

(** gzseek64's frame from its sp (the both image): the word at 0 is never written, then s7 down to s0, then ra. *)
Definition sk_frame (s0 s1 s2 s3 s4 s5 s6 s7 : word) (j : list byte) (ra : word) : list cell :=
  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** At the epilogue with the result [v] in a3 (s8 .. s11 are never touched). *)
Definition sk_exit_st (usp : Z) (gp tp : word) (v : Z) (s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms => exists (ra' t0 t1 t2 x0 x1 a0 a1 a2 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 t3 t4 t5 t6 : word),
    ms = MS (mkR ra' (wz (usp + -80)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 (wz v) a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11
                 t3 t4 t5 t6) F (wz SK_EX) fc None m (seg_rom bsegs).

(** The epilogue: a0 := a3; ra, s0 .. s7 back; the frame popped; the return. *)
Lemma sk14_exit : forall (usp lo v : Z) (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 gp tp s8 s9 s10 s11 : word) (j : list byte)
    F fc (m : mem) ms,
  sk_exit_st usp gp tp v s8 s9 s10 s11 F fc m ms ->
  rw_cells bsegs m (usp + -80) (sk_frame cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 j cra) ->
  stk bsegs m lo (usp + -80) -> lo <= usp - 80 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR cra (wz usp) gp tp t0' t1' t2' cs0 cs1 (wz v) a1' a2' a3' a4' a5' a6' a7' cs2 cs3 cs4 cs5 cs6 cs7 s8
                    s9 s10 s11 t3' t4' t5' t6') F (ret_pc cra) fc None m (seg_rom bsegs)
      /\ stk bsegs m lo usp) ms.
Proof.
  intros until ms.
  intros (ra' & t0 & t1 & t2 & x0 & x1 & a0 & a1 & a2 & a4 & a5 & a6 & a7 & x2 & x3 & x4 & x5 & x6 & x7 & t3 & t4 &
          t5 & t6 & ->) FR ST LO SPH LOS MI.
  unfold SK_EX, sk_frame in *.
  do 12 zstep. release_frame FR ST usp.
  apply evt_done. do 14 eexists.
  split; [first [reflexivity | lazymatch goal with |- ?G => fail 2 "RETGOAL" G end]| exact ST].
Qed.

(** NULL: the frame, then -1. *)
Lemma sk14_null : forall (usp lo : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 80 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (j : list byte),
      sk_exit_st usp gp tp (-1) s8 s9 s10 s11 F fc m' ms'
      /\ rw_cells bsegs m' (usp + -80) (sk_frame s0 s1 s2 s3 s4 s5 s6 s7 j ra)
      /\ stk bsegs m' lo (usp + -80)
      /\ munch [(usp - 80, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc SK m).
Proof.
  intros until m. intros ST LO SPH LOS MI.
  unfold entry_st, SK in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 80, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 lstep.
  zstep. zstep. first [if_lit | br K0].
  apply evt_done. do 2 eexists.
  split; [unfold sk_exit_st, SK_EX; do 23 eexists; reflexivity|].
  split; [unfold sk_frame; exact FR|]. split; [exact ST|].
  split; [first [exact MU | replace (usp - 80) with (usp + -80) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

Section Walks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (mode fd path size want inp outp direct how start eof past level strategy reset seek er msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation shd hv nx ps sk :=
  (gz_head hv nx ps mode fd path size want inp outp direct how start eof past level strategy reset sk seek er msg
           pad0 pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** The entry for a handle (the both image): the frame; NULL; UBSan's alignment check on the handle; the mode, the
    error and whence tests; SEEK_CUR's base (x.pos, plus skip while past is 0, behind UBSan's overflow check).  Either
    -1, or at the range tests: SEEK_CUR at [SK_RNG] with pos0 in a2, SEEK_SET at [SK_RNG0] with 0 in a2. *)
Lemma sk14_entry : forall (Σ : rts RT) (usp lo hv nx ps sk off whence : Z)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 80 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (shd hv nx ps sk) ->
  - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= er < 2 ^ 31 -> - 2 ^ 31 <= past < 2 ^ 31 ->
  - 2 ^ 31 <= whence < 2 ^ 31 -> - 2 ^ 63 <= ps < 2 ^ 63 -> 0 <= sk < 2 ^ 63 -> ps + sk < 2 ^ 63 ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (j : list byte),
      rw_cells bsegs m' (usp + -80) (sk_frame s0 s1 s2 s3 s4 s5 s6 s7 j ra)
      /\ stk bsegs m' lo (usp + -80) /\ rw_cells bsegs m' A (shd hv nx ps sk)
      /\ munch [(usp - 80, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ ((((mode <> 7247 /\ mode <> 31153) \/ (er <> 0 /\ er <> -5) \/ (whence <> 0 /\ whence <> 1))
           /\ sk_exit_st usp gp tp (-1) s8 s9 s10 s11 F fc m' ms')
          \/ ((mode = 7247 \/ mode = 31153) /\ (er = 0 \/ er = -5) /\ (whence = 0 \/ whence = 1)
              /\ exists (pc : Z) (a2' a3' a4' a5' a6' : word),
                 ms' = MS (mkR ra (wz (usp + -80)) gp tp t0 t1 t2 s0 (wz (A + 24)) (wz A) (wz off) a2' a3' a4'
                               (wz mode) a6' a7 s2 (wz SHB) s4 a5' s6 (wz ((A + 24) ≫ 3 + SHB)) s8 s9 s10 s11
                               t3 t4 t5 t6)
                          F (wz pc) fc None m' (seg_rom bsegs)
                 /\ (pc = SK_RNG \/ (pc = SK_RNG0 /\ whence = 0))
                 /\ a2' = wz (if whence =? 0 then 0 else ps + (if past =? 0 then sk else 0)))))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) (wz off) (wz whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc SK m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH Hmd Her Hpst Hwh Hps Hsk Hpsk MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, SK, SK_RNG, SK_RNG0, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold gz_head in GH.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 80, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 80, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 80%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 10 lstep.
  (* li a3,-1; beqz a0: a handle; UBSan's alignment check on it *)
  zstep. zstep. br K0.
  zstep. zstep. ubr KA.
  (* the shadow base; the check on mode passes; the mode *)
  do 8 zstep. first [if_lit | br K1].
  zstep. try rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  all: at_pc constr:(0x888a4) ltac:(zstep; zstep; zstep; brf K3).
  (* the check on err passes; err *)
  all: at_pc constr:(0x888b0)
         ltac:(do 5 zstep; first [if_lit | br K4]; zstep; try rewrite sx32_wz by lia; zstep; brf K5).
  all: at_pc constr:(0x888cc) ltac:(zstep; zstep; brf K6).
  (* whence *)
  all: at_pc constr:(0x888d4) ltac:(zstep; brf K7).
  all: at_pc constr:(0x888d8) ltac:(zstep; zstep; brf K8).
  (* SEEK_CUR: the checks on x.pos and past pass; x.pos, past *)
  all: at_pc constr:(0x888e0)
         ltac:(do 5 zstep; first [if_lit | br K9]; do 6 zstep; first [if_lit | br K10];
               zstep; try rewrite sx32_wz by lia; zstep; brf K11).
  (* past <> 0: pos0 = x.pos, UBSan's check of x.pos + 0 *)
  all: at_pc constr:(0x88914) ltac:(do 4 zstep; ubr K12).
  (* past = 0: the check on skip passes; pos0 = x.pos + skip, UBSan's overflow check *)
  all: at_pc constr:(0x88928) ltac:(do 5 zstep; first [if_lit | br K13]; do 5 zstep; ubr K14).
  all: apply evt_done; do 2 eexists.
  all: split; [unfold sk_frame; exact FR|]; split; [exact ST|]; split; [unfold gz_head; exact GH|].
  all: split; [first [exact MU | replace (usp - 80) with (usp + -80) by lia; exact MU]|]; split; [exact WM|].
  all: split; [exact MI|].
  all: first
         [ (left; split;
            [ solve [ (left; split; kz) | (right; left; split; kz) | (right; right; split; kz) ]
            | unfold sk_exit_st, SK_EX; do 23 eexists; reflexivity ])
         | (right; split; [solve [ (left; kz) | (right; kz) ]|]; split; [solve [ (left; kz) | (right; kz) ]|];
            split; [solve [ (left; kz) | (right; kz) ]|]; do 6 eexists;
            split; [first [ reflexivity | stuck ]|];
            split; [unfold SK_RNG, SK_RNG0; first [ (left; reflexivity) | (right; split; [reflexivity| kz]) ]|];
            first [ (assert (Ew : whence = 0) by kz; rewrite Ew; reflexivity)
                  | (assert (Ew : whence = 1) by kz; rewrite Ew; change (1 =? 0) with false; cbv iota;
                     first [ (assert (Ep : past = 0) by kz; rewrite Ep; change (0 =? 0) with true; cbv iota;
                              first [ reflexivity | (f_equal; lia) | (apply wz_eqm; kz) ])
                           | (replace (past =? 0) with false by (symmetry; apply Z.eqb_neq; kz); cbv iota;
                              first [ reflexivity | (f_equal; lia) | (apply wz_eqm; kz) ]) ])
                  | stuck ])
         | stuck ].
Qed.

(** The range tests (the both image's branch forms): from SEEK_CUR's [SK_RNG] (PR #1361's test, run only for
    pos0 > 0), or SEEK_SET's [SK_RNG0] (pos0 = 0); before the start (UBSan: -pos0 must not overflow); pos =
    pos0 + offset (UBSan: no overflow, by the tests passed); from a negative x.pos the displacement must fit.  -1,
    or to the mode test with pos in s4 and x.pos in a2. *)
Lemma sk14_range : forall (Σ : rts RT) (usp hv nx ps sk off p0 pc : Z)
    (ra gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) -> rw_cells bsegs m A (shd hv nx ps sk) ->
  - 2 ^ 63 < p0 < 2 ^ 63 -> - 2 ^ 63 <= off < 2 ^ 63 -> - 2 ^ 63 <= ps < 2 ^ 63 -> mem_inv bsegs m ->
  (pc = SK_RNG \/ (pc = SK_RNG0 /\ p0 = 0)) ->
  evt bsegs (fun ms' =>
      (((0 < p0 /\ 9223372036854775807 - p0 < off) \/ off < - p0
        \/ (ps < 0 /\ 9223372036854775807 + ps < p0 + off))
       /\ sk_exit_st usp gp tp (-1) s8 s9 s10 s11 F fc m ms')
      \/ (~ (0 < p0 /\ 9223372036854775807 - p0 < off) /\ - p0 <= off
          /\ ~ (ps < 0 /\ 9223372036854775807 + ps < p0 + off)
          /\ exists a1' a4' a6' : word,
             ms' = MS (mkR ra (wz (usp + -80)) gp tp t0 t1 t2 (wz (A + 16)) (wz (A + 24)) (wz A) a1' (wz ps) (wz (-1)) a4'
                           (wz mode) a6' a7 s2 (wz SHB) (wz (p0 + off)) a5 (wz ((A + 16) ≫ 3 + SHB))
                           (wz ((A + 24) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
                      F (wz SK_MD) fc None m (seg_rom bsegs)))
    (MS (mkR ra (wz (usp + -80)) gp tp t0 t1 t2 s0 (wz (A + 24)) (wz A) (wz off) (wz p0) a3 a4 (wz mode) a6 a7 s2
             (wz SHB) s4 a5 s6 (wz ((A + 24) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hp0 Hoff Hps MI Hpc.
  unfold SK_RNG, SK_RNG0, SK_MD in *. unfold gz_head in GH.
  destruct Hpc as [-> | [-> ->]].
  all: at_pc constr:(0x88950) ltac:(zstep; brf Ka).
  all: at_pc constr:(0x88954) ltac:(do 4 zstep; brf Kb).
  all: at_pc constr:(0x88964) ltac:(do 4 zstep; ubr Kc; do 2 zstep; brf Kd).
  all: at_pc constr:(0x8897c)
         ltac:(knorm; do 4 zstep; ubr Ke; do 5 zstep; first [if_lit | br Kf]; do 3 zstep; brf Kg).
  all: at_pc constr:(0x889ac) ltac:(do 3 zstep; brf Kh).
  all: at_pc constr:(0x88c1c) ltac:(stuck).
  all: apply evt_done.
  all: knorm.
  all: first
         [ (left; split;
            [ solve [ (left; split; kz) | (right; left; kz) | (right; right; split; kz) ]
            | unfold sk_exit_st, SK_EX; do 23 eexists; reflexivity ])
         | (right; split; [intros [X Y]; kz|]; split; [kz|]; split; [intros [X Y]; kz|];
            do 3 eexists; first [reflexivity | stuck])
         | stuck ].
Qed.

(** At the tail ([SK_TL], 0x88b38) with the target [pn] in s4: the handle in a0; x.pos's and mode's addresses in
    s0 / s1 and their shadow addresses in s6 / s7; the shadow base in s3 (s2 is the entry's, or the handle after
    gzrewind; s5 the alignment test's result). *)
Definition sk_tail_st (usp : Z) (gp tp : word) (pn : Z) (s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms => exists (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x2 x5 t3 t4 t5 t6 : word),
    ms = MS (mkR ra' (wz (usp + -80)) gp tp t0 t1 t2 (wz (A + 16)) (wz (A + 24)) (wz A) a1 a2 a3 a4 a5 a6 a7 x2 (wz SHB)
                 (wz pn) x5 (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 24) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz SK_TL) fc None m (seg_rom bsegs).

(** The mode test with the target [pn] in s4 and x.pos in a2: writing backward is -1; forward goes to the tail;
    reading backward (how is not COPY) calls gzrewind with the handle kept in s2. *)
Lemma sk14_mode : forall (Σ : rts RT) (usp hv nx ps sk pn : Z)
    (ra gp tp t0 t1 t2 a1 a4 a6 a7 s2 x5 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) -> rw_cells bsegs m A (shd hv nx ps sk) ->
  (mode = 7247 \/ mode = 31153) -> (mode = 7247 -> how <> 1) -> (mode = 7247 -> - 2 ^ 31 <= how < 2 ^ 31) ->
  - 2 ^ 63 <= pn < 2 ^ 63 -> - 2 ^ 63 <= ps < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      (mode = 31153 /\ pn < ps /\ sk_exit_st usp gp tp (-1) s8 s9 s10 s11 F fc m ms')
      \/ (ps <= pn /\ sk_tail_st usp gp tp pn s8 s9 s10 s11 F fc m ms')
      \/ (mode = 7247 /\ pn < ps
          /\ exists a1' a3' : word,
             ms' = MS (mkR (wz SK_RW) (wz (usp + -80)) gp tp t0 t1 t2 (wz (A + 16)) (wz (A + 24)) (wz A) a1' (wz ps)
                           a3' a4 (wz mode) a6 a7 (wz A) (wz SHB) (wz pn) x5 (wz ((A + 16) ≫ 3 + SHB))
                           (wz ((A + 24) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
                      F (wz SK_GRW) fc None m (seg_rom bsegs)))
    (MS (mkR ra (wz (usp + -80)) gp tp t0 t1 t2 (wz (A + 16)) (wz (A + 24)) (wz A) a1 (wz ps) (wz (-1)) a4 (wz mode) a6 a7
             s2 (wz SHB) (wz pn) x5 (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 24) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz SK_MD) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hmode Hhow Hhw Hpn Hps MI.
  unfold SK_MD, SK_TL, SK_RW, SK_GRW in *. unfold gz_head in GH.
  (* bne mode, GZ_READ *)
  zstep. zstep. zstep. brf Ka.
  (* writing: forward to the tail, backward -1 *)
  all: at_pc constr:(0x88ad4) ltac:(zstep; brf Kb).
  all: at_pc constr:(0x88ad8) ltac:(idtac; zstep).
  (* reading: the check on how passes; how is not COPY *)
  all: at_pc constr:(0x889c4)
         ltac:(assert (Em : mode = 7247) by kz; pose proof (Hhow Em) as Hh1; pose proof (Hhw Em) as Hh2;
               do 5 zstep; first [if_lit | br Kc]; zstep; try rewrite sx32_wz by lia; zstep; zstep; brf Kd).
  all: at_pc constr:(0x889e4) ltac:(idtac; exfalso; kz).
  (* forward to the tail; backward: gzrewind(state), the handle in s2 *)
  all: at_pc constr:(0x88adc) ltac:(zstep; brf Ke).
  all: at_pc constr:(0x88ae0) ltac:(zstep; zstep).
  all: apply evt_done.
  all: knorm.
  all: first
         [ (left; split; [kz|]; split; [lia|]; unfold sk_exit_st, SK_EX; do 23 eexists; reflexivity)
         | (right; left; split; [lia|]; unfold sk_tail_st, SK_TL; do 17 eexists; reflexivity)
         | (right; right; split; [kz|]; split; [lia|]; do 2 eexists; reflexivity)
         | stuck ].
Qed.

(** gzrewind returned [rr]: -1 is passed on; else to the tail. *)
Lemma sk14_after : forall (usp pn rr : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x5 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  - 2 ^ 63 <= rr < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      (rr = -1 /\ sk_exit_st usp gp tp (-1) s8 s9 s10 s11 F fc m ms')
      \/ (rr <> -1 /\ sk_tail_st usp gp tp pn s8 s9 s10 s11 F fc m ms'))
    (MS (mkR (wz SK_RW) (wz (usp + -80)) gp tp t0 t1 t2 (wz (A + 16)) (wz (A + 24)) (wz rr) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz SHB) (wz pn) x5 (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 24) ≫ 3 + SHB)) s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz SK_RW) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hrr MI.
  unfold SK_RW, SK_TL in *.
  (* li a3,-1; mv a1,a0; mv a0,s2; beq a1,a3 *)
  zstep. zstep. zstep. zstep. brf Ka.
  all: apply evt_done.
  all: first
         [ (left; split; [kz|]; unfold sk_exit_st, SK_EX; do 23 eexists; reflexivity)
         | (right; split; [kz|]; unfold sk_tail_st, SK_TL; do 17 eexists; reflexivity)
         | stuck ].
Qed.

(** Two cell lists that differ only in the terms under their words: word by word, modulo 2^64. *)
Local Ltac cells_eq :=
  lazymatch goal with
  | |- (_ :: _) = (_ :: _) =>
      apply f_equal2;
      [ first [ reflexivity | (apply f_equal; first [ reflexivity | (apply wz_eqm; kz) ]) ] | cells_eq ]
  | |- _ => reflexivity
  end.

(** A signed-overflow check's trap case [K] ([slt] / [slti] flags compared): the mods folded, the comparisons split,
    the sign flips undone on in-range values, then the ranges. *)
Local Ltac sk_ovf_close K E :=
  exfalso; knorm;
  rewrite ?E in K; rewrite ?Zplus_mod_idemp_l, ?Zplus_mod_idemp_r in K;
  revert K; repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end; intros K;
  cbn [Z.b2z] in K;
  repeat match goal with
         | H : context [Z.lxor (?v mod 18446744073709551616) 9223372036854775808] |- _ =>
             rewrite (slt_sign v) in H by kz
         end;
  repeat match goal with
         | H : context [Z.lxor ?v 9223372036854775808] |- _ => rewrite (slt_sign_nn v) in H by kz
         end;
  first [ kz | stuck ].

(** The drain's pointer checks on x.next + n (the trap's case [K]): n is left (< x.have) or x.have, so it is 0 when
    out is empty, and x.next is a live pointer below 2^63 (from [Hnx]) when it is not. *)
Local Ltac sk_ptr_close K Hnx hv pn ps :=
  exfalso;
  let Em := fresh "Em" in
  assert (Em : mode = 7247) by kz;
  let Hn := fresh "Hn" in
  pose proof (Hnx Em) as Hn;
  knorm;
  let Eo := fresh "Eo" in
  assert (Eo : (pn + - (ps mod 18446744073709551616)) mod 18446744073709551616 = pn - ps) by kz;
  rewrite ?Eo in *;
  (* x.next's two flags (not NULL; not NULL after the step), xor-ed: split, then computed *)
  try (lazymatch type of K with
       | context [Z.lxor (Z.b2z _) (Z.b2z _)] =>
           revert K; repeat match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end;
           intros K; cbn [Z.b2z] in K; rewrite ?lxor_00, ?lxor_01, ?lxor_10, ?lxor_11 in K
       end);
  first
    [ (let Hv := fresh "Hv" in assert (Hv : 0 < hv) by kz; specialize (Hn Hv); kz)
    | (let Hv := fresh "Hv" in assert (Hv : hv = 0) by kz; subst hv; kz)
    | stuck ].

(** The tail from x.pos = [ps] with the target [pn] ahead (the both image): reading drains out (x.have, x.next,
    x.pos), each step behind UBSan's checks (x.next + n: no pointer wrap, and not NULL once moved, from
    [0 < nx < 2^63] while out holds bytes); what is left of the way is stored as skip; [pn] is returned. *)
Lemma sk14_tail : forall (Σ : rts RT) (usp lo hv nx ps sk pn : Z) (gp tp s8 s9 s10 s11 : word) F fc (m : mem) ms,
  sk_tail_st usp gp tp pn s8 s9 s10 s11 F fc m ms ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) -> A + 248 <= lo ->
  rw_cells bsegs m A (shd hv nx ps sk) ->
  - 2 ^ 31 <= mode < 2 ^ 31 -> 0 <= hv < 2 ^ 31 -> - 2 ^ 63 <= ps < 2 ^ 63 ->
  0 <= pn - ps < 2 ^ 63 -> - 2 ^ 63 <= pn < 2 ^ 63 -> (mode = 7247 -> 0 < hv -> 0 < nx < 2 ^ 63) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem),
      sk_exit_st usp gp tp pn s8 s9 s10 s11 F fc m' ms'
      /\ munch [(A, A + 120)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ ((mode <> 7247 /\ rw_cells bsegs m' A (shd hv nx ps (pn - ps)))
          \/ (mode = 7247
              /\ rw_cells bsegs m' A
                   (shd (hv - (if hv >? pn - ps then pn - ps else hv)) (nx + (if hv >? pn - ps then pn - ps else hv))
                        (ps + (if hv >? pn - ps then pn - ps else hv))
                        (pn - ps - (if hv >? pn - ps then pn - ps else hv)))))) ms.
Proof.
  intros until ms.
  intros (ra' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x2 & x5 & t3 & t4 & t5 & t6 & ->)
         HA LOW IN HAlo GH Hmd Hhv Hps Ho Hpn Hnx MI.
  unfold SK_TL in *. unfold gz_head in GH.
  assert (Eo : (pn + - (ps mod 18446744073709551616)) mod 18446744073709551616 = pn - ps) by kz.
  pose proof (munch_refl [(A, A + 120)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 120)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248;
        split; [exact IN| lia]).
  (* the check on x.pos passes; x.pos; left = pos - x.pos (UBSan: no overflow) *)
  zstep. zstep. first [if_lit | br Ka].
  do 5 zstep. ubr Kb.
  (* the check on mode passes; mode *)
  zstep. zstep. first [if_lit | br Kc].
  zstep. try rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf Kd.
  (* reading: the check on x.have passes; n = min(left, x.have) *)
  all: at_pc constr:(0x88b2c)
         ltac:(do 4 zstep; first [if_lit | br Ke]; zstep; try rewrite sk_zx32 by lia; zstep; zstep; brf Kf).
  all: at_pc constr:(0x88b48) ltac:(idtac; zstep).
  (* x.have -= n; x.next += n (UBSan's pointer checks); x.pos += n; left -= n (each store behind its check) *)
  all: at_pc constr:(0x88b4c)
         ltac:(zstep; zstep; first [if_lit | br Kg];
               zstep; zstep; ls;
               do 4 zstep; first [if_lit | br Kh];
               do 5 zstep; brf Ki; at_pc constr:(0x88c1c) ltac:(sk_ptr_close Ki Hnx hv pn ps);
               do 4 zstep; brf Kj; at_pc constr:(0x88c1c) ltac:(sk_ptr_close Kj Hnx hv pn ps);
               zstep; zstep; first [if_lit | br Kk];
               do 3 zstep; ls; zstep; brf Kl; at_pc constr:(0x88c1c) ltac:(sk_ovf_close Kl Eo);
               zstep; zstep; first [if_lit | br Km];
               do 3 zstep; ls; zstep; brf Kn; at_pc constr:(0x88c1c) ltac:(sk_ovf_close Kn Eo);
               zstep).
  (* skip = left; the result is pos *)
  all: at_pc constr:(0x88bd0) ltac:(do 5 zstep; first [if_lit | br Ko]; ls; zstep).
  all: at_pc constr:(0x88c1c) ltac:(stuck).
  all: apply evt_done; eexists.
  all: split; [unfold sk_exit_st, SK_EX; do 23 eexists; first [reflexivity | stuck]|].
  all: split; [exact MU|]; split; [exact WM|]; split; [exact MI|].
  all: rewrite ?sk_sub_w in GH.
  (* writing *)
  all: try (solve [left; split; [kz|]; unfold gz_head; exact GH]).
  (* reading: the cells in the model's terms *)
  all: knorm.
  all: rewrite ?Eo in GH.
  all: destruct (Z.gtb_spec hv (pn - ps)) as [G|G]; try (exfalso; lia).
  all: try (rewrite sk_swrap in GH by kz).
  all: right; split; [kz|]; unfold gz_head.
  all: lazymatch type of GH with
       | rw_cells _ _ _ ?L1 =>
           lazymatch goal with
           | |- rw_cells _ _ _ ?L2 => replace L2 with L1; [exact GH|]
           end
       end.
  all: first [ cells_eq | stuck ].
Qed.

End Walks.

(** The range tests as the model writes them. *)
Lemma sk_b1 : forall p o, ((0 <? p) && (o >? GZ_OFF_MAX - p)) = true <-> (0 < p /\ 9223372036854775807 - p < o).
Proof. intros p o. unfold GZ_OFF_MAX. rewrite andb_true_iff, Z.ltb_lt, Z.gtb_lt. intuition lia. Qed.

Lemma sk_b2 : forall p o, (o <? - p) = true <-> o < - p.
Proof. intros p o. apply Z.ltb_lt. Qed.

Lemma sk_b3 : forall x p o, ((x <? 0) && (GZ_OFF_MAX + x <? p + o)) = true <-> (x < 0 /\ 9223372036854775807 + x < p + o).
Proof. intros x p o. unfold GZ_OFF_MAX. rewrite andb_true_iff, !Z.ltb_lt. intuition lia. Qed.

Lemma sk_bfalse : forall (b : bool) (P : Prop), (b = true <-> P) -> ~ P -> b = false.
Proof. intros b P H N. destruct b; [exfalso; apply N; apply H; reflexivity| reflexivity]. Qed.

Section Gzseek.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGzseek64 = 0x8883c.
Hypothesis Hpcr : pc_of FGzrewind = 0x884a4.
Hypothesis Hstk_rw : 96 + stack_of FGzrewind <= stack_of FGzseek64.
Hypothesis Hstk_rt : 96 + RT_STACK <= stack_of FGzseek64.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hcr0 : 0 <= cr_of FGzseek64.
Hypothesis Hfk_rw : (fk_of FGzrewind <= fk_of FGzseek64)%nat.
Hypothesis Hcr_rw : cr_of FGzrewind <= cr_of FGzseek64.
Hypothesis Hlv_rw : (lv_of FGzrewind <= lv_of FGzseek64)%nat.
(** The credit constants: the charge is gzrewind's, the handle's potential and [C + K] a new pending zero. *)
Variables (crC crK : Z) (crphi : DS -> Z).
Hypothesis HCK : 0 <= crC + crK.
Hypothesis Hcr0rw : 0 <= cr_of FGzrewind.
Hypothesis Hrw : gzrewind_x_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                   cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation atf := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzseek64's post at runtime state [Σ']. *)
Definition sk_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file off : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               c s m lo ERRNO_IV [] (fun r => owned (fst r))
               (fun r s' m' a0' => res_api f (Z.max off 0) file r s' m' a0' /\ errno_cellA m') r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The epilogue from the exit state, at runtime state [Σ'] from memory [m2], whose frame cells are the entry's. *)
Lemma skA_exit : forall (f : option G) (file off v : Z) (r : option G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (j : list byte) (F : bvmap 5 word) (fc : bv 32) ms,
  sk_exit_st (bv_unsigned sp) gp tp v s8 s9 s10 s11 F fc m2 ms ->
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst r)) (wz (bv_unsigned sp + -80)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst r)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst r)))%nat ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells bsegs m2 (bv_unsigned sp + -80) (sk_frame s0 s1 s2 s3 s4 s5 s6 s7 j ra) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -80) ->
  res_api f (Z.max off 0) file r s2' m2 (wz v) -> errno_cellA m2 ->
  frm0 fc -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo ->
  evt bsegs (sk_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file off r s2') ms.
Proof.
  intros f file off v r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo j F fc ms
         Hex Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART Hmi Hstk HR Hec Hfc Hlo SPH LOS.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (Hs80 : bv_unsigned (wz (usp + -80)) = usp + -80) by (apply unsigned_lit; ul).
  eapply evt_cut.
  { eapply (sk14_exit usp lo v ra s0 s1 s2 s3 s4 s5 s6 s7 gp tp s8 s9 s10 s11 j F fc m2 ms Hex FR Hstk);
      first [ exact Hmi | exact SPH | exact LOS | lia ]. }
  intros ms' (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK6).
  destruct (stk_split bsegs m2 lo (usp + -80) usp STK6 ltac:(lia)) as [_ STKf].
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Henv2 Henv0); [rewrite Hs80; lia| rewrite Hs80; exact STKf]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|]. split; [apply keeps_nil| exact (conj HR Hec)].
  - cbn [ms_mem]. split; [exact HART|]. split; [exact Hmi| exact STK6].
Qed.

(** After the frame's own stores (below the entry's sp): the world at the lower sp. *)
Lemma skA_push : forall (f : option G) (Σ : rts RT) (c : Cl) (s : St) (m m1 : mem) (sp tp : word) (lo : Z),
  env c s m (owned f) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - stack_of FGzseek64 -> errno_cellA m ->
  munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  env c s m1 (owned f) (wz (bv_unsigned sp + -80)) tp lo /\ frame c s s m m1 sp ERRNO_IV /\ ART RT Σ m1
  /\ errno_cellA m1 /\ keeps bsegs (fp_of addr (owned f)) m m1.
Proof.
  intros f Σ c s m m1 sp tp lo Henv HART Hcall Hlo Hec MU1 WM1 MI1.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof Hcall as (Hst & LOW & Hrt & USPH & USP16).
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  set (usp := bv_unsigned sp) in *.
  assert (Hs80 : bv_unsigned (wz (usp + -80)) = usp + -80) by (apply unsigned_lit; ul).
  assert (LO80 : lo <= usp - 80) by ul.
  split.
  { apply (Lpush c s m m1 (owned f) sp (wz (usp + -80)) tp lo Henv); [rewrite Hs80; lia| | exact WM1| exact MI1].
    eapply munch_weaken; [| exact MU1]. intros xq Hxq. cbn [outside] in Hxq |- *. destruct Hxq as [Hxq _].
    split; [| exact I]. lia. }
  split.
  { exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV
             (Lloc c s m m1 sp [] (usp - 80) MU1 WM1 ltac:(do 3 eexists; split; [exact Henv| lia]))
             (Z.le_refl _) (fun _ _ => I)). }
  split.
  { apply (ART_of_munch RT AF Σ m m1 _ lo HART LOW MU1 WM1).
    apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. left. ul. }
  split.
  { apply (errno_munch m m1 _ Hec MU1 WM1). cbn [disjoint_from]. split; [unfold TP_A; ul| exact I]. }
  apply (disj_all_keeps bsegs _ _ m m1 MU1 WM1). unfold disj_all. refine (Forall_impl _ _ Hssep).
  intros [xa ya] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I].
Qed.

(** Inside gzseek64's frame at runtime state [Σ'] and memory [m1], the handle [gc] at its address in state [st]. *)
Definition sk_in (Σ' : rts RT) (c : Cl) (s st : St) (m m1 : mem) (sp tp : word) (lo : Z) (gc : G)
    (s0 s1 s2 s3 s4 s5 s6 s7 : word) (j : list byte) (ra : word) : Prop :=
  env c st m1 (owned (Some gc)) (wz (bv_unsigned sp + -80)) tp lo /\ frame c s st m m1 sp ERRNO_IV
  /\ mem_inv bsegs m1 /\ ART RT Σ' m1 /\ stk bsegs m1 lo (bv_unsigned sp + -80)
  /\ rw_cells bsegs m1 (bv_unsigned sp + -80) (sk_frame s0 s1 s2 s3 s4 s5 s6 s7 j ra)
  /\ gzf st m1 (addr (g_self gc)) (Some gc) /\ errno_cellA m1.

(** The handle's block and the stack at a call of gzseek64. *)
Lemma skA_facts : forall (g : G) (Σ : rts RT) (c : Cl) (s : St) (m : mem) (sp tp : word) (lo : Z),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> lo <= bv_unsigned sp - stack_of FGzseek64 ->
  0 < addr (g_self g) /\ addr (g_self g) mod 8 = 0 /\ addr (g_self g) + 248 < 2 ^ 47 /\ 0x7fff7f800000 <= lo
  /\ lo <= bv_unsigned sp - 80 /\ bv_unsigned sp + 16 <= USTACK_TOP /\ rt_sp0 RT Σ - STACK_WIN <= lo
  /\ addr (g_self g) + 248 <= lo /\ In (addr (g_self g), 248) (rt_live RT Σ) /\ stk bsegs m lo (bv_unsigned sp).
Proof.
  intros g Σ c s m sp tp lo (Henv & Htp & Hlive & Hcl & Hcf & Hbd) HART Hcall Hlo.
  pose proof Hcall as (Hst & LOW & Hrt & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  assert (Hin : In (addr (g_self g), 248) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART Hin) as (Hp0 & Hpe & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  split; [exact Hp0|]. split; [exact HA8|]. split; [ul|]. split; [ul|]. split; [ul|]. split; [exact USPH|].
  split; [exact LOW|]. split; [lia|]. split; [exact Hin| exact Hst].
Qed.

(** The handle's cells as the walks take them (past and skip are the model's in both modes; how when reading). *)
Lemma skA_head : forall (st : St) (m1 : mem) (gc : G), gzf st m1 (addr (g_self gc)) (Some gc) ->
  exists nxt inp outp start ni no ti to how eof rst ao pad0 pad1 p1 p2,
    rw_cells bsegs m1 (addr (g_self gc))
      (gz_head (x_have (g_x gc)) nxt (x_pos (g_x gc)) (g_mode gc) (g_fd gc) (addr (fst (g_path gc))) (g_size gc)
               (g_want gc) inp outp (g_direct gc) how start eof (g_past gc) (g_level gc) (g_strategy gc) rst
               (g_skip gc) (g_seek gc) (g_err gc) (msg_addr addr gc) (pad0_14 gc pad0) pad1)
    /\ rw_cells bsegs m1 (addr (g_self gc) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm gc)) ti no ao to p1 p2)
    /\ gz_fields addr gc inp outp nxt start (g_skip gc) ni no how eof (g_past gc) rst ao
    /\ gz_mem bsegs addr dblocks iblocks m1 gc inp outp ni
    /\ gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m1 (addr (g_self gc) + GZ_OFF_STRM) gc ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks gc)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks gc)
    /\ gz_ok gc /\ (g_mode gc = GZ_READ -> how = g_how gc).
Proof.
  intros st m1 gc [[_ Hrel] Hok]. destruct (Hok gc eq_refl) as (Hgok & _ & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  assert (Epast : past = g_past gc) by (eapply gz_fields_past; exact Hf).
  assert (Eskip : skip = g_skip gc) by (destruct Hf as (_ & _ & _ & _ & _ & E & _); exact E).
  subst past skip.
  exists nxt, inp, outp, start, ni, no, ti, to, how, eof, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hgok|].
  intros Hm. destruct Hf as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hm) as (_ & Ehw & _). exact Ehw.
Qed.

(** From gzseek64's entry for a handle: the frame, the mode / error / whence tests, the base.  Either -1, or at the
    range tests with pos0 in a2. *)
Lemma skA_entry : forall (g : G) (off whence : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  atf (Some g) (addr (g_self g)) s m a0 -> errno_cellA m -> in_int whence ->
  lo <= bv_unsigned sp - stack_of FGzseek64 -> ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok (Some g) ->
  x_pos (g_x g) + g_skip g < 2 ^ 63 ->
  evt bsegs (fun ms' => exists (m1 : mem) (j : list byte),
      sk_in Σ c s s m m1 sp tp lo g s0 s1 s2 s3 s4 s5 s6 s7 j ra
      /\ (((not_rw g = true \/ negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = true
            \/ negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) = true)
           /\ sk_exit_st (bv_unsigned sp) gp tp (-1) s8 s9 s10 s11 F fc m1 ms')
          \/ (not_rw g = false /\ negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = false
              /\ negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) = false
              /\ exists (pc : Z) (a2' a3' a4' a5' a6' : word),
                 ms' = MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (wz (addr (g_self g) + 24))
                               (wz (addr (g_self g))) (wz off) a2' a3' a4' (wz (g_mode g)) a6' a7 s2 (wz SHB) s4 a5'
                               s6 (wz ((addr (g_self g) + 24) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz pc) fc None m1 (seg_rom bsegs)
                 /\ (pc = SK_RNG \/ (pc = SK_RNG0 /\ whence = SEEK_SET))
                 /\ a2' = wz (if whence =? SEEK_SET then 0
                              else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)))))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 (gzw off) (gzw whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x8883c m).
Proof.
  intros until Σ. intros HenvA [Hf Ha0] Hec Hwh Hlo HART Hcall Hapi Hsum.
  pose proof (skA_facts g Σ c s m sp tp lo HenvA HART Hcall Hlo)
    as (HA0 & HA8 & HAh & LOS & LO80 & USPH & LOW & HAlo & IN & ST).
  pose proof HenvA as (Henv & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (skA_head s m g Hf) as (nxt & inp & outp & start & ni & no & ti & to & how & eof & rst & ao & pad0 & pad1 &
                                   p1 & p2 & Hhead & _ & _ & _ & _ & _ & _ & Hgok & _).
  pose proof Hgok as Hg'. gz_ok_parts Hg'.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  subst a0. rewrite !gzw_wz.
  assert (Est : entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) (wz off) (wz whence) a3 a4 a5 a6 a7 s2 s3 s4 s5
                         s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x8883c m
                = entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) (wz off) (wz whence) a3 a4 a5 a6 a7 s2
                           s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc SK m)
    by (rewrite <- ESP; reflexivity).
  rewrite Est. clear Est.
  eapply evt_cut.
  { eapply (sk14_entry RT AF) with (Σ := Σ) (lo := lo);
      first [ exact HA0 | exact HA8 | exact HAh | exact HART | exact LOW | exact IN | exact ST | exact LO80
            | exact USPH | exact LOS | exact HAlo | exact (af_client_consts RT AF Σ m HART) | exact Hhead
            | exact MI | (unfold in_int, POS_MAX in *; lia) ]. }
  intros ms1 (m1 & j & FR1 & ST1 & GH1 & MU1 & WM1 & MI1 & Hcase).
  destruct (skA_push (Some g) Σ c s m m1 sp tp lo Henv HART Hcall Hlo Hec MU1 WM1 MI1)
    as (Henv1 & Hfr1 & ART1 & Hec1 & KEEP).
  assert (Hin1 : sk_in Σ c s s m m1 sp tp lo g s0 s1 s2 s3 s4 s5 s6 s7 j ra).
  { split; [exact Henv1|]. split; [exact Hfr1|]. split; [exact MI1|]. split; [exact ART1|]. split; [exact ST1|].
    split; [exact FR1|]. split; [| exact Hec1].
    exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf
             (proj1 (Hapi g eq_refl)) KEEP). }
  apply evt_done. exists m1, j. split; [exact Hin1|].
  destruct Hcase as [[Hbad Hex]|(Hm & He & Hw & pc & a2' & a3' & a4' & a5' & a6' & -> & HPC & Ea2)].
  - left. split; [| exact Hex].
    destruct Hbad as [[B1 B2]|[[B1 B2]|[B1 B2]]]; [left| right; left| right; right].
    + unfold not_rw. apply negb_true_iff, orb_false_iff. split; apply Z.eqb_neq; [exact B1| exact B2].
    + apply negb_true_iff, orb_false_iff. split; apply Z.eqb_neq; [exact B1| exact B2].
    + apply negb_true_iff, orb_false_iff. split; apply Z.eqb_neq; [exact B1| exact B2].
  - right.
    split; [unfold not_rw; apply negb_false_iff, orb_true_iff; destruct Hm as [E|E]; [left| right]; apply Z.eqb_eq;
            exact E|].
    split; [apply negb_false_iff, orb_true_iff; destruct He as [E|E]; [left| right]; apply Z.eqb_eq; exact E|].
    split; [apply negb_false_iff, orb_true_iff; destruct Hw as [E|E]; [left| right]; apply Z.eqb_eq; exact E|].
    assert (EX : (if whence =? 0 then 0 else x_pos (g_x g) + (if g_past g =? 0 then g_skip g else 0))
                 = (if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)))
      by (unfold SEEK_SET; destruct (whence =? 0); [reflexivity|]; destruct (g_past g =? 0); reflexivity).
    rewrite EX in Ea2. exists pc, a2', a3', a4', a5', a6'. split; [reflexivity|].
    split; [destruct HPC as [E|[E Ew]]; [left; exact E| right; split; [exact E| exact Ew]]| exact Ea2].
Qed.

(** What the tail leaves of the handle [gc] for the target [pn]: reading drains out, the rest is skip. *)
Definition sk_res (gc : G) (pn : Z) : G :=
  if g_mode gc =? GZ_READ
  then set_skip14 (pn - x_pos (g_x gc) - sk_n gc (pn - x_pos (g_x gc))) (sk_dr gc (pn - x_pos (g_x gc)))
  else set_skip14 (pn - x_pos (g_x gc)) gc.

Lemma sk_owned_res : forall (gc : G) pn, owned (Some (sk_res gc pn)) = owned (Some gc).
Proof. intros gc pn. unfold sk_res, sk_dr. destruct (g_mode gc =? GZ_READ); reflexivity. Qed.

Lemma sk_mode_res : forall (gc : G) pn, g_mode (sk_res gc pn) = g_mode gc.
Proof. intros gc pn. unfold sk_res, sk_dr. destruct (g_mode gc =? GZ_READ); reflexivity. Qed.

(** Stores inside the head keep what a handle with the same blocks keeps (GzP.GzSeekP's [sk_kh]). *)
Lemma sk_kh : forall (gc g' : G) mA mB, g_self g' = g_self gc ->
  incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks gc)) ->
  ivs_disjoint (gz_fp addr dblocks iblocks gc) ->
  munch [(addr (g_self gc), addr (g_self gc) + 120)] mA mB -> wmono bsegs mA mB ->
  keeps bsegs (GzKeepB.tail_K addr dblocks iblocks g') mA mB.
Proof.
  intros gc g' mA mB Es' Hinc Hdisj MUh WMh. apply (disj_all_keeps bsegs _ _ mA mB MUh WMh).
  unfold disj_all, GzKeepB.tail_K. constructor.
  - cbn. rewrite Es'. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - apply Forall_forall. intros iv Hiv. apply Hinc in Hiv.
    pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv). cbn.
    unfold GZ_STATE_SIZE in Hd. split; [lia| exact I].
Qed.

(** The tail from inside the frame: the handle after the drain and the skip store, then the epilogue. *)
Lemma skA_tail : forall (g gc : G) (pn off : Z) (Σ' : rts RT) (c : Cl) (s st : St) (m m2 : mem) (sp gp tp : word)
    (lo : Z) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (F : bvmap 5 word) (fc : bv 32) ms,
  sk_tail_st (addr (g_self gc)) (bv_unsigned sp) gp tp pn s8 s9 s10 s11 F fc m2 ms ->
  sk_in Σ' c s st m m2 sp tp lo gc s0 s1 s2 s3 s4 s5 s6 s7 j ra ->
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A -> addr (g_self gc) = addr (g_self g) ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (Some gc)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (Some gc)))%nat ->
  rt_sp0 RT Σ' - STACK_WIN <= lo -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  0x7fff7f800000 <= lo ->
  frm0 fc -> api_ok (Some gc) -> (g_mode gc = GZ_WRITE \/ g_mode gc = GZ_READ) ->
  g_mode gc = g_mode g -> g_fd gc = g_fd g ->
  0 <= pn - x_pos (g_x gc) < 2 ^ 63 -> 0 <= pn <= POS_MAX ->
  pn <= Z.max 0 (gz_used g) + Z.max off 0 -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x gc) ->
  evt bsegs (sk_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g)) off
               (Some (sk_res gc pn), pn) st) ms.
Proof.
  intros g gc pn off Σ' c s st m m2 sp gp tp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j F fc ms
         Htl (Henv2 & Hfr2 & Hmi2 & HART2 & Hstk2 & FR2 & Hf2 & Hec2) Henv Htp Es Hlive2 Hcl2 Hcf2 Hbd2 LOW Hlo SPH LOS
         Hfc Hapi Hmd Emd Efd Ho Hpn Hu Hl.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  destruct (skA_head st m2 gc Hf2) as (nxt & inp & outp & start & ni & no & ti & to & how & eof & rst & ao & pad0 &
                                       pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hgok & _).
  pose proof Hgok as Hg'. gz_ok_parts Hg'.
  pose proof Hf2 as [_ Hok2]. destruct (Hok2 gc eq_refl) as (_ & Hnz & Hhi).
  assert (IN : In (addr (g_self gc), 248) (rt_live RT Σ')) by (inversion Hlive2; assumption).
  pose proof (af_live_range RT AF Σ' m2 _ _ HART2 IN) as (HA0 & Hpe & Hsg0).
  pose proof (af_sp0_range RT AF Σ' m2 HART2) as SP0R.
  pose proof (Halign _ _ _ _ _ _ _ Henv2) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof Hstk2 as (Hlo0 & _ & _).
  set (usp := bv_unsigned sp) in *.
  assert (Hs80 : bv_unsigned (wz (usp + -80)) = usp + -80) by (apply unsigned_lit; ul).
  assert (HAh : addr (g_self gc) + 248 < 2 ^ 47) by ul.
  assert (HAlo : addr (g_self gc) + 248 <= lo) by lia.
  (* x.next is a live pointer into out while a read handle's out holds bytes, so UBSan's
     pointer checks on x.next + n pass *)
  assert (Hnx : g_mode gc = 7247 -> 0 < x_have (g_x gc) -> 0 < nxt < 2 ^ 63).
  { intros Hm7 Hh.
    destruct (Hapi gc eq_refl) as (_ & _ & Her0).
    destruct (Her0 Hm7) as (_ & _ & _ & _ & Hhv0 & _).
    specialize (Hhv0 ltac:(lia)).
    assert (Hol : out_live gc) by (split; [lia| left; exact Hm7]).
    pose proof Hfields as (_ & Fout & Fnxt & _).
    destruct (Fout Hol) as (po & Eout & Eoutp).
    pose proof (Fnxt Hol (fun _ => ltac:(lia))) as Enxt.
    pose proof (Houtlen Hol) as Hzl.
    replace (g_mode gc =? GZ_READ) with true in Hzl by (symmetry; apply Z.eqb_eq; exact Hm7).
    assert (Hpo0 : In (addr po, addr po + zlen (b_data (g_out gc))) (fp_of addr (gz_owned dblocks iblocks gc)))
      by (apply (in_fp addr _ (po, zlen (b_data (g_out gc)))); apply in_owned_out; [exact (proj1 Hol)| exact Eout]).
    assert (Hpo : In (addr po, addr po + zlen (b_data (g_out gc))) (gz_fp addr dblocks iblocks gc))
      by (unfold gz_fp, gz_allocs;
          change (In (addr po, addr po + zlen (b_data (g_out gc)))
                     ((addr (g_self gc), addr (g_self gc) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks gc)));
          right; exact Hpo0).
    rewrite Forall_forall in Hrng. pose proof (Hrng _ Hpo) as Hb. cbn [fst snd] in Hb. lia. }
  eapply evt_cut.
  { eapply (sk14_tail RT AF) with (Σ := Σ') (lo := lo);
      first [ exact Htl | exact HA0 | exact HA8 | exact HAh | exact HART2 | exact LOW | exact IN | exact HAlo
            | exact Hhead | exact Hmi2 | exact Hnx | (unfold in_int, POS_MAX in *; lia)
            | lazymatch goal with |- ?G => fail 9 "TAILPREM" G end ]. }
  intros ms3 (m3 & Hex & MU3 & WM3 & MI3 & Hcase).
  destruct (Lown c st m2 m3 (owned (Some gc)) (wz (usp + -80)) tp lo Henv2) as [Henv3 Hfr3].
  { eapply munch_weaken; [| exact MU3]. intros xq [_ Hxo].
    unfold GzContracts.owned, gz_allocs, fp_of in Hxo. cbn [map outside fst snd] in Hxo.
    destruct Hxo as [Hxo _]. cbn [outside]. split; [unfold GZ_STATE_SIZE in Hxo; lia| exact I]. }
  { exact WM3. }
  { exact MI3. }
  assert (Hec3 : errno_cellA m3)
    by (apply (errno_munch m2 m3 _ Hec2 MU3 WM3); cbn [disjoint_from]; split;
        [unfold TP_A, SEGTOP_A, STACK_WIN, USTACK_TOP in *; lia| exact I]).
  assert (ART3 : ART RT Σ' m3).
  { apply (ART_of_munch RT AF Σ' m2 m3 _ lo HART2 LOW MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]. intros xq Hxq. right. right. left. exists (addr (g_self gc)), 248.
    split; [exact IN| lia]. }
  assert (FR3 : rw_cells bsegs m3 (usp + -80) (sk_frame s0 s1 s2 s3 s4 s5 s6 s7 j ra)).
  { unfold sk_frame in FR2 |- *. eapply (rw_cells_transport bsegs _ m2 m3); [exact FR2| exact MU3| exact WM3|].
    cbn [cells_size csize Nat.add Z.of_nat disjoint_from]. split; [lia| exact I]. }
  assert (ST3 : stk bsegs m3 lo (usp + -80)).
  { eapply (stk_transport_disjoint bsegs); [exact Hstk2| exact MU3| exact WM3|].
    cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr2
                (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr3 ltac:(rewrite Hs80; lia) (fun _ _ => I))) as FrT.
  set (o := pn - x_pos (g_x gc)) in *.
  (* the handle after the stores *)
  assert (Hres : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 (addr (g_self gc))
                   (sk_res gc pn)
                 /\ gz_ok (sk_res gc pn) /\ gz_step (Some g) (Some (sk_res gc pn)) (Z.max off 0)
                 /\ api_ok (Some (sk_res gc pn))).
  { unfold sk_res. fold o.
    destruct Hcase as [[Hnr GH3]|[Hrd GH3]].
    - (* writing *)
      replace (g_mode gc =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hnr).
      split.
      { eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m2 m3 gc
                  (set_skip14 o gc) nxt inp outp start o ni no ti to how eof (g_past gc) rst ao pad0 pad1 p1 p2
                  Hzs Hmem Hz Hdisj Hrng (proj1 (Hapi gc eq_refl)));
          [ reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| right; reflexivity
          | exact (sk_kh gc (set_skip14 o gc) m2 m3 eq_refl (fun iv H => H) Hdisj MU3 WM3)
          | exact GH3
          | exact (sk_fields14 addr gc o inp outp nxt start (g_skip gc) ni no how eof (g_past gc) rst ao Hfields) ]. }
      split; [apply sk_ok_w14; [exact Hgok| lia]|].
      split; [apply sk_step14; [exact Emd| exact Efd| lia| unfold o; lia| exact Hl]|].
      apply sk_api14. exact Hapi.
    - (* reading *)
      replace (g_mode gc =? GZ_READ) with true by (symmetry; apply Z.eqb_eq; exact Hrd).
      split.
      { eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m2 m3 gc
                  (set_skip14 (o - sk_n gc o) (sk_dr gc o)) (nxt + sk_n gc o) inp outp start (o - sk_n gc o) ni no ti
                  to how eof (g_past gc) rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng (proj1 (Hapi gc eq_refl)));
          [ reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| right; reflexivity
          | exact (sk_kh gc (set_skip14 (o - sk_n gc o) (sk_dr gc o)) m2 m3 eq_refl (fun iv H => H) Hdisj MU3 WM3)
          | exact GH3
          | apply sk_fields14 with (skip := g_skip gc); apply sk_dr_fields; [exact Hfields| exact Hrd| lia| lia] ]. }
      split; [apply sk_ok_dr; [exact Hgok| exact Hapi| exact Hrd| lia| unfold o; lia]|].
      split; [apply sk_step_dr; [exact Emd| exact Efd| lia| unfold o; lia| exact Hl| lia]|].
      apply sk_api14. apply sk_dr_api; [exact Hapi| exact Hrd| lia| lia]. }
  destruct Hres as (Hrel3 & Hok3 & Hstep3 & Hapi3).
  eapply (skA_exit (Some g) (addr (g_self g)) off pn (Some (sk_res gc pn), pn) Σ');
    first [ exact Hex | exact Henv | exact Htp | exact Hcl2 | exact Hcf2 | exact FrT | exact FR3 | exact ART3
          | exact MI3 | exact ST3 | exact Hec3 | exact Hfc | exact SPH | exact LOS | lia
          | (cbn [fst]; rewrite sk_owned_res; first [ exact Henv3 | exact Hlive2 | exact Hbd2 ])
          | idtac ].
  split; [split; [rewrite gzw_wz; reflexivity|]|].
  - cbn [fst]. split; [split; [rewrite <- Es; unfold sk_res, sk_dr; destruct (g_mode gc =? GZ_READ); reflexivity|]|].
    + rewrite <- Es. exact Hrel3.
    + intros g0 E. injection E as <-. split; [exact Hok3|]. rewrite <- Es. split; [exact Hnz| exact Hhi].
  - cbn [fst snd]. split; [unfold POS_MAX in *; lia|]. split; [exact Hstep3| exact Hapi3].
Qed.

(** ** The potential *)

(** The result's potential is within the charge, and the size invariant is kept. *)
Definition sk_potok (f : option G) (off : Z) (h : option G) : Prop :=
  cr_potw crC crK crphi h <= cr_potw crC crK crphi f + (crC + crK) * Z.max off 0 /\ sz_keep f h.

Lemma sk_mx0 : forall off, 0 <= (crC + crK) * Z.max off 0.
Proof. intros off. apply Z.mul_nonneg_nonneg; lia. Qed.

Lemma sk_potok_refl : forall f off, sk_potok f off f.
Proof. intros f off. split; [pose proof (sk_mx0 off); lia| apply sz_keep_refl]. Qed.

Lemma sk_rw_ne : GZ_READ <> GZ_WRITE.
Proof. unfold GZ_READ, GZ_WRITE. lia. Qed.

(** A read handle (and its result, still reading) has no potential; the size invariant speaks of write handles. *)
Lemma sk_potok_read : forall (g g' : G) off, g_mode g = GZ_READ -> g_mode g' = GZ_READ ->
  sk_potok (Some g) off (Some g').
Proof.
  intros g g' off Hm Hm'. pose proof (sk_mx0 off) as M. split.
  - rewrite (cr_potw_other crC crK crphi g') by (rewrite Hm'; exact sk_rw_ne).
    rewrite (cr_potw_other crC crK crphi g) by (rewrite Hm; exact sk_rw_ne). lia.
  - intros _ g1 E Hw. injection E as <-. rewrite Hm' in Hw. exfalso. exact (sk_rw_ne Hw).
Qed.

(** A write handle's forward seek (1.4: the skip store; the ghost seek follows): the new pending skip is at most the
    old one and [max off 0]. *)
Lemma sk_potok_wfwd : forall (g : G) off o, g_mode g = GZ_WRITE -> gz_ok g -> 0 <= o <= g_skip g + Z.max off 0 ->
  sk_potok (Some g) off (Some (set_skip14 o g)).
Proof.
  intros g off o Hm Hgok Ho. pose proof (sk_mx0 off) as M. pose proof (gz_ok_seek g Hgok) as Esk.
  pose proof Hgok as Hg'. gz_ok_parts Hg'.
  split.
  - rewrite (cr_potw_write crC crK crphi (set_skip14 o g)) by exact Hm.
    rewrite (cr_potw_write crC crK crphi g) by exact Hm.
    unfold gz_Phi, gz_pot, gz_pend, gz_skp, gz_phi, gz_ind. cbn [set_skip14 set_skip set_seek g_seek g_strm g_skip].
    rewrite Esk.
    destruct (Z.eqb_spec o 0) as [Eo|Eo]; destruct (Z.eqb_spec (g_skip g) 0) as [Es|Es]; cbn [Z.eqb]; nia.
  - intros H g1 E Hw. injection E as <-. exact (H g eq_refl Hw).
Qed.

(** ** gzseek64 *)

Theorem gzseek64_okA : gzseek64_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                         frame cl_live cl_frames RT nstep fk_of cr_of lv_of crC crK crphi.
Proof.
  unfold gzseek64_stmtA, gzseek_at_stmtA, gz_contract_Acr, call_contract_Ar.
  intros f file off whence Habs Hwh Hroom Hapi Hlowf Hwpos.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as (Hat & Ha1 & Ha2 & Hec). subst a1 a2.
  pose proof (sk_mx0 off) as Hmx.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & LOW & Hrt & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ m HART) as SPW.
  pose proof Hst as (Hlo0 & _ & _).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.
  assert (Hlo80 : lo + 80 <= bv_unsigned sp) by ul.
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; ul).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0).
  { rewrite Esp. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia.
    rewrite Z.mod_add by lia. exact USP16. }
  lazymatch goal with |- implMA _ _ _ _ _ _ ?Q _ => set (QQ := Q) end.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep
                       & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  (* a path without a call: the post at Σ *)
  assert (Hpure : forall r, owned (fst r) = owned f -> sk_potok f off (fst r) ->
            evt bsegs (sk_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file off r s)
              (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 (gzw off) (gzw whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                        s11 t3 t4 t5 t6 F fc 0x8883c m) ->
            implMA bsegs node nstep obsF (gret gops r) s QQ cf).
  { intros r Eo Hpk Hw. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (sk_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file off r s) cf Hms HAp).
    - intros ms <-. exact Hw.
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      unfold QQ. exists Σ. split.
      + apply (asta_mono RT Σ (fun _ => True) _ _ c' (asta_true RT Σ PMc _ c' HA')).
        intros ms0 [HP0 Ha0]. split; [| exact Ha0].
        eapply gz_post_R; [exact HP0|]. intros m0 v0 [Hr0 He0]. exact (conj Hr0 (conj He0 (proj2 Hpk))).
      + pose proof (proj1 Hpk) as Hpk1.
        split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia|]]]]].
        rewrite Eo. exact (live_keep_refl _ _ _). }
  (* -1 from the exit state inside the frame, the handle unchanged *)
  assert (Hm1 : forall (m1 : mem) (j : list byte) ms,
            sk_exit_st (bv_unsigned sp) gp tp (-1) s8 s9 s10 s11 F fc m1 ms ->
            env c s m1 (owned f) (wz (bv_unsigned sp + -80)) tp lo -> frame c s s m m1 sp ERRNO_IV ->
            mem_inv bsegs m1 -> ART RT Σ m1 -> stk bsegs m1 lo (bv_unsigned sp + -80) ->
            rw_cells bsegs m1 (bv_unsigned sp + -80) (sk_frame s0 s1 s2 s3 s4 s5 s6 s7 j ra) ->
            match f with Some _ => gzf s m1 file f | None => True end -> errno_cellA m1 ->
            evt bsegs (sk_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file off (f, -1) s) ms).
  { intros m1 j ms Hex Henv1 Hfr1 Hmi1 HART1 Hstk1 FR1 Hf1 Hec1.
    eapply (skA_exit f file off (-1) (f, -1) Σ);
      first [ exact Hex | exact Henv0 | exact Henv1 | exact Htp | exact Hlive | exact Hcl | exact Hcf | exact Hbd
            | exact Hfr1 | exact FR1 | exact HART1 | exact Hmi1 | exact Hstk1 | exact Hec1 | exact Hfc | exact USPH
            | exact LOS | lia | idtac ].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|].
    split; [cbn; lia| split; [apply gz_step_same; lia| exact Hapi]]. }
  destruct f as [g|].
  2: { (* NULL *)
       change (gzseek64 gops None off whence) with (gret gops (@None G, -1)).
       apply Hpure; [reflexivity| apply sk_potok_refl|].
       destruct Hat as [[Hfile _] Ha0]. cbn in Hfile. subst file a0.
       rewrite !gzw_wz.
       assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
       assert (Est : entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz off) (wz whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                              s9 s10 s11 t3 t4 t5 t6 F fc 0x8883c m
                     = entry_st ra (wz (bv_unsigned sp)) gp tp t0 t1 t2 s0 s1 (wz 0) (wz off) (wz whence) a3 a4 a5 a6 a7
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc SK m)
         by (rewrite <- ESP; reflexivity).
       rewrite Est. clear Est.
       eapply evt_cut.
       { eapply (sk14_null (bv_unsigned sp) lo); first [ exact Hst | exact MI | exact USPH | exact LOS | lia ]. }
       intros ms1 (m1 & j & Hex & FR1 & ST1 & MU1 & WM1 & MI1).
       destruct (skA_push None Σ c s m m1 sp tp lo Henv0 HART Hcall Hlo Hec MU1 WM1 MI1)
         as (Henv1 & Hfr1 & ART1 & Hec1 & _).
       exact (Hm1 m1 j ms1 Hex Henv1 Hfr1 MI1 ART1 ST1 FR1 I Hec1). }
  pose proof Hat as [Hf Ha0]. pose proof Hf as [[Hfile _] Hok]. cbn in Hfile. subst file.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  (* x.pos + skip fits, for UBSan's overflow check on SEEK_CUR's base *)
  assert (Hsum : x_pos (g_x g) + g_skip g < 2 ^ 63)
    by (pose proof (gz_room_ok g (Z.max off 0) Hgok Hroom) as R; pose proof (Z.le_max_r off 0);
        unfold POS_MAX in R; lia).
  pose proof (skA_entry g off whence ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                t5 t6 F fc m c s lo Σ Henv Hat Hec Hwh Hlo HART Hcall Hapi Hsum) as W0.
  pose proof (skA_facts g Σ c s m sp tp lo Henv HART Hcall Hlo) as (HA0 & HA8 & HAh & _ & _ & _ & _ & HAlo & IN & _).
  assert (Hm1g : forall (m1 : mem) (j : list byte) ms, sk_in Σ c s s m m1 sp tp lo g s0 s1 s2 s3 s4 s5 s6 s7 j ra ->
             sk_exit_st (bv_unsigned sp) gp tp (-1) s8 s9 s10 s11 F fc m1 ms ->
             evt bsegs (sk_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                          off (Some g, -1) s) ms).
  { intros m1 j ms (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1 & Hec1) Hex.
    exact (Hm1 m1 j ms Hex Henv1 Hfr1 Hmi1 HART1 Hstk1 FR1 Hf1 Hec1). }
  assert (Hexit : not_rw g = true \/ negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = true
                  \/ negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) = true ->
                  gzseek64 gops (Some g) off whence = gret gops (Some g, -1) ->
                  implMA bsegs node nstep obsF (gzseek64 gops (Some g) off whence) s QQ cf).
  { intros Hn E. rewrite E. apply Hpure; [reflexivity| apply sk_potok_refl|].
    eapply evt_cut; [exact W0|].
    intros ms1 (m1 & j & Hin1 & [[_ Hex]|(G1 & G2 & G3 & _)]).
    - exact (Hm1g m1 j ms1 Hin1 Hex).
    - exfalso. destruct Hn as [Hn|[Hn|Hn]]; congruence. }
  destruct (not_rw g) eqn:Enr.
  { apply Hexit; [left; reflexivity|]. cbn [gzseek64]. rewrite Enr. reflexivity. }
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Eer.
  { apply Hexit; [right; left; reflexivity|]. cbn [gzseek64]. rewrite Enr, Eer. reflexivity. }
  destruct (negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR))) eqn:Ewh.
  { apply Hexit; [right; right; reflexivity|]. cbn [gzseek64]. rewrite Enr, Eer, Ewh. reflexivity. }
  clear Hexit.
  assert (Hmd : g_mode g = GZ_WRITE \/ g_mode g = GZ_READ).
  { pose proof Enr as E. unfold not_rw in E. apply negb_false_iff, orb_true_iff in E.
    destruct E as [E|E]; apply Z.eqb_eq in E; [right| left]; exact E. }
  pose proof Hgok as Hg'. gz_ok_parts Hg'.
  pose proof (gz_room_ok g (Z.max off 0) Hgok Hroom) as Hroom'.
  pose proof (Hlowf g eq_refl) as Hlow.
  pose proof (gz_used_ok g Hgok) as Eused.
  set (pos0 := if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)) in *.
  assert (Hp0 : - POS_MAX < pos0 /\ pos0 <= Z.max 0 (gz_used g) /\ pos0 + Z.max off 0 <= POS_MAX
                /\ pos0 <= Z.max 0 (x_pos (g_x g)) + g_skip g).
  { rewrite Eused. unfold pos0. destruct (whence =? SEEK_SET); [unfold POS_MAX in *; lia|].
    destruct (negb (g_past g =? 0)); unfold POS_MAX in *; lia. }
  destruct Hp0 as (Hp01 & Hp02 & Hp03 & Hp04).
  (* to the mode test, or -1 from a range test *)
  assert (W1 : evt bsegs (fun ms' => exists (m1 : mem) (j : list byte),
                 sk_in Σ c s s m m1 sp tp lo g s0 s1 s2 s3 s4 s5 s6 s7 j ra
                 /\ ((((0 <? pos0) && (off >? GZ_OFF_MAX - pos0) = true \/ (off <? - pos0) = true
                       \/ (x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off) = true)
                      /\ sk_exit_st (bv_unsigned sp) gp tp (-1) s8 s9 s10 s11 F fc m1 ms')
                     \/ ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0) = false /\ (off <? - pos0) = false
                         /\ (x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off) = false
                         /\ exists a1' a4' a5' a6' : word,
                            ms' = MS (mkR ra (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (addr (g_self g) + 16))
                                          (wz (addr (g_self g) + 24)) (wz (addr (g_self g))) a1' (wz (x_pos (g_x g)))
                                          (wz (-1)) a4' (wz (g_mode g)) a6' a7 s2 (wz SHB) (wz (pos0 + off)) a5'
                                          (wz ((addr (g_self g) + 16) ≫ 3 + SHB))
                                          (wz ((addr (g_self g) + 24) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
                                     F (wz SK_MD) fc None m1 (seg_rom bsegs))))
               (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 (gzw off) (gzw whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6 F fc 0x8883c m)).
  { eapply evt_cut; [exact W0|].
    intros ms1 (m1 & j & Hin1 & [[Hb _]|(_ & _ & _ & pc & a2' & a3' & a4' & a5' & a6' & -> & HPC & Ea2)]).
    { exfalso. destruct Hb as [Hb|[Hb|Hb]]; congruence. }
    fold pos0 in Ea2. subst a2'.
    assert (HPC' : pc = SK_RNG \/ (pc = SK_RNG0 /\ pos0 = 0)).
    { destruct HPC as [E|[E Ew]]; [left; exact E| right; split; [exact E|]].
      unfold pos0. rewrite Ew. reflexivity. }
    pose proof Hin1 as (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1 & Hec1).
    destruct (skA_head s m1 g Hf1) as (nxt & inp & outp & start & ni & no & ti & to & how & eof & rst & ao & pad0 &
                                       pad1 & p1 & p2 & Hhead & _).
    eapply evt_cut.
    { eapply (sk14_range RT AF) with (Σ := Σ);
        first [ exact HA0 | exact HA8 | exact HAh | exact HART1 | exact IN | exact Hhead | exact Hmi1 | exact HPC'
              | (unfold POS_MAX in *; lia) ]. }
    intros ms2 [[Hb Hex]|(G1 & G2 & G3 & a1'' & a4'' & a6'' & ->)]; apply evt_done; exists m1, j;
      (split; [exact Hin1|]).
    - left. split; [| exact Hex].
      destruct Hb as [B|[B|B]];
        [left; apply sk_b1; exact B| right; left; apply sk_b2; exact B| right; right; apply sk_b3; exact B].
    - right. split; [exact (sk_bfalse _ _ (sk_b1 pos0 off) G1)|].
      split; [apply (sk_bfalse _ _ (sk_b2 pos0 off)); lia|].
      split; [exact (sk_bfalse _ _ (sk_b3 (x_pos (g_x g)) pos0 off) G3)|].
      do 4 eexists. reflexivity. }
  assert (Hrbad : (0 <? pos0) && (off >? GZ_OFF_MAX - pos0) = true \/ (off <? - pos0) = true
                  \/ (x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off) = true ->
                  implMA bsegs node nstep obsF (gret gops (Some g, -1)) s QQ cf).
  { intros Hb. apply Hpure; [reflexivity| apply sk_potok_refl|].
    eapply evt_cut; [exact W1|].
    intros ms1 (m1 & j & Hin1 & [[_ Hex]|(G1 & G2 & G3 & _)]).
    - exact (Hm1g m1 j ms1 Hin1 Hex).
    - exfalso. destruct Hb as [Hb|[Hb|Hb]]; congruence. }
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)) eqn:E1.
  { eapply skm_range with (pos0 := pos0);
      [exact Enr| exact Eer| exact Ewh| reflexivity| left; exact E1| apply Hrbad; left; reflexivity]. }
  destruct (off <? - pos0) eqn:E2.
  { eapply skm_range with (pos0 := pos0);
      [exact Enr| exact Eer| exact Ewh| reflexivity| right; exact E2| apply Hrbad; right; left; reflexivity]. }
  destruct ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off)) eqn:E3.
  { eapply skm_range3 with (pos0 := pos0);
      [exact Enr| exact Eer| exact Ewh| reflexivity| exact E1| exact E2| exact E3
      | apply Hrbad; right; right; reflexivity]. }
  clear Hrbad.
  pose proof (proj1 (Z.ltb_ge _ _) E2) as G2.
  set (pn := pos0 + off) in *.
  assert (Epn : pn = pos0 + off) by reflexivity.
  assert (Hpn : 0 <= pn <= POS_MAX /\ pn <= Z.max 0 (gz_used g) + Z.max off 0) by lia.
  destruct Hpn as (Hpn1 & Hpn2).
  (* past the mode test: -1 (writing backward), the tail, or gzrewind's entry *)
  assert (W2 : evt bsegs (fun ms' => exists (m1 : mem) (j : list byte),
                 sk_in Σ c s s m m1 sp tp lo g s0 s1 s2 s3 s4 s5 s6 s7 j ra
                 /\ ((g_mode g = GZ_WRITE /\ pn < x_pos (g_x g)
                      /\ sk_exit_st (bv_unsigned sp) gp tp (-1) s8 s9 s10 s11 F fc m1 ms')
                     \/ (x_pos (g_x g) <= pn
                         /\ sk_tail_st (addr (g_self g)) (bv_unsigned sp) gp tp pn s8 s9 s10 s11 F fc m1 ms')
                     \/ (g_mode g = GZ_READ /\ pn < x_pos (g_x g)
                         /\ exists a1' a3' a4' a5' a6' : word,
                            ms' = entry_st (wz SK_RW) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2
                                    (wz (addr (g_self g) + 16)) (wz (addr (g_self g) + 24)) (wz (addr (g_self g))) a1'
                                    (wz (x_pos (g_x g))) a3' a4' (wz (g_mode g)) a6' a7 (wz (addr (g_self g)))
                                    (wz SHB) (wz pn) a5' (wz ((addr (g_self g) + 16) ≫ 3 + SHB))
                                    (wz ((addr (g_self g) + 24) ≫ 3 + SHB))
                                    s8 s9 s10 s11 t3 t4 t5 t6 F fc SK_GRW m1)))
               (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 (gzw off) (gzw whence) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                         s10 s11 t3 t4 t5 t6 F fc 0x8883c m)).
  { eapply evt_cut; [exact W1|].
    intros ms1 (m1 & j & Hin1 & [[Hb _]|(_ & _ & _ & a1' & a4' & a5' & a6' & ->)]).
    { exfalso. destruct Hb as [Hb|[Hb|Hb]]; congruence. }
    pose proof Hin1 as (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1 & Hec1).
    destruct (skA_head s m1 g Hf1) as (nxt & inp & outp & start & ni & no & ti & to & how & eof & rst & ao & pad0 &
                                       pad1 & p1 & p2 & Hhead & _ & _ & _ & _ & _ & _ & _ & Hhowr).
    eapply evt_cut.
    { eapply (sk14_mode RT AF) with (Σ := Σ);
        first [ exact HA0 | exact HA8 | exact HAh | exact HART1 | exact IN | exact Hhead | exact Hmi1
              | (destruct Hmd as [E|E]; [right| left]; exact E)
              | (intros Em; rewrite (Hhowr Em); destruct (Hapi g eq_refl) as (_ & _ & Her);
                 destruct (Her Em) as (Ehow & _); destruct Ehow as [E|(E & _)]; rewrite E; unfold LOOK, GZIP; lia)
              | (intros Em; rewrite (Hhowr Em); unfold in_int in *; lia)
              | (unfold in_int, POS_MAX in *; lia) ]. }
    intros ms2 Hc. apply evt_done. exists m1, j. split; [exact Hin1|].
    destruct Hc as [(Hm & Hlt & Hex)|[(Hge & Htl)|(Hm & Hlt & a1'' & a3'' & ->)]].
    - left. split; [exact Hm|]. split; [exact Hlt| exact Hex].
    - right; left. split; [exact Hge| exact Htl].
    - right; right. split; [exact Hm|]. split; [exact Hlt|]. do 5 eexists. reflexivity. }
  destruct Hmd as [Hmw|Hrd].
  - (* writing *)
    destruct (Z.lt_ge_cases pn (x_pos (g_x g))) as [Hlt|Hge].
    + (* backward: -1 *)
      eapply skm_wb with (pos0 := pos0);
        first [ exact gret_mret | exact gbind_mbind | exact Hnobs | exact Enr | exact Eer | exact Ewh | exact E1
              | exact E2 | exact E3 | exact Hmw | reflexivity | exact Hlt | idtac ].
      apply Hpure; [reflexivity| apply sk_potok_refl|].
      eapply evt_cut; [exact W2|].
      intros ms2 (m1 & j & Hin1 & [(_ & _ & Hex)|[(Hc & _)|(Hc & _)]]).
      * exact (Hm1g m1 j ms2 Hin1 Hex).
      * exfalso. lia.
      * exfalso. rewrite Hmw in Hc. exact (sk_rw_ne (eq_sym Hc)).
    + (* forward: all of the way becomes skip *)
      eapply skm_wf with (pos0 := pos0);
        first [ exact gret_mret | exact gbind_mbind | exact Hnobs | exact Enr | exact Eer | exact Ewh | exact E1
              | exact E2 | exact E3 | exact Hmw | reflexivity | exact Hge | idtac ].
      apply Hpure; [reflexivity| |].
      { apply sk_potok_wfwd; [exact Hmw| exact Hgok|].
        pose proof (proj2 (Hwpos g eq_refl Hmw)) as Hx0. lia. }
      eapply evt_cut; [exact W2|].
      intros ms2 (m1 & j & Hin1 & [(_ & Hc & _)|[(_ & Htl)|(Hc & _)]]).
      * exfalso. lia.
      * pose proof (skA_tail g g pn off Σ c s s m m1 sp gp tp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j F fc ms2
                      Htl Hin1 Henv0 Htp eq_refl Hlive Hcl Hcf Hbd LOW Hlo80 USPH LOS Hfc Hapi (or_introl Hmw)
                      eq_refl eq_refl ltac:(unfold POS_MAX in *; lia) (conj (proj1 Hpn1) (proj2 Hpn1)) Hpn2
                      ltac:(lia)) as W.
        replace (sk_res g pn) with (set_skip14 (pn - x_pos (g_x g)) g) in W
          by (unfold sk_res; rewrite Hmw; reflexivity).
        exact W.
      * exfalso. rewrite Hmw in Hc. exact (sk_rw_ne (eq_sym Hc)).
  - (* reading: how is LOOK or GZIP *)
    assert (Hhc : (g_how g =? COPY) = false).
    { destruct (Hapi g eq_refl) as (_ & _ & Her). destruct (Her Hrd) as (Ehow & _).
      destruct Ehow as [E|(E & _)]; rewrite E; reflexivity. }
    destruct (Z.lt_ge_cases pn (x_pos (g_x g))) as [Hlt|Hge].
    2: { (* forward: the drain, the rest pending *)
      eapply skm_rf with (pos0 := pos0);
        first [ exact gret_mret | exact gbind_mbind | exact Hnobs | exact Enr | exact Eer | exact Ewh | exact E1
              | exact E2 | exact E3 | exact Hrd | exact Hhc | reflexivity | exact Hge | idtac ].
      apply Hpure; [reflexivity| apply sk_potok_read; [exact Hrd| exact Hrd]|].
      eapply evt_cut; [exact W2|].
      intros ms2 (m1 & j & Hin1 & [(Hc & _)|[(_ & Htl)|(_ & Hc & _)]]).
      - exfalso. rewrite Hrd in Hc. exact (sk_rw_ne Hc).
      - pose proof (skA_tail g g pn off Σ c s s m m1 sp gp tp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j F fc ms2
                      Htl Hin1 Henv0 Htp eq_refl Hlive Hcl Hcf Hbd LOW Hlo80 USPH LOS Hfc Hapi (or_intror Hrd)
                      eq_refl eq_refl ltac:(unfold POS_MAX in *; lia) (conj (proj1 Hpn1) (proj2 Hpn1)) Hpn2
                      ltac:(lia)) as W.
        replace (sk_res g pn)
          with (set_skip14 (pn - x_pos (g_x g) - sk_n g (pn - x_pos (g_x g))) (sk_dr g (pn - x_pos (g_x g)))) in W
          by (unfold sk_res; rewrite Hrd; reflexivity).
        exact W.
      - exfalso. lia. }
    (* backward: gzrewind, then the tail *)
    eapply skm_rb with (pos0 := pos0);
      first [ exact gret_mret | exact gbind_mbind | exact Hnobs | exact Enr | exact Eer | exact Ewh | exact E1
            | exact E2 | exact E3 | exact Hrd | exact Hhc | reflexivity | exact Hlt | idtac ].
    fold pn.
    assert (Hp0c : cr_potw crC crK crphi (Some g) = 0) by (apply cr_potw_other; rewrite Hrd; exact sk_rw_ne).
    lazymatch goal with |- implMA _ _ _ _ _ _ ?K _ => set (KK := K) end.
    set (Q0 := fun (r : option G * Z) (s' : St) (cf' : config) =>
                 match fst r with
                 | Some g' => KK (g', snd r) s' cf'
                 | None => False
                 end).
    eapply implMA_mono.
    { apply (implMA_bind_ret_inv bsegs nstep obsF (gzrewind_st gops g)
               (fun x => let '(g', r) := x in gret gops (Some g', r)) (fun a => (Some (fst a), snd a)) s Q0 cf).
      - intros [g' r] s'. rewrite gret_mret. reflexivity.
      - rewrite <- gbind_mbind.
        change (implMA bsegs node nstep obsF (gzrewind gops (Some g)) s Q0 cf).
        apply (implMA_bind_ret_inv bsegs nstep obsF (gzrewind gops (Some g)) mret (fun a => a) s Q0 cf).
        { intros a s'. reflexivity. }
        (* to gzrewind's entry *)
        apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
                 (fun ms => exists (m1 : mem) (j : list byte) (a1' a3' a4' a5' a6' : word),
                    ms = entry_st (wz SK_RW) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz (addr (g_self g) + 16))
                           (wz (addr (g_self g) + 24)) (wz (addr (g_self g))) a1' (wz (x_pos (g_x g))) a3' a4'
                           (wz (g_mode g)) a6' a7 (wz (addr (g_self g))) (wz SHB) (wz pn) a5'
                           (wz ((addr (g_self g) + 16) ≫ 3 + SHB)) (wz ((addr (g_self g) + 24) ≫ 3 + SHB))
                           s8 s9 s10 s11 t3 t4 t5 t6 F fc SK_GRW m1
                    /\ sk_in Σ c s s m m1 sp tp lo g s0 s1 s2 s3 s4 s5 s6 s7 j ra) cf Hms HAp).
        { intros ms <-. eapply evt_cut; [exact W2|].
          intros ms2 (m1 & j & Hin1 & [(Hc & _)|[(Hc & _)|(_ & _ & a1' & a3' & a4' & a5' & a6' & ->)]]).
          - exfalso. rewrite Hrd in Hc. exact (sk_rw_ne Hc).
          - exfalso. lia.
          - apply evt_done. exists m1, j, a1', a3', a4', a5', a6'. split; [reflexivity| exact Hin1]. }
        intros ms1 c1 (m1 & j & a1' & a3' & a4' & a5' & a6' & -> & Hin1) HA1.
        destruct Hin1 as (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1 & Hec1).
        unfold SK_GRW in HA1. rewrite <- Hpcr in HA1.
        assert (Hroom1 : gz_room (Some g) 0).
        { intros g0 E. injection E as <-. pose proof (Hroom g eq_refl) as R. lia. }
        eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
        16: exact HA1.
        + exact (Hrw (Some g) (addr (g_self g)) Hroom1 Hapi).
        + split; [exact Henv1|]. split; [exact Htp|]. split; [exact Hlive|]. split; [exact Hcl|].
          split; [exact Hcf| exact Hbd].
        + split; [split; [exact Hf1| reflexivity]| exact Hec1].
        + constructor.
        + rewrite Esp. lia.
        + exact Esp16.
        + exact Hfc.
        + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
        + exact (pin_mat_stable PMc (cfg_model cf) Hms).
        + exact HART1.
        + split; [rewrite Esp; exact Hstk1|]. split; [exact LOW|]. split; [rewrite Esp; lia|].
          split; [rewrite Esp; lia| exact Esp16].
        + rewrite Esp. lia.
        + lia.
        + lia.
        + lia.
        + intros [fo rr] s' cf' (Σ1 & HA2 & Hfrs' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
          apply (implMA_ret bsegs node nstep obsF (fun mo => conj eq_refl eq_refl)).
          destruct fo as [g''|].
          2: { exfalso. pose proof (asta_eq RT Σ1 _ _ cf' HA2) as (ms2 & [Hpost _] & _).
               destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 &
                                  fc2 & m2 & _ & _ & _ & _ & _ & HR2).
               destruct HR2 as [[_ [_ [[Hn _] _]]] _]. cbn [fst] in Hn. specialize (Hn eq_refl). discriminate Hn. }
          (* the rewound handle still reads, so neither result has potential *)
          assert (Hm'' : g_mode g'' = GZ_READ).
          { pose proof (asta_eq RT Σ1 _ _ cf' HA2) as (ms2 & [Hpost _] & _).
            destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 &
                               fc2 & m2 & _ & _ & _ & _ & _ & HR2).
            destruct HR2 as [[_ [_ [[_ Hs] _]]] _]. cbn [fst] in Hs.
            destruct (Hs _ _ eq_refl eq_refl) as [Em _]. rewrite Em. exact Hrd. }
          assert (Hpk1 : sk_potok (Some g) off (Some g'')) by (apply sk_potok_read; [exact Hrd| exact Hm'']).
          assert (Hpk2 : sk_potok (Some g) off (Some (sk_res g'' pn)))
            by (apply sk_potok_read; [exact Hrd| rewrite sk_mode_res; exact Hm'']).
          assert (Eres : sk_res g'' pn
                         = set_skip14 (pn - x_pos (g_x g'') - sk_n g'' (pn - x_pos (g_x g'')))
                                      (sk_dr g'' (pn - x_pos (g_x g''))))
            by (unfold sk_res; rewrite Hm''; reflexivity).
          pose proof (asta_pin RT Σ1 _ _ cf' HA2) as HA2'.
          (* the post at Σ1: gzrewind's budgets are within gzseek64's *)
          assert (HQ1 : forall (r : option G * Z), owned (fst r) = owned (Some g'') ->
                    sk_potok (Some g) off (fst r) ->
                    forall c'', ASTA RT Σ1 (pin (fun _ => True) (cfg_model cf'))
                                  (sk_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g)
                                     (addr (g_self g)) off r s') c'' ->
                    QQ r s' c'').
          { intros r Eo Hpk c'' H. destruct (asta_unpin RT Σ1 (fun _ => True) _ _ c'' H) as [HA' _].
            unfold QQ. exists Σ1. split.
            - apply (asta_mono RT Σ1 (fun _ => True) _ _ c'' HA'). intros msZ [HPZ HaZ]. split; [| exact HaZ].
              eapply gz_post_R; [exact HPZ|]. intros mZ vZ [HrZ HeZ]. exact (conj HrZ (conj HeZ (proj2 Hpk))).
            - pose proof (proj1 Hpk) as Hq1.
              split; [exact Hfrs'|]. split; [lia|]. split; [exact Hsp0'|]. split; [exact Hvs'|]. split; [lia|].
              cbv beta in Hlk'. cbn [fst] in Hlk' |- *. rewrite Eo. exact Hlk'. }
          (* gzrewind's return state inside the frame *)
          lazymatch type of HA2' with
          | ASTA _ _ _ ?Pm _ =>
          assert (Hret : forall ms2, Pm ms2 ->
                    exists (m2 : mem) (F2 : bvmap 5 word) (fc2 : bv 32) (v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 : word),
                      ms2 = MS (mkR (wz SK_RW) (wz (bv_unsigned sp + -80)) gp tp v0 v1 v2 (wz (addr (g_self g) + 16))
                                    (wz (addr (g_self g) + 24)) (wz rr) e1 e2 e3 e4 e5 e6 e7 (wz (addr (g_self g)))
                                    (wz SHB) (wz pn) a5' (wz ((addr (g_self g) + 16) ≫ 3 + SHB))
                                    (wz ((addr (g_self g) + 24) ≫ 3 + SHB))
                                    s8 s9 s10 s11 v3 v4 v5 v6) F2 (wz SK_RW) fc2 None m2 (seg_rom bsegs)
                      /\ frm0 fc2
                      /\ sk_in Σ1 c s s' m m2 sp tp lo g'' s0 s1 s2 s3 s4 s5 s6 s7 j ra
                      /\ Forall (fun pn0 => In (addr (fst pn0), snd pn0) (rt_live RT Σ1)) (owned (Some g''))
                      /\ incl (cl_live c) (rt_live RT Σ1) /\ incl (cl_frames c) (rt_frames RT Σ1)
                      /\ (length (rt_live RT Σ1) <= length (cl_live c) + length (owned (Some g'')))%nat
                      /\ addr (g_self g'') = addr (g_self g) /\ - 2 ^ 63 <= rr < 2 ^ 63
                      /\ gz_step (Some g) (Some g'') 0 /\ api_ok (Some g'')
                      /\ (rr <> -1 -> x_pos (g_x g'') = 0 /\ g_seek g'' = 0))
          end.
          { intros ms2 Hms2. cbv beta in Hms2. destruct Hms2 as [Hpost Haft].
            destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 &
                               m2 & -> & Hfc2 & [Henv2 [_ [Hlive2 [Hcl2 [Hcf2 Hbd2]]]]] & Hfr2 & _ & HR2).
            destruct Haft as (HART2 & Hmi2 & Hstk2). cbn [ms_mem] in HART2, Hmi2, Hstk2. rewrite Esp in Hstk2.
            destruct HR2 as [[[Hb0 Hf2] [Hrng2 [Hstep2 Hapi2]]] [Hshape [Hec2 _]]].
            cbn [fst snd] in Hb0, Hf2, Hrng2, Hstep2, Hapi2, Hshape, Henv2, Hlive2, Hbd2. subst e0.
            assert (Es2 : addr (g_self g'') = addr (g_self g))
              by (destruct Hf2 as [[E _] _]; cbn in E; symmetry; exact E).
            assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -80) (sk_frame s0 s1 s2 s3 s4 s5 s6 s7 j ra)).
            { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FR1). intros yq Hyq. cbv beta in Hyq.
              unfold sk_frame in Hyq. cbn [cells_size csize Nat.add Z.of_nat] in Hyq.
              apply (Labove c s s' m1 m2 (wz (bv_unsigned sp + -80)) ERRNO_IV yq Hfr2); [rewrite Esp; lia|].
              unfold ERRNO_IV, TP_A. cbn [outside]. split; [lia| exact I]. }
            assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV)
              by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1
                          (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Esp; lia) (fun x H => H))).
            exists m2, F2, fc2, v0, v1, v2, e1, e2, e3, e4, e5, e6, e7, v3, v4, v5, v6.
            split; [rewrite ret_pc_even by (unfold SK_RW; lia); rewrite gzw_wz; reflexivity|].
            split; [exact Hfc2|].
            split.
            { split; [exact Henv2|]. split; [exact Hfr12|]. split; [exact Hmi2|]. split; [exact HART2|].
              split; [exact Hstk2|]. split; [exact FR2|]. split; [rewrite Es2; exact Hf2| exact Hec2]. }
            split; [exact Hlive2|]. split; [exact Hcl2|]. split; [exact Hcf2|]. split; [exact Hbd2|].
            split; [exact Es2|]. split; [exact Hrng2|]. split; [exact Hstep2|]. split; [exact Hapi2|].
            intros Er. exact (Hshape Er g'' eq_refl). }
          unfold Q0, KK. cbv beta iota. cbn [fst snd]. unfold skm_rb_k.
          destruct (Z.eqb_spec rr (-1)) as [Er|Er]; cbv iota.
          * (* gzrewind failed: -1 *)
            rewrite gret_mret.
            apply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf') _
                     (sk_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                        off (Some g'', -1) s') cf' mat_stable_true HA2').
            2: exact (HQ1 (Some g'', -1) eq_refl Hpk1).
            intros ms2 Hms2.
            destruct (Hret ms2 Hms2) as (m2 & F2 & fc2 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5
                                         & v6 & -> & Hfc2 & Hin2 & Hlive2 & Hcl2 & Hcf2 & Hbd2 & Es2 & Hrng2 & Hstep2
                                         & Hapi2 & Hshape).
            pose proof Hin2 as (Henv2 & Hfr12 & Hmi2 & HART2 & Hstk2 & FR2 & Hf2 & Hec2).
            eapply evt_cut.
            { eapply sk14_after; first [ exact HA0 | exact HA8 | exact HAh | exact Hrng2 | exact Hmi2 ]. }
            intros ms3 [[_ Hex]|[Er' _]]; [| exfalso; exact (Er' Er)].
            eapply (skA_exit (Some g) (addr (g_self g)) off (-1) (Some g'', -1) Σ1);
              first [ exact Hex | exact Henv0 | exact Henv2 | exact Htp | exact Hlive2 | exact Hcl2 | exact Hcf2
                    | exact Hbd2 | exact Hfr12 | exact FR2 | exact HART2 | exact Hmi2 | exact Hstk2 | exact Hec2
                    | exact Hfc2 | exact USPH | exact LOS | lia | idtac ].
            split; [split; [rewrite gzw_wz; reflexivity| rewrite <- Es2; exact Hf2]|].
            split; [cbn; lia|]. split; [exact (sk_step_mono _ _ 0 (Z.max off 0) Hstep2 ltac:(lia))| exact Hapi2].
          * (* rewound: the tail from position 0 *)
            replace (g_mode g'' =? GZ_READ) with true by (rewrite Hm''; reflexivity).
            cbv iota. rewrite <- Eres. rewrite gret_mret.
            apply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf') _
                     (sk_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                        off (Some (sk_res g'' pn), pn) s') cf' mat_stable_true HA2').
            2: exact (HQ1 (Some (sk_res g'' pn), pn) (sk_owned_res g'' pn) Hpk2).
            intros ms2 Hms2.
            destruct (Hret ms2 Hms2) as (m2 & F2 & fc2 & v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5
                                         & v6 & -> & Hfc2 & Hin2 & Hlive2 & Hcl2 & Hcf2 & Hbd2 & Es2 & Hrng2 & Hstep2
                                         & Hapi2 & Hshape).
            destruct (Hshape Er) as (Ex0 & _).
            destruct (proj2 Hstep2 g g'' eq_refl eq_refl) as (Em2 & Efd2 & _ & _).
            pose proof Hin2 as (_ & _ & Hmi2 & _).
            eapply evt_cut.
            { eapply sk14_after; first [ exact HA0 | exact HA8 | exact HAh | exact Hrng2 | exact Hmi2 ]. }
            intros ms3 [[Er' _]|[_ Htl]]; [exfalso; exact (Er Er')|].
            exact (skA_tail g g'' pn off Σ1 c s s' m m2 sp gp tp lo ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j F2 fc2 ms3
                     ltac:(rewrite Es2; exact Htl) Hin2 Henv0 Htp Es2 Hlive2 Hcl2 Hcf2 Hbd2
                     ltac:(rewrite Hsp0'; exact LOW) Hlo80 USPH LOS Hfc2 Hapi2 (or_intror Hm'') Em2 Efd2
                     ltac:(rewrite Ex0; unfold POS_MAX in *; lia) (conj (proj1 Hpn1) (proj2 Hpn1)) Hpn2
                     ltac:(rewrite Ex0; lia)). }
    intros [g' r] s' cf' H. exact H.
Qed.

(** gzseek: one jump to gzseek64 (GzP.GzSeekP's [gzseek_ok]); its budgets cover gzseek64's. *)
Hypothesis Hpc_s : pc_of FGzseek = 0x88f6c.
Hypothesis Hstk_s : stack_of FGzseek64 <= stack_of FGzseek.
Hypothesis Hfk_s : (fk_of FGzseek64 <= fk_of FGzseek)%nat.
Hypothesis Hcr_s : cr_of FGzseek64 <= cr_of FGzseek.
Hypothesis Hlv_s : (lv_of FGzseek64 <= lv_of FGzseek)%nat.

Theorem gzseek_okA : gzseek_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                       cl_live cl_frames RT nstep fk_of cr_of lv_of crC crK crphi.
Proof.
  unfold gzseek_stmtA, gzseek_at_stmtA, gz_contract_Acr, call_contract_Ar.
  intros f file off whence Habs Hwh Hroom Hapi Hlowf Hwpos.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  pose proof (gzseek64_okA f file off whence Habs Hwh Hroom Hapi Hlowf Hwpos) as H64.
  unfold gz_contract_Acr, call_contract_Ar in H64.
  rewrite Hpc_s in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc 0x8883c m)) cf Hms HAp).
  { intros ms <-. unfold entry_st. zstep. apply evt_done. reflexivity. }
  intros ms' c' <- HA1.
  eapply implMA_mono.
  { exact (H64 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m c s lo Σ (WalkB.pin PMc (cfg_model cf)) c' Henv Hpre HBs ltac:(lia) Hsp Hfc
             (pin_fdfs_only PMc (cfg_model cf) Hfd) (pin_mat_stable PMc (cfg_model cf) Hms) HART Hcall Hceil
             ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Hpc; exact HA1)). }
  intros r s' c'' (Σ' & HA' & Hfr & Hcr' & Hsp0 & Hvs & Hlv & Hlk).
  exists Σ'.
  split; [exact HA'| split; [exact Hfr| split; [lia| split; [exact Hsp0| split; [exact Hvs| split; [lia| exact Hlk]]]]]].
Qed.

End Gzseek.
