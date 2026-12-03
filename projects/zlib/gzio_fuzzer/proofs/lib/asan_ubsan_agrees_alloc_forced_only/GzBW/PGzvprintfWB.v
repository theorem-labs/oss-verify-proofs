(* SPDX-License-Identifier: MIT *)
(** * GzBW.PGzvprintfWB — gzvprintf on gzio's both image (zlib 1.4): the walk stretches *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac Arr ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzU Require Import UTrap.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzvprintf's addresses on gzio's both image (the ASan text's names, B's values). *)
Definition VP : Z := 0x998c0.
Definition VP_EP : Z := 0x99cf4.
Definition VP_ERR : Z := 0x88d4c.
Definition VP_RE : Z := 0x9998c.
Definition VP_INIT : Z := 0x9a0a4.
Definition VP_RI : Z := 0x999b0.
Definition VP_S : Z := 0x999b8.
Definition VP_ZERO : Z := 0x99320.
Definition VP_RZ : Z := 0x999dc.
Definition VP_V : Z := 0x999e4.

Section VWalks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (have pos fd path want direct how start eof past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte).

Local Notation head nxt mode size inp outp err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek err msg
           pad0 pad1).

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

(** The registers from gz_error's return on (B: s8 = &err, s0 = err's shadow; s1 = the state, s9 = the shadow base);
    from the size test on also s5 = &size and s10 = its shadow ([bregs]). *)
Local Notation eregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz ((A + 120) ≫ 3 + SHB)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
       (wz (A + 120)) (wz SHB) s10 s11 t3 t4 t5 t6).
Local Notation bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz ((A + 120) ≫ 3 + SHB)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
       (wz (A + 40)) s6 s7 (wz (A + 120)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) s11 t3 t4 t5 t6).

(** gz_error returned, nothing allocated (size = 0): to gz_init(state), its return at [VP_RI]. *)
Lemma vp_w2i : forall (Σ : rts RT) (usp nxt mode inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode 0 inp outp err) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (bregs (wz VP_RI) usp gp tp t0 t1 t2 (wz A) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_INIT) fc None m (seg_rom bsegs))
    (MS (eregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6)
        F (wz VP_RE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH MI.
  unfold VP_RE, VP_RI, VP_INIT in *. unfold gz_head in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_false].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_error returned, the buffers exist (size <> 0): to the skip test. *)
Lemma vp_w2s : forall (Σ : rts RT) (usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) -> 0 < size < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_S) fc None m (seg_rom bsegs))
    (MS (eregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6)
        F (wz VP_RE) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hsz MI.
  unfold VP_RE, VP_S in *. unfold gz_head in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K1; [| exfalso; clear - K1 Hsz; Z.div_mod_to_equations; lia].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** A callee (gz_init at [VP_RI], gz_zero at [VP_RZ]) returned -1: the handle's err, to the epilogue (B: through
    0x99b4c / 0x99b30, the shadow test, err's load at 0x99bc8 and the jump to the epilogue). *)
Lemma vp_w3f : forall (Σ : rts RT) (pcr usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  pcr = VP_RI \/ pcr = VP_RZ ->
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 (wz err) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom bsegs))
    (MS (bregs rr usp gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz pcr) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hpc HA IN GH He MI.
  pose proof (af_client_consts RT AF Σ m HA) as (G1 & G2 & _ & _).
  pose proof (af_acc_live RT AF Σ m _ _ HA IN) as (_ & Hacc).
  pose proof (acc_zero_byte m _ _ (A + 120) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (A + 120) 8 ltac:(lia)); lia) ltac:(lia)) as SH.
  pose proof (bytes_at_ov_read bsegs m _ _ 0 1 SH ltac:(cbn; lia)) as RD.
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD.
  assert (Hb : 0 <= (A + 120) ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).
  clear SH Hacc.
  unfold VP_RI, VP_RZ, VP_EP in *. unfold gz_head in GH.
  destruct Hpc as [-> | ->].
  - do 2 zstep. first [if_lit | if_true].
    do 2 zstep. first [if_lit | br K0].
    zstep. rewrite sx32_wz by lia.
    zstep.
    apply evt_done. eexists. reflexivity.
  - do 2 zstep. first [if_lit | if_true].
    do 2 zstep. first [if_lit | br K0].
    zstep. rewrite sx32_wz by lia.
    zstep.
    apply evt_done. eexists. reflexivity.
Qed.

(** gz_init returned 0: to the skip test. *)
Lemma vp_w3s : forall (usp : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 (wz 0) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_S) fc None m (seg_rom bsegs))
    (MS (bregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_RI) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  unfold VP_RI, VP_S in *.
  do 2 zstep. first [if_lit | if_false].
  apply evt_done. eexists. reflexivity.
Qed.

(** The skip test, a skip pending: to gz_zero(state), its return at [VP_RZ]. *)
Lemma vp_w4z : forall (Σ : rts RT) (usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) -> skip <> 0 -> 0 <= skip < 2 ^ 63 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (bregs (wz VP_RZ) usp gp tp t0 t1 t2 (wz A) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_ZERO) fc None m (seg_rom bsegs))
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_S) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hsk0 Hsk MI.
  unfold VP_S, VP_RZ, VP_ZERO in *. unfold gz_head in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep.
  zstep. brf K1.
  1: (exfalso; apply Hsk0; try rewrite Z.mod_small in K1 by lia; lia).
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** The skip test, no skip pending: to the inlined vacate. *)
Lemma vp_w4n : forall (Σ : rts RT) (usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) -> skip = 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_V) fc None m (seg_rom bsegs))
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_S) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hsk MI.
  unfold VP_S, VP_V in *. unfold gz_head in GH. rewrite Hsk in GH.
  do 5 zstep. first [if_lit | br K0].
  zstep.
  zstep. first [if_lit | if_true].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_zero returned 0: to the inlined vacate. *)
Lemma vp_w5s : forall (usp : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (bregs rr usp gp tp t0 t1 t2 (wz 0) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
               F (wz VP_V) fc None m (seg_rom bsegs))
    (MS (bregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_RZ) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  unfold VP_RZ, VP_V in *.
  do 2 zstep. first [if_lit | if_false].
  apply evt_done. eexists. reflexivity.
Qed.

(** gz_comp's entry and its return (the inlined vacate); the error test after the vacate (B 0x99b7c); the formatting
    (B 0x99bec). *)
Definition VP_GC : Z := 0x9a984.
Definition VP_RC : Z := 0x99a80.
Definition VP_E : Z := 0x99b3c.
Definition VP_F : Z := 0x99bac.

(** gzvprintf's frame from its sp: three eight-byte spill slots, then s11 down to s0, then ra ([vp_frame]); with
    its slot at 16 written ([vp_frame1]: B spills &avail_in there before the NULL test), and with all three
    ([vp_frameS]: B's slots 0 / 8 hold err's shadow / &err while s0 / s8 serve the vacate). *)
Definition vp_frame (j0 j1 j2 : list byte) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [CB 8 j0; CB 8 j1; CB 8 j2; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
   C8 ra].
Definition vp_frame1 (j0 j1 : list byte) (w16 : word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [CB 8 j0; CB 8 j1; C8 w16; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
   C8 ra].
Definition vp_frameS (w0 w8 w16 : word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra : word) : list cell :=
  [C8 w0; C8 w8; C8 w16; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0;
   C8 ra].

Lemma vp_zx32 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma vp_sxb0 : sxb (Z_to_bv 8 0) = Z_to_bv 64 0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** The registers at the error test [VP_E] and on (B): s0 = err's shadow, s8 = &err (back from the spill slots),
    s4 = 1, s5 = &size, s6 = &next_in, s7 = &in, a5 = &avail_in, s10 = size's shadow, s11 = next_in's shadow. *)
Local Notation fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz ((A + 120) ≫ 3 + SHB)) (wz A) a0 a1 a2 a3 a4 (wz (A + 144)) a6 a7 s2 s3
       (wz 1) (wz (A + 40)) (wz (A + 136)) (wz (A + 48)) (wz (A + 120)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB))
       (wz ((A + 136) ≫ 3 + SHB)) t3 t4 t5 t6).

(** The inlined vacate, [next_in] NULL (right after gz_init): &avail_in spilled at 16, nothing to vacate; to the error
    test. *)
Lemma vp_w6z : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ai ti no ao to : Z) (zp1 zp2 j0 j1 j2 : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -128) (vp_frame j0 j1 j2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  rw_cells bsegs m (A + 136) (zs_head 0 ai ti no ao to zp1 zp2) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' : word),
      ms' = MS (fregs rr usp gp tp t0 t1 t2 a0' a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6)
               F (wz VP_E) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -128)
           (vp_frame1 j0 j1 (wz (A + 144)) cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ rw_cells bsegs m' A (head nxt mode size inp outp err)
      /\ rw_cells bsegs m' (A + 136) (zs_head 0 ai ti no ao to zp1 zp2)
      /\ munch [(usp + -128, usp + -104)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_V) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR LO SPH LOS HAlo GH ZP MI.
  unfold VP_V, VP_E, vp_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(usp + -128, usp + -104)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp + -128, usp + -104)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  do 5 zstep. first [if_lit | br K0].
  zstep.
  do 3 zstep.
  lstep.
  zstep. first [if_lit | if_true].
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold vp_frame1; exact FR|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The inlined vacate, the input within the first half ([next_in + avail_in <= in + size]): s0 / s8 spilled and back;
    the UBSan checks (next_in + avail_in and in + size do not wrap, in is not NULL) pass; to the error test. *)
Lemma vp_w6n : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ai ti no ao to : Z) (zp1 zp2 j0 j1 j2 : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -128) (vp_frame j0 j1 j2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  rw_cells bsegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < ni < 2 ^ 63 -> 0 <= ai < 2 ^ 32 -> 0 <= size < 2 ^ 31 -> 0 < inp < 2 ^ 63 -> ni + ai <= inp + size ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' a1' a2' a3' a4' : word),
      ms' = MS (fregs rr usp gp tp t0 t1 t2 a0' a1' a2' a3' a4' a6 a7 s2 s3 t3 t4 t5 t6)
               F (wz VP_E) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -128)
           (vp_frameS (wz ((A + 120) ≫ 3 + SHB)) (wz (A + 120)) (wz (A + 144))
                      cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ rw_cells bsegs m' A (head nxt mode size inp outp err)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2)
      /\ munch [(usp + -128, usp + -104)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_V) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR LO SPH LOS HAlo GH ZP Hni Hai Hsz Hinp Hle MI.
  unfold VP_V, VP_E, vp_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(usp + -128, usp + -104)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp + -128, usp + -104)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  do 5 zstep. first [if_lit | br K0].
  zstep.
  do 3 zstep.
  lstep.
  zstep. brf K1; [exfalso; clear - K1 Hni; Z.div_mod_to_equations; lia|].
  lstep. lstep.
  do 3 zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K2 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite (vp_zx32 ai) by lia.
  zstep. try rewrite zb_lxor_ones by lia. zstep. ubr K3.
  do 4 zstep. first [if_lit | br K4].
  zstep. try rewrite vp_sxb0. zstep. zstep. first [if_lit | br K5 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite (vp_zx32 size) by lia.
  zstep. zstep. ubr K6.
  do 4 zstep. ubr K7.
  zstep. zstep. brf K8; [| exfalso; clear - K8 Hni Hai Hsz Hinp Hle; Z.div_mod_to_equations; lia].
  zstep. zstep.
  apply evt_done. do 6 eexists. split; [reflexivity|].
  split; [unfold vp_frameS; exact FR|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The inlined vacate, the input past the first half: to gz_comp(state, Z_NO_FLUSH), its return at [VP_RC]
    (s0 = in's shadow, s8 = avail_in's shadow, s11 = next_in's; err's shadow and &err in the spill slots). *)
Lemma vp_w6c : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ai ti no ao to : Z) (zp1 zp2 j0 j1 j2 : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11
     t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -128) (vp_frame j0 j1 j2 cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  rw_cells bsegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < ni < 2 ^ 63 -> 0 <= ai < 2 ^ 32 -> 0 <= size < 2 ^ 31 -> 0 < inp < 2 ^ 63 -> inp + size < ni + ai ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a2' a3' a4' : word),
      ms' = MS (mkR (wz VP_RC) (wz (usp + -128)) gp tp t0 t1 t2 (wz ((A + 48) ≫ 3 + SHB)) (wz A) (wz A) (wz 0) a2' a3'
                    a4' (wz (A + 144)) a6 a7 s2 s3 (wz 1) (wz (A + 40)) (wz (A + 136)) (wz (A + 48))
                    (wz ((A + 144) ≫ 3 + SHB)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 136) ≫ 3 + SHB))
                    t3 t4 t5 t6)
               F (wz VP_GC) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -128)
           (vp_frameS (wz ((A + 120) ≫ 3 + SHB)) (wz (A + 120)) (wz (A + 144))
                      cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ rw_cells bsegs m' A (head nxt mode size inp outp err)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2)
      /\ munch [(usp + -128, usp + -104)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (bregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6)
        F (wz VP_V) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR LO SPH LOS HAlo GH ZP Hni Hai Hsz Hinp Hlt MI.
  unfold VP_V, VP_GC, VP_RC, vp_frame in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(usp + -128, usp + -104)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(usp + -128, usp + -104)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  do 5 zstep. first [if_lit | br K0].
  zstep.
  do 3 zstep.
  lstep.
  zstep. brf K1; [exfalso; clear - K1 Hni; Z.div_mod_to_equations; lia|].
  lstep. lstep.
  do 3 zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K2 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite (vp_zx32 ai) by lia.
  zstep. try rewrite zb_lxor_ones by lia. zstep. ubr K3.
  do 4 zstep. first [if_lit | br K4].
  zstep. try rewrite vp_sxb0. zstep. zstep. first [if_lit | br K5 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite (vp_zx32 size) by lia.
  zstep. zstep. ubr K6.
  do 4 zstep. ubr K7.
  zstep. zstep. brf K8; [exfalso; clear - K8 Hni Hai Hsz Hinp Hlt; Z.div_mod_to_equations; lia|].
  do 3 zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [unfold vp_frameS; exact FR|]. split; [exact GH|]. split; [exact ZP|].
  split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** gz_comp returned, nothing left ([avail_in = 0]): avail_in reloaded through the spill slot; [next_in = in];
    s8 / s0 back from the slots; to the error test. *)
Lemma vp_w7 : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ti no ao to : Z) (zp1 zp2 : list byte)
    (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 : word)
    F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m (usp + -128)
    (vp_frameS (wz ((A + 120) ≫ 3 + SHB)) (wz (A + 120)) (wz (A + 144))
               cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra) ->
  lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a0' a1' a2' : word),
      ms' = MS (fregs (wz VP_RC) usp gp tp t0 t1 t2 a0' a1' a2' a3 a4 a6 a7 s2 s3 t3 t4 t5 t6)
               F (wz VP_E) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -128)
           (vp_frameS (wz ((A + 120) ≫ 3 + SHB)) (wz (A + 120)) (wz (A + 144))
                      cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cra)
      /\ rw_cells bsegs m' A (head nxt mode size inp outp err)
      /\ rw_cells bsegs m' (A + 136) (zs_head inp 0 ti no ao to zp1 zp2)
      /\ munch [(A + 136, A + 144)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (mkR (wz VP_RC) (wz (usp + -128)) gp tp t0 t1 t2 (wz ((A + 48) ≫ 3 + SHB)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7 s2
             s3 (wz 1) (wz (A + 40)) (wz (A + 136)) (wz (A + 48)) (wz ((A + 144) ≫ 3 + SHB)) (wz SHB)
             (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 136) ≫ 3 + SHB)) t3 t4 t5 t6)
        F (wz VP_RC) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN FR LO SPH LOS HAlo GH ZP MI.
  unfold VP_RC, VP_E, vp_frameS in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 136, A + 144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 144)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb])].
  do 3 zstep. first [if_lit | br K1].
  zstep. rewrite ?vp_zx32 by lia.
  do 2 zstep. first [if_lit | if_true].
  do 2 zstep. first [if_lit | br K2].
  ls.
  zstep. zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact GH|]. split; [exact ZP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The head with its [again] word (bytes 76..79: pad0's 8..12) as a C4 cell, so that [lw] reads a word (
    [vp_hd_ag], GzBW/PGzputcB's [hd_again]). *)
Definition vp_hd_ag (nxt mode size inp outp err again : Z) : list cell :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); C4 (wz again);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].

Lemma vp_hd_again : forall (m : mem) (nxt mode size inp outp err again : Z),
  length pad0 = 16%nat -> length pad1 = 4%nat -> firstn 4 (skipn 8 pad0) = le4 (wz again) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) -> rw_cells bsegs m A (vp_hd_ag nxt mode size inp outp err again).
Proof.
  intros m nxt mode size inp outp err again LP0 LP1 HAG GH. unfold gz_head in GH.
  apply (rw_cells_recast m A _ _ GH).
  - unfold vp_hd_ag. cbn [cells_wf cell_wf]. rewrite ?length_firstn, ?length_skipn, LP0, LP1.
    repeat split; reflexivity.
  - unfold vp_hd_ag. cbn [cells_bytes cbytes]. rewrite HAG. reflexivity.
Qed.

(** The error test after the vacate: no error, or an error with EAGAIN pending: to the formatting (B: s4 = 1 sends an
    error to the again test at 0x99bd0). *)
Lemma vp_w8f : forall (Σ : rts RT) (usp nxt mode size inp outp err again : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (err = 0 \/ again <> 0) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a0' a1' a2' : word,
      ms' = MS (fregs rr usp gp tp t0 t1 t2 a0' a1' a2' a3 a4 a6 a7 s2 s3 t3 t4 t5 t6)
               F (wz VP_F) fc None m (seg_rom bsegs))
    (MS (fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6) F (wz VP_E) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH He LP0 LP1 HAG Hag HN MI.
  unfold VP_E, VP_F in *.
  pose proof (vp_hd_again m nxt mode size inp outp err again LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite sx32_wz by lia.
  destruct (Z.eq_dec err 0) as [E0|EN].
  - subst err. zstep. first [if_lit | if_true].
    apply evt_done. do 3 eexists. reflexivity.
  - zstep. brf K4.
    1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
        [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K4 by lia; lia]).
    destruct HN as [HN|HN]; [exfalso; exact (EN HN)|].
    zstep. first [if_lit | if_true].
    do 5 zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K6.
    1: (exfalso; apply HN; destruct (Z_lt_le_dec again 0) as [Hn|Hp];
        [replace (again mod 2 ^ 64) with (again + 2 ^ 64) in K6 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K6 by lia; lia]).
    apply evt_done. do 3 eexists. reflexivity.
Qed.

(** The error test after the vacate: an error and no EAGAIN pending: the handle's err, to the epilogue. *)
Lemma vp_w8x : forall (Σ : rts RT) (usp nxt mode size inp outp err : Z)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz 0) -> err <> 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2' : word,
      ms' = MS (fregs rr usp gp tp t0 t1 t2 (wz err) a1' a2' a3 a4 a6 a7 s2 s3 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom bsegs))
    (MS (fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6) F (wz VP_E) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH He LP0 LP1 HAG EN MI.
  unfold VP_E, VP_EP in *.
  pose proof (vp_hd_again m nxt mode size inp outp err 0 LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
      [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
      | rewrite Z.mod_small in K4 by lia; lia]).
  zstep. first [if_lit | if_true].
  do 5 zstep. first [if_lit | br K5].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_true].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** The formatting from [VP_N] on (next_in set); vsnprintf's entry and return; the accepted text (B 0x99d70);
    gz_vacate's entry and return. *)
Definition VP_N : Z := 0x99be8.
Definition VP_VSN : Z := 0x473c0.
Definition VP_RV : Z := 0x99cac.
Definition VP_A : Z := 0x99d30.
Definition VP_VAC : Z := 0x9a45c.
Definition VP_RVA : Z := 0x99d88.

(** The registers at [VP_N] (B): [fregs] with avail_in in a0 and avail_in's shadow in s4. *)
Local Notation nregs rr usp gp tp t0 t1 t2 ai a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz ((A + 120) ≫ 3 + SHB)) (wz A) (wz ai) a1 a2 a3 a4 (wz (A + 144)) a6 a7
       s2 s3 (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 40)) (wz (A + 136)) (wz (A + 48)) (wz (A + 120)) (wz SHB)
       (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 136) ≫ 3 + SHB)) t3 t4 t5 t6).

(** The formatting, nothing pending ([avail_in = 0]): [next_in = in]; to [VP_N]. *)
Lemma vp_w9z : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ti no ao to : Z) (zp1 zp2 : list byte)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a1' : word),
      ms' = MS (nregs rr usp gp tp t0 t1 t2 0 a1' a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6)
               F (wz VP_N) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (head nxt mode size inp outp err)
      /\ rw_cells bsegs m' (A + 136) (zs_head inp 0 ti no ao to zp1 zp2)
      /\ munch [(A + 136, A + 144)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6) F (wz VP_F) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN GH ZP MI.
  unfold VP_F, VP_N in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(A + 136, A + 144)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A + 136, A + 144)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  do 4 zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite ?vp_zx32 by lia.
  zstep. first [if_lit | if_false].
  do 4 zstep. first [if_lit | br K1].
  do 2 zstep. first [if_lit | br K2].
  zstep. ls.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact ZP|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** The formatting, input pending ([avail_in <> 0]): to [VP_N]. *)
Lemma vp_w9p : forall (Σ : rts RT) (usp nxt mode size inp outp err ni ai ti no ao to : Z) (zp1 zp2 : list byte)
    (rr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  rw_cells bsegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) -> 0 < ai < 2 ^ 32 -> mem_inv bsegs m ->
  evt bsegs (fun ms' =>
      ms' = MS (nregs rr usp gp tp t0 t1 t2 ai a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6)
               F (wz VP_N) fc None m (seg_rom bsegs))
    (MS (fregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6) F (wz VP_F) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH ZP Hai MI.
  unfold VP_F, VP_N in *. unfold gz_head in GH. unfold zs_head in ZP.
  do 4 zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite (vp_zx32 ai) by lia.
  zstep. brf K1; [| exfalso; clear - K1 Hai; Z.div_mod_to_equations; lia].
  apply evt_done. reflexivity.
Qed.

(** The registers at vsnprintf's return (B): s6 = next (then the byte's address), s4 = avail_in's shadow, s2 / s3 the
    va_list / the format. *)
Local Notation rregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz ((A + 120) ≫ 3 + SHB)) (wz A) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
       (wz ((A + 144) ≫ 3 + SHB)) (wz (A + 40)) s6 (wz (A + 48)) (wz (A + 120)) (wz SHB) (wz ((A + 40) ≫ 3 + SHB))
       (wz ((A + 136) ≫ 3 + SHB)) t3 t4 t5 t6).

(** From [VP_N]: next = in + (next_in - in) + avail_in with B's UBSan checks on the pointer arithmetic (in and
    next_in not NULL, next_in - in not wrapping, next and next + size - 1 not wrapping), next[size - 1] = 0 (the byte
    in [in], a live chunk [(Bi, N)]; its shadow 0, or a partial granule covering it), to vsnprintf(next, size, format,
    va), its return at [VP_RV]. *)
Lemma vp_w9v : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ai ti no ao to Bi N Ab : Z) (zp1 zp2 : list byte)
    (b bo : byte) (rr gp tp t0 t1 t2 a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) -> In (Bi, N) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  rw_cells bsegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < size < 2 ^ 31 -> 0 <= ai < 2 ^ 32 -> 0 < inp <= ni -> Ab = ni + ai + (size - 1) -> Ab < 2 ^ 47 ->
  Bi <= Ab < Bi + N ->
  bytes_at bsegs m (Ab ≫ 3 + SHB) [b] -> sh_ok b Ab -> rw_cells bsegs m Ab [C1 bo] ->
  (Ab + 1 <= A \/ A + 248 <= Ab) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a4' a5' a6' : word),
      ms' = MS (rregs (wz VP_RV) usp gp tp t0 t1 t2 (wz (ni + ai)) (wz size) s3 s2 a4' a5' a6' a7 s2 s3 (wz (ni + ai))
                      t3 t4 t5 t6)
               F (wz VP_VSN) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (head nxt mode size inp outp err)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2)
      /\ rw_cells bsegs m' Ab [C1 (Z_to_bv 8 0)]
      /\ munch [(Ab, Ab + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (nregs rr usp gp tp t0 t1 t2 ai a1 a2 a3 a4 a6 a7 s2 s3 t3 t4 t5 t6) F (wz VP_N) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN INB GH ZP Hsz Hai Hni EAb HAb HBi HB SB RB Hsep MI.
  unfold VP_N, VP_VSN, VP_RV in *. unfold gz_head in GH. unfold zs_head in ZP.
  pose proof (munch_refl [(Ab, Ab + 1)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(Ab, Ab + 1)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists Bi, N; split; [exact INB| lia]).
  pose proof (keep_intro _ INB) as KB. clear INB.
  (* in's and next_in's shadow tests; in, next_in *)
  do 4 zstep. first [if_lit | br K0].
  do 2 zstep. first [if_lit | br K1].
  zstep. zstep.
  (* snez a2,a1; seqz a3,a4; beq a2,a3: in and next_in both non-NULL (UBSan) *)
  do 3 zstep. ubr K2.
  (* sub a3,a4,a1; the subtraction's overflow test (UBSan) *)
  zstep. do 4 zstep. zstep. ubr K3.
  (* add a5,a4,a0; bltu a5,a4; snez / seqz / xor; beqz: next_in + avail_in (UBSan) *)
  zstep. zstep. ubr K4.
  do 4 zstep. ubr K5.
  (* size's shadow test; size *)
  do 2 zstep. try rewrite vp_sxb0. first [if_lit | br K6 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite sx32_wz by lia.
  (* next = in + (next_in - in) + avail_in; size - 1; next + size - 1 *)
  do 2 zstep. do 3 zstep. zstep.
  try rewrite (Z.mod_small (size + -1) 18446744073709551616) by lia.
  try rewrite (Z.mod_small (size + -1) 4294967296) by lia.
  (* bltu a0,s6; seqz / xor / beqz; beqz a1: the byte's address (UBSan) *)
  zstep. ubr K7.
  do 3 zstep. ubr K8.
  zstep. ubr K9.
  (* next = in + (next_in - in) + avail_in = next_in + avail_in; its last byte Ab *)
  try replace (inp + (ni + - inp) + ai + (size + -1)) with Ab in * by lia.
  try replace (inp + (ni + - inp) + ai) with (ni + ai) in * by lia.
  assert (LND : Z.land Ab 7 = Ab mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound Ab 8 ltac:(lia)) as NM.
  pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RDb.
  rewrite Z.add_0_r in RDb. cbn [firstn skipn] in RDb.
  do 2 zstep.
  destruct SB as [Sb0 | (Sb1 & Sb2)];
    [ assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b;
      zstep; zstep; first [if_lit | br K10]
    | assert (Es : sxb b = wz (bv_unsigned b))
        by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
            change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia);
      zstep; zstep; rewrite Es; br K10; zstep; rewrite ?LND; zstep; brf K11;
      [ | rewrite !signed_wz in K11 by lia; exfalso; lia ] ].
  all: ls.
  all: do 2 zstep; try rewrite vp_sxb0; first [if_lit | br K12 | (rewrite bv_eqb_refl; cbn [negb])].
  all: zstep; rewrite (vp_zx32 size) by lia.
  all: do 4 zstep.
  all: apply evt_done; do 4 eexists; split; [reflexivity|].
  all: split; [exact GH|]; split; [exact ZP|]; split; [exact RB|]; split; [exact MU|]; split; [exact WM| exact MI].
Qed.

(** vsnprintf returned 0: the epilogue, 0 in a0. *)
Lemma vp_w10z : forall (usp : Z) (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = MS (rregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6)
                              F (wz VP_EP) fc None m (seg_rom bsegs))
    (MS (rregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6) F (wz VP_RV) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros MI. unfold VP_RV, VP_EP.
  zstep. first [if_lit | if_true].
  apply evt_done. reflexivity.
Qed.

(** The text did not fit (len >= size): the epilogue, 0 in a0 (B: through 0x99d30). *)
Lemma vp_w10b : forall (Σ : rts RT) (usp nxt mode size inp outp err len : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  0 < len < 2 ^ 31 -> 0 < size < 2 ^ 31 -> size <= len -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' : word,
      ms' = MS (rregs rr usp gp tp t0 t1 t2 (wz 0) a1' a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom bsegs))
    (MS (rregs rr usp gp tp t0 t1 t2 (wz len) a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6) F (wz VP_RV) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hlen Hsz Hle MI.
  unfold VP_RV, VP_EP. unfold gz_head in GH.
  zstep. brf K0; [exfalso; clear - K0 Hlen; Z.div_mod_to_equations; lia|].
  zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K1 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2; [| exfalso; clear - K2 Hlen Hsz Hle; Z.div_mod_to_equations; lia].
  zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** The text fit (0 < len < size) and next[size - 1] is 0: to [VP_A], s6 = the byte's address (B: next + size - 1
    does not wrap, UBSan).  The byte's shadow is 0, or a partial granule covering it (the slow check passes). *)
Lemma vp_w10a : forall (Σ : rts RT) (usp nxt mode size inp outp err nx len Ab : Z) (b : byte)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  0 < len < 2 ^ 31 -> 0 < size < 2 ^ 31 -> len < size ->
  Ab = nx + (size - 1) -> 0 <= nx -> Ab < 2 ^ 47 ->
  bytes_at bsegs m (Ab ≫ 3 + SHB) [b] -> sh_ok b Ab -> rw_cells bsegs m Ab [C1 (Z_to_bv 8 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2' : word,
      ms' = MS (rregs rr usp gp tp t0 t1 t2 (wz len) a1' a2' a3 a4 a5 a6 a7 s2 s3 (wz Ab) t3 t4 t5 t6)
               F (wz VP_A) fc None m (seg_rom bsegs))
    (MS (rregs rr usp gp tp t0 t1 t2 (wz len) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz nx) t3 t4 t5 t6) F (wz VP_RV) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH Hlen Hsz Hlt EAb Hnx HAb HB SB RB MI.
  unfold VP_RV, VP_A. unfold gz_head in GH.
  zstep. brf K0; [exfalso; clear - K0 Hlen; Z.div_mod_to_equations; lia|].
  zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K1 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K2; [exfalso; clear - K2 Hlen Hsz Hlt; Z.div_mod_to_equations; lia|].
  do 3 zstep.
  try rewrite (Z.mod_small (size + -1) 18446744073709551616) by lia.
  try rewrite (Z.mod_small (size + -1) 4294967296) by lia.
  (* not a2,s6; bltu a2,a1: next + size - 1 does not wrap (UBSan) *)
  zstep. try rewrite zb_lxor_ones by lia. zstep. ubr K3.
  zstep.
  replace (nx + (size + -1)) with Ab by lia.
  assert (LND : Z.land Ab 7 = Ab mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound Ab 8 ltac:(lia)) as NM.
  pose proof (bytes_at_ov_read bsegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RDb.
  rewrite Z.add_0_r in RDb. cbn [firstn skipn] in RDb.
  do 2 zstep.
  destruct SB as [Sb0 | (Sb1 & Sb2)].
  - assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity). subst b.
    zstep. zstep. first [if_lit | br K4].
    zstep. zstep. first [if_lit | br K5].
    apply evt_done. do 2 eexists. reflexivity.
  - assert (Es : sxb b = wz (bv_unsigned b))
      by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
          change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia).
    zstep. zstep. rewrite Es. br K4. zstep. rewrite ?LND. zstep. brf K5;
      [| rewrite !signed_wz in K5 by lia; exfalso; lia].
    zstep. zstep. first [if_lit | br K6].
    apply evt_done. do 2 eexists. reflexivity.
Qed.

(** The registers at gz_vacate's call and return (B): s0 = len, s2 = &x.pos, s3 = its shadow, s4 = avail_in's shadow,
    s5 = err's shadow, s6 = the byte's address. *)
Local Notation wregs rr usp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len s6 t3 t4 t5 t6 :=
  (mkR rr (wz (usp + -128)) gp tp t0 t1 t2 (wz len) (wz A) a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 16))
       (wz ((A + 16) ≫ 3 + SHB)) (wz ((A + 144) ≫ 3 + SHB)) (wz ((A + 120) ≫ 3 + SHB)) s6 (wz (A + 48)) (wz (A + 120))
       (wz SHB) (wz ((A + 40) ≫ 3 + SHB)) (wz ((A + 136) ≫ 3 + SHB)) t3 t4 t5 t6).

(** From [VP_A] (the text accepted): avail_in += len, x.pos += len (B: the signed overflow test on x.pos + len,
    UBSan), to gz_vacate(state), its return at [VP_RVA]. *)
Lemma vp_w11 : forall (Σ : rts RT) (usp lo nxt mode size inp outp err ni ai ti no ao to len : Z) (zp1 zp2 : list byte)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) ->
  rw_cells bsegs m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  0 < len < 2 ^ 31 -> 0 <= ai < 2 ^ 31 -> - 2 ^ 62 <= pos -> pos + len <= 2 ^ 62 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (a1' a2' a3' : word),
      ms' = MS (wregs (wz VP_RVA) usp gp tp t0 t1 t2 (wz A) a1' a2' a3' a4 a5 a6 a7 len s6 t3 t4 t5 t6)
               F (wz VP_VAC) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' A (gz_head have nxt (pos + len) mode fd path size want inp outp direct how start eof past
                                     level strategy reset skip seek err msg pad0 pad1)
      /\ rw_cells bsegs m' (A + 136) (zs_head ni (ai + len) ti no ao to zp1 zp2)
      /\ munch [(A, A + 184)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (MS (rregs rr usp gp tp t0 t1 t2 (wz len) a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 t3 t4 t5 t6) F (wz VP_A) fc None m
        (seg_rom bsegs)).
Proof.
  intros until m. intros HA LOW IN GH ZP Hlen Hai Hp0 Hp1 MI.
  unfold VP_A, VP_VAC, VP_RVA in *. unfold gz_head in GH |- *. unfold zs_head in ZP |- *.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(A, A + 184)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact IN| lia]).
  zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep.
  ls.
  zstep.
  do 2 zstep. first [if_lit | br K1].
  do 2 zstep.
  (* slt a2,a1,a2; slti a3,a0,0; bne a3,a2: x.pos + len does not overflow (UBSan) *)
  do 3 zstep. ubr K2.
  do 2 zstep.
  do 2 zstep. first [if_lit | br K3].
  ls.
  do 2 zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption| eassumption].
Qed.

(** gz_vacate returned (the flag false): no error, or an error with EAGAIN pending: the epilogue, len in a0. *)
Lemma vp_w12l : forall (Σ : rts RT) (usp nxt mode size inp outp err again len : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (err = 0 \/ again <> 0) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2' : word,
      ms' = MS (wregs rr usp gp tp t0 t1 t2 (wz len) a1' a2' a3 a4 a5 a6 a7 len s6 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom bsegs))
    (MS (wregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 len s6 t3 t4 t5 t6)
        F (wz VP_RVA) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH He LP0 LP1 HAG Hag HN MI.
  unfold VP_RVA, VP_EP in *.
  pose proof (vp_hd_again m nxt mode size inp outp err again LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  zstep. first [if_lit | if_true].
  zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite sx32_wz by lia.
  destruct (Z.eq_dec err 0) as [E0|EN].
  - subst err. zstep. first [if_lit | if_true].
    do 2 zstep.
    apply evt_done. do 2 eexists. reflexivity.
  - zstep. brf K4.
    1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
        [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K4 by lia; lia]).
    destruct HN as [HN|HN]; [exfalso; exact (EN HN)|].
    do 5 zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K6.
    1: (exfalso; apply HN; destruct (Z_lt_le_dec again 0) as [Hn|Hp];
        [replace (again mod 2 ^ 64) with (again + 2 ^ 64) in K6 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K6 by lia; lia]).
    do 2 zstep.
    apply evt_done. do 2 eexists. reflexivity.
Qed.

(** gz_vacate returned (the flag false): an error and no EAGAIN pending: the epilogue, the handle's err in a0. *)
Lemma vp_w12x : forall (Σ : rts RT) (usp nxt mode size inp outp err len : Z)
    (rr gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells bsegs m A (head nxt mode size inp outp err) -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz 0) -> err <> 0 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists a1' a2' : word,
      ms' = MS (wregs rr usp gp tp t0 t1 t2 (wz err) a1' a2' a3 a4 a5 a6 a7 len s6 t3 t4 t5 t6)
               F (wz VP_EP) fc None m (seg_rom bsegs))
    (MS (wregs rr usp gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 len s6 t3 t4 t5 t6)
        F (wz VP_RVA) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HA IN GH He LP0 LP1 HAG EN MI.
  unfold VP_RVA, VP_EP in *.
  pose proof (vp_hd_again m nxt mode size inp outp err 0 LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  zstep. first [if_lit | if_true].
  zstep. try rewrite vp_sxb0. zstep. first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb])].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
      [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
      | rewrite Z.mod_small in K4 by lia; lia]).
  do 5 zstep. first [if_lit | br K5].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_true].
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** From the entry, a handle not writing, or with an error and no EAGAIN pending: the frame, the tests (B: the
    handle's alignment arm, closed from [HA8]), to the epilogue with Z_STREAM_ERROR (-2) in a0 ([vp_w0x]). *)
Lemma vp_w0x : forall (Σ : rts RT) (usp lo nxt mode size inp outp err again : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (head nxt mode size inp outp err) ->
  - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (mode <> GZ_WRITE \/ (err <> 0 /\ again = 0)) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (j0 j1 j2 : list byte)
                               (r0 t0' t1' t2' x0 x1 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3' t4' t5' t6' : word),
      ms' = MS (mkR r0 (wz (usp + -128)) gp tp t0' t1' t2' x0 x1 (wz (-2)) b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9
                    x10 x11 t3' t4' t5' t6')
               F (wz VP_EP) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -128)
      /\ munch [(usp - 128, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc VP m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH Hm He LP0 LP1 HAG Hag HN MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, VP, VP_EP, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *. unfold GZ_WRITE in HN.
  pose proof (vp_hd_again m nxt mode size inp outp err again LP0 LP1 HAG GH) as GH'. clear GH. unfold vp_hd_ag in GH'.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 128, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  (* mv s1,a0; li a0,-2; beqz s1 *)
  do 3 zstep. br K0.
  (* mv s3,a1; B (UBSan): and a1,s1,7; bnez a1 -> the trap at 0x99e90 (from HA8) *)
  do 3 zstep. ubr Kal.
  (* mv s2,a2; the shadow base; the check on mode; lw mode *)
  do 9 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep. brf K2.
  1: (apply evt_done; do 31 eexists; split; [reflexivity|];
      split; [unfold vp_frame; exact FR|]; split; [exact ST|];
      split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]; split; [exact WM| exact MI]).
  apply mod64_int_eq_l in K2; [|lia|lia].
  destruct HN as [HN|(HE & HAG0)]; [exfalso; exact (HN K2)|].
  (* the check on err; lw err *)
  do 5 zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  1: (exfalso; apply HE; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
      [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
      | rewrite Z.mod_small in K4 by lia; lia]).
  subst again.
  (* the check on again; lw again; beqz: to the epilogue *)
  do 5 zstep. first [if_lit | br K5].
  zstep. rewrite ?sx32_wz by lia.
  zstep. first [if_lit | if_true].
  apply evt_done; do 31 eexists; split; [reflexivity|].
  split; [unfold vp_frame; exact FR|]. split; [exact ST|].
  split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

(** From the entry, a writing handle with no error, or an error with EAGAIN pending: the frame, the tests, to
    gz_error(state, Z_OK, NULL), its return at [VP_RE] (B: s1 = the state, s2 = va, s3 = the format, s8 = &err, s0 its
    shadow, s9 the shadow base) ([vp_w0e]). *)
Lemma vp_w0e : forall (Σ : rts RT) (usp lo nxt size inp outp err again : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  stk bsegs m lo usp -> lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> A + 248 <= lo ->
  client_consts m -> rw_cells bsegs m A (head nxt GZ_WRITE size inp outp err) ->
  - 2 ^ 31 <= err < 2 ^ 31 ->
  length pad0 = 16%nat -> length pad1 = 4%nat ->
  firstn 4 (skipn 8 pad0) = le4 (wz again) -> - 2 ^ 31 <= again < 2 ^ 31 ->
  (err = 0 \/ again <> 0) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (j0 j1 j2 : list byte) (t0' t1' t2' t3' t4' t5' t6' : word),
      ms' = MS (mkR (wz VP_RE) (wz (usp + -128)) gp tp t0' t1' t2' (wz ((A + 120) ≫ 3 + SHB)) (wz A) (wz A) (wz 0) (wz 0)
                    a3 a4 a5 a6 a7 a2 a1 s4 s5 s6 s7 (wz (A + 120)) (wz SHB) s10 s11 t3' t4' t5' t6')
               F (wz VP_ERR) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -128)
      /\ munch [(usp - 128, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc VP m).
Proof.
  intros until m. intros HA LOW IN ST LO SPH LOS HAlo CC GH He LP0 LP1 HAG Hag HN MI.
  destruct CC as (G1 & G2 & _ & _).
  unfold entry_st, VP, VP_ERR, VP_RE, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof (vp_hd_again m nxt GZ_WRITE size inp outp err again LP0 LP1 HAG GH) as GH'. clear GH.
  unfold vp_hd_ag, GZ_WRITE in GH'.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 128, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  do 3 zstep. br K0.
  do 3 zstep. ubr Kal.
  do 9 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep. first [if_lit | br K2].
  do 5 zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  destruct (Z.eq_dec err 0) as [E0|EN].
  - subst err. zstep. first [if_lit | if_true].
    do 4 zstep.
    apply evt_done. do 11 eexists. split; [reflexivity|].
    split; [unfold vp_frame; exact FR|]. split; [exact ST|].
    split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]. split; [exact WM| exact MI].
  - zstep. brf K4.
    1: (exfalso; apply EN; destruct (Z_lt_le_dec err 0) as [Hn|Hp];
        [replace (err mod 2 ^ 64) with (err + 2 ^ 64) in K4 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K4 by lia; lia]).
    destruct HN as [HN|HN]; [exfalso; exact (EN HN)|].
    do 5 zstep. first [if_lit | br K5].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K6.
    1: (exfalso; apply HN; destruct (Z_lt_le_dec again 0) as [Hn|Hp];
        [replace (again mod 2 ^ 64) with (again + 2 ^ 64) in K6 by (apply Z.mod_unique with (-1); lia); lia
        | rewrite Z.mod_small in K6 by lia; lia]).
    do 4 zstep.
    apply evt_done. do 11 eexists. split; [reflexivity|].
    split; [unfold vp_frame; exact FR|]. split; [exact ST|].
    split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

End VWalks.

Section VNull.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** From the entry with a NULL handle: the frame, [beqz s1], to the epilogue with Z_STREAM_ERROR (-2) in a0. *)
Lemma vp_w0null : forall (Σ : rts RT) (usp lo : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk bsegs m lo usp -> lo <= usp - 128 -> usp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : mem) (j0 j1 j2 : list byte)
                               (r0 t0' t1' t2' x0 x1 b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3' t4' t5' t6' : word),
      ms' = MS (mkR r0 (wz (usp + -128)) gp tp t0' t1' t2' x0 x1 (wz (-2)) b1 b2 b3 b4 b5 b6 b7 x2 x3 x4 x5 x6 x7 x8 x9
                    x10 x11 t3' t4' t5' t6')
               F (wz VP_EP) fc None m' (seg_rom bsegs)
      /\ rw_cells bsegs m' (usp + -128) (vp_frame j0 j1 j2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)
      /\ stk bsegs m' lo (usp + -128)
      /\ munch [(usp - 128, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m')
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc VP m).
Proof.
  intros until m. intros HA LOW ST LO SPH LOS MI.
  unfold entry_st, VP, VP_EP in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (AM : forall m', munch [(usp - 128, usp)] m m' -> wmono bsegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; left; unfold USTACK_TOP in *; lia).
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  do 3 zstep. first [if_lit | if_true].
  apply evt_done; do 31 eexists; split; [reflexivity|].
  split; [unfold vp_frame; exact FR|]. split; [exact ST|].
  split; [first [exact MU | replace (usp - 128) with (usp + -128) by lia; exact MU]|]. split; [exact WM| exact MI].
Qed.

End VNull.
