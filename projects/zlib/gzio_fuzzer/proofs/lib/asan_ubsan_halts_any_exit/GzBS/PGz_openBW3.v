(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBW3 — gz_open's machine stretches on gzio's ASan image, part 3

    Around the mode loop (PGz_openBW2), zlib 1.4's code:
    - [goA_w2]: from the mode string's first check (0x87728: its shadow byte, full or partial) and first byte
      (0x87738) to the loop head 0x877b0 with that byte in t5 and the loop's constants set (8 / 16 / 24 / 32 (sp) the
      state fields' granule bounds; t1 GZ_WRITE, t2 1, t3 9, t4 77, s1 GZ_READ, s7 4, s9 0x800, s10 the jump table,
      ra -1), or, for the empty mode, through the mode test at 0x879b8 (mode GZ_NONE) to the free of the state at
      0x87ccc. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import PGz_openBW1 PGz_openBW2.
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
Local Ltac solve_load_md :=
  match goal with
  | RD : ov_read_bytes ?s ?m ?a 1 = Some _ |- context [ov_read_bytes ?s ?m ?a 1] => rewrite RD; fold_lit_load; load_post
  | RD : ov_read_bytes ?s ?m ?a 1 = Some _ |- context [ov_read_bytes ?s ?m ?a 1] => idtac
  end.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_md ].

(** A shadow check's branch: its loaded byte is a literal (0), so [if_lit] decides it; or [zstep] already did. *)
Local Ltac chk K := first [if_lit | br K | idtac].

Section Around.

Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (lo usp P Mo A : Z).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 gp tp : word).
Variables (F : bvmap 5 word) (fc : bv 32).

Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis LO : lo <= usp - 176.
Hypothesis SPH : usp + 16 <= USTACK_TOP.

Lemma goA3_sxb0 : sxb (Z_to_bv 8 0) = Z_to_bv 64 0.
Proof. rewrite goA_sxb; [|rewrite goA_u8; lia]. rewrite goA_u8 by lia. reflexivity. Qed.

Lemma rw_cells_recast3 : forall m B0 cs cs', rw_cells bsegs m B0 cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells bsegs m B0 cs'.
Proof.
  intros m B0 cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Local Notation fr1 := (goA_fr1 A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11).
Local Notation lms := (goA_lms usp P A gp tp F fc).

(** one cell of a frame, by itself (B keeps GZ_WRITE in the frame's word at 64; the loop reads it). *)
Lemma goA_rw_slot : forall m B0 pre c post, rw_cells bsegs m B0 (pre ++ c :: post) ->
  rw_cells bsegs m (B0 + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m B0 pre c post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [Hw1 [Hwc Hw2]].
  rewrite cells_bytes_app in Hb. apply (proj1 (bytes_at_app bsegs _ _ _ _)) in Hb. destruct Hb as [_ Hb2].
  cbn [cells_bytes] in Hb2. apply (proj1 (bytes_at_app bsegs _ _ _ _)) in Hb2. destruct Hb2 as [Hb2 _].
  rewrite (cells_bytes_length pre Hw1) in Hb2.
  destruct Hw as (H0 & H1 & H2). rewrite cells_size_app in H1, H2. cbn [cells_size] in H1, H2.
  split; [split; [cbn; split; [exact Hwc| exact I]| cbn [cells_bytes]; rewrite app_nil_r; exact Hb2]|].
  cbn [cells_size]. rewrite Nat.add_0_r.
  split; [lia|]. split; [lia|].
  intros i Hi. specialize (H2 (Z.of_nat (cells_size pre) + i) ltac:(lia)). rewrite Z.add_assoc in H2. exact H2.
Qed.

Definition goA_fq (j0 : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
                    (m' : mem) (k8 k16 k24 k64 : list byte) (md dr lvl strat : Z)
                    (b0 b1 b2 b3 b4 b4b b5 : list byte),
    ms' = MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                  s11 t3 t4 t5 t6)
             F (wz GOA_PLUS) fc None m' (seg_rom bsegs)
    /\ bv_unsigned s0 < 2 ^ 46
    /\ rw_cells bsegs m' (usp + -176) (fr1 j0 k8 k16 k24 k64)
    /\ rw_cells bsegs m' A (goA_cells md dr lvl strat b0 b1 b2 b3 b4 b4b b5)
    /\ stk bsegs m' lo (usp + -176) /\ munch [(usp - 176, usp); (A, A + 248)] m m' /\ wmono bsegs m m'
    /\ mem_inv bsegs m'.

(** At the loop head with the mode's first byte [c] (in t6), its address Mo in s5 and Mo + 1 in a4; the frame
    (0 / 8 / 16 / 64 now the loop's granule bounds and GZ_WRITE, as bytes) and its GZ_WRITE word by itself. *)
Definition goA_lq (j0 : list byte) (c : Z) (b0 b1 b2 b3 b4 b4b b5 : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (vra va1 vs6 : word) (m' : mem) (k0 k8 k16 k24 k64 : list byte),
    ms' = lms GOA_LH mode0 Mo vra va1 vs6 (wz c) m'
    /\ rw_cells bsegs m' (usp + -176) (fr1 k0 k8 k16 k24 k64)
    /\ rw_cells bsegs m' (usp + -112) [C8 (wz 31153)]
    /\ rw_cells bsegs m' A (goA_lcells mode0 b0 b1 b2 b3 b4 b4b b5)
    /\ stk bsegs m' lo (usp + -176) /\ munch [(usp - 176, usp); (A, A + 248)] m m' /\ wmono bsegs m m'
    /\ mem_inv bsegs m'.

Definition goA_w2_post (mode : list Z) (j0 : list byte) (b0 b1 b2 b3 b4 b4b b5 : list byte) (m : mem)
    : machine_state -> Prop :=
  match mode with
  | [] => goA_fq j0 m
  | c :: _ => goA_lq j0 c b0 b1 b2 b3 b4 b4b b5 m
  end.

(** GZ_WRITE's word of the loop's frame, by itself. *)
Lemma goA_h64 : forall m (c0 c8 c16 c24 c32 c40 c48 c56 : cell) post,
  rw_cells bsegs m (usp + -176)
    (c0 :: c8 :: c16 :: c24 :: c32 :: c40 :: c48 :: c56 :: C8 (wz 31153) :: post) ->
  csize c0 = 8%nat -> csize c8 = 8%nat -> csize c16 = 8%nat -> csize c24 = 8%nat -> csize c32 = 8%nat ->
  csize c40 = 8%nat -> csize c48 = 8%nat -> csize c56 = 8%nat ->
  rw_cells bsegs m (usp + -112) [C8 (wz 31153)].
Proof.
  intros m c0 c8 c16 c24 c32 c40 c48 c56 post H E0 E8 E16 E24 E32 E40 E48 E56.
  pose proof (goA_rw_slot m (usp + -176) [c0; c8; c16; c24; c32; c40; c48; c56] (C8 (wz 31153)) post H) as S.
  cbn [cells_size] in S. rewrite E0, E8, E16, E24, E32, E40, E48, E56 in S. cbn [Nat.add] in S.
  replace (usp + -176 + Z.of_nat 64) with (usp + -112) in S by lia. exact S.
Qed.

(** B's mode field shadow address is below 2^46. *)
Lemma goA3_s0 : 0 <= A -> A + 248 < 2 ^ 47 -> bv_unsigned (wz ((A + 24) ≫ 3 + SHB)) < 2 ^ 46.
Proof.
  intros H0 H1. unfold SHB.
  assert (E : (A + 24) ≫ 3 = (A + 24) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  rewrite E.
  assert (B : 0 <= (A + 24) / 8 <= 2 ^ 44) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]).
  rewrite unsigned_lit by lia. lia.
Qed.

(** The mode string's first check, its first byte, and the loop's set-up (or the empty mode's exit). *)
Lemma goA_w2 : forall (Σ : rts RT) (mode : list Z) (t0 t1 t2 a1 a4 t3 t4 t5 t6 : word) (m : mem)
    (j0 j8 j16 j24 j64 b0 b1 b2 b3 b4 b4b b5 : list byte),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo ->
  rw_cells bsegs m (usp + -176) (fr1 j0 j8 j16 j24 j64) -> stk bsegs m lo (usp + -176) ->
  rw_cells bsegs m A (goA_cells 0 0 (-1) 0 b0 b1 b2 b3 b4 b4b b5) ->
  Forall (fun x => 0 < x < 256) mode -> 0 <= Mo -> Mo + zlen mode + 1 < 2 ^ 47 ->
  bytes_at bsegs m Mo (gz_bytes (mode ++ [0])) -> acc bsegs m Mo (zlen mode + 1) -> mem_inv bsegs m ->
  evt bsegs (goA_w2_post mode j0 b0 b1 b2 b3 b4 b4b b5 m)
    (MS (mkR (wz GOA_M1) (wz (usp + -176)) gp tp t0 t1 t2 (wz ((A + 24) ≫ 3 + SHB)) cs1 (wz A) a1 (wz (A + 96))
             (wz (A + 100)) a4 (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 96) ≫ 3 + SHB)) (wz ((A + 100) ≫ 3 + SHB))
             (wz (A + 24)) (wz (-1)) (wz P) (wz Mo) cs6 (wz (A + 64)) (wz SHB) cs9 cs10 cs11 t3 t4 t5 t6)
        F (wz GOA_C1) fc None m (seg_rom bsegs)).
Proof using AF LOS LO SPH.
  intros Σ mode t0 t1 t2 a1 a4 t3 t4 t5 t6 m j0 j8 j16 j24 j64 b0 b1 b2 b3 b4 b4b b5.
  intros HA LOW IN HA0 HA16 HAlo FR ST HB Hmode HMo HMh BA ACC MI.
  assert (HS0 : bv_unsigned (wz ((A + 24) ≫ 3 + SHB)) < 2 ^ 46)
    by (apply goA3_s0; unfold USTACK_TOP in *; lia).
  unfold GOA_M1, GOA_C1 in *.
  destruct (ACC 0 ltac:(unfold zlen; destruct mode; cbn; lia)) as (b & Hb & Hok).
  rewrite Z.add_0_r in Hb. unfold shad in Hb.
  assert (RD : forall bb, bytes_at bsegs m (Mo / 8 + SHB) [bb] ->
            ov_read_bytes bsegs m (wz ((Mo mod 18446744073709551616) ≫ 3 + SHB)) 1 = Some [bb]).
  { intros bb H. apply (u8ro_read bsegs m (Mo / 8 + SHB) [bb] 0 bb); [exact H| reflexivity| lia|].
    unfold wa. f_equal. rewrite Z.mod_small by (unfold zlen in HMh; destruct mode; cbn in HMh; lia).
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia. }
  unfold shad in Hok. unfold goA_cells in HB.
  assert (RM : forall c rest, mode = c :: rest \/ (mode = [] /\ c = 0 /\ rest = []) ->
            ov_read_bytes bsegs m (wz Mo) 1 = Some [Z_to_bv 8 c]).
  { intros c rest Hc. apply (u8ro_read bsegs m Mo (gz_bytes (mode ++ [0])) 0 (Z_to_bv 8 c)); [exact BA| | lia|].
    - destruct Hc as [->|(-> & -> & ->)]; reflexivity.
    - unfold wa. f_equal. lia. }
  destruct Hok as [H0|(H1 & H2)].
  - assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Z_to_bv_unsigned; exact H0).
    subst b. pose proof (RD _ Hb) as RD0. clear RD.
    zstep. zstep. zstep. zstep. rewrite ?goA3_sxb0. chk K0.
    destruct mode as [|c rest].
    + pose proof (RM 0 [] (or_intror (conj eq_refl (conj eq_refl eq_refl)))) as RM0.
      do 4 zstep. chk K1.
      do 3 zstep. chk K2.
      do 4 zstep. chk K3. zstep. chk K4.
      apply evt_done. unfold goA_w2_post, goA_fq.
      do 28 eexists. exists j8, j16, j24, j64, 0, 0, (-1), 0, b0, b1, b2, b3, b4, b4b, b5.
      split; [reflexivity|].
      split; [exact HS0|].
      split; [unfold fr1; eassumption|]. split; [unfold goA_cells; eassumption|]. split; [exact ST|].
      split; [replace (usp - 176) with (usp + -176) by lia; exact (munch_refl _ m)|].
      split; [exact (wmono_refl bsegs m)| exact MI].
    + pose proof (RM c rest (or_introl eq_refl)) as RM0.
      assert (Hc : 0 < c < 256) by (inversion Hmode; assumption).
      do 4 zstep. br K1; try (rewrite goA_u8 in K1 by lia; lia).
      pose proof (munch_refl [(usp - 176, usp); (A, A + 248)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
      (* B's loop set-up (0x87aec .. 0x87b48): 64(sp) := GZ_WRITE, the granule bounds to 16 / 8 / 0(sp) *)
      unfold goA_fr1 in FR. zstep. zstep. lstep. do 13 zstep. lstep. do 2 zstep. lstep. zstep. lstep. do 2 zstep.
      rewrite goA_u8 by lia.
      pose proof (proj1 (proj1 FR)) as Wf. cbn in Wf. destruct Wf as (_ & _ & _ & W24 & _).
      pose proof (goA_h64 _ _ _ _ _ _ _ _ _ _ FR eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
        as H64.
      apply evt_done. unfold goA_w2_post, goA_lq.
      do 4 eexists.
      match goal with H : rw_cells _ _ (usp + -176) (C8 ?v0 :: C8 ?v1 :: C8 ?v2 :: CB _ _ :: _) |- _ =>
        exists (le8 v0), (le8 v1), (le8 v2), j24, (le8 (wz 31153)) end.
      split; [reflexivity|].
      split; [unfold goA_fr1; eapply rw_cells_recast3; [exact FR | cbn; repeat first [split | exact I | reflexivity | exact W24] | cbn; reflexivity]|].
      split; [exact H64|].
      split; [unfold goA_lcells, goA_cells; cbn; eassumption|]. split; [eassumption|].
      split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM|]. exact MI.
  - pose proof (RD _ Hb) as RD0. clear RD.
    assert (Hsx : sxb b = wz (bv_unsigned b)) by (apply goA_sxb; lia).
    do 4 zstep. rewrite Hsx.
    br K0; try (intro Hz; apply bv_eq in Hz; rewrite !Z_to_bv_unsigned in Hz; lia).
    do 2 zstep.
    assert (EM : Z.land (Mo mod 18446744073709551616) 7 = Mo mod 8)
      by (rewrite Z.mod_small; [apply goA_land7; lia | unfold zlen in HMh; destruct mode; cbn in HMh; lia]).
    pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. cbn [Z.of_N] in Rb.
    br K00. all: try (exfalso; rewrite EM in K00; rewrite !goA_signed in K00 by lia; lia).
    destruct mode as [|c rest].
    + pose proof (RM 0 [] (or_intror (conj eq_refl (conj eq_refl eq_refl)))) as RM0.
      do 4 zstep. chk K1.
      do 3 zstep. chk K2.
      do 4 zstep. chk K3. zstep. chk K4.
      apply evt_done. unfold goA_w2_post, goA_fq.
      do 28 eexists. exists j8, j16, j24, j64, 0, 0, (-1), 0, b0, b1, b2, b3, b4, b4b, b5.
      split; [reflexivity|].
      split; [exact HS0|].
      split; [unfold fr1; eassumption|]. split; [unfold goA_cells; eassumption|]. split; [exact ST|].
      split; [replace (usp - 176) with (usp + -176) by lia; exact (munch_refl _ m)|].
      split; [exact (wmono_refl bsegs m)| exact MI].
    + pose proof (RM c rest (or_introl eq_refl)) as RM0.
      assert (Hc : 0 < c < 256) by (inversion Hmode; assumption).
      do 4 zstep. br K1; try (rewrite goA_u8 in K1 by lia; lia).
      pose proof (munch_refl [(usp - 176, usp); (A, A + 248)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
      (* B's loop set-up (0x87aec .. 0x87b48): 64(sp) := GZ_WRITE, the granule bounds to 16 / 8 / 0(sp) *)
      unfold goA_fr1 in FR. zstep. zstep. lstep. do 13 zstep. lstep. do 2 zstep. lstep. zstep. lstep. do 2 zstep.
      rewrite goA_u8 by lia.
      pose proof (proj1 (proj1 FR)) as Wf. cbn in Wf. destruct Wf as (_ & _ & _ & W24 & _).
      pose proof (goA_h64 _ _ _ _ _ _ _ _ _ _ FR eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
        as H64.
      apply evt_done. unfold goA_w2_post, goA_lq.
      do 4 eexists.
      match goal with H : rw_cells _ _ (usp + -176) (C8 ?v0 :: C8 ?v1 :: C8 ?v2 :: CB _ _ :: _) |- _ =>
        exists (le8 v0), (le8 v1), (le8 v2), j24, (le8 (wz 31153)) end.
      split; [reflexivity|].
      split; [unfold goA_fr1; eapply rw_cells_recast3; [exact FR | cbn; repeat first [split | exact I | reflexivity | exact W24] | cbn; reflexivity]|].
      split; [exact H64|].
      split; [unfold goA_lcells, goA_cells; cbn; eassumption|]. split; [eassumption|].
      split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM|]. exact MI.
Qed.

End Around.
