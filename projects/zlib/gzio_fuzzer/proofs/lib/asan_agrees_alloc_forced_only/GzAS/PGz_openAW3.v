(* SPDX-License-Identifier: MIT *)
(** * GzAS.PGz_openAW3 — gz_open's machine stretches on gzio's ASan image, part 3

    Around the mode loop (PGz_openAW2), zlib 1.4's code:
    - [goA_w2]: from the mode string's first check (0x87760: its shadow byte, full or partial) and first byte
      (0x87770) to the loop head 0x877e8 with that byte in t5 and the loop's constants set (8 / 16 / 24 / 32 (sp) the
      state fields' granule bounds; t1 GZ_WRITE, t2 1, t3 9, t4 77, s1 GZ_READ, s7 4, s9 0x800, s10 the jump table,
      ra -1), or, for the empty mode, through the mode test at 0x879b8 (mode GZ_NONE) to the free of the state at
      0x87ccc. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec Arr ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzLib GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import PGz_openAW1 PGz_openAW2.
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

Lemma rw_cells_recast3 : forall m B0 cs cs', rw_cells asegs m B0 cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells asegs m B0 cs'.
Proof.
  intros m B0 cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Local Notation fr1 := (goA_fr1 A cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11).
Local Notation lms := (goA_lms usp P A gp tp F fc).

Definition goA_fq (j0 : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
                    (m' : mem) (k8 k16 k24 k32 : list byte) (md dr lvl strat : Z) (b0 b1 b2 b3 b4 b4b b5 : list byte),
    ms' = MS (mkR ra (wz (usp + -176)) gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                  s11 t3 t4 t5 t6)
             F (wz GOA_PLUS) fc None m' (seg_rom asegs)
    /\ bv_unsigned s0 < 2 ^ 20
    /\ rw_cells asegs m' (usp + -176) (fr1 j0 k8 k16 k24 k32)
    /\ rw_cells asegs m' A (goA_cells md dr lvl strat b0 b1 b2 b3 b4 b4b b5)
    /\ stk asegs m' lo (usp + -176) /\ munch [(usp - 176, usp); (A, A + 248)] m m' /\ wmono asegs m m'
    /\ mem_inv asegs m'.

(** At the loop head with the mode's first byte [c] (in t5), the next byte's address Mo + 1 in a4 / s5. *)
Definition goA_lq (j0 : list byte) (c : Z) (b0 b1 b2 b3 b4 b4b b5 : list byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (va1 vt6 : word) (m' : mem) (k8 k16 k24 k32 : list byte),
    ms' = lms GOA_LH mode0 (Mo + 1) va1 (wz c) vt6 m'
    /\ rw_cells asegs m' (usp + -176) (fr1 j0 k8 k16 k24 k32)
    /\ rw_cells asegs m' A (goA_lcells mode0 b0 b1 b2 b3 b4 b4b b5)
    /\ stk asegs m' lo (usp + -176) /\ munch [(usp - 176, usp); (A, A + 248)] m m' /\ wmono asegs m m'
    /\ mem_inv asegs m'.

Definition goA_w2_post (mode : list Z) (j0 : list byte) (b0 b1 b2 b3 b4 b4b b5 : list byte) (m : mem)
    : machine_state -> Prop :=
  match mode with
  | [] => goA_fq j0 m
  | c :: _ => goA_lq j0 c b0 b1 b2 b3 b4 b4b b5 m
  end.

(** The mode string's first check, its first byte, and the loop's set-up (or the empty mode's exit). *)
Lemma goA_w2 : forall (Σ : rts RT) (mode : list Z) (t0 t1 t2 a1 a4 t3 t4 t5 t6 : word) (m : mem)
    (j0 j8 j16 j24 j32 b0 b1 b2 b3 b4 b4b b5 : list byte),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  0 < A -> A mod 16 = 0 -> A + 248 <= lo ->
  rw_cells asegs m (usp + -176) (fr1 j0 j8 j16 j24 j32) -> stk asegs m lo (usp + -176) ->
  rw_cells asegs m A (goA_cells 0 0 (-1) 0 b0 b1 b2 b3 b4 b4b b5) ->
  Forall (fun x => 0 < x < 256) mode -> 0 <= Mo -> Mo + zlen mode + 1 < 2 ^ 47 ->
  bytes_at asegs m Mo (gz_bytes (mode ++ [0])) -> acc asegs m Mo (zlen mode + 1) -> mem_inv asegs m ->
  evt asegs (goA_w2_post mode j0 b0 b1 b2 b3 b4 b4b b5 m)
    (MS (mkR (wz GOA_M1) (wz (usp + -176)) gp tp t0 t1 t2 cs0 cs1 (wz A) a1 (wz (A + 96)) (wz (A + 100)) a4
             (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 96) ≫ 3 + SHB)) (wz ((A + 100) ≫ 3 + SHB)) (wz (A + 24))
             (wz (-1)) (wz P) (wz Mo) (wz (A + 64)) cs7 (wz SHB) cs9 cs10 (wz ((A + 24) ≫ 3 + SHB)) t3 t4 t5 t6)
        F (wz GOA_C1) fc None m (seg_rom asegs)).
Proof using AF LOS LO SPH.
  intros Σ mode t0 t1 t2 a1 a4 t3 t4 t5 t6 m j0 j8 j16 j24 j32 b0 b1 b2 b3 b4 b4b b5.
  intros HA LOW IN HA0 HA16 HAlo FR ST HB Hmode HMo HMh BA ACC MI.
  unfold GOA_M1, GOA_C1 in *.
  destruct (ACC 0 ltac:(unfold zlen; destruct mode; cbn; lia)) as (b & Hb & Hok).
  rewrite Z.add_0_r in Hb. unfold shad in Hb.
  assert (RD : forall bb, bytes_at asegs m (Mo / 8 + SHB) [bb] ->
            ov_read_bytes asegs m (wz ((Mo mod 18446744073709551616) ≫ 3 + SHB)) 1 = Some [bb]).
  { intros bb H. apply (u8ro_read asegs m (Mo / 8 + SHB) [bb] 0 bb); [exact H| reflexivity| lia|].
    unfold wa. f_equal. rewrite Z.mod_small by (unfold zlen in HMh; destruct mode; cbn in HMh; lia).
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia. }
  unfold shad in Hok. unfold goA_cells in HB.
  assert (RM : forall c rest, mode = c :: rest \/ (mode = [] /\ c = 0 /\ rest = []) ->
            ov_read_bytes asegs m (wz Mo) 1 = Some [Z_to_bv 8 c]).
  { intros c rest Hc. apply (u8ro_read asegs m Mo (gz_bytes (mode ++ [0])) 0 (Z_to_bv 8 c)); [exact BA| | lia|].
    - destruct Hc as [->|(-> & -> & ->)]; reflexivity.
    - unfold wa. f_equal. lia. }
  destruct Hok as [H0|(H1 & H2)].
  - assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Z_to_bv_unsigned; exact H0).
    subst b. pose proof (RD _ Hb) as RD0. clear RD.
    zstep. zstep. zstep. zstep. rewrite ?goA3_sxb0. chk K0.
    destruct mode as [|c rest].
    + pose proof (RM 0 [] (or_intror (conj eq_refl (conj eq_refl eq_refl)))) as RM0.
      do 3 zstep. chk K1.
      do 4 zstep. chk K2.
      do 4 zstep. chk K3. zstep. chk K4.
      apply evt_done. unfold goA_w2_post, goA_fq.
      do 28 eexists. exists j8, j16, j24, j32, 0, 0, (-1), 0, b0, b1, b2, b3, b4, b4b, b5.
      split; [reflexivity|].
      split; [vm_compute; reflexivity|].
      split; [unfold fr1; eassumption|]. split; [unfold goA_cells; eassumption|]. split; [exact ST|].
      split; [replace (usp - 176) with (usp + -176) by lia; exact (munch_refl _ m)|].
      split; [exact (wmono_refl asegs m)| exact MI].
    + pose proof (RM c rest (or_introl eq_refl)) as RM0.
      assert (Hc : 0 < c < 256) by (inversion Hmode; assumption).
      do 3 zstep. br K1; try (rewrite goA_u8 in K1 by lia; lia).
      pose proof (munch_refl [(usp - 176, usp); (A, A + 248)] m) as MU. pose proof (wmono_refl asegs m) as WM.
      unfold goA_fr1 in FR. do 15 zstep. lstep. do 2 zstep. lstep. zstep. lstep. zstep. lstep. do 4 zstep.
      rewrite goA_u8 by lia.
      apply evt_done. unfold goA_w2_post, goA_lq.
      do 3 eexists.
      match goal with H : rw_cells _ _ _ (CB _ _ :: C8 ?v1 :: C8 ?v2 :: C8 ?v3 :: C8 ?v4 :: _) |- _ =>
        exists (le8 v1), (le8 v2), (le8 v3), (le8 v4) end.
      split; [reflexivity|].
      pose proof (proj1 (proj1 FR)) as Wf. cbn in Wf. destruct Wf as [Wj _].
      split; [unfold goA_fr1; eapply rw_cells_recast3; [exact FR | cbn; repeat first [split | exact I | exact Wj | reflexivity] | cbn; reflexivity]|].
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
      do 3 zstep. chk K1.
      do 4 zstep. chk K2.
      do 4 zstep. chk K3. zstep. chk K4.
      apply evt_done. unfold goA_w2_post, goA_fq.
      do 28 eexists. exists j8, j16, j24, j32, 0, 0, (-1), 0, b0, b1, b2, b3, b4, b4b, b5.
      split; [reflexivity|].
      split; [vm_compute; reflexivity|].
      split; [unfold fr1; eassumption|]. split; [unfold goA_cells; eassumption|]. split; [exact ST|].
      split; [replace (usp - 176) with (usp + -176) by lia; exact (munch_refl _ m)|].
      split; [exact (wmono_refl asegs m)| exact MI].
    + pose proof (RM c rest (or_introl eq_refl)) as RM0.
      assert (Hc : 0 < c < 256) by (inversion Hmode; assumption).
      do 3 zstep. br K1; try (rewrite goA_u8 in K1 by lia; lia).
      pose proof (munch_refl [(usp - 176, usp); (A, A + 248)] m) as MU. pose proof (wmono_refl asegs m) as WM.
      unfold goA_fr1 in FR. do 15 zstep. lstep. do 2 zstep. lstep. zstep. lstep. zstep. lstep. do 4 zstep.
      rewrite goA_u8 by lia.
      apply evt_done. unfold goA_w2_post, goA_lq.
      do 3 eexists.
      match goal with H : rw_cells _ _ _ (CB _ _ :: C8 ?v1 :: C8 ?v2 :: C8 ?v3 :: C8 ?v4 :: _) |- _ =>
        exists (le8 v1), (le8 v2), (le8 v3), (le8 v4) end.
      split; [reflexivity|].
      pose proof (proj1 (proj1 FR)) as Wf. cbn in Wf. destruct Wf as [Wj _].
      split; [unfold goA_fr1; eapply rw_cells_recast3; [exact FR | cbn; repeat first [split | exact I | exact Wj | reflexivity] | cbn; reflexivity]|].
      split; [unfold goA_lcells, goA_cells; cbn; eassumption|]. split; [eassumption|].
      split; [replace (usp - 176) with (usp + -176) by lia; exact MU|]. split; [exact WM|]. exact MI.
Qed.

End Around.
