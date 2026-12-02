(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessTplP — the template's copy into the harness's fake frame on gzio_fuzzer's PATCHED ASan build, up
    to the call of the sealed mkstemp (the walk on the patched harness)

    From the call of __asan_memcpy(f + 32, "gzio.XXXXXX", 12) that [HarnessHeadP.hwp_head] leaves:
    - the interceptor's contract (RT_iface's [memcpy_icontract], exact fc at the combined stage): the source is the
      template in .rodata (addressable by ART's ACC_LITS row, [ACCT] here until the dev tree carries the row), the
      destination the fake frame's addressable 12 bytes (its shadow 00 04, [hwp_sh_tpl]);
    - [HarnessProP.hwp_tplret] to the jal to __wrap_mkstemp(f + 32). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac
  Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessProP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** The template "gzio.XXXXXX" with its NUL. *)
Definition HW_TPL0 : list Z := [103; 122; 105; 111; 46; 88; 88; 88; 88; 88; 88; 0].

Lemma hwp_tpl_bytes : forall m, mem_inv asegs m -> bytes_at asegs m HW_TPL (gz_bytes HW_TPL0).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold HW_TPL; lia | unfold HW_TPL; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

(** The fake frame's template bytes are addressable: their shadow is 00 04. *)
Lemma hwp_sh_tpl : forall m f, f mod 64 = 0 -> 0 <= f -> rw_cells asegs m (f ≫ 3 + 2147450880) hw_sh ->
  acc asegs m (f + 32) 12.
Proof.
  intros m f H64 H0 SH. apply acc_ushadow; [Z.div_mod_to_equations; lia | lia | lia |].
  destruct SH as [[_ B] _].
  change (cells_bytes hw_sh)
    with ([Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 (-15)] ++ [Z_to_bv 8 0; Z_to_bv 8 4]
          ++ [Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-8); Z_to_bv 8 (-13); Z_to_bv 8 (-13); Z_to_bv 8 (-13)]) in B.
  apply bytes_at_app in B as [_ B]. apply bytes_at_app in B as [B _]. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in B.
  unfold shad, SHB. replace ((f + 32) / 8 + 2147450880) with (f ≫ 3 + 2147450880 + 4)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  exact B.
Qed.

Section Tpl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCP : memcpy_icontract RT e_asan_memcpy.
Hypothesis AFW : forall (Σ : rts RT) (m : mem) (f : Z) (k : nat), ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
  wr_at asegs m f (fs_size k - 8) /\ wr_at asegs m (shad f) (fs_size k / 8).
(** The template in .rodata is addressable (ART's ACC_LITS row (0x21020, 12), fix_rt ). *)
Hypothesis ACCT : forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc asegs m HW_TPL 12.

Lemma hwp_tpl : forall (Σ1 : rts RT) PMc (usp sp1 lo f : Z)
    (gp tp t0 t1 t2 a5 a6 a7 a0 a1 s5 s6 s10 t3 t4 t5 t6 : word) F fc (m3 : mem),
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ1 m3 -> mem_inv asegs m3 -> stk asegs m3 lo sp1 ->
  rt_sp0 RT Σ1 - STACK_WIN <= lo -> lo + RT_STACK <= sp1 -> sp1 + 16 <= USTACK_TOP -> sp1 mod 32 = 0 ->
  sp1 + 256 <= usp -> usp <= USTACK_TOP ->
  In (f, 1%nat) (rt_frames RT Σ1) -> 0 < f -> f mod 64 = 0 -> SEGTOP_A <= f -> f + 128 <= lo ->
  rw_cells asegs m3 (f ≫ 3 + 2147450880) hw_sh ->
  cps asegs (ASTA RT Σ1 PMc (eq (entry_st (wz HW_RA_TPL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32))
                                   (wz HW_TPL) (wz 12) (wz (-14)) (wz (-15)) a5 a6 a7 (wz f) (wz (f ≫ 3 + 2147450880)) a1
                                   s5 s6 (wz f) a0 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6 F fc e_asan_memcpy m3)))
    (fun cf => exists (m4 : mem) (w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 : word) F',
       ASTA RT Σ1 PMc (eq (entry_st (wz HW_RA_MK) (wz sp1) gp tp w0 w1 w2 (wz usp) (wz sp1) (wz (f + 32)) e1 e2 e3 e4 e5
                              e6 e7 (wz f) (wz (f ≫ 3 + 2147450880)) a1 s5 s6 (wz f) a0 (wz (f + 32)) s10 (wz 2147450880)
                              w3 w4 w5 w6 F' fc HW_MKSTEMP m4)) cf
       /\ rt_after RT Σ1 sp1 lo m3 m4 /\ rt_pres_ex (rt_live RT Σ1) (rt_frames RT Σ1) sp1 (f + 32) 12 m3 m4
       /\ bytes_at asegs m4 (f + 32) (gz_bytes HW_TPL0)).
Proof.
  intros until m3. intros FDO MST HA MI ST LOW LRT SPH S32 SPU UT INF F0 F64 FSEG FLO SH.
  intros T c Hc Hk.
  assert (EUB : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; ul).
  pose proof (hwp_tpl_bytes m3 MI) as TB.
  eapply (cps_realizes asegs _ _ T c).
  { apply (MCP Σ1 PMc (wz HW_RA_TPL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) (wz HW_TPL) (wz 12)
             (wz (-14)) (wz (-15)) a5 a6 a7 (wz f) (wz (f ≫ 3 + 2147450880)) a1 s5 s6 (wz f) a0 (wz (f + 32)) s10
             (wz 2147450880) t3 t4 t5 t6 F fc m3 (f + 32) HW_TPL (gz_bytes HW_TPL0) lo FDO MST eq_refl eq_refl).
    - reflexivity.
    - ul.
    - unfold HW_TPL; lia.
    - change (Z.of_nat (length (gz_bytes HW_TPL0))) with 12. lia.
    - exact TB.
    - (* the source: .rodata, addressable *)
      change (Z.of_nat (length (gz_bytes HW_TPL0))) with 12.
      split; [intros _; split; [exact (ACCT Σ1 m3 HA)| right; right; right; unfold HW_TPL; split; ul]|].
      left. unfold HW_TPL. ul.
    - (* the destination: the fake frame's template bytes *)
      change (Z.of_nat (length (gz_bytes HW_TPL0))) with 12.
      split; [intros _; split; [exact (hwp_sh_tpl m3 f F64 ltac:(lia) SH)|]|].
      { right; left. exists f, 1%nat. split; [exact INF| change (fs_size 1) with 128; lia]. }
      split.
      + intros i Hi. right; right; right; left. exists f, 1%nat. split; [exact INF| change (fs_size 1) with 128; lia].
      + destruct (AFW Σ1 m3 f 1 HA INF) as [W _]. change (fs_size 1) with 128 in W.
        exact (wr_at_sub m3 f 120 (f + 32) 12 W ltac:(lia) ltac:(lia) ltac:(lia)).
    - change (Z.of_nat (length (gz_bytes HW_TPL0))) with 12. right; unfold HW_TPL; ul.
    - exact HA.
    - exact MI.
    - unfold call_ok. rewrite EUB. split; [exact ST|]. split; [exact LOW|]. split; [exact LRT|]. split; [exact SPH|].
      clear - S32. Z.div_mod_to_equations. lia. }
  { exact Hc. }
  intros cf2 Hcf2. unfold icpt_post in Hcf2.
  destruct (ASTA_unpack RT Σ1 _ _ cf2 Hcf2) as (ms2 & (m4 & RS & AFT & PRE & BY) & Hc2'). clear Hcf2.
  destruct RS as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
  rewrite EUB in AFT, PRE.
  eapply (cps_realizes asegs _ _ T cf2). 2: exact Hc2'.
  { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
    replace (ret_pc (wz HW_RA_TPL)) with (wz HW_RA_TPL) by (symmetry; apply ret_pc_even; unfold HW_RA_TPL; lia).
    exact (hwp_tplret sp1 usp f gp tp w0 w1 w2 (wz (f + 32)) e1 e2 e3 e4 e5 e6 e7 (wz (f ≫ 3 + 2147450880)) a1 s5 s6 a0 s10
             w3 w4 w5 w6 F2 fc m4). }
  intros cf3 Hc3. apply Hk.
  exists m4, w0, w1, w2, e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F2.
  split; [exact Hc3|]. split; [exact AFT|]. split; [exact PRE| exact BY].
Qed.

End Tpl.
