(* SPDX-License-Identifier: MIT *)
(** * GzBH.HarnessTplP — the template's copy into the harness's fake frame on gzio_fuzzer's PATCHED ASan build, up
    to the call of the sealed mkstemp (the template copy's walk on the patched harness)

    From the call of __asan_memcpy(f + 32, "gzio.XXXXXX", 12) that [HarnessHeadP.hwp_head] leaves:
    - the interceptor's contract (RT_iface's [memcpy_icontract], exact fc at the combined stage): the source is the
      template in .rodata (addressable by ART's ACC_LITS row, [ACCT] here until the dev tree carries the row), the
      destination the fake frame's addressable 12 bytes (its shadow 00 04, [hwp_sh_tpl]);
    - [HarnessProP.hwp_tplret] to the jal to __wrap_mkstemp(f + 32). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac
  Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessProP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** The template "gzio.XXXXXX" with its NUL. *)
Definition HW_TPL0 : list Z := [103; 122; 105; 111; 46; 88; 88; 88; 88; 88; 88; 0].

Lemma hwp_tpl_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m HW_TPL (gz_bytes HW_TPL0).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI | unfold HW_TPL; lia | unfold HW_TPL; cbn; lia |].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

(** The fake frame's template bytes are addressable: their shadow is 00 04. *)
Lemma hwp_sh_tpl : forall m f, f mod 64 = 0 -> 0 <= f -> rw_cells bsegs m (f ≫ 3 + 2147450880) hw_sh ->
  acc bsegs m (f + 32) 12.
Proof.
  intros m f H64 H0 SH. apply acc_ushadow; [Z.div_mod_to_equations; lia | lia | lia |].
  destruct SH as [[_ B] _].
  change (cells_bytes hw_sh)
    with ([Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 (-15); Z_to_bv 8 (-15)] ++ [Z_to_bv 8 0; Z_to_bv 8 4]
          ++ [Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-8); Z_to_bv 8 (-8); Z_to_bv 8 (-8); Z_to_bv 8 (-14);
              Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-14); Z_to_bv 8 (-8); Z_to_bv 8 (-13);
              Z_to_bv 8 (-13); Z_to_bv 8 (-13)]) in B.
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
  wr_at bsegs m f (fs_size k - 8) /\ wr_at bsegs m (shad f) (fs_size k / 8).
(** The template in .rodata is addressable (ART's ACC_LITS row (0x21020, 12)). *)
Hypothesis ACCT : forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc bsegs m HW_TPL 12.

(** On the both image the copy is followed by a store: the name's address f + 32 goes to the frame's cell at
    sp1 + 64 ([hwp_tplret]).  So the post names two memories: [m4] after the interceptor (what it keeps and the
    template's bytes), and [m5] after the store (m4 with that one cell written). *)
Lemma hwp_tpl : forall (Σ1 : rts RT) PMc (usp sp1 lo f : Z)
    (gp tp t0 t1 t2 a6 a7 s4 s5 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m3 : mem) (j64 : list byte),
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ1 m3 -> mem_inv bsegs m3 -> stk bsegs m3 lo sp1 ->
  rt_sp0 RT Σ1 - STACK_WIN <= lo -> lo + RT_STACK <= sp1 -> sp1 + 16 <= USTACK_TOP -> sp1 mod 32 = 0 ->
  sp1 + 256 <= usp -> usp + 16 <= USTACK_TOP ->
  In (f, 2%nat) (rt_frames RT Σ1) -> 0 < f -> f mod 64 = 0 -> SEGTOP_A <= f -> f + 256 <= lo ->
  rw_cells bsegs m3 (f ≫ 3 + 2147450880) hw_sh ->
  rw_cells bsegs m3 (sp1 + 64) [CB 8 j64] ->
  cps bsegs (ASTA RT Σ1 PMc (eq (entry_st (wz HW_RA_TPL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32))
                                   (wz HW_TPL) (wz 12) (wz (-14)) (wz (-15)) (wz 2147450880) a6 a7
                                   (wz f) (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) (wz (f + 32)) (wz (-8)) s9 s10 s11
                                   t3 t4 t5 t6 F fc e_asan_memcpy m3)))
    (fun cf => exists (m4 m5 : mem) (w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 : word) F',
       ASTA RT Σ1 PMc (eq (entry_st (wz HW_RA_MK) (wz sp1) gp tp w0 w1 w2 (wz usp) (wz sp1) (wz (f + 32)) e1 e2 e3 e4 e5
                              e6 e7 (wz f) (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) (wz (f + 32)) (wz (-8)) s9 s10 s11
                              w3 w4 w5 w6 F' fc HW_MKSTEMP m5)) cf
       /\ rt_after RT Σ1 sp1 lo m3 m4 /\ rt_pres_ex (rt_live RT Σ1) (rt_frames RT Σ1) sp1 (f + 32) 12 m3 m4
       /\ bytes_at bsegs m4 (f + 32) (gz_bytes HW_TPL0)
       /\ munch [(sp1 + 64, sp1 + 72)] m4 m5 /\ wmono bsegs m4 m5 /\ mem_inv bsegs m5
       /\ rw_cells bsegs m5 (sp1 + 64) [C8 (wz (f + 32))]).
Proof.
  intros until j64. intros FDO MST HA MI ST LOW LRT SPH S32 SPU UT INF F0 F64 FSEG FLO SH H64.
  intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ1 m3 HA) as SP0R. pose proof (af_sp0_win RT AF Σ1 m3 HA) as SPW.
  assert (EUB : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; ul).
  pose proof (hwp_tpl_bytes m3 MI) as TB.
  eapply (cps_realizes bsegs _ _ T c).
  { apply (MCP Σ1 PMc (wz HW_RA_TPL) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (f + 32)) (wz HW_TPL) (wz 12)
             (wz (-14)) (wz (-15)) (wz 2147450880) a6 a7 (wz f) (wz (f ≫ 3 + 2147450880)) s4 s5 (wz f) (wz (f + 32))
             (wz (-8)) s9 s10 s11 t3 t4 t5 t6 F fc m3 (f + 32) HW_TPL (gz_bytes HW_TPL0) lo FDO MST eq_refl eq_refl).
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
      { right; left. exists f, 2%nat. split; [exact INF| change (fs_size 2) with 256; lia]. }
      split.
      + intros i Hi. right; right; right; left. exists f, 2%nat. split; [exact INF| change (fs_size 2) with 256; lia].
      + destruct (AFW Σ1 m3 f 2 HA INF) as [W _]. change (fs_size 2) with 256 in W.
        exact (wr_at_sub m3 f 248 (f + 32) 12 W ltac:(lia) ltac:(lia) ltac:(lia)).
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
  pose proof AFT as (_ & MI4 & _ & _).
  (* the frame's cell at sp1 + 64 across the copy: client memory at Σ1 (the stack), outside the template *)
  assert (H64' : rw_cells bsegs m4 (sp1 + 64) [CB 8 j64]).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ H64). intros a Ha. apply PRE.
    - left. cbn [cells_size csize Nat.add] in Ha. clear - Ha SPU UT. ul.
    - intros Ht. cbn [cells_size csize Nat.add] in Ha.
      change (Z.of_nat (length (gz_bytes HW_TPL0))) with 12 in Ht. clear - Ha Ht FLO LRT. ul. }
  eapply (cps_realizes bsegs _ _ T cf2). 2: exact Hc2'.
  { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
    replace (ret_pc (wz HW_RA_TPL)) with (wz HW_RA_TPL) by (symmetry; apply ret_pc_even; unfold HW_RA_TPL; lia).
    exact (hwp_tplret sp1 usp f gp tp w0 w1 w2 (wz (f + 32)) e1 e2 e3 e4 e5 e6 e7 (wz (f ≫ 3 + 2147450880)) s4 s5
             (wz (-8)) s9 s10 s11 w3 w4 w5 w6 F2 fc m4 j64 S32 ltac:(ul) ltac:(lia) ltac:(ul) H64' MI4). }
  cbv beta. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m5 & -> & MU5 & WM5 & MI5 & C64) & Hc3'). clear Hc3.
  apply Hk.
  exists m4, m5, w0, w1, w2, e1, e2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F2.
  split; [exact Hc3'|]. split; [exact AFT|]. split; [exact PRE|]. split; [exact BY|].
  split; [exact MU5|]. split; [exact WM5|]. split; [exact MI5| exact C64].
Qed.

End Tpl.
