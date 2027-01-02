(*                    (P callee kits,          ): U6MemcpyMIS carried to the dsl plain image (Src_zlib_checksum_fuzzer_dsl, AddrP)
   by                    memcpy's code is fact-for-fact U6's (            ), so only the image is renamed. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: the UBSan twin's names, re-pointed to the P table by                           *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require MmapSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.P6MemcpyBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6_code_31000_32000.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.

(* [comment removed for export] *)
Module P6MemcpyAL.
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.WalkTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.MmapSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.RefMemcpyLib OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyBase.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section AL.
  Variable mem0 : word -> option byte.
  Variables dst src : word.
  Variable n : Z.
  Variable bs : list byte.
  Variable rom : word -> option byte.
  Hypothesis HOK : mcH mem0 dst src n bs.

  #[local] Notation MK := (memk mem0 dst bs).
  #[local] Notation SB := (sb_ bs).
  #[local] Notation B := (b_ bs).
  Let Hn0 : (0 <= n < 2 ^ 64)%Z := Hn _ _ _ _ _ HOK.
  Let Hnws : (bv_unsigned src + n < 2 ^ 64)%Z := Hnws _ _ _ _ _ HOK.
  Let Hnwd : (bv_unsigned dst + n < 2 ^ 64)%Z := Hnwd _ _ _ _ _ HOK.

  (* [comment removed for export] *)
  Ltac mlw F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lw _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
  Ltac mlbu F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lbu _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
  (* [comment removed for export] *)
  Ltac mk_at kk := match goal with |- msteps _ (mkst _ _ (MK ?a) _) _ =>
                     first [constr_eq a kk | replace (MK a) with (MK kk) by (f_equal; lia)] end.
  Ltac msw F D kk valtac :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sw _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
  Ltac msb F D kk valtac :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sb _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].

  (* [comment removed for export] *)
  Ltac cond :=
    rwH; unfold c_eq, c_ltu, bv_eqb, bv_ltu; rewrite ?u_andi by lia; imm_norm; unorm;
    first [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.ltb_lt | apply Z.ltb_ge];
    rewrite ?land_3 by lia; lia.
  Ltac mk_eq := match goal with |- context [mkst _ _ (MK ?a) _] =>
                  match goal with |- msteps _ _ (mkst _ _ (MK ?b) _) => replace (MK a) with (MK b) by (f_equal; lia) end end.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma b1_run : forall regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k ->
    (0 <= k)%Z -> (k + 1 = n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x3f8)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k Hret H1 H11 H13 Hk Hkn.
    eexists. split.
    - mlbu F_memcpy_x3f8 D_memcpy_x3f8 k.                      (* [comment removed for export] *)
      msb F_memcpy_x3fc D_memcpy_x3fc k ltac:(apply sb_val_plain).   (* [comment removed for export] *)
      replace (k + 1)%Z with n by lia.
      stepret F_memcpy_x400 D_memcpy_x400 ret ltac:(exact H1).
      apply mst_refl.
    - solve_keeps.
  Qed.


  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma t2_run : forall regs (ret : word) k m,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z ->
    (Z.land m 2 = 0 \/ Z.land m 2 = 2)%Z -> (Z.land m 1 = 0 \/ Z.land m 1 = 1)%Z ->
    (0 <= k)%Z -> (n - k = Z.land m 2 + Z.land m 1)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k m Hret H1 H11 H13 H12 Hm [HL2|HL2] [HL1|HL1] Hk Hrem.
    - (* [comment removed for export] *)
      eexists. split.
      + stepn F_memcpy_x3c0 D_memcpy_x3c0.                          (* [comment removed for export] *)
        stepb_ft F_memcpy_x3c4 D_memcpy_x3c4 ltac:(cond).           (* [comment removed for export] *)
        stepn F_memcpy_x3c8 D_memcpy_x3c8.                          (* [comment removed for export] *)
        stepb_ft F_memcpy_x3cc D_memcpy_x3cc ltac:(cond).           (* [comment removed for export] *)
        stepret F_memcpy_x3d0 D_memcpy_x3d0 ret ltac:(exact H1).
        mk_eq. apply mst_refl.
      + solve_keeps.
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x3f8)) : word) (MK k) rom)
                (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x3c0 D_memcpy_x3c0.
          stepb_ft F_memcpy_x3c4 D_memcpy_x3c4 ltac:(cond).
          stepn F_memcpy_x3c8 D_memcpy_x3c8.
          stepb_tk F_memcpy_x3cc D_memcpy_x3cc ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. repeat split; [gres; exact H1 | gres; exact H11 | gres; exact H13 | solve_keeps].
      + cbv beta. intros r1 (R1 & R11 & R13 & K1).
        destruct (b1_run r1 ret k Hret R1 R11 R13 ltac:(lia) ltac:(lia)) as (r2 & RUN & K2).
        exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
    - (* [comment removed for export] *)
      eexists. split.
      + stepn F_memcpy_x3c0 D_memcpy_x3c0.
        stepb_tk F_memcpy_x3c4 D_memcpy_x3c4 ltac:(cond).           (* [comment removed for export] *)
        mlbu F_memcpy_x3d4 D_memcpy_x3d4 k.                         (* [comment removed for export] *)
        mlbu F_memcpy_x3d8 D_memcpy_x3d8 (k + 1)%Z.                 (* [comment removed for export] *)
        stepn F_memcpy_x3dc D_memcpy_x3dc.                          (* [comment removed for export] *)
        stepn F_memcpy_x3e0 D_memcpy_x3e0.                          (* [comment removed for export] *)
        msb F_memcpy_x3e4 D_memcpy_x3e4 k ltac:(apply sb_val_plain).          (* [comment removed for export] *)
        msb F_memcpy_x3e8 D_memcpy_x3e8 (k + 1)%Z ltac:(apply sb_val_plain).  (* [comment removed for export] *)
        stepn F_memcpy_x3ec D_memcpy_x3ec.                          (* [comment removed for export] *)
        stepn F_memcpy_x3f0 D_memcpy_x3f0.                          (* [comment removed for export] *)
        stepb_tk F_memcpy_x3f4 D_memcpy_x3f4 ltac:(cond).           (* [comment removed for export] *)
        stepret F_memcpy_x3d0 D_memcpy_x3d0 ret ltac:(exact H1).
        mk_eq. apply mst_refl.
      + solve_keeps.
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x3f8)) : word) (MK (k + 2)) rom)
                (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 2) /\ getr r 13 = at_ dst (k + 2) /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x3c0 D_memcpy_x3c0.
          stepb_tk F_memcpy_x3c4 D_memcpy_x3c4 ltac:(cond).
          mlbu F_memcpy_x3d4 D_memcpy_x3d4 k.
          mlbu F_memcpy_x3d8 D_memcpy_x3d8 (k + 1)%Z.
          stepn F_memcpy_x3dc D_memcpy_x3dc.
          stepn F_memcpy_x3e0 D_memcpy_x3e0.
          msb F_memcpy_x3e4 D_memcpy_x3e4 k ltac:(apply sb_val_plain).
          msb F_memcpy_x3e8 D_memcpy_x3e8 (k + 1)%Z ltac:(apply sb_val_plain).
          stepn F_memcpy_x3ec D_memcpy_x3ec.
          stepn F_memcpy_x3f0 D_memcpy_x3f0.
          stepb_ft F_memcpy_x3f4 D_memcpy_x3f4 ltac:(cond).         (* [comment removed for export] *)
          mk_eq. apply mst_refl.
        * cbv beta. repeat split; [gres; exact H1 | gres; rwH; rewrite ?at_addi; reflexivity
                                 | gres; rwH; rewrite ?at_addi; reflexivity | solve_keeps].
      + cbv beta. intros r1 (R1 & R11 & R13 & K1).
        destruct (b1_run r1 ret (k + 2)%Z Hret R1 R11 R13 ltac:(lia) ltac:(lia)) as (r2 & RUN & K2).
        exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
  Qed.


  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma al4_run : forall regs (ret : word) k m,
    getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 4 = 0 \/ Z.land m 4 = 4 /\ k + 4 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x17c)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 4)
      /\ getr regs' 13 = at_ dst (k + Z.land m 4) /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk [HL4|[HL4 Hk4]].
    - eexists. split.
      + stepn F_memcpy_x17c D_memcpy_x17c.                          (* [comment removed for export] *)
        stepb_tk F_memcpy_x180 D_memcpy_x180 ltac:(cond).           (* [comment removed for export] *)
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; try (f_equal; lia); try reflexivity. solve_keeps.
    - eexists. split.
      + stepn F_memcpy_x17c D_memcpy_x17c.
        stepb_ft F_memcpy_x180 D_memcpy_x180 ltac:(cond).           (* [comment removed for export] *)
        mlw F_memcpy_x184 D_memcpy_x184 k.                          (* [comment removed for export] *)
        stepn F_memcpy_x188 D_memcpy_x188.                          (* [comment removed for export] *)
        msw F_memcpy_x18c D_memcpy_x18c k ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).   (* [comment removed for export] *)
        stepn F_memcpy_x190 D_memcpy_x190.                          (* [comment removed for export] *)
        stepn F_memcpy_x194 D_memcpy_x194.                          (* [comment removed for export] *)
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity. solve_keeps.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma al8_run : forall regs (ret : word) k m e8,
    getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (m < 8 /\ e8 = 0 \/ 8 <= m /\ e8 = 8 /\ k + 8 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x15c)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x17c)) : word) (MK (k + e8)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + e8)
      /\ getr regs' 13 = at_ dst (k + e8) /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m e8 H1 H11 H13 H12 Hm Hk [[HL8 He]|[HL8 [He Hk8]]]; subst e8.
    - eexists. split.
      + stepn F_memcpy_x15c D_memcpy_x15c.                          (* [comment removed for export] *)
        stepb_tk F_memcpy_x160 D_memcpy_x160 ltac:(cond).           (* [comment removed for export] *)
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; try (f_equal; lia); try reflexivity. solve_keeps.
    - eexists. split.
      + stepn F_memcpy_x15c D_memcpy_x15c.
        stepb_ft F_memcpy_x160 D_memcpy_x160 ltac:(cond).
        mlw F_memcpy_x164 D_memcpy_x164 k.                          (* [comment removed for export] *)
        mlw F_memcpy_x168 D_memcpy_x168 (k + 4)%Z.                  (* [comment removed for export] *)
        msw F_memcpy_x16c D_memcpy_x16c k ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).         (* [comment removed for export] *)
        msw F_memcpy_x170 D_memcpy_x170 (k + 4)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia). (* [comment removed for export] *)
        stepn F_memcpy_x174 D_memcpy_x174.                          (* [comment removed for export] *)
        stepn F_memcpy_x178 D_memcpy_x178.                          (* [comment removed for export] *)
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity. solve_keeps.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma al_loop : forall (q : nat) regs (ret : word) k,
    getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 (n - k) ->
    getr regs 14 = Z_to_bv 64 15 ->
    (0 <= k)%Z -> (16 * (Z.of_nat q + 1) <= n - k < 16 * (Z.of_nat q + 1) + 16)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x12c)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x15c)) : word) (MK (k + 16 * (Z.of_nat q + 1))) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + 16 * (Z.of_nat q + 1))
      /\ getr regs' 13 = at_ dst (k + 16 * (Z.of_nat q + 1))
      /\ getr regs' 12 = Z_to_bv 64 (n - (k + 16 * (Z.of_nat q + 1))) /\ keeps regs regs'.
  Proof.
    induction q as [|q IH]; intros regs ret k H1 H11 H13 H12 H14 Hk Hq.
    - (* [comment removed for export] *)
      eexists. split.
      + mlw F_memcpy_x12c D_memcpy_x12c k.                          (* [comment removed for export] *)
        mlw F_memcpy_x130 D_memcpy_x130 (k + 4)%Z.                  (* [comment removed for export] *)
        mlw F_memcpy_x134 D_memcpy_x134 (k + 8)%Z.                  (* [comment removed for export] *)
        mlw F_memcpy_x138 D_memcpy_x138 (k + 12)%Z.                 (* [comment removed for export] *)
        stepn F_memcpy_x13c D_memcpy_x13c.                          (* [comment removed for export] *)
        stepn F_memcpy_x140 D_memcpy_x140.                          (* [comment removed for export] *)
        msw F_memcpy_x144 D_memcpy_x144 k ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).          (* [comment removed for export] *)
        msw F_memcpy_x148 D_memcpy_x148 (k + 4)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).  (* [comment removed for export] *)
        msw F_memcpy_x14c D_memcpy_x14c (k + 8)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).  (* [comment removed for export] *)
        msw F_memcpy_x150 D_memcpy_x150 (k + 12)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia). (* [comment removed for export] *)
        stepn F_memcpy_x154 D_memcpy_x154.                          (* [comment removed for export] *)
        stepb_ft F_memcpy_x158 D_memcpy_x158 ltac:(unfold v_addi; cond).   (* [comment removed for export] *)
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity.
        * unfold v_addi. unorm. f_equal. lia.
        * solve_keeps.
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x12c)) : word) (MK (k + 16)) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 16) /\ getr r 13 = at_ dst (k + 16)
                         /\ getr r 12 = Z_to_bv 64 (n - (k + 16)) /\ getr r 14 = Z_to_bv 64 15 /\ keeps regs r)).
      + eexists. split.
        * mlw F_memcpy_x12c D_memcpy_x12c k.
          mlw F_memcpy_x130 D_memcpy_x130 (k + 4)%Z.
          mlw F_memcpy_x134 D_memcpy_x134 (k + 8)%Z.
          mlw F_memcpy_x138 D_memcpy_x138 (k + 12)%Z.
          stepn F_memcpy_x13c D_memcpy_x13c.
          stepn F_memcpy_x140 D_memcpy_x140.
          msw F_memcpy_x144 D_memcpy_x144 k ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).
          msw F_memcpy_x148 D_memcpy_x148 (k + 4)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).
          msw F_memcpy_x14c D_memcpy_x14c (k + 8)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).
          msw F_memcpy_x150 D_memcpy_x150 (k + 12)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).
          stepn F_memcpy_x154 D_memcpy_x154.
          stepb_tk F_memcpy_x158 D_memcpy_x158 ltac:(unfold v_addi; cond).   (* [comment removed for export] *)
          mk_eq. apply mst_refl.
        * cbv beta. repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity.
          -- unfold v_addi. unorm. f_equal. lia.
          -- solve_keeps.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & R14 & K1).
        destruct (IH r1 ret (k + 16)%Z R1 R11 R13 R12 R14 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
        exists r2. split.
        * replace (k + 16 * (Z.of_nat (S q) + 1))%Z with (k + 16 + 16 * (Z.of_nat q + 1))%Z by lia. exact RUN.
        * replace (k + 16 * (Z.of_nat (S q) + 1))%Z with (k + 16 + 16 * (Z.of_nat q + 1))%Z by lia.
          decompose [and] P. repeat split; try assumption. eapply keeps_trans; eassumption.
  Qed.

  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

  (* [comment removed for export] *)
  Lemma al16_run : forall regs (ret : word) k,
    getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 (n - k) ->
    (0 <= k <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x120)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x15c)) : word) (MK (n - (n - k) mod 16)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (n - (n - k) mod 16)
      /\ getr regs' 13 = at_ dst (n - (n - k) mod 16)
      /\ getr regs' 12 = Z_to_bv 64 ((n - k) mod 16) /\ keeps regs regs'.
  Proof.
    intros regs ret k H1 H11 H13 H12 Hk.
    destruct (Z.lt_ge_cases (n - k) 16) as [Hsmall|Hbig].
    - (* [comment removed for export] *)
      eexists. split.
      + stepn F_memcpy_x120 D_memcpy_x120.                          (* [comment removed for export] *)
        stepb_tk F_memcpy_x124 D_memcpy_x124 ltac:(cond).           (* [comment removed for export] *)
        replace (n - (n - k) mod 16)%Z with k by (rewrite Z.mod_small; lia).
        apply mst_refl.
      + rewrite (Z.mod_small (n - k) 16) by lia. replace (n - (n - k))%Z with k by lia.
        repeat split; gres; rwH; try reflexivity. solve_keeps.
    - set (q := Z.to_nat ((n - k) / 16 - 1)).
      assert (Hq : (16 * (Z.of_nat q + 1) <= n - k < 16 * (Z.of_nat q + 1) + 16)%Z).
      { subst q. rewrite Z2Nat.id by (apply Z.le_0_sub, Z.div_le_lower_bound; lia).
        pose proof (Z.div_mod (n - k) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (n - k) 16 ltac:(lia)). lia. }
      assert (Hk' : (k + 16 * (Z.of_nat q + 1) = n - (n - k) mod 16)%Z).
      { subst q. rewrite Z2Nat.id by (apply Z.le_0_sub, Z.div_le_lower_bound; lia).
        pose proof (Z.div_mod (n - k) 16 ltac:(lia)). lia. }
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x12c)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k
                         /\ getr r 12 = Z_to_bv 64 (n - k) /\ getr r 14 = Z_to_bv 64 15 /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x120 D_memcpy_x120.                        (* [comment removed for export] *)
          stepb_ft F_memcpy_x124 D_memcpy_x124 ltac:(cond).         (* [comment removed for export] *)
          stepn F_memcpy_x128 D_memcpy_x128.                        (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. repeat split; gres; rwH; try reflexivity. solve_keeps.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & R14 & K1).
        destruct (al_loop q r1 ret k R1 R11 R13 R12 R14 ltac:(lia) Hq) as (r2 & RUN & P).
        exists r2. rewrite <- Hk'. replace ((n - k) mod 16)%Z with (n - (k + 16 * (Z.of_nat q + 1)))%Z by lia.
        decompose [and] P. repeat split; try assumption. eapply keeps_trans; eassumption.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
(* [comment removed for export] *)

End AL.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
End P6MemcpyAL.

(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.WalkTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.MmapSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.RefMemcpyLib OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyBase P6MemcpyAL.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section MIS.
  Variable mem0 : word -> option byte.
  Variables dst src : word.
  Variable n : Z.
  Variable bs : list byte.
  Variable rom : word -> option byte.
  Hypothesis HOK : mcH mem0 dst src n bs.

  #[local] Notation MK := (memk mem0 dst bs).
  #[local] Notation SB := (sb_ bs).
  #[local] Notation B := (b_ bs).
  Let Hn0 : (0 <= n < 2 ^ 64)%Z := Hn _ _ _ _ _ HOK.
  Let Hnws : (bv_unsigned src + n < 2 ^ 64)%Z := Hnws _ _ _ _ _ HOK.
  Let Hnwd : (bv_unsigned dst + n < 2 ^ 64)%Z := Hnwd _ _ _ _ _ HOK.

  (* [comment removed for export] *)
  Ltac mlw F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lw _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
  Ltac mlbu F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lbu _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
  (* [comment removed for export] *)
  Ltac mk_at kk := match goal with |- msteps _ (mkst _ _ (MK ?a) _) _ =>
                     first [constr_eq a kk | replace (MK a) with (MK kk) by (f_equal; lia)] end.
  Ltac msw F D kk valtac :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sw _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
  Ltac msb F D kk valtac :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sb _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].

  (* [comment removed for export] *)
  Ltac cond :=
    rwH; unfold c_eq, c_ltu, bv_eqb, bv_ltu; rewrite ?u_andi by lia; imm_norm; unorm;
    first [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.ltb_lt | apply Z.ltb_ge];
    rewrite ?land_3 by lia; lia.
  Ltac mk_eq := match goal with |- context [mkst _ _ (MK ?a) _] =>
                  match goal with |- msteps _ _ (mkst _ _ (MK ?b) _) => replace (MK a) with (MK b) by (f_equal; lia) end end.

  Ltac post := repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity; try solve_keeps.
  Ltac sbp := apply sb_val_plain.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma b4_blk : forall regs (ret : word) k (a2 : word),
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = a2 ->
    (0 <= k)%Z -> (k + 4 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x394)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (k + 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + 4) /\ getr regs' 13 = at_ dst (k + 4)
      /\ getr regs' 12 = a2 /\ keeps regs regs'.
  Proof.
    intros regs ret k a2 H1 H11 H13 H12 Hk Hk4. eexists. split.
    - mlbu F_memcpy_x394 D_memcpy_x394 k. mlbu F_memcpy_x398 D_memcpy_x398 (k+1)%Z. mlbu F_memcpy_x39c D_memcpy_x39c (k+2)%Z. mlbu F_memcpy_x3a0 D_memcpy_x3a0 (k+3)%Z.
      stepn F_memcpy_x3a4 D_memcpy_x3a4.                            (* [comment removed for export] *)
      stepn F_memcpy_x3a8 D_memcpy_x3a8.                            (* [comment removed for export] *)
      msb F_memcpy_x3ac D_memcpy_x3ac k ltac:(sbp). msb F_memcpy_x3b0 D_memcpy_x3b0 (k+1)%Z ltac:(sbp).
      msb F_memcpy_x3b4 D_memcpy_x3b4 (k+2)%Z ltac:(sbp). msb F_memcpy_x3b8 D_memcpy_x3b8 (k+3)%Z ltac:(sbp).
      stepn F_memcpy_x3bc D_memcpy_x3bc.                            (* [comment removed for export] *)
      mk_eq. apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma b8_blk : forall regs (ret : word) k (a2 : word),
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = a2 ->
    (0 <= k)%Z -> (k + 8 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x340)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrP.f_memcpy + 0x38c)) : word) (MK (k + 8)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + 8) /\ getr regs' 13 = at_ dst (k + 8)
      /\ getr regs' 12 = a2 /\ keeps regs regs'.
  Proof.
    intros regs ret k a2 H1 H11 H13 H12 Hk Hk8. eexists. split.
    - mlbu F_memcpy_x340 D_memcpy_x340 k. mlbu F_memcpy_x344 D_memcpy_x344 (k+1)%Z. mlbu F_memcpy_x348 D_memcpy_x348 (k+2)%Z. mlbu F_memcpy_x34c D_memcpy_x34c (k+3)%Z.
      mlbu F_memcpy_x350 D_memcpy_x350 (k+4)%Z. mlbu F_memcpy_x354 D_memcpy_x354 (k+5)%Z. mlbu F_memcpy_x358 D_memcpy_x358 (k+6)%Z. mlbu F_memcpy_x35c D_memcpy_x35c (k+7)%Z.
      stepn F_memcpy_x360 D_memcpy_x360.                            (* [comment removed for export] *)
      msb F_memcpy_x364 D_memcpy_x364 k ltac:(sbp). msb F_memcpy_x368 D_memcpy_x368 (k+1)%Z ltac:(sbp).
      msb F_memcpy_x36c D_memcpy_x36c (k+2)%Z ltac:(sbp). msb F_memcpy_x370 D_memcpy_x370 (k+3)%Z ltac:(sbp).
      stepn F_memcpy_x374 D_memcpy_x374.                            (* [comment removed for export] *)
      msb F_memcpy_x378 D_memcpy_x378 (k+4)%Z ltac:(sbp). msb F_memcpy_x37c D_memcpy_x37c (k+5)%Z ltac:(sbp).
      msb F_memcpy_x380 D_memcpy_x380 (k+6)%Z ltac:(sbp). msb F_memcpy_x384 D_memcpy_x384 (k+7)%Z ltac:(sbp).
      stepn F_memcpy_x388 D_memcpy_x388.                            (* [comment removed for export] *)
      mk_eq. apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma b16_blk : forall regs (ret : word) k (a2 : word),
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = a2 ->
    (0 <= k)%Z -> (k + 16 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x2ac)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrP.f_memcpy + 0x338)) : word) (MK (k + 16)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + 16) /\ getr regs' 13 = at_ dst (k + 16)
      /\ getr regs' 12 = a2 /\ keeps regs regs'.
  Proof.
    intros regs ret k a2 H1 H11 H13 H12 Hk Hk16. eexists. split.
    - mlbu F_memcpy_x2ac D_memcpy_x2ac k. mlbu F_memcpy_x2b0 D_memcpy_x2b0 (k+1)%Z. mlbu F_memcpy_x2b4 D_memcpy_x2b4 (k+2)%Z. mlbu F_memcpy_x2b8 D_memcpy_x2b8 (k+3)%Z.
      mlbu F_memcpy_x2bc D_memcpy_x2bc (k+4)%Z. mlbu F_memcpy_x2c0 D_memcpy_x2c0 (k+5)%Z. mlbu F_memcpy_x2c4 D_memcpy_x2c4 (k+6)%Z. mlbu F_memcpy_x2c8 D_memcpy_x2c8 (k+7)%Z.
      msb F_memcpy_x2cc D_memcpy_x2cc k ltac:(sbp). msb F_memcpy_x2d0 D_memcpy_x2d0 (k+1)%Z ltac:(sbp).
      msb F_memcpy_x2d4 D_memcpy_x2d4 (k+2)%Z ltac:(sbp). msb F_memcpy_x2d8 D_memcpy_x2d8 (k+3)%Z ltac:(sbp).
      mlbu F_memcpy_x2dc D_memcpy_x2dc (k+8)%Z. mlbu F_memcpy_x2e0 D_memcpy_x2e0 (k+9)%Z. mlbu F_memcpy_x2e4 D_memcpy_x2e4 (k+10)%Z. mlbu F_memcpy_x2e8 D_memcpy_x2e8 (k+11)%Z.
      msb F_memcpy_x2ec D_memcpy_x2ec (k+4)%Z ltac:(sbp). msb F_memcpy_x2f0 D_memcpy_x2f0 (k+5)%Z ltac:(sbp).
      msb F_memcpy_x2f4 D_memcpy_x2f4 (k+6)%Z ltac:(sbp). msb F_memcpy_x2f8 D_memcpy_x2f8 (k+7)%Z ltac:(sbp).
      mlbu F_memcpy_x2fc D_memcpy_x2fc (k+12)%Z. mlbu F_memcpy_x300 D_memcpy_x300 (k+13)%Z. mlbu F_memcpy_x304 D_memcpy_x304 (k+14)%Z. mlbu F_memcpy_x308 D_memcpy_x308 (k+15)%Z.
      stepn F_memcpy_x30c D_memcpy_x30c.                            (* [comment removed for export] *)
      msb F_memcpy_x310 D_memcpy_x310 (k+8)%Z ltac:(sbp). msb F_memcpy_x314 D_memcpy_x314 (k+9)%Z ltac:(sbp).
      msb F_memcpy_x318 D_memcpy_x318 (k+10)%Z ltac:(sbp). msb F_memcpy_x31c D_memcpy_x31c (k+11)%Z ltac:(sbp).
      stepn F_memcpy_x320 D_memcpy_x320.                            (* [comment removed for export] *)
      msb F_memcpy_x324 D_memcpy_x324 (k+12)%Z ltac:(sbp). msb F_memcpy_x328 D_memcpy_x328 (k+13)%Z ltac:(sbp).
      msb F_memcpy_x32c D_memcpy_x32c (k+14)%Z ltac:(sbp). msb F_memcpy_x330 D_memcpy_x330 (k+15)%Z ltac:(sbp).
      stepn F_memcpy_x334 D_memcpy_x334.                            (* [comment removed for export] *)
      mk_eq. apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma t4_run : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 4 = 0 \/ Z.land m 4 = 4 /\ k + 4 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x68)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 4) /\ getr regs' 13 = at_ dst (k + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk [HL|[HL H4]].
    - eexists. split.
      + stepn F_memcpy_x68 D_memcpy_x68.                          (* [comment removed for export] *)
        stepb_ft F_memcpy_x6c D_memcpy_x6c ltac:(cond).           (* [comment removed for export] *)
        stepn F_memcpy_x70 D_memcpy_x70.                          (* [comment removed for export] *)
        mk_eq. apply mst_refl.
      + post.
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x394)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x68 D_memcpy_x68.
          stepb_tk F_memcpy_x6c D_memcpy_x6c ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (b4_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

  (* [comment removed for export] *)
  Lemma b8_tail : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 4 = 0 \/ Z.land m 4 = 4 /\ k + 4 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x38c)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 4) /\ getr regs' 13 = at_ dst (k + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk [HL|[HL H4]].
    - eexists. split.
      + stepn F_memcpy_x38c D_memcpy_x38c.                          (* [comment removed for export] *)
        stepb_tk F_memcpy_x390 D_memcpy_x390 ltac:(cond).           (* [comment removed for export] *)
        mk_eq. apply mst_refl.
      + post.
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x394)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x38c D_memcpy_x38c.
          stepb_ft F_memcpy_x390 D_memcpy_x390 ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (b4_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

  (* [comment removed for export] *)
  Lemma t8_run : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 8 = 0 \/ Z.land m 8 = 8)%Z -> (Z.land m 4 = 0 \/ Z.land m 4 = 4)%Z ->
    (k + Z.land m 8 + Z.land m 4 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x60)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 8 + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 8 + Z.land m 4)
      /\ getr regs' 13 = at_ dst (k + Z.land m 8 + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk HL8 HL4 Hkn.
    assert (0 <= Z.land m 4)%Z by (apply Z.land_nonneg; lia).
    destruct HL8 as [HL8|HL8].
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x68)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x60 D_memcpy_x60.                        (* [comment removed for export] *)
          stepb_ft F_memcpy_x64 D_memcpy_x64 ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (t4_run r1 ret k m R1 R11 R13 R12 Hm Hk ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL8, Z.add_0_r. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x340)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x60 D_memcpy_x60.
          stepb_tk F_memcpy_x64 D_memcpy_x64 ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x38c)) : word) (MK (k + 8)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 8) /\ getr r 13 = at_ dst (k + 8) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
        * destruct (b8_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
          exists r2. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
        * cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
          destruct (b8_tail r2 ret (k + 8)%Z m S1 S11 S13 S12 Hm ltac:(lia) ltac:(lia)) as (r3 & RUN & P).
          exists r3. rewrite HL8. replace (k + 8 + Z.land m 4)%Z with (k + 8 + Z.land m 4)%Z by lia.
          split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

  (* [comment removed for export] *)
  Lemma b16_tail : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 8 = 0 \/ Z.land m 8 = 8)%Z -> (Z.land m 4 = 0 \/ Z.land m 4 = 4)%Z ->
    (k + Z.land m 8 + Z.land m 4 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x338)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 8 + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 8 + Z.land m 4)
      /\ getr regs' 13 = at_ dst (k + Z.land m 8 + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk HL8 HL4 Hkn.
    assert (0 <= Z.land m 4)%Z by (apply Z.land_nonneg; lia).
    destruct HL8 as [HL8|HL8].
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x68)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x338 D_memcpy_x338.                        (* [comment removed for export] *)
          stepb_tk F_memcpy_x33c D_memcpy_x33c ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (t4_run r1 ret k m R1 R11 R13 R12 Hm Hk ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL8, Z.add_0_r. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x340)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x338 D_memcpy_x338.
          stepb_ft F_memcpy_x33c D_memcpy_x33c ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x38c)) : word) (MK (k + 8)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 8) /\ getr r 13 = at_ dst (k + 8) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
        * destruct (b8_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
          exists r2. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
        * cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
          destruct (b8_tail r2 ret (k + 8)%Z m S1 S11 S13 S12 Hm ltac:(lia) ltac:(lia)) as (r3 & RUN & P).
          exists r3. rewrite HL8. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

  (* [comment removed for export] *)
  Lemma t16_run : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 32)%Z -> (0 <= k)%Z ->
    (k + Z.land m 16 + Z.land m 8 + Z.land m 4 <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x58)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 16 + Z.land m 8 + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 16 + Z.land m 8 + Z.land m 4)
      /\ getr regs' 13 = at_ dst (k + Z.land m 16 + Z.land m 8 + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk Hkn.
    destruct (bits_lt32 m Hm) as (B16 & B8 & B4 & B2 & B1 & Bsum).
    assert (0 <= Z.land m 8)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land m 4)%Z by (apply Z.land_nonneg; lia).
    assert (0 <= Z.land m 2)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land m 1)%Z by (apply Z.land_nonneg; lia).
    destruct B16 as [HL16|HL16].
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x60)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x58 D_memcpy_x58.                        (* [comment removed for export] *)
          stepb_ft F_memcpy_x5c D_memcpy_x5c ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (t8_run r1 ret k m R1 R11 R13 R12 ltac:(lia) Hk B8 B4 ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL16, Z.add_0_r. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x2ac)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x58 D_memcpy_x58.
          stepb_tk F_memcpy_x5c D_memcpy_x5c ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x338)) : word) (MK (k + 16)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 16) /\ getr r 13 = at_ dst (k + 16) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
        * destruct (b16_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
          exists r2. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
        * cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
          destruct (b16_tail r2 ret (k + 16)%Z m S1 S11 S13 S12 ltac:(lia) ltac:(lia) B8 B4 ltac:(lia)) as (r3 & RUN & P).
          exists r3. rewrite HL16. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

End MIS.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
