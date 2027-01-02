(*                    (P callee kits,          ): U6MemcpyC1 carried to the dsl plain image (Src_zlib_checksum_fuzzer_dsl, AddrP)
   by                    memcpy's code is fact-for-fact U6's (            ), so only the image is renamed. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: the UBSan twin's names, re-pointed to the P table by                           *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require MmapSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.P6MemcpyBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.P6MemcpyMIS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.WalkTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.MmapSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.RefMemcpyLib OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyBase OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyMIS.P6MemcpyAL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyMIS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6_code_31000_32000   .
Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section C1.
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
  Ltac m24 := eapply (merge_s24 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia | lia].

  (* [comment removed for export] *)
  Lemma c1_pro : forall regs (ret : word) k,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k ->
    getr regs 12 = Z_to_bv 64 (n - k) -> getr regs 15 = Z_to_bv 64 1 ->
    (0 <= k)%Z -> (32 <= n - k)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x74)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrP.f_memcpy + 0x240)) : word) (MK (k + 3)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + 16) /\ getr regs' 13 = at_ dst (k + 3)
      /\ getr regs' 12 = Z_to_bv 64 (n - (k + 3)) /\ getr regs' 14 = LWv (SB k 4)
      /\ getr regs' 15 = Z_to_bv 64 16 /\ keeps regs regs'.
  Proof.
    intros regs ret k H1 H11 H13 H12 H15 Hk Hnk. eexists. split.
    - mlw F_memcpy_x74 D_memcpy_x74 k.                            (* [comment removed for export] *)
      stepn F_memcpy_x78 D_memcpy_x78.                            (* [comment removed for export] *)
      stepb_ft F_memcpy_x7c D_memcpy_x7c ltac:(cond).             (* [comment removed for export] *)
      stepn F_memcpy_x80 D_memcpy_x80.                            (* [comment removed for export] *)
      stepb_tk F_memcpy_x84 D_memcpy_x84 ltac:(cond).             (* [comment removed for export] *)
      stepn F_memcpy_x21c D_memcpy_x21c.                            (* [comment removed for export] *)
      stepn F_memcpy_x220 D_memcpy_x220.                            (* [comment removed for export] *)
      stepn F_memcpy_x224 D_memcpy_x224.                            (* [comment removed for export] *)
      msb F_memcpy_x228 D_memcpy_x228 k ltac:(eapply (sb_val_word0' _ _ _ _ _ HOK); lia).         (* [comment removed for export] *)
      msb F_memcpy_x22c D_memcpy_x22c (k + 1)%Z ltac:(eapply (sb_val_srli8 _ _ _ _ _ HOK); lia).  (* [comment removed for export] *)
      msb F_memcpy_x230 D_memcpy_x230 (k + 2)%Z ltac:(eapply (sb_val_srli16 _ _ _ _ _ HOK); lia). (* [comment removed for export] *)
      stepn F_memcpy_x234 D_memcpy_x234.                            (* [comment removed for export] *)
      stepn F_memcpy_x238 D_memcpy_x238.                            (* [comment removed for export] *)
      stepn F_memcpy_x23c D_memcpy_x23c.                            (* [comment removed for export] *)
      mk_eq. apply mst_refl.
    - post. unfold v_addi. unorm. f_equal. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma c1_loop : forall (q : nat) regs (ret : word) kk ja jw,
    getr regs 1 = ret -> getr regs 11 = at_ src ja -> getr regs 13 = at_ dst kk ->
    getr regs 12 = Z_to_bv 64 (n - kk) -> getr regs 14 = LWv (SB jw 4) -> getr regs 15 = Z_to_bv 64 16 ->
    (ja = kk + 13)%Z -> (jw = kk - 3)%Z -> (3 <= kk)%Z ->
    (16 * (Z.of_nat q + 1) + 1 <= n - kk < 16 * (Z.of_nat q + 1) + 17)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x240)) : word) (MK kk) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x2a0)) : word) (MK (kk + 16 * (Z.of_nat q + 1))) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (kk + 16 * (Z.of_nat q + 1) + 13)
      /\ getr regs' 13 = at_ dst (kk + 16 * (Z.of_nat q + 1))
      /\ getr regs' 12 = Z_to_bv 64 (n - (kk + 16 * (Z.of_nat q + 1))) /\ keeps regs regs'.
  Proof.
    induction q as [|q IH]; intros regs ret kk ja jw H1 H11 H13 H12 H14 H15 Hja Hjw Hkk Hq; subst ja jw.
    - eexists. split.
      + stepn F_memcpy_x240 D_memcpy_x240.                          (* [comment removed for export] *)
        mlw F_memcpy_x244 D_memcpy_x244 (kk + 1)%Z.                 (* [comment removed for export] *)
        mlw F_memcpy_x248 D_memcpy_x248 (kk + 5)%Z.                 (* [comment removed for export] *)
        mlw F_memcpy_x24c D_memcpy_x24c (kk + 9)%Z.                 (* [comment removed for export] *)
        mlw F_memcpy_x250 D_memcpy_x250 (kk + 13)%Z.                (* [comment removed for export] *)
        stepn F_memcpy_x254 D_memcpy_x254. stepn F_memcpy_x258 D_memcpy_x258. stepn F_memcpy_x25c D_memcpy_x25c.
        stepn F_memcpy_x260 D_memcpy_x260. stepn F_memcpy_x264 D_memcpy_x264. stepn F_memcpy_x268 D_memcpy_x268.
        stepn F_memcpy_x26c D_memcpy_x26c. stepn F_memcpy_x270 D_memcpy_x270. stepn F_memcpy_x274 D_memcpy_x274.
        stepn F_memcpy_x278 D_memcpy_x278. stepn F_memcpy_x27c D_memcpy_x27c.
        stepn F_memcpy_x280 D_memcpy_x280.                          (* [comment removed for export] *)
        msw F_memcpy_x284 D_memcpy_x284 kk ltac:(m24).
        msw F_memcpy_x288 D_memcpy_x288 (kk + 4)%Z ltac:(m24).
        msw F_memcpy_x28c D_memcpy_x28c (kk + 8)%Z ltac:(m24).
        msw F_memcpy_x290 D_memcpy_x290 (kk + 12)%Z ltac:(m24).
        stepn F_memcpy_x294 D_memcpy_x294.                          (* [comment removed for export] *)
        stepn F_memcpy_x298 D_memcpy_x298.                          (* [comment removed for export] *)
        stepb_ft F_memcpy_x29c D_memcpy_x29c ltac:(unfold v_addi; cond).   (* [comment removed for export] *)
        mk_eq. apply mst_refl.
      + post. unfold v_addi. unorm. f_equal. lia.
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x240)) : word) (MK (kk + 16)) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src (kk + 16 + 13) /\ getr r 13 = at_ dst (kk + 16)
                         /\ getr r 12 = Z_to_bv 64 (n - (kk + 16)) /\ getr r 14 = LWv (SB (kk + 13) 4)
                         /\ getr r 15 = Z_to_bv 64 16 /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x240 D_memcpy_x240.
          mlw F_memcpy_x244 D_memcpy_x244 (kk + 1)%Z.
          mlw F_memcpy_x248 D_memcpy_x248 (kk + 5)%Z.
          mlw F_memcpy_x24c D_memcpy_x24c (kk + 9)%Z.
          mlw F_memcpy_x250 D_memcpy_x250 (kk + 13)%Z.
          stepn F_memcpy_x254 D_memcpy_x254. stepn F_memcpy_x258 D_memcpy_x258. stepn F_memcpy_x25c D_memcpy_x25c.
          stepn F_memcpy_x260 D_memcpy_x260. stepn F_memcpy_x264 D_memcpy_x264. stepn F_memcpy_x268 D_memcpy_x268.
          stepn F_memcpy_x26c D_memcpy_x26c. stepn F_memcpy_x270 D_memcpy_x270. stepn F_memcpy_x274 D_memcpy_x274.
          stepn F_memcpy_x278 D_memcpy_x278. stepn F_memcpy_x27c D_memcpy_x27c.
          stepn F_memcpy_x280 D_memcpy_x280.
          msw F_memcpy_x284 D_memcpy_x284 kk ltac:(m24).
          msw F_memcpy_x288 D_memcpy_x288 (kk + 4)%Z ltac:(m24).
          msw F_memcpy_x28c D_memcpy_x28c (kk + 8)%Z ltac:(m24).
          msw F_memcpy_x290 D_memcpy_x290 (kk + 12)%Z ltac:(m24).
          stepn F_memcpy_x294 D_memcpy_x294.
          stepn F_memcpy_x298 D_memcpy_x298.
          stepb_tk F_memcpy_x29c D_memcpy_x29c ltac:(unfold v_addi; cond).   (* [comment removed for export] *)
          mk_eq. apply mst_refl.
        * cbv beta. post. unfold v_addi. unorm. f_equal. lia.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & R14 & R15 & K1).
        destruct (IH r1 ret (kk + 16)%Z (kk + 16 + 13)%Z (kk + 13)%Z R1 R11 R13 R12 R14 R15
                     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
        exists r2. replace (kk + 16 * (Z.of_nat (S q) + 1))%Z with (kk + 16 + 16 * (Z.of_nat q + 1))%Z by lia.
        split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

  (* [comment removed for export] *)
  Lemma c1_exit : forall regs (ret : word) kk,
    getr regs 1 = ret -> getr regs 11 = at_ src (kk + 13) -> getr regs 13 = at_ dst kk ->
    getr regs 12 = Z_to_bv 64 (n - kk) ->
    (0 <= kk)%Z -> (n - kk < 32)%Z -> (kk <= n)%Z ->
    let m := (n - kk)%Z in
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x2a0)) : word) (MK kk) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (kk + Z.land m 16 + Z.land m 8 + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (kk + Z.land m 16 + Z.land m 8 + Z.land m 4)
      /\ getr regs' 13 = at_ dst (kk + Z.land m 16 + Z.land m 8 + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret kk H1 H11 H13 H12 Hkk Hm Hkn m. subst m.
    destruct (bits_lt32 (n - kk) ltac:(lia)) as (B16 & B8 & B4 & B2 & B1 & Bsum).
    assert (0 <= Z.land (n - kk) 8)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land (n - kk) 4)%Z by (apply Z.land_nonneg; lia).
    assert (0 <= Z.land (n - kk) 2)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land (n - kk) 1)%Z by (apply Z.land_nonneg; lia).
    destruct B16 as [HL16|HL16].
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x60)) : word) (MK kk) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src kk /\ getr r 13 = at_ dst kk /\ getr r 12 = Z_to_bv 64 (n - kk) /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x2a0 D_memcpy_x2a0.                        (* [comment removed for export] *)
          stepn F_memcpy_x2a4 D_memcpy_x2a4.                        (* [comment removed for export] *)
          stepb_tk F_memcpy_x2a8 D_memcpy_x2a8 ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (t8_run _ _ _ _ _ rom HOK r1 ret kk (n - kk) R1 R11 R13 R12 ltac:(lia) Hkk B8 B4 ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL16, Z.add_0_r. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x2ac)) : word) (MK kk) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src kk /\ getr r 13 = at_ dst kk /\ getr r 12 = Z_to_bv 64 (n - kk) /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x2a0 D_memcpy_x2a0.
          stepn F_memcpy_x2a4 D_memcpy_x2a4.
          stepb_ft F_memcpy_x2a8 D_memcpy_x2a8 ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x338)) : word) (MK (kk + 16)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (kk + 16) /\ getr r 13 = at_ dst (kk + 16) /\ getr r 12 = Z_to_bv 64 (n - kk) /\ keeps regs r)).
        * destruct (b16_blk _ _ _ _ _ rom HOK r1 ret kk _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
          exists r2. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
        * cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
          destruct (b16_tail _ _ _ _ _ rom HOK r2 ret (kk + 16)%Z (n - kk) S1 S11 S13 S12 ltac:(lia) ltac:(lia) B8 B4 ltac:(lia)) as (r3 & RUN & P).
          exists r3. rewrite HL16. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

  (* [comment removed for export] *)
  Lemma c1_run : forall regs (ret : word) k,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k ->
    getr regs 12 = Z_to_bv 64 (n - k) -> getr regs 15 = Z_to_bv 64 1 ->
    (0 <= k)%Z -> (32 <= n - k)%Z ->
    exists regs' m,
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x74)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (n - (Z.land m 2 + Z.land m 1))) rom)
      /\ (0 <= m < 32)%Z
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (n - (Z.land m 2 + Z.land m 1))
      /\ getr regs' 13 = at_ dst (n - (Z.land m 2 + Z.land m 1))
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k H1 H11 H13 H12 H15 Hk Hnk.
    set (q := Z.to_nat ((n - k - 4) / 16 - 1)).
    assert (Hq : (16 * (Z.of_nat q + 1) + 1 <= n - (k + 3) < 16 * (Z.of_nat q + 1) + 17)%Z).
    { subst q. rewrite Z2Nat.id by (apply Z.le_0_sub, Z.div_le_lower_bound; lia).
      pose proof (Z.div_mod (n - k - 4) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (n - k - 4) 16 ltac:(lia)). lia. }
    set (kk := (k + 3 + 16 * (Z.of_nat q + 1))%Z).
    set (m := (n - kk)%Z).
    destruct (bits_lt32 m ltac:(lia)) as (B16 & B8 & B4 & B2 & B1 & Bsum).
    destruct (c1_pro regs ret k H1 H11 H13 H12 H15 Hk Hnk) as (r1 & RUN1 & P1 & P11 & P13 & P12 & P14 & P15 & K1).
    destruct (c1_loop q r1 ret (k + 3)%Z (k + 16)%Z k P1 P11 P13 P12 P14 P15 ltac:(lia) ltac:(lia) ltac:(lia) Hq)
      as (r2 & RUN2 & Q1 & Q11 & Q13 & Q12 & K2).
    fold kk in RUN2, Q11, Q13, Q12.
    destruct (c1_exit r2 ret kk Q1 Q11 Q13 Q12 ltac:(lia) ltac:(lia) ltac:(lia)) as (r3 & RUN3 & S1 & S11 & S13 & S12 & K3).
    fold m in RUN3, S11, S13, S12.
    exists r3, m.
    assert (E : (kk + Z.land m 16 + Z.land m 8 + Z.land m 4 = n - (Z.land m 2 + Z.land m 1))%Z) by lia.
    rewrite E in RUN3, S11, S13.
    split; [| split; [lia | repeat split; try assumption]].
    - eapply msteps_trans; [exact RUN1|]. eapply msteps_trans; [exact RUN2|]. exact RUN3.
    - eapply keeps_trans; [| exact K3]. eapply keeps_trans; eassumption.
  Qed.

End C1.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
