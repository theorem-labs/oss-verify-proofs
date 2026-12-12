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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: the UBSan twin's names, re-pointed to the P table by                           *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require MmapSim. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require D17b.P6MemcpyBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import D17b.P6_code_31000_32000.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P6MemcpyMIS () := KReplay.lz_vm "#$6AI47Corelib4Init9Datatypes3nat00C!sE;7nat_indC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK!ss+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/!v9$5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!tkD!v$>1Z!uy/!tk-4True01!tmW5Hoare3at_C!ti@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3sub!sC<2le!uM@1!w:83and00!t@=mul!sC=add!sC<6of_nat!t}>t!xs:x00I!w+V6CatSim6msteps00C:!wpVWorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!zpamkstC9!shU4D17b<P6MemcpyBase4memk!t[W<Ref!sm%Lib5keepsK!#50?1K!x$;1!v'`6regupd!u:d3LWv!vri3sb_!v&A2!uhav_addi!}o@3K!}o<1K!|7e2!#:d;4bool00!#:DH6bv_eqb!#58@4BvWf!yS:q!#4P3!tX,6option00K!sHC2!xfi5mc_lw!sr\CP6_code_31000_32000=W_m!t-$_x12c!t%qF!t%/K!x>A2!tIqD!uL0!xI78eq_ind_rC4!#8Z%9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB5mkrel!ta9iff_refl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#;w;>pow_pos_nonneg!#=+<powI!#@P<!#>&<:pow!t'&!yY=list01I!u@5:ZM!uK,!t#$!yq$!#Cq3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#>/3!uq31!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#4vA1!sxA=!sx0C!y]<4find!zB@3!sD@1!zBF8!sJF5!wsE5!wsI!y0F4!t_F3!#O$=N00!#>#@;bv_unsigned!sPA5bv_eq!#7L76!#9/$!#<t{30!#<t{!t%sD!t%0!#C{U7WalkTacAgetr_!#H6$s_miss!#8:A!#DM=prod!#Bq=!sF%1!x,}4!x,}4!x,}4!v/}8!v/}8!v/}8!{6_?step_addi_at_pc!v{}!#I%|!t%s!v{/c!#6|@9bv_!#7L%!vW{4!#6d|4!#6d|!t%^!#PW3s!#PW|4!#5Z|4!#5Z|44!~Q_@!#:a/hit!#UkC1!x:i<sw_val_plain!xA}!#7l|4!#7l|48C3!#3o$7tactics<f_equal_help!vL}!#7=|4!#7=|4!#:F|5!#6m|5!#6m|!t%s!v//!#5y|5!#5y|54!#ALdbltu_f!#AL~15!#4[|5!#4[|58!#k{_5c_ltu!#_g<lt!#wL<6ltb_ge!#TxH5!xrXStepTac6u_Z2bv!#UcD7!#bvA;!#en%_rev!#n-e!#|1]7at_addi!#s#c9keeps_!#srf:!sq%refl!srd?not_in_regs_dec!swd;callee_kept!u`eruns_trans!{E34Znat5Nat2Z8inj_succ!sJ>9i!#i<&K!#`R?!#go/2!|BD5Psatz06!sOK5!sOK7!sOK2!uFN1!#8/itk_pc!#3v@lt!tfN3!#5r_4btgt!#`\77and_in!}$e;!}$%!zG$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.

(* [comment removed for export] *)
Module P6MemcpyAL.
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StepTac OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.WalkTac OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.MmapSim OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.RefMemcpyLib OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.P6MemcpyBase.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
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
    ltac2:(KReplay.run1z (kr_t_P6MemcpyMIS ()) [] "#-v<p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2g0000S10g000OQ!s-$!s'%\S11g002:S12g002_S13g003DS14O1O1S15O1S16g003iS17Q11Q13!s%4!sR&8O1S19O1S1:!s7%;O1S1<O1S1=O2S1>Q1=g004LS1?g004jS1@!s9%5DS1Af2g006FS1BQ!t@$6iS1C!t'$g007GS1DO3S1EO2f1O3S1FQ!sd$Q1Af3Q!sZ$Q1CQ12Q15!tL%GQ!sX%HO2g007cS1Ip,3srcf1O2O3S1J!sh,4!sh13!s+$!uM&KO1S1LO1S1M!sx&NO2S1OQ!sv$dstf2!sv%P!sv,5!sv-3Q!si%QO1S1R!si&SO2S1Tg008aS1UQ1<g009GS1Vp,1nf3O!sy&W!sy,6!sy12!tq/X!s,%Y!t'&ZO2Q!s{$!uF'XO1S1[O1S1\O2S1]O3S1^g009dS1_g00:@S1`f5O2S1ag00:^S1bQ!s@$;9S1c!sm$:O1S1dg00;VS1eg00<3S1ff9O1Q!wm&O2O2S1gQ!u;&6O2S1h!wC$<SS1iQ1hQ1eQ1gQ1d!uV$!s@$oS1jQ1>!s%$bg00=IS1kg00>MS1lg00@6S1mp,2fxf:!ux$<!ux'3!wq'3!v/-2!s>4QO1!s$1S1nO1S1oO1S1p!s=/q!v]&rg00A8S1sp,4mem0!xT%p,2bsf8O4S1tp,3romO5S1uQ!tl'0!tl:!tc%!tA$v!t6%w!tA,x!tA&yQ!t<7Q1ef8Q1cQ1d!vX$ff;!w4/S1z!w9%{O4!t`'O3Q1b!yK,0Q1EO2S1|f9O3S1}!sC3HO2S1~Q!|$'Q1{O2!si5NO2S20!{V+!sL:SO2S21!z7'!xr$!sP%2O3g00BCS22f:f0O2S2!{G%!s$$i205regs'pB0120O2pB1000!s+Gi211kpB1121i223ret!s3$2i234regs!s4$3S24i241q!t-$4!z#$=Q1?Q1FQ1JQ1PQ1WQ1^Q1a!uG$_!w6/g00CJS25!w<026O2S27Q1hO2Q!{=+27!{=$S28!{@&CiS29!{@+Q1kQ1lQ!yF1!xd?27O2S2:O4S2;!xK2!x4/!x&-2:O2S2<!w_/!w{/!sE%=!sE0!wt22:!yf$2>O3Q!wi/!w`%g00DCS2?Q!s%4f9!#4J&\!{6%2@g00EGS2Ag00FLS2B!|L%7g00GVS2CQ!s%,!#7T$2DO1S2EO1S2FO3O1S2GO3S2H!t#'d!t#&IQ2AQ!su&Q1ef7!w_$8O1S2JO2Q!sc'KO3S2L!#7{09!t7%!#7k%2N!sp89O1S2O!sp-PO3S2Q!sp-5O1S2!#7m%2S!sk5R!sc-TO3S2UQ1Hg00H5S2VQ1Af9!},%2W!yG&XO3Q1SQ!sC+!|V$Yg00I9!#6t$2ZO2S2[O3Q1N!sM,!}K$\!sj&]O3S2^g00IWS2_!z''!z$&9Q1r!z$8f7O4S2`!#4|'2a!sZ'Q2^!z]?7!z]&b!#4#+S2c!~q1!si$EO2S2df8O3S2e!sD4!u}$f!{$-bO2S2gO3S2h!sS4!uf$i!{6-!sS$jO3S2k!sS4!vb$l!{D2!sW$mO2S2nO3S2oQ22f9Q2^O2S2pO2S2qO2S2rO2S2s!}y$J2S2tQ1lQ!v7,g00K6S2uQ1>g00KVS2v!y/$!{e,g00LCS2w!s7%O2dO3S2x!sH'`!yO&yO3f9!|I%2xQ2GO3n010!s#$20000!xV$rQ2JO2S2zQ!wk/{Q2cg00LfS2|g00M@S2}Q1=O1S2~g00MbS30!s6$O2S31g00NDS32!u4$!x<23srcp,1n!xF$p,3HOK!yC$!t:%g00OPS33Q!u4,GQ1DQ!uQ&G!uQ%3!#Aq$1Q1QO1S35!uY%Q2wQ!s2$!sK&6f7f7!~]$PkS37Q2|Q2ug00RFS38O2S39g00RfS3:g00TAS3;!x;$!#C7&7O2S3<!s9$@Q1=f0!sA,!sd$=O3i251bpB0125Q2|Q1=Q3<O2Q2Wf5O6S3>g00T_S3?!#83%27!#@5&!t&$@O2S3AQ1iQ3@Q2!sz$BO2!#8_3`!#8U,3CO2S3DQ3@!#8U$3@Q1eQ3D!}H%3EO2O2S3Fg00UFS3GQ3AQ3B!su1?f0i261x!u,$6Q1`O1S3H!t2/IO2S3J!t23J!t2&K!zd$UoS3LQ1?!s%$_!s|$!sw'_!s=%g00VTS3MQ1_f1f0O2O1i271y!sM$7!sS%S3NQ27Q3Jg00W2S3O!sx'!s%/c!t+0!s19c!sS&2|!tH%WXS3P!tV+X;S3QQ1c!tV&4O2i281m!sc$8i291n!s1$9S3R!vD$d!sn%!ug&SQ26Q3IQ!tl9e!tlFe!tl/Q!tg'Q3QQ1e!tb,!t]%!tX'TQ1fQ25O1Q3Hg00X_S3UQ10!tH-f!s%$!t@90!u8'ff0O1!t&&6S3VQ2!|;$!sD&`O2O<S3W!xl'!s-+!sF&!y&,XOBOBS3YQ3@!zl$!u@%!{$$ZO<Q!xz,i!tV0i!ua'MQ1i!ua%S3[O1!xs1\!s|&3ZQ28Q3K!w1`3T!yi%Q3Y!x;&3SOBS3]O<O6f0O4S3^Q!|1$YD!#G^&!#L@$3_!s6$;O1S3`O2S3a!u7$`Q3_O2!{>$`Q3`!#B^%`g00YlQ3_!s9$S3b!#Dr0S3c!sX'_O2S3dg00ZIS3eg00Ze!s]%f1O3pB0000i2:2Ha!u:$:S3fQ3dQ3e!sf'!t$/!sF$g!{<%[IS3hg00[iS3iO1g00\US3jQ!s3&]5S3kQ1?f!x-$lg00]SS3mQ1?!sE$^1S3ng00^US3o!s;'_@S3pg00__S3qQ3qg00`?S3rg00`_S3s!tG%aJS3t!s1&mS3u!wc$4O2S3vg00bPS3w!yt'S3xO3g00c3S3yQ3vO4g00cZS3zO7g00d:Q!tK&Q3rO2S3{g00d\f0f2!#7T'eNS3|O2S3}Q1@!s9&nf0f2O2Q3|O!vx$fZ!t?%f1O3O4S3~i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x!zU%>S4!|u%@!z4%f0!uA$f0O3!wH$>S41f0f;O1i2?7__arith!sn$?i2@7__sat15!s7$@i2A!s7&6!s7$Ai2B3Hq0!s3$BQ!zH$Q3aQ3cQ3fQ3gp-!~@'3h!x7$Q!x?,g9S42!sA$!xE$2O2S43f!s@$WS44!ve$O4S45Q!xT,h5S46!w&,pQ!xE$Q!x@$hYS47!sB7Q3n!s=9!xn&i=S48!tW$!xV%dO2S49Q!y&$Q3x!s='!#3C'4:O3O3S4;g00i`S4<g00jGS4=!sV$!yU%3!sS+>Q3vO3S4?O4Q!y=&jjS4@!ta7f4O6S4AO7S4BQ30Q3qO1Q!ug9!uK@Q3xQ4<!z^$!tB$S4C!su,!vB94C!sxBvQ4<Q4>!sx&O7O8S4DO8Q3{Q3~!zV%!zJ%!zA%!z9%i2C4__x!#7V$Ci2D4__p!zU%DS4E!y5,!#>c$3DQ1V!#6U%4FO2!y'%G!#3@$!~W$4H!#?6&`!sC%IQ1_f2!#[3$!#R;112>!s+$C!s+$DS4Jf0Q1i!#@B&;O2S4KQ3EO2S4L!s9%f3f5O!{R%?!{X%!{M%!{F;!{@6Q3l!zo'!x%;!wT/C!vaCS4M!v?$!ui$!v7$NQ4H!u[/S4Of0f;f5O2!u0M!}P<Q!}#,!u6<!z[,!yJA!|P%v!|P&2JO2S4PO3S4Q!yc0S4R!u|C!yW%!yO'S!u4,!y4&ef1!t-&Tf!xx/!xr4Uf0Q!x\,O4!vP;OIg00kNS4VQ17f0O1Q17f1O1!#M<&7f2O1!zi$3!#6X$g00klS4Wf3f2O2Q!s/$!#dR$4X!t]%!#7$%4Wf2f1!sI%2f0!#[L$!sx$3O1!sA$3!#<b%4YQ4X!sB&4O1!t$$!sB&g00lVf2!tO%f0n20!#Lh&12!s-%0i2E2b!}0%Ei2F2b!}-%F!s+$9S4ZQ!uR44Y!vE$E!s+$F!s+$9S4[f0Q1<!#`$3!#_}$pO1S4\!#_s'4]!#NZ$4^Q2z!#B5%4]O2!ur+Q1<Q4^!ut$Q1<Q2zO2O3dO4i2G1H!wA$GS4_!#Q?&!tA$!sz$Q2w!s2%O2dO3Q2zO3S4`g00m:S4aQ1=Q4^!sY$!#Td-Q2?f;Q2@!#V_,f9!#VW&4bO3S4cf0!#U,89O4S4d!#P@'4e!s{-!s%34cQ!#YK39Q!#YC-4fO3S4gQ!#Y$39Q2OO2S4h!sP+iO3Q!#Xb39!#Xb-O3Q1H!#Wk%;!#UX$4j!#g7$!#XT,;!#Tp$4kQ2Z!s@%N!s@,NO2S4l!sZ&S4m!#WO>9Q27O2!#WL,4nO3!y\$5Q!#U1$!w5-:!w528!uN+oO3S4p!wm$!#fz+4q!sc,uQ1>Q!#Ua/d!#S1,d!#Rd$4rQ2yO3Q4p!w?$pQ4r!vI28!~g&s!tH+t!#Uo11Q2VQ4^!sN&u!t^0v!xU?pQ2IQ4tO3!x658Q!#^0,!x078!x01S4w!x3,:!x3&x!x34:!x3&y!x3$S4z!x6/:!x6&{!#@B%|O3S4}Q1yQ!#cu+Q31Q!#W_K!vn$^!#W`'mVS4~Q4rQ!#WF$35Q2J!#W>+2J!wX%50f8f8Q4sg00o1S51Q39g010LS52Q!#W&$4x!#Vu79O2S53!yb'S54!sU&3=Q54!#W#&=O2Q4xf6O6Q1AQ4p!vI$g011gS55f:g0135S56g013UQ17Q16O1S57Q1=O2S58g0145S59Q!s9$Q2@Q4oO4Q3hQ58O1S5:!|[%31O4O6S5;Q!#X+58O2S5<O2S5=Q1iQ5<!#X+$5>!#X+'3DQ5<!#M`$5<Q!#W^%5?Q3GQ5=Q5>!sJ$J!sJ0KO2Q!#Vq<!#VG&Q3YQ5<!tA$|Q1?!sh$S5@!#QY?3\!sY&5@!#Q6&!#P;$1O4S5AQ5?!#@QM!#=w?4QQ3yQ4Q!#=^%!#@WA5BQ!#KM0!}6$5CQ5C!#KQ'5Df0f<O1!#@W;!u654EQ!#C`1!vB$E!#C`$5F!s9%f3f6!#C`=!v5S!#C`D!#HnE!vW+!#D2C5G!w5$N!#SJ%4T!#@q0S5Hf0f<f6O2S5I!u[M!#D3~!#D304QQ4PO3S5J!#D$05K!#D$O5L!#D$4Q4T!y`$!#C~?5Mf0Q!xz,!#C~>Q4ZQ!#A&:2Q!#@z,5N!#@z$5OQ4u!}V'N!#@z15O!#@z'4u!#@z%!t8$GS5P!#@u/!su$!#@u%5N!#@u$4uO3S5QQ!#@p$5O!#@p6Q2?f<!#<d1:!#;B&5RO3!#@&4:!#@&/5SO3S5T!#A?::O4S5U!#;h'5V!#;h:5T!#;]4:!#;]-S5WO3S5X!#;c4:Q1RO2S5Y!sP+Z!#@s-<!#;f$5[!#;f3<!#;f$5\!#@s3<!#;c$5]!#@s&5!#qD?:!#@s25_!#@s94gQ5OQ!#DI,5`!#@R=2M!#@R+2M!#;x%a!#@R%gQ2?!sv$aQ4i!#@3/1!#@3$5O!#5{%b!t?0cQ4n!#=oQgQ5O!#=o&14US5dQ5a!#=o,O!#=o,O!tu&ef9f9Q4hg0160S5f!#=o$7KS5g!#=o&j!#=o7:O2S5h!#=o+i!sU&53Q5i!#=o%53O2Q4jf7!#=o%g!xR$Q55f;Q56Q58Q!#=K+IQ4fO4!s=4@Q4bO4Q5:O3!#=\0j!#=\69O2S5kO2S5lQ1iQ5k!#=\%m!#=\/k!#=8%k!#=\'nQ3GQ5lQ5m!#=\&!sJ-!#=\Mk!tA$!#3+$!tU$o!#=\C!sY$5o!#=\02O4S5pQ5n!#=\j!#TU2O!|=%qQ3yQ5q!#=rIrQ!#=r1OO2S5sQ5s!#=r+tf0f=!#=r>!uL4!#=r4=O2S5u!#=r%v!s9%f3f7!#=r>!vKR!#=rg!vW+!#=rD!w<$!#=r'!#Wq$!v\$x!#=|2yf0f=f7O2S5z!ueM!#=|~!#=|05q!#=|%{!#=|1|!#=|P}!#=|55x!#=|E~f0Q!y+,!#=|Z!#X''oO1S60O1S6!$:@+62!#>4$63Q5b!~-&62!#>4163!#>4'5b!#>4064!#>4/!su$!#>4%62!#>4$5bO3S65!#>4%63!#>49Q2?f=!#>71;!#</&66!#>76;!#9E$67!sM+8!#R'6;!#=L/69O3S6:!#>^:;O4S6!#P~'S6<!#>^76:!#>44;!$1_/6=O3S6>!#>4+=!#>4$6!#kY%6@O3S6A!#>:+=!#>:$6B!#Rz$6CO3S6D!#>@+=!#>@$6E!#>@&6F!#>@>;!#>@26G!#>@95XQ63Q!#AJ,6H!#>@>R!#>@,R!#<I$6I!#>@$5XQ2?!sv$IQ5Z!#>@663!wy&J!t?0KQ5_!#>@P!u'$!#>@'8fS6LQ6I!#>@+1R!$,I,!tu'Mf:f:Q5Yg01:AS6N!#>@$;\S6O!#=i&[!#>@7;O2!#>='6P!sR'hQ6P!#>=&hO2Q5[f8!#>=$5X!#>='<!#=~3NQ5W!#>=5IQ5S!#>T75R!#>T'!#>V/6Q!#>V6:O2S6RO2S6SQ1iQ6R!#>V$6T!#>V-6R!#>2$6R!#>V&6UQ3GQ6SQ6T!#>V%!sJ/!#>VL6R!tA$!#3N$!tU$V!#>VB!sY%6V!#>V03O4S6WQ6U!#>Vy1R!|S%XQ3yQ6X!#>VH6YQ!#>V01!uY$ZQ6Z!#>V'6[f0f>!#>V=!uL5!#>V4>O2S6\!#>V$6]!s9%f3f8!#>V=!vKS!#>Vg!vW+!#>VC6^Q!#>V3!v\%_!#>V16`f0f>f!zt$a!ueM!#>V~!#>V06X!#>V$6b!#>V06c!#>VO6d!#>V56_!#>VD6ef0Q!y+,!#UT\!#>F-f!#>F%gQ6J!}v'f!#>F2g!#>F'6J!#>F1h!#>F0f!#>F,f!#>F$6JO3S6i!#>F&g!#>F<Q2?f>!#>I1<!#<G'j!#>I6<!#9N%k!sM+l!#>I6<!#>I0m!#iQ6<!#=^0nO3S6o!#>m:<!#<P-p!u@56o!#>@+>!#>@%q!#>@%r!#UQ->!#>=%s!#>=%tO3S6u!#>=+>!#>=%v!#>='w!#>=><!#>=3x!#>=96>Q6gQ!#A%-y!u=/6>Q34Q6@O3!#v18!#E#$z!y_,{!xh-{!#<g%|!t-0}Q6GQ31g01=7S6~!t9%1l!tX2g01>CQ34!#=j,d!#=j,!#pO%70Q6@Q6|g01?^!#=f$A9Q39!#=:%6?!#=f'Q2Vf0g01BTS71!si$!s{,O3O2O2S72Q6r!vE,|!sh$@O2Q1AQ6>!#=i'=!#=;3SQ6=!#=R5NQ69!#>$768!#>$766!#>$,O3S7!#>,,!~$/2VQ6g!{W%74!}$'{!}w%75!}t'{!}t274!}t+75!}t0OBS76!y,3AQ75!w}/77!y,0A!#u+&!#D>,!#BG&78Q6C!yG62Q!y?-79!y?,79!s_&:!t@0;!y?%Q!y:/!te0g01C<Q78Q78!x='!#Le4!s%+[!tH'<!tS'!s5%=!ym,7=!#4Z%CQ7:g01DW!yj%F2!yj-B!yj1Q!ye/!ss$!ye%Q6t!yb3C!yb&A!~K$!yb81HQ6@O4Q7!xo$>Q1S!xo97!#ta$S7?!w,&!vn$O3S7!$CF&79!xo3?!xo,@!xo4A!xo3DQ7@!wU0B!sB/2VQ7@!tQ&C!#45867!#4-,7D!~T+GMS7E!#I_J!tU$!x\+HYS7F!z8'!#bj,1!#bj%7GQ2xQ36f;f;Q66g01J4S7H!x3%KOS7I!x3'EQ!#I_2dstf<O2S7J!#Ib'7KQ!$PE,dstf;O2S7LQ7K!xA&7LO2Q6E!#Io&6DQ1N!xH;SQ6CO4Q7>O3S7MQ1N!#I@&7N!#I@/4KO2S7OQ1iQ4K!#I5$7P!#I5-!sG%QQ4LO2S7RQ3GQ7OQ7P!#I0%4K!#I0$4K!#I0N4K!t<$!$-b$!t/$S!#I0B!sY%7S!#I004O4S7TQ7R!#Fb00Q41f0f?!#G@=!wa&6!wa/6j!|S36!|S&DQ2@O2g01LjS7Uf=Q7M!#6C$Q39Q2|Q2~g01N7S7V!s]'O2O6O6S7Wg01NYS7X!$WcE;Q!uB6MQ4Of0f?f9O2S7Y!uG;S7Z!sd7SQ4U!#Id/?O2S7[!#Id$7\!s9%!#C^>S7]O9Q7ZQ7]OJ!#[AD3Q1vO1S7^O1S7_!#5N+!$\#%7aQ7C!#3:&`!#3:2a!#3:+C!#Cy07b!#Cy/7`!#7v,!$ZC$Q7CO3S7c!#Cy%7!s+$!#Cy;!#D#%?!#D#1=!$,\,!#C|2=!#4/%d!#C4&7e!#C|6=!#b`$7f!$-O==!$3Y:?!#>6$!#qa2?!#C6$7g!#qa%S7h!#DR9Q7d!#5^-i!ur/7h!#Ch+?!#3A$!#Ce%7j!#Ce>=!#Ce1!#Cb:u!w;$!#7C7k!tc/k!sY/2VQ7a!vx&l!tQ;Q6k!sI$!sl/mQ6xQ31Q!#8+MuQ7a!#8+'OlS7nQ7GQ4rQ50Q6kf<Q6lg01QGS7o!#7k$RbS7p!#30&v!#7k7=!#ZL,7q!sR&7JQ7q!#7[&JO2Q6vf9!#7[%u!#7['>!#7[6t!#C341HQ6r!#CJ5SQ6n!#D78m!#D78l!#D78j!#D7/!#D;$r!#9$-s!#9$/5EO2S7tQ1iQ5E!#9$%u!#9$-5EO2Q5FO2S7vQ3GQ7tQ7u!#8}%!sB$!s`%!#r_NE!t9$!#r_$!tM$w!#r_C!sY$7w!#8}05O4S7xQ7v!#5{/5BQ5Df0f@!#8}Dl!xs/7e!#8}2l!#8}%uQ2IO2Q7Uf>Q7r!wC%!#8x'Q!#8s%l!#8s+yQ!#8nFQ6kQ!u46GQ5Hf0f@f:O2S7!#oD;S7{!sd7LQ5M!#8o/@O2S7|!#8o%}!s9%!#8o@~O9Q7{Q7~!#8o@2Q!#8_,80!#8_$81Q7l!xI&80!#8_181!#8_+l!#8_082!#8_/!su$!#8_%80!#8_%lO3S83!#8_%81Q!#8_E@!#8_1>!#8;&84!#8b6>!#4h$85!sM+6!#8b6>!#8b$8!#mR'88!#8e6>!#Uc/89!#8h-@!#T~$8:!#T~$8;!#8n-@!#8n$8<!#T~$8=O3S8>!#8q:1eQ8!#IG$O4S8?!#6Q'8@!v7/8>!#8|+@!#Uf$8A!#9#&8B!#9#>>!#Uf28C!|7'g01T=S8D!}m$=Q2}Q!%6T%9!y-%!$N=%8E!t'8O3S8FQ8FQ7fQ1eQ7d!wE&G!yW'E!$OU%8FO2S8H!#4f0uO2S8IQ1iQ5u!#4f$8J!#4f/uO2Q5vO2S8KQ3GQ8IQ8J!#4f&u!#4f%u!#4fOu!t9$!#4f$!tM$L!#4fC!sY$8L!#4f06O4Q8K!#hlj!$$-%J!#hVH8!$XS$!}M$5!yT$5C!yT%!#hT&8Nf0fA!#6;<O8Q1@Q!xB:Q7fO4!s@98GO4O3S8OQ4a!se<87O4S8P!sF$!~;BA!~;2?!#Ct=!$Y&$!sG-N!sG5!~2$Q!}f+R!~27!#lk$S8S!#Ct5A!#Ct8!#T_%!#Cq%8TQ81f0!|Z,U!}\0T!}\,A!#CZ/8V!}Y??!#CZ3i2H1o!xa$H!#C_18>Q81Q8P!tQ,W!sB/2VQ8!$[H%8X!#3x<7!#CH28YQ8C!#CHP!tX$!#CH'TZS8ZQ7GQ5aQ5eQ87f>Q88g01V5S8[!#CH$WPS8\!#=S%8AQ!#CH6?!#CH,8]!#T22>O2S8^Q8]!#=y%8^O2Q8Af;!#CU$8>!#CU'@!#CU58=!#CU78;!#CU78!#`O6NQ8!#`O6IQ86!#CU784!#CU48_!#CU,8`!#5m/6\O2S8aQ1iQ6\!#5m%b!#5m-6\O2Q6]O2S8cQ3GQ8aQ8!sB%J!sB%!s`%!#w^N\!t9$!#ap$!tM$d!#w^C!s%$8d!#5m0!~Y$eQ8c!#@a0rQ5tf0fB!#CUC88!y$/8R!#CU188!#CU$8>Q2N!#CU$@Q8_!wZ%!#CU288!#CU'8f!#CUH87Q!u46wQ5yf0fBf<!$g{<S8g!sa7}Q5~!#CR/BO2S8h!#CR$8i!s9%!#CR?8jO9Q8gQ8j!#UCC2Q7^O1S8k!#CZ+l!#CZ%mQ8X!#=%&l!#CZ2m!#CZ'8X!#CZ1n!#CZ0l!#CZ,l!#CZ$8XO3S8o!#CZ&mQ!#CZEB!#8E1@!#7X'p!#8H6@!#8H-S8q!#8K6@!#8K%r!sM+s!#8K6@!#8K%t!sM+u!#8N-B!#8N+S8v!#8Q-B!#8Q+S8wO3S8x!#CT>r!#CT'y!#6]+z!#8v/x!#8v+B!#CT%{!#8y'|!#8y>@!#CT3}!|6+!#CO$8EQ!#Bu$8S!t]$Q!#8\%~Q!#Ba17[O2S9!z_$7[!#3r$91!#3r-7[O2Q7\O2S92Q3GQ90Q91!#3r%!sB$!s`%!#3rM7[!t9$!#\_$!tM$3!#3rB!sY%93!#3r08O4Q92!#Baj!$+9$5{!#BaH94Q!#Ba'6ZQ1eQ5s!#Ba095f0fC!#BaZ8S!#Ba;~O4O3S96!#Ba?tO4S97!#BaFC!}B2A!|$'98!}B7A!}B099!}B7A!#|U/9:!}?7A!}?%9!$=:'9<!}?/C!}?-9=!}?/C!#Mp$9>!}B%9?O3S9@Q8m!#Bp,9A!ug/9@!|x,C!|x%9B!t%&CO3S9D!|{?A!%E0$9EO4S9F!t1,!$;V&!#Bz3xQ8mQ97!sP,H!sB/2VQ8m!}D%9I!#3F<t!#Bz29JQ8}!#BzQxQ8m!#Bz'XkS9KQ7GQ6IQ6MQ8tf@Q8ug01ZFS9L!#Bz$[aS9M!#<x&{Q!#Bz6A!#Bz,9N!#Bz2@O2S9OQ9N!#=F%9OO2Q8{f=!#Bz%x!#Bz'B!#Bz6w!#Bz8v!#Bz8u!#Bz8s!#Bz8q!#Bz8p!#Bz49P!#Bz,9!$;m07|O2S9RQ1iQ7|!#6-%S!#6-/|O2Q7}O2S9TQ3GQ9RQ9S!#6-&|!#6-%|!#6-O|!t9$!#6-$!tM$U!#6-C!sY$9U!#6-09O4S9VQ9T!#61/6YQ6[f0fD!#BzDu!y$/9<!#Bz2u!#Bz%xQ2S!#Bz$BQ9P!wq%!#Bz3u!#Bz'9W!#BzItQ!u46^Q6`f0fDf>!#Bz=9X!sa7dQ6e!#Bz/DO2Q3EO2!s3%!#Bt?9YO9Q9XQ9Y!#_HB!#Bl,9Z!#Bl$9[Q9I!x@&9Z!#Bl19[!#Bl'9I!#Bl09\!#Bl/!su$!#Bl%9Z!#Bl$9IO3S9]!#Bl%9!$Ef$!#8PAD!#8P1B!#T3=B!#T3BB!$xIBB!#8G%^!#T,5D!#T,8D!#8A%_!#T0&9`!#BZ=9^!#BZ&9a!#6=+b!#8`/`!#8`+D!#TR+S9cO3S9d!#8]>B!#BZ%S9e!t',f!#q799@!wI$!tw;!$Q7%9gO4S9h!su,i!#:\17GQ9C!$6@8!%f8+9j!x|-j!$%F$9kQ!s~/lQ9!$/w2!tp%!sK'g01]<Q7G!s%$0Q9CQ9kg01^!$/,%`!$/,,9!$/,,72Q9c!~l29!$-k%9@!#8A'C!#8A59?!#8A79!$5f6SQ9<!#8A79:!#8A79!#Tk6@Q98!#8A5m!#8A+!$0819[!wl&n!},'j!}|&o!}y'j!}y3n!}y,oO!$0819p!y;3DQ9o!wn0q!sB/!xc&x!xL,1x!xL&r!s\-!xI%g01aM!xK,!t$0g01bYS9s!$/f&Y!$/f,Y!sx&t!$5a%11Q1LO1S9u!#4z/!s++!$5Z0O1S9v!st&9uQ9v!st&wQ9rg01d4S9x!yX%eOS9y!#>s&AfCQ1ZO2S9z!yb&2ug01fjS9{f0!yS$d!~X$O2S9|Q38!yy+!zA&!$=4&2uQ9{!~&&ZO2f0O2S9}!sW51]!sW/f0!%_t&e!ws'_!#`s&!tA$~!sh6!%`M,fAO2S:0O2S:1!tW1]!t#2f0!s~/:2!s~3?Q1\!#Jm%!ux$gmS:3f0!td&!ts2!s5%8hO2!s{-O2S:4!s}$i2I1z!t&$!$4Z$?Q:!%Kw&2uQ:3Q1\!s~2f0!sm&S:5!s,%6!to,!sk'1eQ:!sN%S:7!sv2!w6$:8!s[/!#@%%b!sM+!%E^%:9!sL$!%[=$!t:$:!%=e&_f0f1!|W%!sX%2f1O2S:;!s~&1000S:<Q::!sI,3!sj%=!sI-g01hJ!t<%!%=`8!tp$!%V\%!tv&:<pB1!s;$1126f0!wU$eQ8h!ug&>!#D1/8hO2S:?Q1i!sH$8O2S:@!#D1-8hO2Q8iO2S:AQ3GQ:?Q:@!#D1%8!%qY%8h!#D1N8h!t9$!#Z]$!tM$B!#D1B!sY%:B!#D10;O4Q:A!$RVk!%Ll9A!%/OA!%OB$vQ4>O3S:Cg01hjS:D!%%T&;Q49O3!%M2'S:E!$SeN:C!$qq&!#>j$:FQ4<!$ZT&\O2S:G!$VsI!s+$!$Su%!%Ms-f!%['$V!zo%S:H!$^D&:I!x5$e!%N6$!s8$J!yY&K!tJ$!$TB:f0!yQ&!#3`%FO2S:LO2f!%'&$!$TR>3!#9O$!~20:7!t]%Mg01iQS:NQ:7!{%0!#4d$OQ1i!~4$!{%$!$>a/:0!ze%:0!uR+Q!{1$OQ:!$>f&!sJ/!{1M:0!tA$!{1$!tU%R!{1C!sY%:R!{11:O4S:SQ:Q!{4~!yr$!{1@;Q4<Q:C!#[{&4AO7S:T!$^BN:F!$[G&:U!zP[!w|'H!%U<%:V!wK$`Q:K!z3A!#Li'EO2S:W!x[$fE!z3'S:X!z6;Q!wAp!~@K:FQ:Dg01jT!t6$!~2$!%eV$<O3S:Y!vh+Z!vhY:I!{7$K!%e-2!}c9:W!vK1[!}[=O6!}W&:1O2S:\Q:N!{:$!vcp!z5Q!zr'S:]!$bVO:^!vN-!y~+J!$bO=:_Q!y_~!y_YCQ:DQ!yG-`!uzQa!yJ4J!yJ@S:bQ!y6H1]O2S:cQ:NQ1\!uw5!%fG$!$npI!xV%G!#iGA!x0&1\O2f!%hI$!%CA0!tR`:G!w-0!tR=i!ue$b!tR,i2J6__sat!s6%Ji2K!s6%!#]<$KO3S:dO6!#HD8:\!#H=,eQ38O3eQ9>f=O6Q9zf<!s^/9zQ9?O2S:f!sN&1AQ9!#Vp%:gQ7U!#Qn5NQ9CO4Q9mO3S:h!#Q~$!#]x29?!tO$6S:i!#d'$9!#Kd$S:j!#Rk$:hQ1ZQ31O4S:k!#Q,4o!#Q,$:lQ1y!#;v%1x!#Pw1:l!#Pw'1y!#Pw0@!#rh29EQ9gQ8Hg01k7S:m!so&!s=$O!%_]%!#if$3DO2S:n!s>%!#=0+@!xS%!#=5-!s9+!z-$M!s7%!%_,$!%wm1:oQ9EQ:n!%wdafAfA!v'%fAO2Q27Q3DQ!%~X^!%}k'!%}`%C!%yUb!%}/&1`Q!%|%5!%{q%:pOBQ9gQ9g!#VA&gO2O<!#5b4Q1!$zPe4;O3Q3yQ6b!#u2G!uf$!x|'0!x|$Q1eQ6Z!zO&q!#u9&f0fE!#u6=4!#u8'9FQ9hO3!#t_%9e!#tEEQ2?fE!#bv1C!#bv=C!#bvBC!#bvBC!$Tp:E!#bs8E!$7z-!#b,+E!$7Y/:rQ1y!#tG+!uf+!s>$!#bB;C!$TM8!}q$bS:sQ1lQ9fO2Q9af0O!%y3$GO7O7Q9I!s7/Q8y!s5,Q8X!sB1?!sB-7l!sB07C!s~1O7Q6J!sH05b!s504u!s502z!s51_Q2eQ2s!#[?+9!&<7$:tQ!#mh+f9!#s_':u!sQ%f8Q:!$BL$=f8O2Q:tf6O6Q2dQ55f9!#7=52]!#b,5SQ2[!#bD72X!#bD72T!#bD72P!#bD72K!#bD72G!#bD3O3S:vQ1E!#sa&:w!v8$hQ2r!v8&2X!v--Q2!#pp'S:x!sH&!&9&,!$mT$1dO2S:y!sS-!#w:-srcQ!&CK$!sM$zO2S:{Q:x!#e{%2gO2Q2V!s|$!sG$|g01lfS:}!%4$%!s_$3S:~O6!&9o%Q2fQ7Uf9Q:v!va%!#;>22X!#;>%;0O6!uW$kQ2!$Y=&2]!uW0=!uW+;1!#yA27O2S;2!ud,:y!sV-!sS2Q!uP$;3Q;1!uP'j!uP%;!#lH%;4Q!uK$!t$$!uK%;!uD$\f4O6Q2i!uK,NQ2]!uK4]!uK'6!uK&oQ2!$\6&2!%7\/2>!#aj73@O2S;7!x+22ZO2S;8!s[3?Q3@!#7,&=Q:5!sF,IQ!$N$'!s~$O1S;9Q;9Q1eQ3@!sv&:Q2m!#>q&=!#_F%;9O2S;;Q!#>7'!sL$!#>7';:!&E'&!yE$3DO2S;<O2S;=!#>CI:oQ;:!s|$!tG$;:O2Q2mQ;=!#<@9V!#<@EV!sS&!sy%!&:z-4F!&:t2!#x}$1n!sS%p,1nO2Q2bQ;<!#?Zb7f7!#?Z%7!#?Z':pOBOBO<!&$T8!#L&@!#RAB3y!#^a+!#^Q%>Q4;O3!#^S'!#KqF!u]'!#=`%Q:H!y4&>Q1Vf0Q1ef1!xV$!$3z+!#Kx$f0f;!v]%!s{$!#=q:!#EM$;!}]$?Q:NQ3@!v'6:^Q:_f0Q4L!s{%!#]b>!se7aQ:bf0Q7Q!seEO3!#IM$!|j$Q;7!ue&@Q2nO3eQ2Yf3O6Q2l!~H,SQ2[!~H4[!~H'AO6!#6s/22f:!#@-+!%sx$:y!#>Q$!%sQ&4|O3!zU&!~]'!~R%!sc72VQ3=!#>h&;BQ1SQ;8!sn=2!sn2!sX%2V!#3g%5<!#?t%S;C!sk%:y!sk4:{!t[:!&&Y$SQ!sb'2V!#70+8!#@^'!ta33!uQ;!#9s-8!#7$%DO2S;E!t50f0!sz,g01mhS;Ff9!ss'U!w$${O3S;G!s[$@!tj%;3Q!sM$!s<'!s4%!sU'!s4&Q!#=`$!s4&L!#=W$!s4&H!#=N$!s4$f9!#=D$g01o3f9O1g020?S;HQ2@g021PS;IQ3}!ys$;!s_$!s61N!s62S!s611H!s62!sF3!sf04Q;5O6Q:|Q!#<`$!#:;%!zx&!&O_$;JO4!s$,i2L2H!&a?$Li2M2Hk!s2$Mi2N3H14!s3$Ni2O3H1!w-%Oi2P3H1!#9D$Pi2Q3H1!#Ni$Qi2R2H!s2%R!s+$!s2%!s^%3Q10Q!&bKQQ2Cf:O1!&jn1;K!&bG1;K!yu%2O2g022]Q!&WF%>!#GU&f0!&[6:Q;DO4S;L!#|&';Mi2S1r!u%$S!&c/&!&b=0!zB%!&b/6!za%NO!&b/=;D!u:%OO!&gT3ZO2Q1]O!&bG0S;P!tZ-!uE,!&j=IQ2Cf<O1O1S;Q!vc,S;RO2S;SO2S;T!#JE+i2T2r!wt%T!uq9!}M+;TO2!u|<!sB3!uy3T!#9&$!u^-!tB&!&gD7;MO3Q;PO2i2U2r!yi%UQ2^Q!&`d'!&`31!xX::z!$@\,;U!tp%!&_i-2f!#33%V!s:-iQ;3O3S;W!s:-!&_+1!#Dj$XO2S;YO3S;Z!xG/!t`$ZO2S;[!xK$S;\Q2pO2S;]O2S;^O2S;_O2S;`O2S;aQ!&_D'2{Q;U!%VSO!&]?,Q!&]:$34Q!&\V&Q37Q39Q3:Q3!#z+,!y@2;!y@%b!y@/cO2S;d!#EU%eQ!&Yi';d!#7=%fO2S;gO!&[a4z!}l1h!&ZR1;h!}l+S;iQ3GQ;eQ;g!sj1!#B4-!#VM$!ti-j!sA%S;k!&rg%O1S;lO1S;m!sM/nO2S;o!tL3o!u5&p!#t$B;dQ;o!#[jk;cQ;!#][bQ;bQ;mQ!&YiM3V!xM&Q;l!s^'!sa'2C!sa&;kg023iS;qf;!&vX&!#I{%!v|%2O<O<!#]%:;r!&Xv'!#w6B!&YF';fQ;p!v'd!wf$;r!&YF,!&YC';sQ;ig024MS;tf<O1!#h{&ff<!y3%u!#D]/!%84&!&-r7i2V4cstr!s4$V!#EI%!t0$Q!t'&!st1!#v_,?Q56Q3ig0252S;vg025^S;wQ1?g026GS;x!s1%7!sX%!zW$yg027YS;z!wk$EO2S;{O3Q!s\$Q!s<&DO2S;|!s4'5O2S;}O3O3g028BS;~O2!#Jf&O3!#Jh+2Q1?Q43f!s1'!&Ta$3O2S<0f3!#kg&O4O4S<1!#p@B!#mYE!&SL%5O2S<2!#p@&<3!&RrB!#|>W8!s+$!&UF'!s+$<2Q4:O3Q!&UA%<4Q4<Q!&Tq'Q!&Tl95O6S<5O7S<6!tx,DO8!#rGHi2W4__x!#A]$W!s+$DS<7!y&04I!#623ef3!#4i+!#6>/<8Q1V!$4B$O2f4O2S<9!sh-`f3O2Q1_f3f4O!&SD4!#s[6W!#sa%<:!#}`$5E!tQ$!tZ,Q1ff@!#B[-!t_1;!#7f%S<<!sP&p,!&7C%4f6O7!#M~9!|HF!%@0$Q!&5S;!}3XQ;v!|K'x!s+$yQ;|!|_3!&|l%2Q;}O3S<=O3Q!|T1S<>!|W+!|'E!{KE!ys/R!ysK!yk1?!yk3<9!y%$ef2!#k8$<@f3O2!xzIAf0Q!x>6!#ec%!wQ<OIQ4_Q4`Q!&N|4!&N&,4m!#B|;!&M+$dO2S<B!#C-,<!%+U'!#AP%4qQ!&IL,4}Q1rQ!#I5+!&GF[Q!&GA'!&G#'Q51Q39Q52Q!&Dv-;S!&C<$<D!|A$<Q1eQ;S!u0&EO2S<F!#AA5e!#9h%!|Y;G!&D{-1eQ<G!#AR+<HQ3GQ<DQ<F!#AR:!#A7$!#I^$<IO1S<J!#A7,<KO2S<L!t13L!u'&M!#A7CSQ<L!#A7lRQ<!&pRc;QQ<J!#A7T<O1Q<I!#A7=Q;qf<!wr'!#A2'<!#A2B<N!&Hr'!&IBK<EQ<M!u~d!wa$<N!#A221O4S<OQ<HQ;tf=!#A,-!'%;$<P!#6m/!%@<&!&2,<!#6p&!s{0!sl2<7Q!#9A'u!#9A5A!{f=Q!#9A'R!sP&p,!&2j%4f7!#9AC!td?5GQ5HQ!&0p;!siF!#6]/!#8M|5K!#8MXS!#8M:Q<!$zV$!#8KLTf0Q!wH6!#8KE5PQ!&FW7!&E6,5^!#8K>!%?k$O4S<!&&6+<V!#8K15`Q5cQ<C!&Ad[Q!&A_'!&AE'Q5fQ39Q5gQ!&?O-!#Rw1=!#6Y$W!#6T-XO2S<Y!&><$<Z!{\$k!w<$Y!#6W%[O2S<\!#8\:=!{t=]!&?{-1eQ<]!#8\,^Q3GQ<ZQ<\!#8\@!u%&_O1S<!'0s-<aO2S<b!t13b!u'&c!#8\B<YQ<b!#8\k<XQ<a!#5\b<WQ<`!#8\T!~H$_!#8\A=!wr'!#8\'=!#8\Cd!&Cr'!&DBK<[Q<c!u~d!wa$<d!#8\2!|e$eQ<^Q;tf>!#8\->!y%%f!#600!%5C%>!#8\D!s{/!sl2!#8\,6\!#8\5B!{f=!'R,&S<h!sP&p,!&+p%4f8!#8\D!td>5wQ5yQ!&&v;!siF!#8\~!#8\-|!#8\Xi!#8\;!#J-$OO2!#8cQjf0Q!wO6!#8cE64Q!&A-7!&?;,6F!#8c>;!#8c'k!#8c+l!#8c16HQ6KQ<V!&</[Q!&<&'!&;h'Q6NQ39Q6OQ!&9\-!#8c1>!#6`$!#bJ-<nO2S<o!&8I$<p!{c$RQ1eQ<!#bM%<qO2S<r!#8c:>!{{=s!&:0-1eQ<s!#8c,tQ3GQ<pQ<r!#8c@!u%&uO1S<v!u-/wO2S<x!t13!&o$$S<y!#8cCoQ<x!#8clnQ<w!#5ccmQ<v!#8cT!~O$u!#8cA>!wr'!#8c'>!#8cCz!&>#'!&>OK<qQ<y!u~d!wa$<z!#8c23O4S<{Q<tQ;tf?!#8c-?!y%%|!#67/!%'+&?!#8cD!s{/!sl2!#8c,7[!#8c5C!{f=}!#8c'~!sP&p,!%so$f4f9!#8cD!td>6^Q6`Q!%u^;!siF!#8c~!#8c,6c!#8cW=0!#8c@!$EN$!#8cN=1f0Q!wO6!#8cFhQ!&;K7!&94,6w!#8c>!$>i%=!%9S-=3!#8c2yQ6}Q<lQ31Q!&2:'77Q7;!s;'!&+^&7BQ7D!s;'!&']VQ7FQ!&'>1Q7HQ39Q7IQ!&%Q-!#951?O1O1S=4!#7,,=5O2S=6!&$N$=7Q!&%;$1eQ=!'%i$S=8O2S=9!#95:?!|M<=:!&&5-1eQ=:!#95+=;Q3GQ=7Q=9!#95@!u%&<O1S==!u-/>O2S=?!t13!#o0%=@!#95B=6Q=?!#95k=5Q=>!#65b=4Q==!#95T?O1Q=<!#95A?!wr'!#95'?!#95B=A!&-+'!&-TK=8Q=@!u~d!wa$=A!#9524O4S=BQ=;Q;t!#m;$!#95&@!y%%C!#vW7@!#95C7!%<<Hf;Q!tM0!t>3MQ4OQ7!#[<AS=D!sl@<?Q<A!#:M%|!#:M5D!|~=!&]=%2S=F!sP&p,!%uM$!#5|DS=GO9Q=DQ=GOJQ7bQ!&,Y7!&&h,7j!#6/>!$=y$S=H!&&N;7kQ7mQ=3!&%3[Q!&%-5Q7oQ39Q7pQ!%~+-!#5[1@!#3X$I!#3S-JO2S=K!%}+$=LQ!#tH'=!$7M$S=MO2S=N!#5['<;!%~B$<<O2S=OQ3GQ=LQ=N!#4z@!tH&PO1S=!$51-=RO2S=S!&#=-1eQ=!#lQ%=T!#4zCKQ=S!#4zlJQ=R!}zdIQ=Q!#4zT!{w$P!#4zA@!vj&!#4z+@!#4zCU!&&%'!&&QK=MQ=T!u~d!wa$=U!#4z25O4S=VQ=OQ;t!#ht$!#4z&A!y%%W!#jL7A!#4zD!&&cL!tN0!t?3!&&m%Af;!$M&;!#3A'X!sq@<SQ<T!#5$$:0!#5$5E!#5$<Y!#5$'Z!sP&p,1nfA!#5$H[O9Q=XQ=[OJQ82Q!&%z7!%~l,8B!#5$>>!#Un%!#D-+\!#5$'!$n417fQ8G!%ak/!#401A!~f%]!~a/^O2S=_!%|N$=`Q!#o7'=_!~d&aO2S=!%o9+<Q!%}d$<RO2S=cQ3GQ=`Q=b!#40@!tH&dO1S=e!tM/fO2S=g!%~_-1eQ=!#^T$S=h!#40C_Q=g!#40l^Q=f!}0d]Q=e!#40T!{#$d!#40AA!vj&!#40+A!#40Ci!&%K'!&%sK=aQ=h!u~d!wa$=i!#4026O4Q=cQ;t!#dE$!#4,&B!}<$!}v/8MQ8N!%t7?!#N$&8Q!&$s'!&$Y-!%~&,8V!|r?!#I3&jO4S=k!#>w1!%aj&8WQ8YQ=\!%|b[Q!%|]5Q8[Q39Q8\Q!%yN-!}m2B!|K%l!|F/mO2S=n!%xN$=oQ!#hH'=n!uB&pO2S=q!}m,g!%yd$<hO2S=r!}m$oQ=q!}mA!tH&sO1S=t!tM/uO2S=v!%z_-1eQ=!&c7$S=w!}mDnQ=v!}mmmQ=u!zmdlQ=t!}mUBO1Q=s!}mBB!vj&!}m,B!}mDx!%}K'!%}sK=pQ=!#b&c!wa%=x!}m37O4S=yQ=rQ;t!#]R$!}p'C!y%%z!#pg7C!#>wC!%~,M!tN0!t?3!%~7%Cf=!#>wD{!sq@<iQ<j!%<`/CO2Q!#?#4G!#?#:!#>|%!sJ&!sh%!#>yH|O9Q={Q=|OJQ8nQ!%}A7!%z9,8|!#5,>@!}E&}!#>|-~!#>|:8SQ!%yi1!#451C!~k$>!$Pe->!s'$2!%xi$>3Q!#cr'>!$ri%>4O2S>5!#45+}!%z#$<~O2S>6Q3GQ>3Q>5!#45@!tH&7O1S>8!tM/9O2S>:!%zz-1eQ>!&C'%>;!#45B>2Q>:!#45k>1Q>9!}5c>0Q>8!#45TCO1Q>7!#45AC!vj&!#45+C!#45B><!%}f'!%~6K>4Q>;!u~d!wa$><!#4528O4Q>6Q;t!#W7$!#42&D!#>|394Q95!%p9?!#>|+!%}6'!%|t-!%z6,9D!|u?!&He$S>=O4S>>!|x+>?!#?#19HQ9JQ=~!%xg[Q!%xb5Q9LQ39Q9MQ9!#wd<D!|N%@!|I/AO2S>B!%tS$>CQ!#[='>!%|\%>DO2S>E!}p+=E!%ui$=FO2S>F!}p$CQ>E!}pA!tH&GO1S>!+9Q->IO2S>!%vd/1eQ>!+9Q%>!%QYC>BQ>J!}pmAQ>I!zpd@Q>H!}pUDO1Q>G!}pBD!vj&!}p,D!}pDL!%yP'!%yxK>DQ>!$EFc!wa%>L!}p39O4S>MQ>FQ;t!#T&$!}s'E!y%%N!#w'7E!#?#C!%z2M!tN0!t?3!%z<%Ef?!#?#C>O!sq@=0Q=1!#Vx%WQ!#>w4I!#>wEI!#>w%E!#>wG>PO9Q>OQ>POJQ9\Q!%yL7!%vV,9d!#5$>!~a%O4S>Q!#4}+R!#dw19iQ9lQ>?Q31Q!%p6'!%ou7q!%ou,q!%n,$>S!%ou-!sk$g028n!sa%!%ou3Q9sQ!%oV$9wQ>SQ9xQ39Q!%n\'!%nR,Q9|Q3|!%241!%n;/}!sF5!%n&/~!sF5!%mJ-:2!sF3!%m$/Q:4!sF,!%lD76!sF6!%kl-8!sF/!}3&!%kb'9!sC$Q1i!%k8%>T!%39%3[!sI';!sf&1000S>UQ>T!s@'=!s@-g02::!%kAC!%1e%!tU&>UpB1!s;$1129f0Q1\Q:!$p0<F!#8J$V!#8E-WO2S>X!%j6$>YQ!%j{$1eQ>X!#8H%ZO2S>[O!#xC9F!#`A;>\!%ku-1eQ>!+WC$!sC%]Q3GQ>YQ>[!#:M@!u%&^O1S>_!u-/`O2S>a!t13a!u'&b!#:MCXQ>a!#:MlWQ>`!#7McVQ>_!#:MTFO1Q>^!#:MAF!wr'!#:M'F!#:MCc!%ol'!%p<K>ZQ>b!u~d!wa$>c!#:M2;O4Q>]Q;t!#OM$!#:J&G!#E?2!$nx7:ZQ<=!$ds,}Q!$nN$~O2!$m}7!$/bf!$lqV!$lM$!%j1+<5O7S>d!%_~I!%[v$!%j1&!$0}V!$lQ8<8Q:J!$l#%>e!xr$!$G<$V!+@>$S>f!%6;$>g!$1:H!#Tz/G!#Tz7K!#=%EKO1fG!sj$!$1uF!%rK&:MQ!%r31!#5~1E!#3{$h!#3v-iO2S>j!%q'$>kQ!#o%'>!+4\$S>lO2S>!'l/+=Y!%rA$=!v5$nQ3GQ>kQ>m!#5E@!tH&oO1S>p!tM/qO2S>r!%s<-1eQ>r!tJ&s!#5ECjQ>r!#5EliQ>q!~EdhQ>p!#5ETEO1Q>o!#5EAE!vj&!#5E+E!#5ECt!%v$'!%vPK>lQ>s!u~d!wa$>t!#5E2:O4S>uQ>nQ;t!#<U$!#5H&F!y%%v!$=Z~!$=Z-!#4,,:U!#3[f>!+Y7&!#35P:L!#3,5J!#3,EJO1!%~J&f4O6S>w!#30@Q!w>0!w/;!$w>2|Q!$vp6>x!%q7M!%#uE!'WX+>y!#9wY!&,8B3v!%n5/O7S>z!xp,Z!xpP!xj-4HQ1bf3Q1if1Q3b!#D6${Q1iQ>gQ!+`32!xx4!%y/%1`p,1nO2S>|!xA&@p,3Hn0O5S>}!xEAO3O6Q!%y4'!xRH!|[~1Q:]!$G7W>~!|^=f!$G%I?0Q!{ki!{EP!zpE!z#/`!z#QS?1!z&0!yq&f!yqFS?2Q!ySIcQ!%v5,:eQ3|!%ur::f!sC&:gQ:iO6Q:jQ!%tW1g02;FQ9oQ71Q9uQ1B!&CE$!'Wy+?3Q1r!#:b&qO!%tl0?!'w~+1r!%tlA>=!%tl$!xB?Q!%p;g9O3S?4!%p>\1dO2S?5Q!%p6/F!#gXE!%p:$>>!%p:->Q!%p:4:rQ1r!%mj9!#Yv<C!tg&6O4S?7!$#v3!%mk$>R!%mk~!%mkv;`Q!%je$;VQ;_!%eg&!%je/;E!#YQ&S?8!%Zp/!%I[$:y!sI-!%Xv+?8!zv$=Q:{O2!%TA+!%i{'!%iU&;WQ;^!tG'!%iU/;N!tG,9!%Zd/!tG,N!tG2;3Q?9!tG&;3O2!%Uj'!%hw+!%hQ&;ZQ;!'$k&!%hQ0;O!s|3!%hF,;8!sF3!%h<3!sF+!%h<,!%h4$;:Q;XQ;;!%8L?!#4o$!%d/s9!%d/^!%c|/!{p%:!%d#5<p!%d#>!}b,!%cx'!u~?>~Q?0!%76-!t,%!#OPF!s~@?1Q?2f0Q>|!sw&6!#?#&!u-B!%dO+;@Q;Y!%dD0;A!ym&\!%o@+!%wP$ZO2S?;!yw/1]!{@,<!#cw+?!+Rw$=Q1]O2Q?;f2O6Q;[!%wS$:v!&-m&O6Q!%][-Q;ae!s-$1>Q;P!#bw%!tK%1!%xu$?=f:!%Yf11!'A3$?>!%Wz+<BO2!sL5NO2S??!%X++!sL9SO2S?@!%Un0!sP$!sR6!%[-+2f;!%CV$!s$%Q!,I-,!#7Z0f3Q1rQ!$pT+!s>+!%[P?;Q=6O2S?A!$PG-!t\-|f!,@i/!%Z~-?A!%Z~<!sB4!%Z~1!sF$2!uV%=f0!uV,!%[-&O2f0!v0,3!wj$!tY2Af4!wg&B!tc,=!vm3!,P?+!sB5!sh$!w]$C!tm1!sP$!sR6!w]/>!%Gk$!w]'!sO-5!te&D!te-H!su45!yN&E!to-!sL3T!te2H!te65!te1?f5!yBF7Q1rQ=!yBR?Q>2O2S?F!yB<@!yB<F!yB>F!yBBF!yB,A!yBE7!wD&G!wD-j!vT48!wD&H!wD-}!sL7!y5$I!wN2}!wN68!wN1Bf8!y352\!t=,>=!um2Y!t31!sF$!sH0?;!t++Cf9!xRD;Q1rQ!#Be+!xRIC!#`t2GO!%jz1O2S?J!xp<D!xp<J!xp>J!xpBJ!xp,E!xpB4l!s~-6!s~15\!s~11efD!#p|'!x=2<!x=1Ff<!x;36B!st4E!st;=!st1Gf=!x'B?!#H6>!%Ip$S?K!wM,!xLIG!xL3K!xL7L!xL<H!xL<L!xL>L!xLBL!xL,If0O2S?M!xO>7g!se2K!w66@!w61Jf@O!#7L2A!sI1KfA!wW@C!wW?!%sc%!wTRK!wT3O!wT7N!wT<L!wT<N!wT>N!wTBN!wT,M!|zB9z!v]+NfDO2fPfEfNQ1efM!v/$fAf=f9f5f1!#m[;QO1O1S?O!#l4,?PO2S?Q!#o^&MO2S?RO2S?SQ1iQ?RQ1eQ?!%J+$S?TO2S?UO!#|f9Q!#|f;?VQ?!%//%!sx&V!#|f+?WQ3GQ?SQ?U!#nG@!u4&XO1S?Y!u9/ZO2S?[!t13!+cT$S?\!#nGB?QQ?[!#nGk?PQ?Z!#kGb?OQ?Y!#nGTQO1Q?X!#nGAQ!wr'!#nG'Q!#nGB?]Q?RQ?!+Gn&!y7%^!#nRB!sY%?^Q?TQ?\!v1d!wl$?]!#nR2FO4S?_Q?WQ;tfR!#nR-R!y4%`!#\@M!#i':!+EZO?4!#{3'!#\VD!+EW'?:O!&[s/f0fRfL!#QpBQ!uq0!ub5!s%%!#Th3!%n/+<0O4!uuD!%lfj3vQ4:O3S?a!%li&?!+F1$=!sS$>!%nW&2!~9+cO3S?d!#Uz'!t@??dQ!&s8'?b!&s80!#fb+!uA_?aO3S?e!u$1!t>%c!#Wt%S?f!t{If!t{-e!t{1!#kFNQ!|X,!#790;j!#7$0gQ:J!#5u$:JQ1eQ?!,tQ+!sa2f!#7l,S?hO2S?iQ1Vf2Q!%os$!$nr$?j!#6k%j!st$i!st+!#lT:f0fR!#C@$ffVO1f4!&=N;!#X'&:!#>_=!%E|?N!#8H%k!#>bQQ?k!#;x-!#3T$!#>^0l!#>^;O!#>^;l!#>^=l!#>^A!'y6$!#G;%!#>^40!#A|?G!vC?O!vC&m!vCTm!vC0S!vC5n!vC<P!vC<n!vC>n!vCBn!vC,G!vC7!vA>H!vA?P!#E?WP!#BT2T!#E?6o!vB<Q!vB<o!vB>o!vBBo!vB,R!#E?<!v@6I!v@?!#DG&p!y[Tp!y[0U!v?5q!v?<R!v?<q!v?>q!v?Bq!v?&!#L}-!v+5J!v+?R!v+&r!v+61!v+@r!v+0V!v+5s!v+9?=fS!s60!#dl,?s!uh1!#db-!sB4!#dX1!sF$!yE&J!#d@IL!v9?T!v9&t!u>,S?!,~gIT!|_3X!|_7v!yF<U!yF<v!yF>v!yFBv!v@,V!|_=!v@$!u_-3!xu@t!xu0X!u[3!uX:Af4!#f0$V!xA0!#e~,1eQ1efU!wJ$!t10Y!vf5w!un1!#fQ-!sB3!#fG2!sF$!v2&M!#f//!&D65!v/&O!yL?!,~}%?x!#7&RW!yI3[!yI7y!yI<X!yI<y!yI>y!yIBy!v=,Y!yI7f5Q!-$g3N!v>?!#SL$S?z!v>65!v>?V!v>3Z!#Sb${!#D%-|O2S?}O2S?~!z8<5!z8%W!y,0!#kQ,?~!yI2!#kG,!sB3!#kG2!sF$!vN&X!#k/+O2!&c9+1eQ?z!{80Z!xU/S@!w+$S@1Q?~O3S@!$-,&@1!u|2@!$sw-@3O2S@4O2S@5!&crL@1Q@!#S[&@1O2Q?~Q@5!#RUafVfV!sz%fVO2Q?}Q@4!#WQl|Q@3!#TFc{Q@0!#WQTZO1!s^-!#WQ9Z!x@'!#WQ'Z!}t$<S@6!#WT;!&e[$!#M#&?}!#]q&VO2S@7O2S@8Q1iQ@7!yT$!%]\$S@9O2S@:!#L{'@4Q@7!#LP$!sO%@4!#]H+@;Q3GQ@8Q@:!#]H@!|d%@<O1S@!%TM-@>O2S@?!t13!%2@%@!%TMC?}Q@?!xup>!xug=!xuZ<Q!x=>S@AQ@7Q@!&k8%!vR$S@!$Z^C!sY%@BQ@9Q@!%S{c!w7%@!%S{3OO4Q@;Q;tf[!#\h-[O!$xw2!t?%!$/hZ!#U~%4!#YL24>!#YF$@CO3!''X$!#Y^+!sP1@C!#Yh%!&mH_?5Q?iO2Q!$:u$!{]'?h!#@51!$0R1Q1ff_O1f[!$0UC4S@DQ@2Q4a!t?'x!#8'/[!#=Z3@E!sP$!#;y/P!#;y>!$g%%@F!#;y57!#;y:f0!#;G-!v:$If2Q?!$;>-!u0/!td&!#;n,7!#;n$YO3S@G!#;U,!#{~+f0!#;T1!s[$NO2S@!#{}+!sK9SO2S@!#{|0!#?E%3Q22fZf7O!#?P0If1!sj06!tl%!#A+0!s=$HO2!#=c+@E!tL46!'-[%!#=j&!sI9SO2!#=q0!sM$!tm&Of6!tm,Q1bQ!v?:Q1eQ@F!x~0\!x~5!#z{1!vZ-Q!sB4!$#O1@!#{?,P!vR/g02<HS@K!uJ,8!vO%ZO3S@L!ud08!vR2!#HI$Y!#HI4]!u25MO2O3S@N!uu-!u5/!sE&O!sE-!u83!#Qr$3S@PQ22fQ!$%L0!tx%!t,%!sl%!sM%[!sM,O2Q!uF/2W!u?3Z!u?5^!u?5Q!w/1!$&g-!sB4!$&g1!sF$!wK&R!$&V&O2Q!wD+4x!tb3[!tb5_!tb5!,5u$@S!tI,4{!te-!sE&T!sE-y!th2R!v{'UQ22fSf:!vy,!xm+:!y/%\!uY%!t<%!s{%!s\%]!s\'!uK%!t\/!$&%,!uN%\!uN5`!uN5V!vn14k!u+2V!vn,Tf;!vl35]!tD3]!tD5a!tD5W!v$%X!tG,!$'u2!sI$!sK$YQ22fU!$'Y$!vK0<!vK%^!u6/5[!#3v,W!uR'!t7%!sp%_!$+K&!u@%!tQ-!$+R4Q1ef^!uG5b!#S`3!vB+V!$+[%!v@+6s!s{7_!s{5c!vD5Z!uy'[Q22fWf>!uw2>!uw%`!uw/6q!uw-Z!xK16v!zp-!sB+!t+%af>!v5/!s:$Xf?O2Q2!,}F'Af@!t@%b!s|/8:!|`3a!uT5e!uT5\!uR%]!sp-A!tn-!sE&^!sE-<!y92\!v>'_Q22fcf@O2S@`O2S@aO2S@bO2f7Q2_Q@]Q@b!#R|$@^Q@af3!s1$_Q@`f1g02<efcfYf@fDf0O5!&{P+X2H5pB012Xi2Y2H!#=P$Yf0O5i2Z2H!&{S$Zi2[2H!#Cv$[f0O!sX%Yi2\2H!#;u$\!s<+[!s+$G!sh%]7_TmpHyp!s;$]f0!$U%%G!#>W/!tX%^1!&xD$^i2_3RUN!s3$!-K0%n2111000010121!%%O,G!s+$T!sL'0!sL-126000i2`1e!t5$`i2a2K!&vJ$ai2b3R!&~%%b!t2+0!t29i2c3R!&~I%c!t_Ci2d3R!&~i%d!tf7!sS1e3R!'#1%e!sSEf2R!sR%f!sRC!s+$UQ!$J<%!#bo;2Q1rQ!&KD+!#\$H:Q<oO2S@c!#[b;;!s60!#[b,@c!}d1!#[b-!sB4!#[b1!sF$!#41%<!#b,8!#vW,UeO!%/[$L!s+$M!s+$!yj%O!s+$!z'%Q!s+$!''@5i2g2IH!s2$g!s+$4f0O!yF%4o").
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
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StepTac OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.WalkTac OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.MmapSim OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.RefMemcpyLib OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.P6MemcpyBase P6MemcpyAL.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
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
