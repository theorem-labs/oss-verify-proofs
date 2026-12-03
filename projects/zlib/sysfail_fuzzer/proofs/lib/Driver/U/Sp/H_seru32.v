(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_fold. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_serbytes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_SER_U32 : Z := AddrUS.f_dsl_ser_u32.

 
Ltac sb_fix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 ?w)) _) => change (le1 w) with [Z_to_bv 8 (bv_unsigned w)]; mem_after_store
  end.

 
Lemma byte_of_shift : forall v k, 0 <= k -> k + 8 <= 64 ->
  ((v mod 18446744073709551616) / 2^k) mod 18446744073709551616 mod 256 = (v / 2^k) mod 256.
Proof.
  intros v k Hk Hk8. change 18446744073709551616 with (2^64).
  assert (R : 0 <= (v mod 2^64) / 2^k < 2^64).
  { pose proof (Z.mod_pos_bound v (2^64) ltac:(lia)) as M. split; [apply Z.div_pos; lia|].
    apply Z.le_lt_trans with (v mod 2^64); [apply Z.div_le_upper_bound; [lia| nia]| lia]. }
  rewrite (Z.mod_small _ (2^64) R). change 256 with (2^8).
  apply Z.bits_inj'. intros n Hn. destruct (Z_lt_dec n 8) as [L|G].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma ser_u32_bytes : forall v,
  map bv_unsigned [Z_to_bv 8 (bv_unsigned (Z_to_bv 64 v)); Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (Z.shiftr (v mod 18446744073709551616) 8)));
                   Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (Z.shiftr (v mod 18446744073709551616) 16)));
                   Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (Z.shiftr (v mod 18446744073709551616) 24)))]
  = DslState.ser_u32 v.
Proof.
  intros v. unfold DslState.ser_u32. cbn [map le_bytes].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. change (bv_modulus 64) with 18446744073709551616.
  rewrite !Z.shiftr_div_pow2 by lia.
  rewrite (byte_of_shift v 8), (byte_of_shift v 16), (byte_of_shift v 24) by lia.
  rewrite !Z.div_div by lia.
  replace (v mod 18446744073709551616 mod 256) with (v mod 256)
    by (rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists 72057594037927936; reflexivity]).
  reflexivity.
Qed.

 
Lemma cb8_bytes4 : forall (m : word -> option byte) A (j : list byte) rest,
  rw_cells psegsUS m A (CB 8 j :: rest) ->
  exists b0 b1 b2 b3 b4 b5 b6 b7 : byte,
    rw_cells psegsUS m A (CB 4 [b0; b1; b2; b3] :: C1 b4 :: C1 b5 :: C1 b6 :: C1 b7 :: rest).
Proof.
  intros m A j rest H. pose proof H as [[[WJ WR] _] _]. cbn [cell_wf] in WJ.
  destruct j as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|b8 j]]]]]]]]]; cbn [length] in WJ; try discriminate WJ.
  exists b0, b1, b2, b3, b4, b5, b6, b7. eapply rw_cells_recast; [exact H| | reflexivity| reflexivity].
  cbn [cells_wf cell_wf length]. repeat split; exact WR.
Qed.

Definition ser_u32_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (v : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(sp - 16, sp); (A, A + 20)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo sp
    /\ scells m' A (s ++ DslState.ser_u32 v).

Lemma dsl_ser_u32_spec : forall (sp lo A v : Z) (s : list Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> stk psegsUS m lo sp -> lo + 16 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> (A + 20 <= lo \/ sp <= A) ->
  scells m A s ->
  evt psegsUS (ser_u32_post x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp lo A s v m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 v) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_SER_U32) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI ST LO AL RA A8 A0 AB AP SC.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(sp - 16, sp); (A, A + 20)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  unfold scells in SC. unfold U_DSL_SER_U32.
   
  zstep. carve_frame 16%nat ST. zstep.
   
  match goal with H : rw_cells psegsUS ?mx (sp + -16) [CB 8 ?jb; C8 x1] |- _ =>
    destruct (cb8_bytes4 mx (sp + -16) jb [C8 x1] H) as (j0 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & FRs); clear H end.
   
  zstep. zstep. zstep. sb_fix. zstep. br_f K0. clear K0.
   
  zstep. zstep. zstep. sb_fix. zstep. br_f K1. clear K1.
   
  zstep. zstep. zstep. zstep. sb_fix. zstep. br_f K2. clear K2.
   
  zstep. zstep. sb_fix. zstep. zstep. zstep.
   
  match goal with H : rw_cells psegsUS ?mx (sp + -16) (CB 4 _ :: C1 _ :: C1 _ :: C1 _ :: C1 _ :: _) |- _ => rename H into FR1 end.
  pose proof (proj1 (rw_cells_app psegsUS _ (sp + -16) [CB 4 _] _) FR1) as [_ BUF].
  pose proof (proj1 (rw_cells_app psegsUS _ _ [C1 _; C1 _; C1 _; C1 _] _) BUF) as [BUF' _]. clear BUF.
  apply rw_cells_bytes_at in BUF'. cbn [cells_size csize cells_bytes cbytes app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in BUF'.
  replace (sp + -16 + Z.of_nat 4) with (sp + -12) in BUF' by lia.
  eapply evt_cut.
  { eapply (dsl_ser_bytes_spec A (sp + -12) 4 s _ _ F fc); [exact A8| exact A0| exact AB| exact BUF'| lia| reflexivity| lia| exact MI| exact SC]. }
  intros ms2 PO2. destruct PO2 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & SC2).
  rewrite (ret_pc_even (addr! (AddrUS.f_dsl_ser_u32 + 0x50))) by (cbn; lia).
  match goal with H : stk psegsUS ?m1 lo (sp + -16) |- _ => rename H into ST1 end.
  assert (FR2 : rw_cells psegsUS m2 (sp + -16) _) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia]).
  assert (ST2 : stk psegsUS m2 lo (sp + -16)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
  clear FR1 ST1.
   
  zstep. release_frame FR2 ST2 sp. zstep. zstep.
  apply evt_done. unfold ser_u32_post. do 11 eexists.
  split; [reflexivity|].
  split. { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]. unfold sub_fp. cbn [outside]. intros x (_ & H & _). split; [exact H| exact I]. }
  split; [eapply wmono_trans; [exact WM| exact WM2]|].
  split; [exact MI2|]. split; [exact ST2|].
  rewrite ser_u32_bytes in SC2. exact SC2.
Qed.
