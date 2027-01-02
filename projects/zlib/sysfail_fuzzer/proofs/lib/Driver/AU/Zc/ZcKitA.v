(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 
Definition ZC_SAVE : Z := 160.
Definition fz_of (sp : Z) : Z := Z.land (sp - ZC_SAVE) (-32).

Lemma fz_of_eq : forall sp, fz_of sp = (sp - ZC_SAVE) / 32 * 32.
Proof.
  intros sp. unfold fz_of. change (-32) with (Z.lnot (Z.ones 5)).
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma fz_of_bounds : forall sp, sp - ZC_SAVE - 31 <= fz_of sp <= sp - ZC_SAVE /\ fz_of sp mod 32 = 0.
Proof.
  intros sp. rewrite fz_of_eq. pose proof (Z.div_mod (sp - ZC_SAVE) 32 ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (sp - ZC_SAVE) 32 ltac:(lia)) as B.
  split; [lia|]. apply Z.mod_mul. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma zc_cell_read8 : forall mem a v e, cell s6a_segs mem a 8 v -> 0 <= v < 2 ^ 64 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 8 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 8) with 64. lia.
Qed.
Lemma zc_cell_read4 : forall mem a v e, cell s6a_segs mem a 4 v -> 0 <= v < 2 ^ 32 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 4) with 32. lia.
Qed.
Lemma zc_cell_read1 : forall mem a v e, cell s6a_segs mem a 1 v -> 0 <= v < 2 ^ 8 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 1 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 1) with 8. lia.
Qed.

 
Lemma zc_cell_ws : forall (M : word -> option byte) a b (w : nat) v' v, b = a -> v' = v -> 0 <= a ->
  a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v' v -> -> Ha Hw. apply cell_write_same; assumption. Qed.

End FXG.

 
Ltac zc_cthru :=
  lazymatch goal with
  | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
      first [ apply zc_cell_ws; [lia | first [reflexivity | lia] | lia | lia]
            | apply cell_write_other; [zc_cthru | lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia
                                      | rewrite ?length_Z_to_le_bytes; lia] ]
  | |- cell _ _ _ _ _ => assumption
  end.
