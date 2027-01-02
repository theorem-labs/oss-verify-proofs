(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma ib_cell_read8 : forall mem a v e, cell s6a_segs mem a 8 v -> 0 <= v < 2 ^ 64 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 8 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 8) with 64. lia.
Qed.
Lemma ib_cell_read4 : forall mem a v e, cell s6a_segs mem a 4 v -> 0 <= v < 2 ^ 32 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 4) with 32. lia.
Qed.
Lemma ib_cell_read1 : forall mem a v e, cell s6a_segs mem a 1 v -> 0 <= v < 2 ^ 8 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 1 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 1) with 8. lia.
Qed.
Lemma cell_neg8 : forall (M : word -> option byte) a x,
  cell s6a_segs M a 8 (- x) -> 0 < x < 2 ^ 64 -> cell s6a_segs M a 8 (2 ^ 64 - x).
Proof.
  intros M a x Cx Hx. unfold cell in *.
  rewrite <- (SymExec.Z_to_le_bytes_mod 8 (2 ^ 64 - x)). rewrite <- (SymExec.Z_to_le_bytes_mod 8 (- x)) in Cx.
  change (8 * Z.of_nat 8) with 64 in *.
  replace ((2 ^ 64 - x) mod 2 ^ 64) with ((- x) mod 2 ^ 64); [exact Cx|].
  pose proof (Z_mod_plus_full (- x) 1 (2 ^ 64)) as P. replace (- x + 1 * 2 ^ 64) with (2 ^ 64 - x) in P by lia.
  exact (eq_sym P).
Qed.

 
Lemma shadow_of_range : forall x, 0 <= x < 2 ^ 62 -> SHB <= shadow_of x < 2 ^ 60.
Proof.
  intros x Hx. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (Z.div_pos x 8 ltac:(lia) ltac:(lia)) as P.
  pose proof (Z.div_lt_upper_bound x 8 (2 ^ 59) ltac:(lia) ltac:(lia)) as Q.
  unfold SHB. lia.
Qed.

 
Lemma cell_ws : forall (M : word -> option byte) a b (w : nat) v' v, b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v' v -> -> Ha Hw. apply cell_write_same; assumption. Qed.

 
Lemma ib_fslot : forall (v : ibcv) M o c, ibframe v M -> In (o, c) (ib_fslots v) -> cell s6a_segs M (fa_of (bc_sp v) + o) 8 c.
Proof. intros v M o c [_ H] Hin. exact (H o c Hin). Qed.

Section Frame.
  Variable v : ibcv.
  Lemma ib_mframe_refl : forall M, ib_mframe v M M.
  Proof. intros M. split; [intros x H; exact H | intros; reflexivity]. Qed.
  Lemma ib_mframe_trans : forall M1 M2 M3, ib_mframe v M1 M2 -> ib_mframe v M2 M3 -> ib_mframe v M1 M3.
  Proof.
    intros M1 M2 M3 [G1 E1] [G2 E2]. split; [intros x H; exact (G2 x (G1 x H))|].
    intros x A B C D E F G H. rewrite (E2 x A B C D E F G H). exact (E1 x A B C D E F G H).
  Qed.
End Frame.
End FXG.

 
Ltac cthru :=
  lazymatch goal with
  | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
      first [ apply cell_ws; [lia | first [reflexivity | lia] | lia | lia]
            | apply cell_write_other; [cthru | lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia
                                      | rewrite ?length_Z_to_le_bytes; lia] ]
  | |- cell _ _ _ _ _ => assumption
  end.
