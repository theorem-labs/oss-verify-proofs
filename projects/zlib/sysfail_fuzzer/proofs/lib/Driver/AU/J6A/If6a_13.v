(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require If6_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require If6_3.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 
Lemma len_step_len : forall inp fin hold bits val e fin' hold' bits' len,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.If6_3.len_step inp fin hold bits val e = (fin', hold', bits', len) -> 0 <= val < 65536 -> 0 <= e < 16 -> 0 <= len < 2 ^ 17.
Proof.
  intros inp fin hold bits val e fin' hold' bits' len H Hv He. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.If6_3.len_step in H.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hp.
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  destruct (Z.eqb_spec e 0); [|destruct (Z.ltb_spec bits e)]; injection H as <- <- <- <-.
  - lia.
  - pose proof (Z.mod_pos_bound (hold + arr_get inp fin * 2 ^ bits) (2 ^ e) Hp). lia.
  - pose proof (Z.mod_pos_bound hold (2 ^ e) Hp). lia.
Qed.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
