(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflRod6.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition IB_LENFIX : Z := AddrUS.d_infback__fixedtables__lenfix.
Definition IB_DISTFIX : Z := AddrUS.d_infback__fixedtables__distfix.

Lemma ib_lenfix_chk : chk_rom s6u_segs IB_LENFIX (ctab_byte (arr_get lenfix_a)) (4 * 512) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ib_distfix_chk : chk_rom s6u_segs IB_DISTFIX (ctab_byte (arr_get distfix_a)) (4 * 32) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ib_lenfix_cells : forall mem, rod6_clear mem -> cells s6u_segs mem IB_LENFIX 4 4 512 (arr_get lenfix_a).
Proof.
  intros mem HM.
  apply (rom_code_cells s6u_segs IB_LENFIX (arr_get lenfix_a) 512 mem ib_lenfix_chk);
    [| unfold IB_LENFIX; lia | unfold IB_LENFIX; lia].
  intros x Hx. apply HM. unfold IB_LENFIX, ROD6_LO, ROD6_HI in *. lia.
Qed.
Lemma ib_distfix_cells : forall mem, rod6_clear mem -> cells s6u_segs mem IB_DISTFIX 4 4 32 (arr_get distfix_a).
Proof.
  intros mem HM.
  apply (rom_code_cells s6u_segs IB_DISTFIX (arr_get distfix_a) 32 mem ib_distfix_chk);
    [| unfold IB_DISTFIX; lia | unfold IB_DISTFIX; lia].
  intros x Hx. apply HM. unfold IB_DISTFIX, ROD6_LO, ROD6_HI in *. lia.
Qed.

 
Lemma ib_fixed_ranges : ROD6_LO <= IB_DISTFIX /\ IB_DISTFIX + 128 <= ROD6_HI /\ ROD6_LO <= IB_LENFIX
                        /\ IB_LENFIX + 2048 <= ROD6_HI /\ IB_LENFIX mod 2 = 0 /\ IB_DISTFIX mod 2 = 0
                        /\ 0 < IB_LENFIX /\ 0 < IB_DISTFIX.
Proof. unfold IB_LENFIX, IB_DISTFIX, ROD6_LO, ROD6_HI. repeat split; first [reflexivity | lia]. Qed.
End FXG.
