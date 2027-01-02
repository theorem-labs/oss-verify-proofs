(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
 
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma ia_lenfix_chk : chk_rom s6a_segs IA_LENFIX (ctab_byte (arr_get lenfix_a)) (4 * 512) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ia_distfix_chk : chk_rom s6a_segs IA_DISTFIX (ctab_byte (arr_get distfix_a)) (4 * 32) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ia_fixed_ranges : RODA_LO <= IA_DISTFIX /\ IA_DISTFIX + 128 <= RODA_HI /\ RODA_LO <= IA_LENFIX
                        /\ IA_LENFIX + 2048 <= RODA_HI /\ IA_LENFIX mod 2 = 0 /\ IA_DISTFIX mod 2 = 0
                        /\ 0 < IA_LENFIX /\ 0 < IA_DISTFIX.
Proof.
  unfold IA_LENFIX, IA_DISTFIX, RODA_LO, RODA_HI.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.

Lemma ia_lenfix_cells : forall mem, roda_clear mem -> cells s6a_segs mem IA_LENFIX 4 4 512 (arr_get lenfix_a).
Proof.
  intros mem HM. pose proof ia_fixed_ranges as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  apply (rom_code_cells s6a_segs IA_LENFIX (arr_get lenfix_a) 512 mem ia_lenfix_chk);
    [| unfold IA_LENFIX; lia | unfold IA_LENFIX; lia].
  intros x Hx. apply HM. lia.
Qed.
Lemma ia_distfix_cells : forall mem, roda_clear mem -> cells s6a_segs mem IA_DISTFIX 4 4 32 (arr_get distfix_a).
Proof.
  intros mem HM. pose proof ia_fixed_ranges as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  apply (rom_code_cells s6a_segs IA_DISTFIX (arr_get distfix_a) 32 mem ia_distfix_chk);
    [| unfold IA_DISTFIX; lia | unfold IA_DISTFIX; lia].
  intros x Hx. apply HM. lia.
Qed.

Definition ctab6a (v : icvA) (p : codeptr) : Z := codeptr_addr IA_LENFIX IA_DISTFIX (ca_S v) p.

Lemma ctab6a_cells : forall v w M p, LMEMA v w M -> InflDec6.cofs_ok p ->
  cells s6a_segs M (ctab6a v p) 4 4 (cext p) (cat (is_codes (w_s w)) p).
Proof.
  intros v w M p HM Hp. destruct p as [ofs| |]; cbn [ctab6a codeptr_addr cext cat InflDec6.cofs_ok] in *.
  - pose proof (cells_shift s6a_segs M (ca_S v + 1384) 4%nat 1444 (arr_get (is_codes (w_s w))) ofs (la_codes _ _ _ HM) Hp)
      as X.
    intros i Hi. exact (X i Hi).
  - apply ia_lenfix_cells. exact (la_rod _ _ _ HM).
  - apply ia_distfix_cells. exact (la_rod _ _ _ HM).
Qed.
End FXG.
