(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group LEN (g-residue,           ): the ASan twin of                infback.c's fixed tables (its static
   fixedtables.lenfix / distfix) in the dsl ASan image's read-only data hold the model's fixed codes, lenfix_a /
   distfix_a, checked against the ASan segments (chk_rom by vm_compute). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma iba_lenfix_chk : chk_rom s6a_segs IB_LENFIX (ctab_byte (arr_get lenfix_a)) (4 * 512) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma iba_distfix_chk : chk_rom s6a_segs IB_DISTFIX (ctab_byte (arr_get distfix_a)) (4 * 32) = true.
Proof. vm_compute. reflexivity. Qed.

(* where they lie: inside the read-only data, 2-byte aligned *)
Lemma iba_fixed_ranges : RODA_LO <= IB_DISTFIX /\ IB_DISTFIX + 128 <= RODA_HI /\ RODA_LO <= IB_LENFIX
                         /\ IB_LENFIX + 2048 <= RODA_HI /\ IB_LENFIX mod 2 = 0 /\ IB_DISTFIX mod 2 = 0
                         /\ 0 < IB_LENFIX /\ 0 < IB_DISTFIX.
Proof.
  unfold IB_LENFIX, IB_DISTFIX, RODA_LO, RODA_HI.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.

Lemma iba_lenfix_cells : forall mem, roda_clear mem -> cells s6a_segs mem IB_LENFIX 4 4 512 (arr_get lenfix_a).
Proof.
  intros mem HM. pose proof iba_fixed_ranges as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  apply (rom_code_cells s6a_segs IB_LENFIX (arr_get lenfix_a) 512 mem iba_lenfix_chk); [| unfold IB_LENFIX; lia | unfold IB_LENFIX; lia].
  intros x Hx. apply HM. lia.
Qed.
Lemma iba_distfix_cells : forall mem, roda_clear mem -> cells s6a_segs mem IB_DISTFIX 4 4 32 (arr_get distfix_a).
Proof.
  intros mem HM. pose proof iba_fixed_ranges as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  apply (rom_code_cells s6a_segs IB_DISTFIX (arr_get distfix_a) 32 mem iba_distfix_chk); [| unfold IB_DISTFIX; lia | unfold IB_DISTFIX; lia].
  intros x Hx. apply HM. lia.
Qed.
End FXG.
