(* ZIB_P (g-residue): the P twin of             (       ), cut by                   infback.c's fixed tables in the P
   image, checked against the P segments (chk_rom by vm_compute).        's header follows. *)
(*            (E24b, LEN): infback.c's own fixed tables (its static fixedtables.lenfix / distfix from inffixed.h) in
   the image's read-only data hold the model's fixed codes, lenfix_a / distfix_a.  inflate.c has its own copy at other
   addresses (J6U/InflRod6.lenfix6_cells); inflateBack's TYPE arm points lencode / distcode at infback.c's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition IB_LENFIX : Z := AddrP.d_infback__fixedtables__lenfix.
Definition IB_DISTFIX : Z := AddrP.d_infback__fixedtables__distfix.

Lemma ib_lenfix_chk : chk_rom DPImg.psegs IB_LENFIX (ctab_byte (arr_get lenfix_a)) (4 * 512) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ib_distfix_chk : chk_rom DPImg.psegs IB_DISTFIX (ctab_byte (arr_get distfix_a)) (4 * 32) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ib_lenfix_cells : forall mem, rod6p_clear mem -> cells DPImg.psegs mem IB_LENFIX 4 4 512 (arr_get lenfix_a).
Proof.
  intros mem HM.
  apply (rom_code_cells DPImg.psegs IB_LENFIX (arr_get lenfix_a) 512 mem ib_lenfix_chk);
    [| unfold IB_LENFIX; lia | unfold IB_LENFIX; lia].
  intros x Hx. apply HM. unfold IB_LENFIX, ROD6P_LO, ROD6P_HI in *. lia.
Qed.
Lemma ib_distfix_cells : forall mem, rod6p_clear mem -> cells DPImg.psegs mem IB_DISTFIX 4 4 32 (arr_get distfix_a).
Proof.
  intros mem HM.
  apply (rom_code_cells DPImg.psegs IB_DISTFIX (arr_get distfix_a) 32 mem ib_distfix_chk);
    [| unfold IB_DISTFIX; lia | unfold IB_DISTFIX; lia].
  intros x Hx. apply HM. unfold IB_DISTFIX, ROD6P_LO, ROD6P_HI in *. lia.
Qed.

(* where they lie: inside the read-only data, 2-byte aligned (code is {op, bits, val}: 4 bytes, alignment 2) *)
Lemma ib_fixed_ranges : ROD6P_LO <= IB_DISTFIX /\ IB_DISTFIX + 128 <= ROD6P_HI /\ ROD6P_LO <= IB_LENFIX
                        /\ IB_LENFIX + 2048 <= ROD6P_HI /\ IB_LENFIX mod 2 = 0 /\ IB_DISTFIX mod 2 = 0
                        /\ 0 < IB_LENFIX /\ 0 < IB_DISTFIX.
Proof. unfold IB_LENFIX, IB_DISTFIX, ROD6P_LO, ROD6P_HI. repeat split; first [reflexivity | lia]. Qed.
End FXG.
