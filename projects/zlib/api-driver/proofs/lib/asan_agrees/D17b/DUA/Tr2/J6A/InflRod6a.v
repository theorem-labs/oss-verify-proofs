(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan (B) re-walk,           ): the ASan twin of the fixed-table part of                 inflate.c's
   lenfix / distfix tables as code cells in the set-16 dsl ASan image's ROM, checked byte by byte (vm_compute), for
   any memory that leaves IfSpec6a's read-only range [ROD6a_LO, ROD6a_HI) unmapped (iff_pre's ifp_rod). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpec6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Definition rod6a_clear (mem : word -> option byte) : Prop :=
  forall x : word, ROD6a_LO <= bv_unsigned x < ROD6a_HI -> mem x = None.

Lemma lenfix6a_chk : chk_rom s6a_segs LFIX6a (ctab_byte (arr_get lenfix_a)) (4 * 512) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma distfix6a_chk : chk_rom s6a_segs DFIX6a (ctab_byte (arr_get distfix_a)) (4 * 32) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lenfix6a_cells : forall mem, rod6a_clear mem -> cells s6a_segs mem LFIX6a 4 4 512 (arr_get lenfix_a).
Proof.
  intros mem HM. apply (rom_code_cells s6a_segs LFIX6a (arr_get lenfix_a) 512 mem lenfix6a_chk); [| unfold LFIX6a; lia | unfold LFIX6a; lia].
  intros x Hx. apply HM. unfold LFIX6a, ROD6a_LO, ROD6a_HI in *. lia.
Qed.
Lemma distfix6a_cells : forall mem, rod6a_clear mem -> cells s6a_segs mem DFIX6a 4 4 32 (arr_get distfix_a).
Proof.
  intros mem HM. apply (rom_code_cells s6a_segs DFIX6a (arr_get distfix_a) 32 mem distfix6a_chk); [| unfold DFIX6a; lia | unfold DFIX6a; lia].
  intros x Hx. apply HM. unfold DFIX6a, ROD6a_LO, ROD6a_HI in *. lia.
Qed.
End FXG.
