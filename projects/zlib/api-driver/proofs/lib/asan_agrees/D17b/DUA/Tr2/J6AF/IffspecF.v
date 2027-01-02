(*         (          ,          ): ASan inflate_fast's NORMAL-mode contract in the footprint form holds:
   `inflate_fast_spec6aF_ok : forall RNG, J6AF/IfSpecF.inflate_fast_spec6aF RNG`. The run of J6AF/Iffrun (the
   footprint twins of the J6A/If6a_k files) under the contract's precondition with its footprint premises packed into
   J6AF/IfCtxF.iff_preA (the shadow ranges through J6BA/IfFpTac.fpsh_of) and the ASan premises into J6A/IfShA.ffshA,
   as J6A/If6a_run.inflate_fast_spec6a_holds does for the plain contract. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa MsgA IfSpeca IfSpec6a IfShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfFpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Import IfSpecF IfCtxF IfShF Iffrun.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Theorem inflate_fast_spec6aF_ok : forall RNG, inflate_fast_spec6aF RNG.
Proof.
  intros RNG. unfold inflate_fast_spec6aF, inflate_fast_spec_atF, A6a_INFLATE_FAST.
  intros mem sp ra s c r ZP S I0 P0 WB regs C HSB HshS HshZ HshI HshP HshW HshL HshD
         Hr_f Hr_Z Hr_S Hr_I Hr_P Hr_W Hr_L Hr_D Rf RZ RS RI RP RW RL RD Rimg SZ SS SI SP SW SL SD Hir H1 H2 H10 H11 Hok.
  pose proof (FFSH s6a_segs mem sp ZP S I0 P0 WB (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s))
                LFIX6a DFIX6a HshZ HshS HshI HshP HshW HshL HshD Hr_f Hr_Z Hr_S Hr_I Hr_P Hr_W Hr_L Hr_D) as A.
  assert (CA : iff_preA RNG s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB).
  { destruct C. constructor; try assumption.
    all: first [ intros Hn; apply fpsh_of; [lia | exact (SW Hn)] | apply fpsh_of; [lia | assumption] ]. }
  symex_pc_lit. change (seg_rom s6a_segs) with s6a_rom.
  exact (inflate_fast_correctA CA A HSB regs H1 H2 H10 H11 Hir Hok).
Qed.
End FXG.
