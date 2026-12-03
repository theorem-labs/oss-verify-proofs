(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section KillXS.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIBX := (librepAx srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).

   
  Definition librepAtA (LA0 : list ablk3) (HA : Z -> option Z) : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop :=
    fun m d ps LA LBL => LA = LA0 /\ LIBX m d ps LA LBL HA.

  

  Definition kill_stmtAx (entry : Z) (act : DS -> Monad.M PStateA (unit * DS)) (pv : Z) (F : actxA) (i : N) (d : DS) : Prop :=
    forall LA HA, kill_stmtA (librepAtA LA HA) hp AI glob_shzA entry act pv F i d.

   
  Lemma kill_stmtA_of_x : forall entry act pv F i d,
    kill_stmtAx entry act pv F i d -> kill_stmtA LIB hp AI glob_shzA entry act pv F i d.
  Proof.
    intros entry act pv F i d KX. unfold kill_stmtA.
    intros RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m c LA LBL
           AOK FP MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc.
    destruct MK as (errv & V & REL & WF & CH & SCR & HP & (HA & LX) & REST).
    assert (MKx : MemInvKcA (librepAtA LA HA) hp AI glob_shzA F RNG i pv d s m c LA LBL).
    { exists errv. exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj (conj eq_refl LX) REST))))))). }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { exact (KX LA HA RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
               m c LA LBL AOK FP MKx DI SPR SP16 Hgp Htp Hra Ha0 Hfc). }
    cbv beta. intros r s' RNG' ms' (FPLE & P). split; [exact FPLE|].
    unfold kill_postA in P |- *.
    destruct P as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR' & fc' & m' & EMS & FRM & MC
                   & REST').
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR', fc', m'.
    split; [exact EMS|]. split; [exact FRM|]. split; [| exact REST'].
    destruct MC as (LA' & LBL' & errv' & V' & REL' & WF' & CH' & SCR' & HP' & (_ & LX') & REST'').
    exists LA', LBL', errv'.
    exact (conj V' (conj REL' (conj WF' (conj CH' (conj SCR' (conj HP' (conj (ex_intro _ HA LX') REST''))))))).
  Qed.
End KillXS.
