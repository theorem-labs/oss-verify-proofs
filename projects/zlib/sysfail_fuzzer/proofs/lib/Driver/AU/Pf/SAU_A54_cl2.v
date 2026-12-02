(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqLeaf SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzqStmtSAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmGzLeafRetStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require EofBodyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A54_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Ltac exact_premN54b n T :=
  lazymatch n with
  | O => lazymatch T with ?A -> _ => exact A end
  | S ?k => lazymatch T with _ -> ?B => exact_premN54b k B end
  end.

 
Lemma eof_val54 : forall p (g : GzStateS.gzst), p <> 0 ->
  GzqLeaf.gzeof_val p (GzStateS.gz_mode g) (GzStateS.gz_past g) = GzqS.gzeof_m g.
Proof. intros p g P. unfold GzqLeaf.gzeof_val, GzqS.gzeof_m. rewrite (proj2 (Z.eqb_neq p 0) P). reflexivity. Qed.

Section Arm54Cl2.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Hypothesis GZLEAF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.arm_gz_leaf_ret_stmtSA librep hp AI.

   
  Lemma EOF54_closeSA :
    ltac:(let T := type of (@EofBodyAU.sa54_core rc RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf
                              zser_gz zser_fd librep hp AI) in
          exact_premN54b 2%nat T).
  Proof using GZLEAF.
    intros F FB RNG d s m c sv slot g pv Q t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc CTX ST DI GSL K.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    destruct ST as (FPA & MC & (lo & mid & DF) & DK).
    destruct GSL as (PV & SL & HPG & PWS).
    destruct (GZLEAF F FB RNG d s m c lo mid sv slot g pv AOK ESP BK LSV FPA MC DF DK DI SL HPG PWS ltac:(lia))
      as ((MI & S1R & STK & LDEP & ALO & RLO & RIMG & EOFC & TELLC & ERRC & SHB & GZB & GZF & PVB & GRANGE) & RET).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.GZLEAF_DEPTH_A in LDEP, PVB, RET.
    assert (U2 : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit (ac_s1 F) S1R).
    assert (RPC : ret_pc (wz SA54_RET_EOF) = wz SA54_RET_EOF) by (apply bv_eq; vm_compute; reflexivity).
    assert (S32 : -2^31 <= GzqS.gzeof_m g < 2^31).
    { pose proof EOFC as (_ & _ & _ & S32P & _). unfold GzStateS.gz_s32 in S32P.
      unfold GzqS.gzeof_m. match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
    unfold arm_regsSAU in K |- *.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzqLeafPfAU.gzeof_stmtSAU_proof rc RNG Q pv
              (GzStateS.gz_mode g) (GzStateS.gz_past g) (ac_lo F) m FR fc).
    - exact MI.
    - rewrite U2. exact STK.
    - rewrite U2. exact LDEP.
    - exact ALO.
    - rewrite U2. exact RLO.
    - exact RIMG.
    - right. rewrite U2. exact (conj EOFC (conj SHB (conj GZB (conj GZF (or_introl PVB))))).
    - intros m' y11 y12 y13 MU WM MI' STK'.
      rewrite U2 in MU, STK'.
      destruct (RET m' MU WM MI' STK') as (MC' & DF' & DK' & PR').
      rewrite RPC, (eof_val54 pv g ltac:(lia)).
      apply (K y11 y12 y13 m').
      + exact (conj FPA (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK'))).
      + exact PR'.
      + exact S32.
  Qed.
End Arm54Cl2.
