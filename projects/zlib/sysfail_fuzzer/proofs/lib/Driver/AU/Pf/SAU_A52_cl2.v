(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqLeaf SysState SysStateBody.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require TellBodyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A52_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Ltac exact_premN52b n T :=
  lazymatch n with
  | O => lazymatch T with ?A -> _ => exact A end
  | S ?k => lazymatch T with _ -> ?B => exact_premN52b k B end
  end.

 
Lemma s64_mod64_52 : forall x, SysState.s64 x mod 2^64 = x mod 2^64.
Proof.
  intros x. unfold SysState.s64, SysState.m64. cbv zeta.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)) as B.
  destruct (Z.ltb_spec (x mod 2^64) (2^63)).
  - apply Z.mod_mod. lia.
  - replace (x mod 2^64 - 2^64) with (x mod 2^64 + (-1) * 2^64) by lia. rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

 
Lemma tell_word52 : forall p (g : GzStateS.gzst), p <> 0 ->
  Z_to_bv 64 (GzqLeaf.gztell_val p (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g) (GzStateS.gz_skip g))
  = Z_to_bv 64 (GzqS.gztell_m g).
Proof.
  intros p g P.
  unfold GzqLeaf.gztell_val, GzqS.gztell_m, GzqS.gz_valid, GzqLeaf.gz_mode_ok.
  rewrite (proj2 (Z.eqb_neq p 0) P).
  destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) || (GzStateS.gz_mode g =? GzStateS.GZ_WRITE)); cbn [negb]; [|reflexivity].
  rewrite <- (Z_to_bv_mod64 (SysState.s64 _)), <- (Z_to_bv_mod64 (GzStateS.gz_pos g + _)). rewrite s64_mod64_52. reflexivity.
Qed.

 
Lemma tell_range52 : forall g : GzStateS.gzst, - 2^63 <= GzqS.gztell_m g < 2^63.
Proof. intros g. unfold GzqS.gztell_m. destruct (GzqS.gz_valid g); [apply SysStateBody.s64_range| lia]. Qed.

Lemma gzip_offset_in_range (g : GzStateS.gzst) : GzStateS.gz_ranges g ->
  GzStateS.gz_pos g + GzStateS.gz_skip g <= GzBoundS.GZ_OFF_MAX /\
  - 2 ^ 63 < GzStateS.gz_pos g + GzStateS.gz_skip g.
Proof.
  intros H. pose proof (proj1 H) as HV.
  assert (POS : GzStateS.gz_posbound g) by (unfold GzStateS.gz_ranges in H; tauto).
  clear - POS HV. unfold GzStateS.gz_posbound, GzStateS.gz_u32, GzStateS.GZ_OFF_MAX, GzBoundS.GZ_OFF_MAX in *. lia.
Qed.

Section Arm52Cl2.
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

   
  Lemma TELL52_closeSA :
    ltac:(let T := type of (@TellBodyAU.sa52_core rc RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf
                              zser_gz zser_fd librep hp AI) in
          exact_premN52b 2%nat T).
  Proof using GZLEAF.
    intros F FB RNG d s m c sv slot g pv Q t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc CTX ST DI GSL K.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    destruct ST as (FPA & MC & (lo & mid & DF) & DK).
    destruct GSL as (PV & SL & HPG & PWS).
    destruct (GZLEAF F FB RNG d s m c lo mid sv slot g pv AOK ESP BK LSV FPA MC DF DK DI SL HPG PWS ltac:(lia))
      as ((MI & S1R & STK & LDEP & ALO & RLO & RIMG & EOFC & TELLC & ERRC & SHB & GZB & GZF & PVB & GRANGE) & RET).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.GZLEAF_DEPTH_A in LDEP, PVB, RET.
    assert (U2 : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit (ac_s1 F) S1R).
    assert (RPC : ret_pc (wz SA52_RET_TELL) = wz SA52_RET_TELL) by (apply bv_eq; vm_compute; reflexivity).
    unfold arm_regsSAU in K |- *.
    eapply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzqLeafPfAU.gztell_stmtSAU_proof rc RNG Q pv
              (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g) (GzStateS.gz_skip g) (ac_lo F) m FR fc).
    - exact MI.
    - rewrite U2. exact STK.
    - rewrite U2. exact LDEP.
    - exact ALO.
    - rewrite U2. exact RLO.
    - exact RIMG.
    - right. rewrite U2. refine (conj TELLC (conj SHB (conj GZB (conj GZF (conj (or_introl PVB) _))))).
      exact (gzip_offset_in_range g GRANGE).
    - intros m' y11 y12 y13 y14 MU WM MI' STK'.
      rewrite U2 in MU, STK'.
      destruct (RET m' MU WM MI' STK') as (MC' & DF' & DK' & PR').
      rewrite RPC, (tell_word52 pv g ltac:(lia)).
      apply (K y11 y12 y13 y14 m').
      + exact (conj FPA (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK'))).
      + exact PR'.
      + exact (tell_range52 g).
  Qed.
End Arm52Cl2.
