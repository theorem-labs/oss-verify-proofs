(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_msg_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

 
Definition A_NOTE_MSG_SA : Z := AddrAUS.f_note_msg.
Definition MSG_OFF_SA : Z := AddrAUS.o_z_stream__msg.

 
Definition nm_lineSA (z : zstrm) : list Z :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.note_msg_siteOSU.nm_linePSU z.



Definition msg_strSA (m : mem) (P : Z) (str : list Z) : Prop :=
  exists slack : list byte,
    rdn psegsAUS m (wz P) (length str + S (length slack)) = Some (to_bytes str ++ Z_to_bv 8 0 :: slack)
    /\ ~ In (Z_to_bv 8 0) (to_bytes str)
    /\ (- (P + zlength str + 1)) mod 8 <= Z.of_nat (length slack)
    /\ Forall (fun b => 0 <= b < 256) str
    /\ AddrAUS.img_lo <= P /\ P + zlength str + 1 + Z.of_nat (length slack) <= AddrAUS.img_hi
    /\ shz psegsAUS m P (zlength str + 1)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P (zlength str + 1).

Section NoteMsgSiteSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  #[local] Abbreviation MINVC := (MemInvAc librep hp AI).

   
  Definition note_msg_siteSA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (z : zstrm) (pv ma sp : Z)
           (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MINVC F RNG d s m c ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
       
      ac_sp F - ARM_STACK_A + NOTE_STACK_A <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
       
      rw_cells psegsAUS m (pv + MSG_OFF_SA) [C8 (wz ma)] -> (pv + MSG_OFF_SA) mod 8 = 0 -> 0 < pv ->
      (pv + MSG_OFF_SA + 8 <= ac_lo F \/ sp <= pv + MSG_OFF_SA) -> pv + MSG_OFF_SA + 8 <= 2^47 ->
      u8ro psegsAUS m (shadow_of (pv + MSG_OFF_SA)) [Z_to_bv 8 0] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (pv + MSG_OFF_SA) 8 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of (pv + MSG_OFF_SA)) 1 ->
       
      (zs_msg z = MSG_NULL -> ma = 0) ->
      (zs_msg z <> MSG_NULL -> 0 < ma /\ msg_strSA m ma (ZApiMisc.zmsg (zs_msg z))) ->
      d_out_bytes d + 239 < 2^63 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa z d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
           /\ note_postA librep hp AI F d c (nm_lineSA z) m sp
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz pv) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_NOTE_MSG_SA) fc None m (seg_rom psegsAUS)).
End NoteMsgSiteSA.
