(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_minvA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Cells MState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DSL_REPORT : Z := AddrAS.f_dsl_report.

Section ReportSiteA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  #[local] Abbreviation MINVC := (MemInvAc librep hp AI).

  

  Definition report_siteA_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (what p : list Z) (W P rv sp : Z)
           (x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MINVC F RNG d s m c ->

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->

      ac_sp F - ARM_STACK_A + NOTE_STACK_A <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->

      strs_hasA W what = true -> (length what <= 64)%nat -> -2^31 <= rv < 2^31 ->
      Forall (fun b => 0 <= b < 256) p -> u8ro psegsAS m P (F_fmt_fp_lib.zb p) -> 0 < P -> P + zlength p < 2^64 ->
       
      P + zlength p + 16 <= 2^47 -> (P + zlength p <= ac_lo F \/ sp <= P) ->
        (0 < zlength p -> rng RNG P (zlength p)) ->
      (0 < zlength p -> rng RNG (shadow_of P) (Z.of_nat (nshz P (zlength p)))) ->
        (0 < zlength p -> shz psegsAS m P (zlength p)) ->
      d_out_bytes d + 239 < 2^63 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (zreport psa_so set_so_psa what rv p d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                              /\ note_postA librep hp AI F d c (firstn 239 (report_line what rv p)) m sp
                                   x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz W) (wz rv) (wz P) (wz (zlength p))
                 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_DSL_REPORT) fc None m (seg_rom psegsAS)).
End ReportSiteA.



Definition room_reportSA : bool := NOTE_STACK_A + 32 <=? ARM_STACK_A.
Lemma room_reportSA_ok : room_reportSA = true.
Proof. vm_compute. reflexivity. Qed.
 
Fail Example room_reportSA_negctl : (ARM_STACK_A + 32 <=? ARM_STACK_A) = true := eq_refl.

 
 
 
Definition A_KEEP : Z := AddrAS.f_keep.



Definition KEEP_DEPTH_A : Z :=
  Z.max (48 + Z.max OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.ZALLOC_STACK_A SA_STK_ICPT)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.KILL_STACK_SA + 64).

Section KeepSiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable zkill_def : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm ->
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm ->
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_gz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> DslMonad.MD PStateA aptrA zt zobj unit.

  

  Definition keep_postA (F : actxA) (d : DS) (m : mem) (sp : Z)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r : unit * DS) (s' : PStateA) (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (c' : vmc),
      ms' = MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc' None m' (seg_rom psegsAS)
      /\ frm0 fc' /\ MemInvAc librep hp AI F RNG' (snd r) s' m' c'
      /\ (forall A0 cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAS m A0 cs -> sp <= A0 ->
            A0 + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs) <= 2^47 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAS m' A0 cs)
      /\ presFA AI F (winVA F) m m' /\ wmono psegsAS m m'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (snd r)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_frame d (snd r)
      /\ d_alloc_n (snd r) <= d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S.

  

  Definition keep_siteA_stmt : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.hput_siteA_stmt librep hp AI zkill_def zkill_inf zkill_gz
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.kill_stmtSA.KILL_STACK_SA ->
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem)
           (c : vmc) (LA LBL : list (aptrA * Z * Z)) (errv : word) (kind : Z) (bs : list Z) (psrc sp : Z)
           (bsrc : aptrA * Z * Z)
           (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> d_pc d <= d_fe d ->

      ac_sp F - ARM_STACK_A + KEEP_DEPTH_A <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->

      (kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW \/ kind = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF) ->
      Forall (fun b => 0 <= b < 256) bs -> zlength bs < 2^63 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at psegsAS m psrc (to_bytes bs) ->
      In bsrc (ac_lb F ++ LA ++ LBL) -> ab3_addr bsrc + 16 <= psrc -> psrc + zlength bs <= ab3_addr bsrc + ab3_size bsrc ->
       
      psrc + zlength bs + 16 <= 2^47 -> (psrc + zlength bs <= ac_lo F \/ sp <= psrc) ->
        rng RNG psrc (zlength bs) -> rng RNG (shadow_of psrc) (Z.of_nat (nshz psrc (zlength bs))) ->
      shz psegsAS m psrc (zlength bs) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD (amallocD RESV) afreeD kind bs d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                              /\ keep_postA F d m sp x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) (wz kind) (wz psrc) (wz (zlength bs))
                 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_KEEP) fc None m (seg_rom psegsAS)).
End KeepSiteA.

 
Definition room_keepSA : bool := KEEP_DEPTH_A + 32 <=? ARM_STACK_A.
Lemma room_keepSA_ok : room_keepSA = true.
Proof. vm_compute. reflexivity. Qed.
Fail Example room_keepSA_negctl : (ARM_STACK_A + 32 <=? ARM_STACK_A) = true := eq_refl.
