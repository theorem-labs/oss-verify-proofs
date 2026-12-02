(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require kill_stmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A05_walk_0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
Local Notation wz z := (Z_to_bv 64 z).

Section DefTune.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Definition ctx05 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SA_DS_FRAME
    /\ ABase.ablk FB (FB + AFake_iface.fk_fsize SA_DS_FKC) /\ length sv = 13%nat /\ AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition state05 (F : actxA) (FB : Z) RNG (d : DS) s m c sv : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c
    /\ (exists lo mid, dframeA F FB lo mid sv m) /\ dfkA FB m.
  Definition room05 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSA d0 /\ mfSA k d0 d /\ dinv d.
  Definition handle05 (w : option ZArmsGen.defh) (pv : Z) (d : DS) (c : vmc) : Prop :=
    match w with
    | None => pv = 0
    | Some (slot,hn,z,ds) => 0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= hn < 2^64
      /\ nthN slot (d_h d) h_empty = {| h_kind := DslZlib.K_DEF; h_p := Some (ZO_def z ds); h_n := hn |}
      /\ nthN slot (pws c) 0 = pv
    end.
  Definition ret05 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSA F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAS).
  Definition mWD05 : MDA (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def (ModelA.amallocD RESV) ModelA.afreeD psa_so set_so_psa.
  Definition wd_post05 (F : actxA) FB RNG (d : DS) m sv (s6 s7 s8 s9 s10 s11 : word)
      (w : option ZArmsGen.defh) (d' : DS) s' RNG' ms' : Prop :=
    fpk (ac_L F) RNG RNG' /\ exists pv fc' m' c',
    ret05 F FB (wz 2) SA5_RET_WD (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
    /\ frm0 fc' /\ state05 F FB RNG' d' s' m' c' sv
    /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'
    /\ room05 d 21 d' /\ handle05 w pv d' c'.
End DefTune.
