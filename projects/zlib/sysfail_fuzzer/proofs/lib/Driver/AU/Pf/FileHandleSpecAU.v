(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileWalkAU FileJoinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Local Notation wz z := (Z_to_bv 64 z).

 
Definition hsrc29 (w : option (N * handle zobj)) : option (list Z) :=
  match w with
  | Some (_, e) => match h_p e with Some o => Some (ltakeN (Z.to_N (h_n e)) (zobj_bytes o)) | None => None end
  | None => None
  end.

Section Arm29Hget.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Definition hg_post29 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word)
      (rcw s6 s7 s8 s9 s10 s11 : word) (w : option (N * handle zobj)) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret29 F FB rcw SA29_RET_HGET (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st29c librep hp AI F FB RNG' d' s' m' c' sv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room29 d0 0 d'
         /\ match hsrc29 w with
            | None => pv = 0
            | Some p => 0 < pv < 2^64 /\ rw_cells psegsAUS m' (ac_s1 F + 104) [C8 (wz (Z.of_nat (List.length p)))]
                        /\ Forall (fun b => 0 <= b < 256) p /\ Z.of_nat (List.length p) <= SysState.FILE_MAX
                         
                        /\ (forall m'' : mem, munch [(ac_s1 F + 112, ac_s1 F + 112 + 8)] m' m'' -> wmono psegsAUS m' m'' ->
                              bytes_at psegsAUS m'' pv (to_bytes p) /\ src_win29 F RNG' m'' pv (Z.of_nat (List.length p)))
            end.

   
  Definition HGET29_stmt : Prop := forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (src : N) (rcw : word)
      (t0 t1 t2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d s m c sv -> room29 d0 0 d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> frm0 fc -> (src = 2%N \/ src = 3%N) ->
    rw_cells psegsAUS m (ac_s1 F + 104) [C8 (wz 0)] ->
    implMDA RNG (dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz
                   (if (src =? 2)%N then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW
                    else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF) d) s
      (fun r s' RNG' ms' => hg_post29 F FB RNG d0 m sv (wz (Z.of_N src)) rcw s7 s8 s9 s10 s11 (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (Z.of_N src)) (wz SA29_RET_HGET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F))
             (wz (if Z.of_N src =? 2 then 1 else 2)) (wz (ac_s1 F + 104)) a3 a4 a5 a6 a7 rcw
             s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)).
End Arm29Hget.
