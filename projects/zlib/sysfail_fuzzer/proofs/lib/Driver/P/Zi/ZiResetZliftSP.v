(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS ZHookAgreeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma iresetH_uniform : forall (s : InflateState.inflate_state) (z : ZIface.zstrm),
  ZHookAgreeS.zh_uniform (fun (G : Type) (hk : ZIface.zhooks G) => InflateSync.inflateResetH_m hk s z).
Proof.
  intros s z G1 G2 R h1 h2 HF.
  change (ZHookAgreeS.sm_fsim R (InflateSync.inflateResetH_m h1 s z) (InflateSync.inflateResetH_m h2 s z)).
  unfold InflateSync.inflateResetH_m, InflateSync.inflateResetH. cbv zeta.
  lazymatch goal with
  | |- ZHookAgreeS.sm_fsim _ (if ?c then _ else _) _ => destruct c; [apply ZHookAgreeS.sm_fsim_ret|]
  end.
  apply ZHookAgreeS.sm_fsim_bind; [|intro; apply ZHookAgreeS.sm_fsim_ret].
  lazymatch goal with
  | |- ZHookAgreeS.sm_fsim _ (if ?c then _ else _) _ => destruct c; [|apply ZHookAgreeS.sm_fsim_ret]
  end.
  apply ZHookAgreeS.sm_fsim_bind; [|intro; apply ZHookAgreeS.sm_fsim_ret].
  destruct (InflateState.is_window_blk s) as [b|]; [|apply ZHookAgreeS.sm_fsim_ret].
  apply ZHookAgreeS.sm_fsim_bind; [apply ZHookAgreeS.sm_fsim_zfree; exact HF|intro; apply ZHookAgreeS.sm_fsim_ret].
Qed.

 
Lemma iresetH_zliftS_of_zcP :
  forall (segs : list Segment) (garb : Z -> Z -> Z) (d : DS) (s : InflateState.inflate_state) (z : ZIface.zstrm)
         (st : PState) (Q : ((InflateState.inflate_state * ZIface.zstrm) * Z) * DS -> PState -> machine_state -> Prop)
         (ms : machine_state),
    implM segs (ZHooksS.zliftZC raw_malloc raw_free ZHooksD.req_zc garb
                  (fun hk => InflateSync.inflateResetH_m hk s z) d) st Q ms ->
    implM segs (ZHooksS.zliftS raw_malloc raw_free garb
                  (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) s z) d) st Q ms.
Proof.
  intros segs garb d s z st Q ms H.
   
  destruct (InflateSync.inflateResetH_m (ZHooksS.gh_z (ZHooksS.hooksS garb)) s z (ZHooksS.gs0 d))
    as [[a gs]|bs k|c|k] eqn:RS;
    [| unfold ZHooksS.zliftS; apply ZcLift.implMD_get_l; cbv beta; rewrite RS; apply DslMonad.implMD_unr ..].
   
  destruct (ZHookAgreeS.zhook_agree bptr _ (fun (G : Type) (hk : ZIface.zhooks G) => InflateSync.inflateResetH_m hk s z)
              (iresetH_uniform s z) garb d a gs RS) as (gz & RD & L & T & SY & ER).
  exact (ZliftSKitP.zliftS_of_zc raw_malloc raw_free segs _ garb
           (fun (G : Type) (hk : ZIface.zhooks G) => InflateSync.inflateResetH_m hk s z)
           d a gz gs st Q ms RD RS L T SY ER H).
Qed.
