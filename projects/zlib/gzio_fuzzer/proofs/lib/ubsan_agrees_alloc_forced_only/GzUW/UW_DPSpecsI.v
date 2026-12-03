(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Zlib_iface Z_drep Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UW_DInstance UW_Par_stmt UW_Par_slide UW_Par_top UW_DA_Path4
  UW_DA_Close4 UW_Br_qz UW_DPBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require UW_DA_ParamsBr UW_Br_dpq.
Import ListNotations.
Open Scope Z_scope.

(** deflateParams on the patched UBSan link, closed *)
Lemma dparams_in_g4 : deflateParams_in_stmtg4P defl_pathg4.
Proof. exact (deflateParams_spec4U deflate_in_g4 slide_hash_specU). Qed.

(** DP_Bridge's four model facts at [dinvq] (GzOblC's [gm_dp], at the U files) *)
Local Ltac dp_fact :=
  first [ exact dparams_in_g4
        | solve [ let Hq := fresh "Hq" in
                  intros ? ? ? ? Hq ? ? ?; cbv zeta;
                  lazymatch goal with
                  | |- dparams_path4P _ _ _ _ _ _ =>
                      eapply UW_DA_ParamsBr.dparams_path_intro; first [exact (proj1 Hq) | eassumption]
                  | |- _ /\ _ => eapply UW_DA_ParamsBr.dparams_strm; first [exact (proj1 Hq) | eassumption]
                  | |- _ -> _ => intros ?; eapply UW_DA_ParamsBr.dparams_live; first [exact (proj1 Hq) | eassumption]
                  | |- _ => eapply UW_Br_dpq.dparams_dinvq; eassumption
                  end ] ].

Section DPSpecsI.
Context {St ptr IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
(** the env laws *)
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
Hypothesis L_img : law_heap_img addr env 0x10000 0x63000.
Hypothesis L_loimg : law_lo_img env 0x63000.
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : law_sp_bound env.
(** the instance's return, deflateParams' model function, pc and stack budget *)
Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis GDP : forall d ao level strategy, gd_params gops d ao level strategy = gd_params_of d ao level strategy.
Hypothesis CPC : cpc_of CDeflateParams = ZU_DEFLATEPARAMS.
Hypothesis CSTK : ZU_DPARAMS_STACK <= cstack_of CDeflateParams.

Theorem dparams_spec_i :
  dparams_spec usegs gops cpc_of cstack_of addr (zrdf addr dinvq) d_tin d_tout dblocks env frame.
Proof. eapply dparams_spec_inst; first [dp_fact | eassumption]. Qed.

End DPSpecsI.
