(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section RGzq.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).

 
Theorem gz_tell_R : RSD (@ArmsGzqS.op_gz_tell S1 P1 get1 set1) (@ArmsGzqS.op_gz_tell S2 P2 get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset.
  intros E w. unfold ArmsGzqS.op_gz_tell, ArmsGzqS.gzq_handle. grchain_with gratom_prim.
Qed.

 
Theorem gz_eof_R : RSD (@ArmsGzqS.op_gz_eof S1 P1 get1 set1) (@ArmsGzqS.op_gz_eof S2 P2 get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset.
  intros E w. unfold ArmsGzqS.op_gz_eof, ArmsGzqS.gzq_handle. grchain_with gratom_prim.
Qed.

 
Theorem gz_error_R : RSD (@ArmsGzqS.op_gz_error S1 P1 get1 set1) (@ArmsGzqS.op_gz_error S2 P2 get2 set2).
Proof using sub1 same1 io1 sub2 same2 io2 HXget HXset.
  intros E w. unfold ArmsGzqS.op_gz_error, ArmsGzqS.gzq_handle. grchain_with gratom_prim.
Qed.
End RGzq.



Section RGzqL.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSDatL := (RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).

 
Lemma lseek_reqsNS : forall garb g, ZArmsFactsR.log_reqsNS 0 garb
  (fun hk => ZIface.sbind (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1) (fun o => ZIface.sret (GzqS.gzoffset_m g o))).
Proof.
  intros garb g t sc cf sy er a g' E. cbv [ZIface.sbind ZIface.sret ZHooksS.hooksS ZHooksS.gh_lseek ZHooksS.sys_step] in E.
  lazymatch type of E with context [SysState.sys_lseek ?s ?e ?f ?o ?wh] =>
    destruct (SysState.sys_lseek s e f o wh) as [[r e'] s'] end.
  injection E as <- <-. cbn. split; [constructor| lia].
Qed.



Ltac atomL53 := idtac;
  lazymatch goal with
  | |- RSimD.RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ _) (ZHooksS.zliftS _ _ _ _) _ =>
      let k := gproom_k in
      eapply (ZArmsFactsR.zliftS_Rb step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF 0 _ _ (lseek_reqsNS _ _) _ _ k);
        [lia| eassumption]
  end.
Ltac fsetupL53 k := pose proof (CL_r CL k ltac:(lia)) as CLr.
Ltac atomF53 := idtac;
  lazymatch goal with
  | |- RSimD.RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) (ZArmsGen.hstore _ _ _ _) _ => unfold ZArmsGen.hstore; gropen
  | |- _ => gratom_prim
  end.

 
Theorem arm53_Rk : forall E (w : dstate (P1 * P2) zt zobj) kk, 0 <= kk -> LROOM (length (d_blocks w)) kk ->
  RSDatL E w (@ArmsGzqS.op_gz_offset S1 P1 malloc1 free1 get1 set1) (@ArmsGzqS.op_gz_offset S2 P2 malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) kk).
Proof.
  intros E w kk Hkk HR. pose proof RSimD.Lz_req as HLz.
  unfold ArmsGzqS.op_gz_offset, ArmsGzqS.gzq_handle. gpchain atomL53 fsetupL53 atomF53.
Qed.
End RGzqL.
