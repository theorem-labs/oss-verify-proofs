(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzCloseRunS GzSeekM GzSeekRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import KillTblSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ZArmsRgzkSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma gzseek_m_reqsNS g off wh :
  ZArmsFactsR.log_reqsNS 0 G0 (fun hk => GzSeekM.gzseek_m hk g off wh).
Proof.
  exact (ZArmsRgzkSA.log_reqsNS_of_runL_nowf _ _ _ _ _ _
           (GzSeekRun.gzseek_run_nowf G0 g off wh _ (Permutation_refl _))).
Qed.

Section RZgk.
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
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSD := (RSimD.RSD (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
Hypothesis HKgzRk : forall k, 0 <= k -> forall g, GzCloseRunS.gzclose_ok g -> RSDr k (zkillD_gz malloc1 free1 g) (zkillD_gz malloc2 free2 g).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
 
#[local] Abbreviation ARMtT m1 m2 K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  TBLk (d_h w) -> RSDatZ E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).

Local Ltac seekframe k := pose proof (CL_r CL k ltac:(lia)) as CLr.
Local Ltac seekplain := idtac; lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) _ _ => unfold ZArmsGen.hstore; gropen
  | |- _ => gratom_prim end.
Local Ltac seeklift := idtac; lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzSeekM.gzseek_m hk ?g ?off ?wh)) _ _ =>
      let k := gproom_k in
      eapply (ZArmsFactsR.zliftS_Rb step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF
                0 G0 _ (gzseek_m_reqsNS g off wh) _ _ k); [lia|eassumption]
  end.

Theorem arm50_RkT : ARMtT (@ArmsGz4951S.op_gz_seek S1 P1 malloc1 free1 get1 set1)
                          (@ArmsGz4951S.op_gz_seek S2 P2 malloc2 free2 get2 set2) 0.
Proof.
  intros E w kk Hk HR _. unfold ArmsGz4951S.op_gz_seek. cbv zeta.
  gpchain seeklift seekframe seekplain.
Qed.

Local Ltac rewindlift := idtac; lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ (fun hk => GzSeekM.gzrewind_m hk ?g)) _ _ =>
      let k := gproom_k in
      let Hreq := fresh "Hreq" in
      pose proof (ZArmsRgzkSA.log_reqsNS_of_runL_nowf _ _ _ _ _ _
                    (GzSeekRun.gzrewind_run_nowf G0 g _ (Permutation_refl _))) as Hreq;
      eapply (ZArmsFactsR.zliftS_Rb step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF
                0 G0 _ Hreq _ _ k); [lia|eassumption]
  end.

Theorem arm51_RkT : ARMtT (@ArmsGz4951S.op_gz_rewind S1 P1 malloc1 free1 get1 set1)
                          (@ArmsGz4951S.op_gz_rewind S2 P2 malloc2 free2 get2 set2) 0.
Proof.
  intros E w kk Hk HR _. unfold ArmsGz4951S.op_gz_rewind. cbv zeta.
  gpchain rewindlift seekframe seekplain.
Qed.
End RZgk.
