(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD VmCells VmRepA KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_bounded H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP A_hsiteS A_hsiteSA ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ArmKitM1SA ArmKitSimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Definition rd39_d2 (d : DS) : DS := snd (hgetDA K_GZ d).
Definition rd39_d3 (d : DS) : DS := snd (boundedDA SC_IO (rd39_d2 d)).
Definition rd39_d4 (d : DS) : DS := snd (flagDA (rd39_d3 d)).
Definition rd39_w (d : DS) : option (N * handle DslZlibS.zobj) := fst (hgetDA K_GZ d).
Definition rd39_b (d : DS) : N := fst (boundedDA SC_IO (rd39_d2 d)).
Definition rd39_k (d : DS) : bool := fst (flagDA (rd39_d3 d)).

 
Definition rd39_c1 (c : vmc) : vmc := set_pc c (u8_pc c).
Definition rd39_c2 (c : vmc) (P : list byte) : vmc := set_pc (rd39_c1 c) (u16_pc (rd39_c1 c) P).
Definition rd39_c3 (c : vmc) (P : list byte) : vmc := flag_vmc (rd39_c2 c P) P.

 
Lemma rd39_sim : forall (hp : option DslZlibS.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc),
  vm_rel hp PAY CFG d c -> vm_wf d ->
  vm_rel hp PAY CFG (rd39_d2 d) (rd39_c1 c) /\ vm_wf (rd39_d2 d) /\ dkeepA d (rd39_d2 d)
  /\ vm_rel hp PAY CFG (rd39_d3 d) (rd39_c2 c (to_bytes (d_prog d))) /\ vm_wf (rd39_d3 d) /\ dkeepA (rd39_d2 d) (rd39_d3 d)
  /\ vm_rel hp PAY CFG (rd39_d4 d) (rd39_c3 c (to_bytes (d_prog d))) /\ vm_wf (rd39_d4 d) /\ dkeepA (rd39_d3 d) (rd39_d4 d)
  /\ Z.of_N (rd39_b d) = bounded_val (rd39_c1 c) (to_bytes (d_prog d)) (Z.of_N SC_IO)
  /\ Z.b2z (rd39_k d) = flag_val (rd39_c2 c (to_bytes (d_prog d))) (to_bytes (d_prog d))
  /\ match rd39_w d with
     | Some (slot, e) => e = nthN slot (d_h d) h_empty /\ (slot < 16)%N /\ h_kind e = K_GZ /\
                         exists p, hget_res c (to_bytes (d_prog d)) K_GZ = Some (K_GZ, p, h_n e) /\ hp (h_p e) p /\ 0 <= p < 2^64
                                   /\ p = pword slot (mv_h c)
     | None => hget_res c (to_bytes (d_prog d)) K_GZ = None
     end.
Proof.
  intros hp PAY CFG d c R WF.
  unfold rd39_d4, rd39_k, rd39_d3, rd39_b, rd39_w, rd39_d2, rd39_c3, rd39_c2, rd39_c1.
  pose proof (hget_sim hp PAY CFG K_GZ d c R WF) as H1.
  destruct (hgetDA K_GZ d) as [w d2]. destruct H1 as (R2 & W2 & K2 & HG). cbn [fst snd].
  assert (PG2 : d_prog d2 = d_prog d) by (destruct K2 as [? _]; assumption).
  pose proof (bounded_sim hp PAY CFG SC_IO d2 _ R2 W2) as (BV & R3 & W3 & K3).
  rewrite PG2 in BV, R3.
  assert (PG3 : d_prog (snd (boundedDA SC_IO d2)) = d_prog d) by (destruct K3 as [E _]; rewrite E; exact PG2).
  pose proof (flag_simA hp PAY CFG _ _ R3 W3) as (FV & R4 & W4 & K4).
  rewrite PG3 in FV, R4.
  split; [exact R2|]. split; [exact W2|]. split; [exact K2|].
  split; [exact R3|]. split; [exact W3|]. split; [exact K3|].
  split; [exact R4|]. split; [exact W4|]. split; [exact K4|].
  split; [exact BV|]. split; [exact FV| exact HG].
Qed.

 
Lemma rd39_prstep3 : forall d : DS, prstep d (rd39_d3 d).
Proof.
  intros d. unfold rd39_d3, rd39_d2.
  eapply prstep_trans; [apply hgetD_prstep| apply boundedD_prstep].
Qed.

Lemma rd39_mf : forall d : DS, d_pc d <= d_fe d -> mfSA 0 d (rd39_d4 d).
Proof.
  intros d LE.
  pose proof (prstep_mfA d (rd39_d3 d) (rd39_prstep3 d) LE) as M3.
  pose proof (flagDA_mf (rd39_d3 d) (mf_pcfeA 0 d (rd39_d3 d) M3)) as M4.
  exact (mf_transA 0 0 d (rd39_d3 d) (rd39_d4 d) M3 M4 ltac:(lia) ltac:(lia)).
Qed.

Lemma rd39_dinv : forall d : DS, ArmSpecSA.dinv d -> d_pc d <= d_fe d -> ArmSpecSA.dinv (rd39_d4 d).
Proof.
  intros d DI LE.
  pose proof (prstep_mfA d (rd39_d3 d) (rd39_prstep3 d) LE) as M3.
  pose proof (prstep_dinv d (rd39_d3 d) (rd39_prstep3 d) LE DI) as DI3.
  exact (flagDA_dinv (rd39_d3 d) DI3 (mf_pcfeA 0 d (rd39_d3 d) M3)).
Qed.

 
Section Run39.
  Context {St : Type}.
  #[local] Abbreviation MDS := (MD St aptrA DslZlibS.zt DslZlibS.zobj).
  Lemma rd39_run_hget : forall (d : DS) (st : St), (DslPrimD.dsl_hget Lz K_GZ : MDS _) d st = mret (hgetDA K_GZ d) st.
  Proof. intros d st. apply dsl_hget_runA. Qed.
  Lemma rd39_run_bounded : forall (d : DS) (st : St), (DslPrimD.dsl_bounded Lz SC_IO : MDS N) d st = mret (boundedDA SC_IO d) st.
  Proof. intros d st. apply dsl_bounded_runA. Qed.
  Lemma rd39_run_flag : forall (d : DS) (st : St), (DslPrimD.dsl_flag : MDS bool) d st = mret (flagDA d) st.
  Proof. intros d st. apply dsl_flag_runA. Qed.
End Run39.
