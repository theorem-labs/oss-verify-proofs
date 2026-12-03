(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec BudDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DispatchS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma impl_evt_postS : forall {node : Type} (segs : list Segment) (at_node : node -> machine_state -> Prop) {R : Type}
    (t : itree node R) (Q : R -> machine_state -> Prop) (ms : machine_state),
  impl segs at_node t (fun r ms' => evt segs (Q r) ms') ms -> impl segs at_node t Q ms.
Proof.
  intros node segs at_node R t. induction t as [r|n k IH]; intros Q ms H; cbn in *.
  - eapply evt_cut; [exact H|]. intros ms' H'. exact H'.
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH. apply Hk.
Qed.

Lemma implM_evt_postS : forall {St A : Type} (segs : list Segment) (c : M St A) (s : St)
    (Q : A -> St -> machine_state -> Prop) (ms : machine_state),
  implM segs c s (fun a s' ms' => evt segs (Q a s') ms') ms -> implM segs c s Q ms.
Proof.
  intros St A segs c s Q ms H. unfold implM in *. apply impl_evt_postS.
  eapply impl_mono; [exact H|]. intros [|[a s']] ms' H'; cbn in *.
  - apply evt_done. exact I.
  - exact H'.
Qed.

 
Lemma presS_reflS : forall (F : actxS) (W : Z -> Prop) (m : mem), presS F W m m.
Proof. intros F W m a _ _. split; [reflexivity| exact (fun H => H)]. Qed.

Lemma presS_weakS : forall (F : actxS) (W W' : Z -> Prop) (m m' : mem),
  (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
Proof.
  intros F W W' m m' HW H a Ha Hc. apply H; [exact Ha|]. unfold pclientS in *.
  destruct Hc as [[H1 H2]|[H1|H1]].
  - left. split; [exact H1|]. intros Hw. apply H2, HW, Hw.
  - right; left; exact H1.
  - right; right; exact H1.
Qed.

Lemma presS_transS : forall (F : actxS) (W : Z -> Prop) (m m1 m2 : mem),
  presS F W m m1 -> presS F W m1 m2 -> presS F W m m2.
Proof.
  intros F W m m1 m2 H1 H2 a Ha Hc. destruct (H1 a Ha Hc) as [E1 V1]. destruct (H2 a Ha Hc) as [E2 V2].
  split; [rewrite E2; exact E1| intros Hv; apply V2, V1, Hv].
Qed.

 
Lemma S_DRET_evenS : bv_and (wz S_DRET) (bv_not (Z_to_bv 64 1)) = wz S_DRET.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Section DDispatchProofS.
  Context {rc : runConstT}.
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Lemma epi_postS : D_EPI_stmtS ->
    forall (F : actxS) (k : N) (d : DS) (m0 m1 : mem) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp : word) (rcv : Z)
           (d4 : DS) (s' : PState) (ms' : machine_state),
      presS F (fun a => winVS F a \/ winDFS F a) m0 m1 ->
      arm_postS librep hp F k d m1 (dsl_savesS (wz S_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) gp tp (rcv, d4) s' ms' ->
      bud_post d4 ->
      evt psegsS (fun ms'' =>
        exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
               (fr : list byte),
          ms'' = MS (mkR (wz S_DRET) (wz (ac_sp F)) gp tp t0' t1' t2' s0 s1 (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR' (wz S_DRET) fc' None m' (seg_rom psegsS)
          /\ frm0 fc' /\ 0 <= rcv <= 2
          /\ MemInvS librep hp F d4 s' m'
          /\ rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 336 fr]
          /\ presS F (fun a => winVS F a \/ winDFS F a) m0 m'
          /\ arm_frame d d4 /\ bud_post d4) ms'.
  Proof.
    intros HE F k d m0 m1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp rcv d4 s' ms' Hp0 Hpost Hbud.
    unfold arm_postS in Hpost.
    destruct Hpost as (ra & t0 & t1 & t2 & x0 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9
                       & x10 & x11 & t3 & t4 & t5 & t6 & FR' & fc' & m' & loc' & -> & Hfc & Hrc & HMI & Hsv & Hloc & Hp1 & Haf).
    eapply evt_mono.
    - apply (HE F rcv ra gp tp t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6
               (wz S_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR' fc' m').
      + split; [exact (proj1 Hrc)| eapply Z.le_lt_trans; [exact (proj2 Hrc)| reflexivity]].
      + exact Hsv.
      + exact S_DRET_evenS.
    - intros ms'' ->.
      assert (HF : rw_cells psegsS m' (ac_sp F - S_DS_FRAME)
                     ([CB 232 loc'] ++ map C8 (dsl_savesS (wz S_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))).
      { apply (proj2 (rw_cells_app _ _ _ _ _)). split; [exact Hloc|].
        replace (ac_sp F - S_DS_FRAME + Z.of_nat (cells_size [CB 232 loc'])) with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF)
          by (cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia).
        exact Hsv. }
      apply rw_cells_forget in HF. destruct HF as [fr HF].
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m', fr.
      split; [reflexivity|]. split; [exact Hfc|]. split; [exact Hrc|]. split; [exact HMI|].
      split; [exact HF|]. split.
      + eapply presS_transS; [exact Hp0|]. eapply presS_weakS; [|exact Hp1].
        intros a [Ha|Ha]; [left; exact Ha| right].
        unfold winDS in Ha. unfold winDFS. unfold S_DS_SAVES_OFF, S_DS_FRAME in *. lia.
      + split; [exact Haf| exact Hbud].
  Qed.

  Theorem D_DISPATCH_S : D_DISPATCH_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using Type.
    unfold D_DISPATCH_stmtS. intros HH HE HA HA27 k Hk.
    assert (HArm : arm_stmtSxB zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp k).
    { destruct (N.eq_dec k 27%N) as [->|Hn]; [exact HA27| exact (HA k Hk Hn)]. }
    unfold dsl_step_call_stmtS.
    intros F d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m Hpre Hgr Habs.
    destruct (HH k Hk F d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m Hpre)
      as [HU HO].
    pose proof Hpre as (Hk' & Hsa & HMI & Hdi & Hroom & Hnb & Hfr & Hgp & Htp & Hfc & Hek & Hbud).
    apply implM_evt_postS.
    assert (Hc : ((k < 28)%N \/ SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)) <= SysState.FILE_MAX)
                 \/ ((28 <= k)%N /\ SysState.FILE_MAX < SysState.sysm_file_size (DslZlibS.zt_sys (d_t d)))).
    { destruct (N.lt_ge_cases k 28) as [Hlt|Hge]; [left; left; exact Hlt|].
      destruct (Z_le_gt_dec (SysState.sysm_file_size (DslZlibS.zt_sys (d_t d))) SysState.FILE_MAX) as [Hle|Hgt].
      - left; right; exact Hle.
      - right; split; [exact Hge| lia]. }
    destruct Hc as [Hc|[H28 Hsz]].
    -  
      eapply implM_evt; [exact (HU Hc)|].
      intros ms1 (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                  & loc & -> & Hfc1 & HMI1 & Hek1 & Hsv1 & Hloc1 & Hp1).
      eapply implM_mono.
      + eapply (HArm F d s ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                 (dsl_savesS (wz S_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) loc FR' fc' m');
          try eassumption.
        * reflexivity.
        * intros H28. destruct Hc as [Hc|Hc]; [lia| exact (conj Hc Habs)].
      + intros [rcv d4] s' ms' [Hpost Hb]. cbv beta iota.
        eapply epi_postS; [exact HE| |exact Hpost| exact Hb].
        eapply presS_weakS; [|exact Hp1]. intros a Ha. right. unfold winDFS. unfold S_DS_SAVES_OFF, S_DS_FRAME in *. lia.
    -  
      eapply implM_mono; [exact (HO H28 Hsz)|].
      intros [rcv d4] s' ms' (m1 & Hp1 & Hpost & Hb). cbv beta iota.
      eapply epi_postS; [exact HE| |exact Hpost| exact Hb].
      eapply presS_weakS; [|exact Hp1]. intros a Ha. right. unfold winDFS. unfold S_DS_SAVES_OFF, S_DS_FRAME in *. lia.
  Qed.
End DDispatchProofS.
