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
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DsFrameSAU.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
Local Notation implF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF.
Local Notation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Local Notation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
Local Notation fk_fsize := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize.

 
Lemma implF_evtF_postSAU : forall {R : Type} (t : itree node R) (RNG : footprint)
    (Q : R -> footprint -> machine_state -> Prop) (ms : machine_state),
  @implF node psegsAUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.NodesA.at_nodeA psegsAUS)
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.fstepS R RNG t
         (fun r RNG' ms' => evtF psegsAUS RNG' (Q r RNG') ms') ms ->
  @implF node psegsAUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.NodesA.at_nodeA psegsAUS)
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.fstepS R RNG t Q ms.
Proof.
  intros R t. induction t as [r|n k IH]; intros RNG Q ms H; cbn in *.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut; [exact H|]. intros ms' H'. exact H'.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [exact H|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp RNG' HF. apply IH. apply Hk. exact HF.
Qed.

Lemma implMDA_evtF_postSAU : forall {rc : runConstT} {A : Type} (RNG : footprint) (c : M PStateA A) (s : PStateA)
    (Q : A -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
  implMDA RNG c s (fun a s' RNG' ms' => evtF psegsAUS RNG' (Q a s' RNG') ms') ms -> implMDA RNG c s Q ms.
Proof.
  intros rc A RNG c s Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA in *.
  apply implF_evtF_postSAU.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_mono; [exact H|].
  intros [|[a s']] RNG' ms' H'; cbn in *.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. exact I.
  - exact H'.
Qed.

 
Lemma implMDA_evtFSAU : forall {rc : runConstT} {A : Type} (RNG : footprint) (c : M PStateA A) (s : PStateA)
    (Q : A -> PStateA -> footprint -> machine_state -> Prop) (P : machine_state -> Prop) (ms : machine_state),
  evtF psegsAUS RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
Proof.
  intros rc A RNG c s Q P ms H K. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H| exact K].
Qed.

Lemma implMDA_monoSAU : forall {rc : runConstT} {A : Type} (RNG : footprint) (c : M PStateA A) (s : PStateA)
    (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
  implMDA RNG c s Q ms -> (forall a s' RNG' ms', Q a s' RNG' ms' -> Q' a s' RNG' ms') -> implMDA RNG c s Q' ms.
Proof.
  intros rc A RNG c s Q Q' ms H HQ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_epost_mono; [exact H|].
  intros [a s'] RNG' ms'. cbn [fst snd]. apply HQ.
Qed.

 
Lemma SAU_DRET_evenSAU : bv_and (wz SAU_DRET) (bv_not (Z_to_bv 64 1)) = wz SAU_DRET.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Section DDispatchProofSAU.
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
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Local Notation MIA := (MemInvA librep hp AI).
  Local Notation PRES := (presFA AI).

   
  Lemma minv_glob_shzSAU : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem),
    MIA F RNG d s m -> glob_shzSAU m.
  Proof using Type.
    intros F RNG d s m (c & LA & LBL & errv & H).
    repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption.
  Qed.

  

  Lemma epi_postSAU : D_EPI_stmtSAU librep hp AI ->
    forall (F : actxA) (FB : Z) (k : N) (RNG RNG' : footprint) (d : DS) (m0 m1 : mem)
           (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp : word) (r : Z * DS) (s' : PStateA) (ms' : machine_state),
      actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ablk FB (FB + fk_fsize SAU_DS_FKC) ->
      fpA F RNG -> ac_sp F <= al_top (ac_L F) -> fpk (ac_L F) RNG RNG' ->
      PRES F (fun _ => False) m0 m1 -> dfk_tailA F FB m1 ->
      arm_postSAU librep hp AI F FB k d m1 (dsl_savesA (wz SAU_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) gp tp
                 r s' RNG' ms' ->
      evtF psegsAUS RNG'
        (fun ms'' => let '(rcv, d4) := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (fr : list byte),
             ms'' = MS (mkR (wz SAU_DRET) (wz (ac_sp F)) gp tp t0' t1' t2' s0 s1 (wz rcv) a1' a2' a3' a4' a5' a6' a7'
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                       FR' (wz SAU_DRET) fc' None m' (seg_rom psegsAUS)
             /\ frm0 fc' /\ 0 <= rcv <= 2
             /\ fpk (ac_L F) RNG RNG'
             /\ MIA F RNG' d4 s' m'
             /\ rw_cells psegsAUS m' (ac_s1 F) [CB 224 fr]
             /\ PRES F (winVA F) m0 m'
             /\ arm_frame d d4) ms'.
  Proof using Type.
    intros HE F FB k RNG RNG' d m0 m1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp [rc0 d4] s' ms'
           AOK ESP BK FP TOP FK P0 TL Hpost.
    unfold arm_postSAU in Hpost.
    destruct Hpost as (ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x6 & x7 & x8 & x9 & x10 & x11
                       & t3 & t4 & t5 & t6 & FR' & fc' & m' & lo' & mid' & -> & Hfc & Hrc & HMI & Hfr & Hfk & Hp1 & Haf).
    pose proof HMI as (c & LA & LBL & errv & _ & _ & _ & _ & _ & HA & _).
    assert (TL' : dfk_tailA F FB m').
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DsFrameSAU.dfk_tail_keepSAU AI F FB _ _ _ _ m1 m' AOK HA Hp1 TL). }
    assert (FP' : fpA F RNG').
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk AI (arm_ctxA F FB) RNG RNG' _ _ _ _
               (actx_site_pushA F FB AOK BK) HA FK FP). }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    - apply (HE F FB RNG' d4 s' rc0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6
               (wz SAU_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo' mid' FR' fc' m').
      + split; [exact (proj1 Hrc)| eapply Z.le_lt_trans; [exact (proj2 Hrc)| reflexivity]].
      + exact AOK.
      + exact ESP.
      + exact BK.
      + exact FP'.
      + exact HMI.
      + exact Hfr.
      + exact Hfk.
      + exact TL'.
      + exact SAU_DRET_evenSAU.
      + exact TOP.
    - intros ms'' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'' & fr
                   & -> & HMI2 & HF & HP2).
      cbv beta iota.
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'', fr.
      split; [reflexivity|]. split; [exact Hfc|]. split; [exact Hrc|]. split; [exact FK|]. split; [exact HMI2|].
      split; [exact HF|]. split; [|exact Haf].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans AI F (winVA F) m0 m1 m'').
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken; [exact P0| intros a []].
      + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans AI F (winVA F) m1 m' m'').
        * exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DsFrameSAU.presFA_arm_callerSAU AI F FB _ _ _ m' m1 m'
                   AOK HA Hp1).
        * eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_weaken; [exact HP2| intros a []].
  Qed.

  Theorem D_DISPATCH_SAU :
    D_DISPATCH_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA.
  Proof using Type.
    unfold D_DISPATCH_stmtSAU. intros HK HH HE HA k Hk.
    unfold dsl_step_call_stmtSAU.
    intros F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m Hpre.
    destruct (HH k Hk F RNG d s gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 FR fc m Hpre) as [HU HO].
    pose proof Hpre as (Hk' & AOK & ESP & FP & HMI & Hdi & Hroom & Hnb & Hrv & Hfr & Hgp & Htp & Hfc & Hek & Hgz & TOP).
    apply implMDA_evtF_postSAU.
    assert (Hc : ((k < 28)%N \/ SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
                 \/ ((28 <= k)%N /\ SysState.FILE_MAX < SysState.sysm_file_size (zt_sys (d_t d)))).
    { destruct (N.lt_ge_cases k 28) as [Hlt|Hge]; [left; left; exact Hlt|].
      destruct (Z_le_gt_dec (SysState.sysm_file_size (zt_sys (d_t d))) SysState.FILE_MAX) as [Hle|Hgt].
      - left; right; exact Hle.
      - right; split; [exact Hge| lia]. }
    destruct Hc as [Hc|[H28 Hsz]].
    -  
      eapply implMDA_evtFSAU; [exact (HU Hc)|].
      intros ms1 (FB & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & s7' & s8' & s9' & s10'
                  & t3' & t4' & t5' & t6' & FR' & fc' & m' & lo & mid & -> & Hfc1 & BK & HMI1 & TL1 & Hfr1 & Hfk1 & Hp1).
      assert (EK : exit_kitA m') by exact (HK F (fun _ => False) m m' Hek Hp1 (minv_glob_shzSAU _ _ _ _ _ HMI1)).
      eapply implMDA_monoSAU.
      + eapply (HA k Hk F FB RNG d s lo mid (dsl_savesA (wz SAU_DRET) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                  ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s7' s8' s9' s10' t3' t4' t5' t6' FR' fc' m');
          try eassumption.
        * reflexivity.
        * intros H28. destruct Hc as [Hc|Hc]; [lia| exact Hc].
      + intros r s' RNG' ms' [FK Hpost].
        exact (epi_postSAU HE F FB k RNG RNG' d m m' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
                 AOK ESP BK FP TOP FK Hp1 TL1 Hpost).
    -  
      eapply implMDA_monoSAU; [exact (HO H28 Hsz)|].
      intros r s' RNG' ms' (FK & FB & m1 & BK & Hp1 & TL1 & Hpost).
      exact (epi_postSAU HE F FB k RNG RNG' d m m1 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp r s' ms'
               AOK ESP BK FP TOP FK Hp1 TL1 Hpost).
  Qed.
End DDispatchProofSAU.
