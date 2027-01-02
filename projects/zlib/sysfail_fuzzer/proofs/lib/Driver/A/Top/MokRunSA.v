(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState DslZlibDS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Driver.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokTickSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysWfKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameState FrameKeep.

Section RunA.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable sc : Z.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  #[local] Abbreviation ZT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt.
  #[local] Abbreviation ZOBJ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj.
  Variable CAPS : list (aptr * Z) -> dstate aptr ZT ZOBJ -> Prop.
  Variables (zser_def : ZT -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : ZT -> Z -> zstrm -> inflate_state -> list Z)
            (zser_gz : ZT -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> list Z)
            (zser_fd : ZT -> Z -> list Z).

  #[local] Abbreviation DS := (dstate aptr ZT ZOBJ).
  #[local] Abbreviation MD := (DslMonad.MD PStateA aptr ZT ZOBJ).
  #[local] Abbreviation dspecT := (MokLogicSA.dspecT NMAX).
  #[local] Abbreviation DINV := (MokLogicSA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=ZT) (Hd:=ZOBJ)).
  #[local] Abbreviation DB := (MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation VMP := (MokPrimSA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation IKP := (MokPrimSA.IKP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation DMAL := (amallocD RESV).
  #[local] Abbreviation ZSTEP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV
                                sc).
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV ZSTEP
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV)
                              zser_def zser_inf zser_gz zser_fd).
  
  #[local] Abbreviation FSZ d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys (d_t d))
                              <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX).

  Hypothesis IOR : MokLogicSA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis CAPS_vm : forall Xdrv, FrameState.stable (CAPS Xdrv).
  
  Hypothesis CAPS_OKH : forall Xdrv d, CAPS Xdrv d -> RSimD.OKH (d_h d).
  Ltac vmeq_tac := unfold MokPrimSA.vmeq; repeat split; reflexivity.

  Definition KS_SA (_ : N) := MokPrimSA.KSMAX_SA.
  Definition KSMAX_SA := MokPrimSA.KSMAX_SA.
  Lemma BUD_SA k : (k < 59)%N -> 0 <= KS_SA k <= KSMAX_SA.
  Proof. intros _. change (0 <= 38 <= 38). lia. Qed.

  Definition graded (m : MD Z) (cost : Z) (P : DS -> Prop) : Prop := forall X kb t,
    dspecT (fun d s mo R A n => DINV X d s mo R A n /\ CAPS X d /\ n + cost <= kb /\ kb <= K_SEC
      /\ 0 <= d_alloc_n d <= t /\ t + 64 < 2^31 /\ P d) m
      (fun _ d s mo R A n => DINV X d s mo R A n /\ CAPS X d /\ n <= kb /\ 0 <= d_alloc_n d <= t + 64).

  Variable rank : Z -> list (handle ZOBJ) -> Prop.
  Hypothesis rank_mono : forall t u h, t <= u -> rank t h -> rank u h.
  Definition indexed (m : MD Z) (cost : Z) (P : DS -> Prop) : Prop := forall X kb t,
    dspecT (fun d s mo R A n => (DINV X d s mo R A n /\ CAPS X d /\ n + cost <= kb /\ kb <= K_SEC
      /\ 0 <= d_alloc_n d <= t /\ t + 64 < 2^31 /\ P d) /\ rank t (d_h d)) m
      (fun _ d s mo R A n => (DINV X d s mo R A n /\ CAPS X d /\ n <= kb /\ 0 <= d_alloc_n d <= t + 64)
         /\ rank (t + 64) (d_h d)).
  Hypothesis library_step : forall k, (k < 59)%N -> k <> 27%N ->
    indexed (ZSTEP k) (KS_SA k) (fun d => (28 <= k)%N -> FSZ d).
  Hypothesis mutate_step : indexed (dtD_step TGT 27%N) (KS_SA 27%N) (fun _ => True).


  Lemma VMP_ret0 {X} (a : X) : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a).
  Proof. apply MokPrimSA.VMP_ret'. Qed.
  Lemma VMP_bind0 {X Y} (m : MD X) (f : X -> MD Y) : VMP m -> (forall x, VMP (f x)) -> VMP (bindD m f).
  Proof. apply MokPrimSA.VMP_bind. Qed.
  Lemma VMP_mod0 (f : DS -> DS) : (forall d, MokPrimSA.vmeq d (f d)) -> VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f).
  Proof. intros Hv. apply MokPrimSA.VMP_modify'. exact Hv. Qed.
  Lemma VMP_pure0 {X} (f : DS -> X * DS) : (forall d, MokPrimSA.vmeq d (snd (f d))) -> VMP (pureD f).
  Proof. intros Hv. apply MokPrimSA.VMP_pure. exact Hv. Qed.
  Lemma VMP_get0 : VMP getD.
  Proof. apply MokPrimSA.VMP_get. Qed.
  Lemma VMP_vnote0 : forall L line, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) psa_so set_so_psa L line).
  Proof. intros L line. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote. eapply MokPrimSA.VMP_vnote; eassumption. Qed.
  Lemma VMP_u8_0 : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)).
  Proof. apply MokPrimSA.VMP_u8. Qed.
  Lemma VMP_u32_0 : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32 (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)).
  Proof. apply MokPrimSA.VMP_u32. Qed.
  Lemma VMP_u64_0 : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64 (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64. apply VMP_bind0; [exact VMP_u32_0| intros lo; apply VMP_bind0; [exact VMP_u32_0| intros hi; apply VMP_ret0]]. Qed.
  Lemma VMP_tget0 : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)).
  Proof. apply MokPrimSA.VMP_tget. Qed.
  Lemma IKP_exit : forall code, IKP (Driver.exit_model (Driver.io_S psa_so set_so_psa) code).
  Proof.
    intros code. unfold Driver.exit_model. cbn [Driver.io_exit Driver.io_S].
    eapply MokPrimSA.IKP_bind.
    - unfold stdout_exit_flush. eapply MokPrimSA.IKP_bind; [eapply MokPrimSA.IKP_rd_so; eassumption|].
      intros so. lazymatch goal with |- context [if ?b then _ else _] => destruct b end;
        [eapply MokPrimSA.IKP_writefn; eassumption| apply MokPrimSA.IKP_ret].
    - intros u. eapply MokPrimSA.IKP_sys; first [eassumption| exact I| (intros ?; exact I)].   
  Qed.
  Lemma refuse_T {Y} Xdrv kb c F (Q : Y -> DS -> MokLogicSA.tassn) : MokPrimSA.vstable F ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.refuseD (ptr:=aptr) psa_so set_so_psa) Q.
    
  Proof.
    intros HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.refuseD. eapply MokLogicSA.dspecT_bind; [apply (MokPrimSA.VMP_liftP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA); [apply IKP_exit| exact HF]|].
    intros [].
  Qed.
  Lemma VMP_refuse0 {Y} : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.refuseD (ptr:=aptr) (A:=Y) psa_so set_so_psa).
    
  Proof. intros Xdrv kb c F HF. apply refuse_T. exact HF. Qed.
  Ltac vmp1 :=
    lazymatch goal with
    | |- VMP (bindD _ _) => apply VMP_bind0; [| intros ?]
    | |- VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret _) => apply VMP_ret0
    | |- VMP getD => apply VMP_get0
    | |- VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify _) => apply VMP_mod0; intros ?; vmeq_tac
    | |- VMP (if ?b then _ else _) => destruct b
    | |- VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_vnote _ _ _ _) => apply VMP_vnote0
    | |- VMP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8 => apply VMP_u8_0
    | |- VMP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32 => apply VMP_u32_0
    | |- VMP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u64 => apply VMP_u64_0
    | |- VMP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget => apply VMP_tget0
    | |- VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.refuseD _ _) => apply VMP_refuse0
    end.
  Ltac vmpg := repeat vmp1.
  Lemma VMP_frame_hdr : VMP (frame_hdrD (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)).
  Proof. unfold frame_hdrD. apply VMP_pure0. intros d. cbv beta. destruct (hdrZ _ _) as [[? ?] ?]. cbn [snd]. vmeq_tac. Qed.
  Lemma VMP_serialize : forall kind p n,
    VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_serS (ptr:=aptr) psa_so set_so_psa zser_def zser_inf zser_gz zser_fd kind p n).
    
  Proof. intros kind p n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_serS. destruct p as [o|]; [destruct o|]; cbv beta iota; vmpg. Qed.
  Lemma VMP_handle_at : forall slot, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) slot).
  Proof. intros slot. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at. apply VMP_pure0. intros d. cbn [snd]. vmeq_tac. Qed.
  Lemma VMP_fr_avail : VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.fr_avail (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ)).
  Proof. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.fr_avail. apply VMP_pure0. intros d. cbn [snd]. vmeq_tac. Qed.
  Lemma VMP_mrep_aux : forall {A} k i (f : N -> MD A) acc, (forall i, VMP (f i)) -> VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.mrep_aux k i f acc).
  Proof.
    intros A k; induction k as [|k IH]; intros i f acc Hf; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.mrep_aux]; [apply VMP_ret0|].
    apply VMP_bind0; [apply Hf| intros y; apply IH; exact Hf].
  Qed.
  Lemma VMP_mrep : forall {A} n (f : N -> MD A), (forall i, VMP (f i)) -> VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.mrep n f).
  Proof. intros A n f Hf. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.mrep. apply VMP_mrep_aux. exact Hf. Qed.
  Ltac vmp2 :=
    lazymatch goal with
    | |- VMP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.fr_avail => apply VMP_fr_avail
    | |- VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.handle_at _) => apply VMP_handle_at
    | |- VMP (match ?e with Some _ => _ | None => _ end) => destruct e
    | |- VMP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.chk_enter => unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.chk_enter
    | |- VMP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.chk_fail => unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.chk_fail
    | |- _ => vmp1
    end.
  Lemma VMP_snap_slot : forall i, VMP (snap_slotD psa_so set_so_psa TGT i).
  Proof.
    intros i. unfold snap_slotD. repeat (first [vmp2 | (cbn [dtD_serialize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e]; apply VMP_serialize)]).
  Qed.
  Lemma VMP_snap : VMP (dsl_snapD psa_so set_so_psa TGT).
  Proof.
    unfold dsl_snapD. apply VMP_bind0; [apply VMP_get0| intros d]. apply VMP_bind0; [apply VMP_vnote0| intros u].
    apply VMP_bind0; [apply VMP_mrep; exact VMP_snap_slot| intros l]. apply VMP_ret0.
  Qed.
  Lemma VMP_vop_check : forall sub, VMP (vop_checkD psa_so set_so_psa TGT sub).
  Proof.
    intros sub. unfold vop_checkD. cbv zeta. repeat (first [vmp2 | (cbn [dtD_serialize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e]; apply VMP_serialize)]).
  Qed.
  Lemma VMP_vop : VMP (dsl_vopD psa_so set_so_psa TGT).
  Proof.
    unfold dsl_vopD. repeat (lazymatch goal with
      | |- VMP (dsl_snapD _ _ _) => apply VMP_snap
      | |- VMP (vop_checkD _ _ _ _) => apply VMP_vop_check
      | |- _ => first [vmp2| apply VMP_snap| apply VMP_vop_check]
      end).
  Qed.
  Lemma VMP_account : forall opn r, VMP (accountD (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) opn r).
  Proof.
    intros opn r. unfold accountD. apply VMP_mod0. intros d. cbv zeta.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; vmeq_tac.
  Qed.
  Definition FCt (Xdrv : list (aptr * Z)) (t : Z) (d : DS) : Prop := CAPS Xdrv d /\ 0 <= d_alloc_n d <= t.
  Lemma FCt_vm : forall Xdrv t, FrameState.stable (FCt Xdrv t).
  Proof.
    intros Xdrv t d d' [HC Ht] Hv S. split; [exact (CAPS_vm Xdrv _ _ HC Hv S)|].
    destruct Hv as (_ & _ & _ & _ & Hn & _). rewrite Hn. exact Ht.
  Qed.
  Lemma FCt_le : forall Xdrv t t' d, t <= t' -> FCt Xdrv t d -> FCt Xdrv t' d.
  Proof. intros Xdrv t t' d Ht [HC Hd]. split; [exact HC| lia]. Qed.
  Definition ranked (X : list (aptr * Z)) t (d : DS) := FCt X t d /\ rank t (d_h d).
  Lemma ranked_vm X t : FrameState.stable (ranked X t).
  Proof. intros d d' [F R] E S. split; [exact (FCt_vm X t d d' F E S)|].
    destruct E as (_ & _ & _ & Eh & _). now rewrite Eh. Qed.
  Lemma ranked_le X t u d : t <= u -> ranked X t d -> ranked X u d.
  Proof. intros T [F R]. exact (conj (FCt_le X t u d T F) (rank_mono _ _ _ T R)). Qed.
  #[local] Abbreviation keep := (FrameState.keep NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Lemma VMP_weakT {X} (m : MD X) Xdrv kb c c' t t' : VMP m -> SysWfKeepD.KHS m -> c' <= c -> t <= t' ->
    dspecT (DB Xdrv kb c (ranked Xdrv t)) m (fun _ => DB Xdrv kb c' (ranked Xdrv t')).
  Proof.
    intros Hm S Hc Ht. eapply MokLogicSA.dspecT_conseq; [exact (keep _ Hm S Xdrv kb c _ (ranked_vm Xdrv t))| intros; assumption|].
    intros x d s mo RNG A k (HD & Hf & H1 & H2). split; [exact HD| split; [exact (ranked_le Xdrv t t' d Ht Hf)| lia]].
  Qed.
  Lemma VMP_modT (f : DS -> DS) Xdrv kb c t : (forall d, MokPrimSA.vmeq d (f d)) ->
    (forall d, DslZlibS.zt_sys (d_t (f d)) = DslZlibS.zt_sys (d_t d)) ->
    dspecT (DB Xdrv kb c (ranked Xdrv t)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) (fun _ => DB Xdrv kb c (ranked Xdrv t)).
  Proof.
    intros Hv S. apply (keep _ (VMP_mod0 f Hv)); [|apply ranked_vm]. intros h st. apply SysWfKeepD.KHSa_modify;
      [intros d; exact (proj1 (proj2 (proj2 (proj2 (Hv d)))))|exact S].
  Qed.
  
  Lemma step_join : forall KS (m : MD Z) (P : DS -> Prop),
    indexed m KS P -> forall X kb c t, 0 <= c -> KS <= KSMAX_SA -> kb <= K_SEC -> t + 64 < 2^31 ->
      dspecT (fun d s mo R A n => DB X kb (c + KSMAX_SA) (ranked X t) d s mo R A n /\ P d) m
        (fun _ => DB X kb c (ranked X (t + 64))).
  Proof.
    intros KS m P G X kb c t Hc K Kb T. eapply MokLogicSA.dspecT_conseq; [exact (G X (kb-c) t)| |].
    - intros d s mo R A n ((D & [(C & N) Rk] & B & _) & F). split; [|exact Rk]. split; [exact D|]. split; [exact C|].
      split; [lia|]. split; [lia|]. split; [exact N|]. split; assumption.
    - intros x d s mo R A n [(D & C & B & N) Rk]. split; [exact D|]. split; [exact (conj (conj C N) Rk)|lia].
  Qed.

  Lemma tget_T : forall Xdrv kb c F,
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ))
           (fun x d' s mo RNG A k => x = d_t d' /\ DB Xdrv kb c F d' s mo RNG A k).
  Proof.
    intros Xdrv kb c F d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget, pureD.
    apply MokLogicSA.mspecT_ret. intros s mo RNG A k HB. cbn [fst snd].
    split; [exact (MokPrimSA.DB_acct NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ _ _ _ _ _ _ HB)| split; [reflexivity| exact HB]].
  Qed.
  Lemma step_T : forall opn Xdrv kb c t, (opn < 59)%N -> 0 <= c -> kb <= K_SEC -> t + 64 < 2 ^ 31 ->
    dspecT (DB Xdrv kb (c + KSMAX_SA) (ranked Xdrv t)) (dtD_step TGT opn) (fun _ => DB Xdrv kb c (ranked Xdrv (t + 64))).
  Proof.
    intros opn Xdrv kb c t Hop Hc Hkb Ht.
    pose proof (BUD_SA 0%N ltac:(lia)) as HB0.
    destruct (N.eq_dec opn 27) as [E|E].
    - 
      subst opn.
      pose proof (step_join (KS_SA 27%N) (dtD_step TGT 27%N) (fun _ => True) mutate_step
                    Xdrv kb c t Hc (proj2 (BUD_SA 27%N ltac:(lia))) Hkb Ht) as J.
      eapply MokLogicSA.dspecT_conseq; [exact J| |].
      + intros d s mo RNG A kk HB. split; [exact HB| exact I].
      + intros a d s mo RNG A kk HB. exact HB.
    - 
      assert (HE : (opn =? 27)%N = false) by (apply N.eqb_neq; exact E).
      pose proof (step_join (KS_SA opn) (ZSTEP opn) (fun d => (28 <= opn)%N -> FSZ d)
                    (library_step opn Hop E)
                    Xdrv kb c t Hc (proj2 (BUD_SA opn Hop)) Hkb Ht) as J.
      cbn [dtD_step OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS. rewrite HE.
      destruct (28 <=? opn)%N eqn:E28.
      + 
        eapply MokLogicSA.dspecT_bind; [exact (tget_T Xdrv kb (c + KSMAX_SA) (ranked Xdrv t))| intros t0]. cbv zeta.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX
                  <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys t0)) eqn:EF.
        * 
          eapply MokLogicSA.dspecT_conseq;
            [apply (VMP_weakT _ Xdrv kb (c + KSMAX_SA) c t (t + 64)); [| | lia| lia]| |].
          -- unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote.
             apply VMP_bind0; [eapply MokPrimSA.VMP_note; eassumption| intros u; apply VMP_ret0].
          -- unfold DslZlibDS.znote. intros h st. apply SysWfKeepD.KHSa_bind; [apply SysWfKeepD.KHSa_of, SysWfKeepD.KHS_note|intros; apply SysWfKeepD.KHSa_ret].
          -- intros d s mo RNG A kk (_ & HB). exact HB.
          -- intros a d s mo RNG A kk HB. exact HB.
        * 
          eapply MokLogicSA.dspecT_conseq; [exact J| |].
          -- intros d s mo RNG A kk (Et & HB). split; [exact HB|]. intros _. subst t0. apply Z.ltb_ge in EF. exact EF.
          -- intros a d s mo RNG A kk HB. exact HB.
      + 
        eapply MokLogicSA.dspecT_conseq; [exact J| |].
        * intros d s mo RNG A kk HB. split; [exact HB|]. intros H28. apply N.leb_gt in E28. lia.
        * intros a d s mo RNG A kk HB. exact HB.
  Qed.
  Lemma frame_iter_T : forall Xdrv kb c t, 0 <= c -> kb <= K_SEC -> t + 64 < 2 ^ 31 ->
    dspecT (DB Xdrv kb (c + KSMAX_SA) (ranked Xdrv t)) (frame_iterD psa_so set_so_psa TGT)
           (fun _ => DB Xdrv kb c (ranked Xdrv (t + 64))).
  Proof.
    intros Xdrv kb c t Hc Hkb Ht. pose proof (BUD_SA 0%N ltac:(lia)) as HB0. unfold frame_iterD.
    eapply MokLogicSA.dspecT_bind; [exact (keep _ VMP_frame_hdr FrameKeep.frame_header Xdrv kb (c + KSMAX_SA) _ (ranked_vm Xdrv t))| intros raw].
    eapply MokLogicSA.dspecT_bind; [apply VMP_modT; intros d; vmeq_tac| intros u].
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c (ranked Xdrv (t + 64))).
    - destruct (raw =? DSL_OP_VM).
      + apply VMP_weakT; [exact VMP_vop|apply FrameKeep.virtual_operation; intros; apply FrameKeep.serialize| lia| lia].
      + eapply MokLogicSA.dspecT_bind; [apply VMP_modT; intros d; vmeq_tac| intros u'].
        cbv zeta.
        eapply MokLogicSA.dspecT_bind; [apply step_T; [apply N.mod_lt; cbn; lia| exact Hc| exact Hkb| exact Ht]| intros r].
        exact (keep _ (VMP_account _ _) (FrameKeep.account _ _) Xdrv kb c _ (ranked_vm Xdrv (t + 64))).
    - intros u'. apply VMP_modT; intros d; vmeq_tac.
  Qed.
  Lemma run_frames_T : forall fuel Xdrv kb c t, 0 <= c -> kb <= K_SEC -> t + 64 * Z.of_nat fuel < 2 ^ 31 ->
    dspecT (DB Xdrv kb (c + KSMAX_SA * Z.of_nat fuel) (ranked Xdrv t)) (run_framesD psa_so set_so_psa TGT fuel)
           (fun _ => DB Xdrv kb c (ranked Xdrv (t + 64 * Z.of_nat fuel))).
  Proof.
    pose proof (BUD_SA 0%N ltac:(lia)) as HB0.
    induction fuel as [|f IH]; intros Xdrv kb c t Hc Hkb Ht; cbn [run_framesD].
    - eapply MokLogicSA.dspecT_bind; [exact (keep _ VMP_get0 (fun h st => SysWfKeepD.KHSa_get h st) Xdrv kb (c + KSMAX_SA * Z.of_nat 0) _ (ranked_vm Xdrv t))| intros d].
      destruct (loop_live d).
      + apply MokLogicSA.dspecT_unr. intros d' s mo RNG A k HB.
        exact (MokPrimSA.DB_acct NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ _ _ _ _ _ _ HB).
      + apply VMP_weakT; [apply VMP_ret0|intros h st; apply SysWfKeepD.KHSa_ret| nia| lia].
    - eapply MokLogicSA.dspecT_bind; [exact (keep _ VMP_get0 (fun h st => SysWfKeepD.KHSa_get h st) Xdrv kb (c + KSMAX_SA * Z.of_nat (S f)) _ (ranked_vm Xdrv t))| intros d].
      destruct (loop_live d).
      + eapply MokLogicSA.dspecT_bind.
        * eapply MokLogicSA.dspecT_conseq; [apply (frame_iter_T Xdrv kb (c + KSMAX_SA * Z.of_nat f) t); [nia| exact Hkb| lia]| |].
          -- intros d' s mo RNG A k HB. rewrite Nat2Z.inj_succ in HB.
             replace (c + KSMAX_SA * Z.succ (Z.of_nat f)) with (c + KSMAX_SA * Z.of_nat f + KSMAX_SA) in HB by ring. exact HB.
          -- intros a d' s mo RNG A k HB. exact HB.
        * intros u. eapply MokLogicSA.dspecT_conseq; [apply (IH Xdrv kb c (t + 64)); [exact Hc| exact Hkb| lia]| |].
          -- intros d' s mo RNG A k HB. exact HB.
          -- intros a d' s mo RNG A k HB. rewrite Nat2Z.inj_succ.
             replace (t + 64 * Z.succ (Z.of_nat f)) with (t + 64 + 64 * Z.of_nat f) by lia. exact HB.
      + apply VMP_weakT; [apply VMP_ret0|intros h st; apply SysWfKeepD.KHSa_ret| nia| lia].
  Qed.
End RunA.
