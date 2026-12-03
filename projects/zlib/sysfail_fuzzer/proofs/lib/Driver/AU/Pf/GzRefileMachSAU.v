(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA ImplA FrameOccA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU SchedRepSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA LibBlkMapA LibBlkMapKeepA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_minvA A_zallocA ArmKeepKitSAU ShzArithA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallSAU GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation BL := (list (N * (aptrA * Z))).

 

 
Lemma to_ablock_injA : forall k1 k2 : ablk3, to_ablock k1 = to_ablock k2 -> k1 = k2.
Proof.
  intros [[p1 A1] n1] [[p2 A2] n2] E. unfold to_ablock in E. cbn in E. injection E as E1 E2 E3. subst. reflexivity.
Qed.

 
Lemma hb_ids_armA : forall (L : list ablk3) (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map to_ablock L ++ FK)
  = map (fun k : ablk3 => fst (fst k)) L ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids FK.
Proof.
  intros L FK. induction L as [|k L IH]; [reflexivity|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids in *. cbn [map app flat_map]. rewrite IH. reflexivity.
Qed.

 
Lemma bmapA_eqA : forall (bl : BL) (LBL : list ablk3) b,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA bl LBL b.
Proof. reflexivity. Qed.
Lemma lremsA_eqA : forall (F : list N) (bl : BL) (LBL : list ablk3),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.lremsA F bl LBL.
Proof. reflexivity. Qed.

 
Lemma lookup_remove_neqA : forall (bl : BL) b x, x <> b ->
  ZHooksD.blk_lookup x (ZHooksD.blk_remove b bl) = ZHooksD.blk_lookup x bl.
Proof.
  induction bl as [|[b' e] bl IH]; intros b x NE; cbn; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NB].
  - destruct (N.eqb_spec b x) as [E|_]; [exfalso; exact (NE (eq_sym E))| reflexivity].
  - cbn. destruct (N.eqb_spec b' x) as [_|_]; [reflexivity| exact (IH b x NE)].
Qed.
Lemma lookup_bremsA : forall (F : list N) (bl : BL) x, ~ In x F ->
  ZHooksD.blk_lookup x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremsA F bl) = ZHooksD.blk_lookup x bl.
Proof.
  induction F as [|b F IH]; intros bl x Hx; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremsA]; [reflexivity|].
  rewrite IH by (intros H; apply Hx; right; exact H).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremA_remove. apply lookup_remove_neqA.
  intros E. apply Hx. left. symmetry. exact E.
Qed.

 
Lemma brems_keep_inA : forall (F : list N) (bl : BL) x, In x (map fst bl) -> ~ In x F ->
  In x (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremsA F bl)).
Proof.
  induction F as [|b F IH]; intros bl x Hin Hx; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremsA]; [exact Hin|].
  apply IH; [| intros H; apply Hx; right; exact H].
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremA_remove.
  destruct (in_dec N.eq_dec b (map fst bl)) as [Hb|Hb].
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_remove_perm b bl Hb) as P.
    pose proof (Permutation_in _ P Hin) as H1. destruct H1 as [E|H1]; [exfalso; apply Hx; left; exact E| exact H1].
  - rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.blk_remove_notinA b bl
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_lookup_notin b bl Hb)).
    exact Hin.
Qed.
Lemma brems_goneA : forall (F : list N) (bl : BL) x, List.NoDup (map fst bl) ->
  In x (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremsA F bl)) -> ~ In x F.
Proof.
  induction F as [|b F IH]; intros bl x ND H HF; [destruct HF|].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremsA] in H.
  destruct HF as [E|HF].
  - subst b.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_brems_in F x _ H) as H1.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremA_remove in H1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_remove_in x x bl H1) as H2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_remove_perm x bl H2) as P.
    pose proof (Permutation_NoDup P ND) as ND2. apply NoDup_cons_iff in ND2. destruct ND2 as [NI _]. exact (NI H1).
  - exact (IH (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremA b bl) x
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.NoDup_bremA b bl ND) H HF).
Qed.

 
Lemma lrems_bmapA : forall (F : list N) (bl : BL) (LBL : list ablk3) k,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.lbl_relA bl LBL -> List.NoDup (map fst bl) ->
  In k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.lremsA F bl LBL) ->
  exists x, ~ In x F /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA bl LBL x = Some k.
Proof.
  intros F bl LBL k HR ND Hk.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.lbl_relA_rems F bl LBL HR) as HRK.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.lbl_relA_length _ _ HRK) as LK.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_in_combine_r_ex
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremsA F bl)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.lremsA F bl LBL) k (eq_sym LK) Hk) as [[x e] Hxe].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_combine_rems_incl F bl LBL HR _ Hxe) as Hxe0.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_bmap_lookup_of_in bl LBL x e k HR ND Hxe0) as [Hbm _].
  exists x. split; [| exact Hbm].
  pose proof (in_combine_l _ _ _ _ Hxe) as Hx1. apply (in_map fst) in Hx1. cbn [fst] in Hx1.
  exact (brems_goneA F bl x ND Hx1).
Qed.

 
Lemma shadow_apart16A : forall A1 n1 A2 n2 a1 a2, A1 mod 16 = 0 -> A2 mod 16 = 0 -> (A1 + n1 <= A2 \/ A2 + n2 <= A1) ->
  A1 <= a1 < A1 + n1 -> A2 <= a2 < A2 + n2 -> shadow_of a1 <> shadow_of a2.
Proof.
  intros A1 n1 A2 n2 a1 a2 M1 M2 DJ R1 R2 E.
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div in E.
  assert (E' : a1 / 8 = a2 / 8) by lia. clear E. Z.div_mod_to_equations. lia.
Qed.



Lemma statics_offA : forall a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a ->
  (A_DSLC_LO <= a < A_DSLC_HI) /\ a < AddrAUS.img_hi /\ ~ (AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io + 32769)
  /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.xsA a.
Proof.
  assert (DH : (A_DSLC_HI <=? AddrAUS.img_hi) = true) by (vm_compute; reflexivity). apply Z.leb_le in DH.
  assert (K : forall lo n a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.dslcb lo n = true ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.offb lo n = true -> lo <= a < lo + n ->
              (A_DSLC_LO <= a < A_DSLC_HI) /\ a < AddrAUS.img_hi /\ ~ (AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io + 32769)
              /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.xsA a).
  { intros lo n a H1 H2 R.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.dslcb_ok _ _ a H1 R) as D0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.offb_ok _ _ a H2 R) as (NW & NS).
    split; [exact D0|]. split; [lia|]. split; [exact NW|]. exact NS. }
  intros a [[H|[H|[H|[H|[H|H]]]]]|H]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA in H.
  - apply (K AddrAUS.d_dsl_alloc_armed 1); [vm_compute; reflexivity| vm_compute; reflexivity| exact H].
  - apply (K AddrAUS.d_fa_ready 1); [vm_compute; reflexivity| vm_compute; reflexivity| exact H].
  - apply (K AddrAUS.d_sc_in 8); [vm_compute; reflexivity| vm_compute; reflexivity| exact H].
  - apply (K AddrAUS.d_sc_out 8); [vm_compute; reflexivity| vm_compute; reflexivity| exact H].
  - apply (K AddrAUS.d_sc_dict 8); [vm_compute; reflexivity| vm_compute; reflexivity| exact H].
  - apply (K AddrAUS.d_sc_win 8); [vm_compute; reflexivity| vm_compute; reflexivity| exact H].
  - apply (K AddrAUS.d_ihdr 48); [vm_compute; reflexivity| vm_compute; reflexivity| exact H].
Qed.

Section GzRefileMachA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable rt_cellsS : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
   
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

   
  #[local] Abbreviation GZPOSTA :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_call_postA rc psegsAUS
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI)
       (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_apresA rc AI)
       (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_repSAU zt zobj)
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_fpSAU rauxv_okA
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells
       (fun tp : word => bv_unsigned tp + (-164))
       (fun a : Z => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent <= a
                     < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent)
       rt_cellsS glob_shzSAU).

  

  Definition refile_mach_stmtA : Prop :=
    forall (F : actxA) (RNG RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d d' : DS) (s s' : PStateA)
           (m m' : mem) (c : vmc) (LA LBL LBL' : list ablk3) (errv : word) (X : Z -> Prop) (D : Z) (sp : word) (lo B : Z)
           (fc' : bv 32) (i : N) (g g' : GzStateS.gzst) (p n nw : Z),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
      GZPOSTA D sp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) (ac_L F) RNG (ac_lb F ++ LA) LBL
        (ac_fk F) X lo m s' d' m' LBL' fc' B RNG' ->
      (forall a, X a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gzfpA
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) p g a
                        \/ (AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io + nw)) ->
      0 <= nw <= 32769 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.blk_isA
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) (GzStateS.gz_self g) p 248 ->
      (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      Permutation (map fst (d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) ->
      List.NoDup (map fst (d_blocks d)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.lbl_relA (d_blocks d) LBL ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.gz_refile_facts d d' i g g' n ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA m m'
        (fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.with_shadowA
                    (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA (GzStateS.gz_blks g) (d_blocks d) LBL) x
                              \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3
                                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) x) a
                  \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a
                      \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a))
       
      /\ (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.with_shadowA
                      (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d') LBL')
                                  (GzStateS.gz_blks g') x) a ->
            ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.with_shadowA
                (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA (GzStateS.gz_blks g) (d_blocks d) LBL) x) a
            /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.with_shadowA
                   (fun x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.in_ablk3
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) x) a
            /\ ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA a
                  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA a)).

  Lemma refile_machA : refile_mach_stmtA.
  Proof.
    unfold refile_mach_stmtA.
    intros F RNG RNG' d d' s s' m m' c LA LBL LBL' errv X D sp lo B fc' i g g' p n nw MI POST XIN NW BIS SL HPG PERM ND LR RF.
    destruct MI as (V & REL & WF & CH & SC & HP & _).
    destruct POST as ((FPK & MEMI' & STK' & AUX' & HP' & LBR' & AP & SYSC' & ERR' & SCHED' & KL & RTC' & GSZ' & SHZ' & SHW')
                      & FC' & ND' & IDS').
    destruct RF as (Fl & nb & INC & DB & DH & PRM & NDB & FRESH).
    clear V REL CH SC FPK MEMI' STK' AUX' SYSC' ERR' SCHED' RTC' GSZ' SHZ' SHW' FC' ND' IDS' FRESH DH.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallSAU.gz_blocks_armA in AP, HP'.
     
    pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallSAU.sys_below_atopA rc) as (SYSB & ATPB & ATPR & ATPE).
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallSAU.errno_in_imgA as EIMG.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.img_layout_fA as (LY1 & LY2 & LY3 & LY4 & LY5).
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.statics_layout_fA
      as (SL1 & SL2 & SL3 & SL4 & SL5 & SL6 & SL7 & SL8 & SL9 & SL10).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (IM0 : (0 <=? AddrAUS.img_lo) && (AddrAUS.img_lo <=? AddrAUS.img_hi) = true) by (vm_compute; reflexivity).
    apply andb_true_iff in IM0. destruct IM0 as [IM1 IM2]. apply Z.leb_le in IM1, IM2.
    assert (ABK : forall lo0 hi0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk lo0 hi0 ->
                  (AddrAUS.img_hi <= lo0 /\ hi0 <= SHB) \/ (SHB + 2 ^ 44 <= lo0 /\ hi0 <= ATOP)).
    { intros lo0 hi0 [[H1 H2]|[H1 H2]].
      - left. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1. lia.
      - right. lia. }
    assert (OXS : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.xsA a -> a < AddrAUS.img_hi).
    { intros a [Q|[Q|Q]]; [lia| lia|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SchedRepSAU.sched_fpSAU in Q. lia. }
    assert (SHR : forall a', 0 <= a' < 2 ^ 47 -> SHB <= shadow_of a' < SHB + 2 ^ 44).
    { intros a' R. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
      pose proof (Z.div_pos a' 8 ltac:(lia) ltac:(lia)).
      assert (a' / 8 < 2 ^ 44) by (apply Z.div_lt_upper_bound; lia). lia. }
     
    assert (KPe : forall a, 0 <= a < 2 ^ 64 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI
                (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) (bv_unsigned sp) a ->
              ~ X a -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.xsA a ->
              m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)).
    { intros a Ha HC NX NS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_apresA in AP.
      apply AP; [exact Ha| exact HC|]. intros [Xa|Sa]; [exact (NX Xa)|]. apply NS.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xsysA in Sa. cbv beta in Sa.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP)
        in Sa by lia.
      rewrite ATPE in Sa. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzArmCallFsAU.xsA. exact Sa. }
     
    assert (BRh : forall b, In b (ac_lb F ++ LA ++ LBL) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ 1 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP).
    { intros b Hb. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP Hb). }
    assert (BRh' : forall b, In b (ac_lb F ++ LA ++ LBL') ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
              /\ 1 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP).
    { intros b Hb. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL' m' b HP' Hb). }
    assert (A16' : forall k, In k (ac_lb F ++ LA ++ LBL') -> ab3_addr k mod 16 = 0).
    { intros [[p0 A0] n0] Hk.
      assert (J : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p0) A0 n0)
                     (map to_ablock (ac_lb F ++ LA ++ LBL') ++ ac_fk F))
        by (apply in_or_app; left; exact (in_map to_ablock _ _ Hk)).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p0 A0 n0 HP' J)
        as (_ & (_ & _ & _ & A16) & _).
      unfold ab3_addr. cbn. exact A16. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as NDB0.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP') as NDB0'.
    assert (NDB2 : List.NoDup (map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))).
    { rewrite !map_app, <- !app_assoc. rewrite !map_app, <- !app_assoc in NDB0. exact NDB0. }
    assert (NDB2' : List.NoDup (map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL' ++ ac_fk F))).
    { rewrite !map_app, <- !app_assoc. rewrite !map_app, <- !app_assoc in NDB0'. exact NDB0'. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP) as HID.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP') as HID'.
    rewrite hb_ids_armA in HID, HID'.
    assert (NDP : List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL)).
    { pose proof (NoDup_app_remove_r _ _ HID) as H0. rewrite !map_app, app_assoc in H0. exact (NoDup_app_remove_l _ _ H0). }
    assert (NDP' : List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL')).
    { pose proof (NoDup_app_remove_r _ _ HID') as H0. rewrite !map_app, app_assoc in H0. exact (NoDup_app_remove_l _ _ H0). }
    assert (DJ : forall k1 k2 a, In k1 (ac_lb F ++ LA ++ LBL) -> In k2 (ac_lb F ++ LA ++ LBL) -> k1 <> k2 ->
                 ab3_addr k1 <= a < ab3_addr k1 + ab3_size k1 -> ab3_addr k2 <= a < ab3_addr k2 + ab3_size k2 -> False).
    { intros k1 k2 a I1 I2 NE R1 R2.
      assert (NE' : to_ablock k1 <> to_ablock k2) by (intros E; exact (NE (to_ablock_injA _ _ E))).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_disjoint AI _ _ _ F LA LBL m _ _ HP
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ I1)))
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ I2))) NE') as D0.
      destruct k1 as [[p1 A1] n1], k2 as [[p2 A2] n2]. unfold ab3_addr, ab3_size, to_ablock in D0, R1, R2.
      cbn in D0, R1, R2. lia. }
    assert (DJ' : forall k1 k2, In k1 (ac_lb F ++ LA ++ LBL') -> In k2 (ac_lb F ++ LA ++ LBL') -> k1 <> k2 ->
                  ab3_addr k1 + ab3_size k1 <= ab3_addr k2 \/ ab3_addr k2 + ab3_size k2 <= ab3_addr k1).
    { intros k1 k2 I1 I2 NE.
      assert (NE' : to_ablock k1 <> to_ablock k2) by (intros E; exact (NE (to_ablock_injA _ _ E))).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_disjoint AI _ _ _ F LA LBL' m' _ _ HP'
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ I1)))
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ I2))) NE') as D0.
      destruct k1 as [[p1 A1] n1], k2 as [[p2 A2] n2]. unfold ab3_addr, ab3_size, to_ablock in D0 |- *.
      cbn in D0 |- *. lia. }
    assert (INL : forall k, In k LBL -> In k (ac_lb F ++ LA ++ LBL))
      by (intros k Hk; apply in_or_app; right; apply in_or_app; right; exact Hk).
    assert (INL' : forall k, In k LBL' -> In k (ac_lb F ++ LA ++ LBL'))
      by (intros k Hk; apply in_or_app; right; apply in_or_app; right; exact Hk).
    assert (INA : forall k, In k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) -> In k (ac_lb F ++ LA)).
    { intros k Hk. apply in_or_app. right.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_scr_tailA LA) as E. rewrite E.
      apply in_or_app. left. exact Hk. }
    assert (INAL : forall L0 k, In k (ac_lb F ++ LA) -> In k (ac_lb F ++ LA ++ L0))
      by (intros L0 k Hk; rewrite app_assoc; apply in_or_app; left; exact Hk).
     
    assert (SELF : In (GzStateS.gz_self g) (GzStateS.gz_blks g))
      by (unfold GzStateS.gz_blks; apply in_or_app; left; left; reflexivity).
    assert (XG : forall a, X a ->
              (exists y kg, In y (GzStateS.gz_blks g) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL y = Some kg
                            /\ ab3_addr kg <= a < ab3_addr kg + ab3_size kg)
              \/ (AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io + nw)).
    { intros a Xa. destruct (XIN a Xa) as [Ga|Wa]; [left| right; exact Wa].
      destruct BIS as (k0 & K0 & A0 & S0).
      destruct Ga as [Ha|(b & kb & Hb & _ & Lb & Hr)].
      - exists (GzStateS.gz_self g), k0. split; [exact SELF|]. split; [exact K0|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size in A0, S0.
        unfold ab3_addr, ab3_size. lia.
      - exists b, kb. split; [exact Hb|]. split; [exact Lb|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size in Hr.
        unfold ab3_addr, ab3_size. lia. }
     
    assert (NXL : forall x k a, ~ In x (GzStateS.gz_blks g) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL x = Some k ->
                  ab3_addr k <= a < ab3_addr k + ab3_size k -> ~ X a).
    { intros x k a Hx Hk Ra Xa.
      pose proof (INL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA_In _ _ _ _ Hk)) as Ik.
      destruct (XG a Xa) as [(y & kg & Hy & Hkg & Rg)|Wa].
      - assert (NE : k <> kg).
        { intros <-. apply Hx.
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzFpKeepSAU.bmapA_inj _ _ x y k LR ND NDP Hk Hkg). exact Hy. }
        exact (DJ k kg a Ik (INL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA_In _ _ _ _ Hkg)) NE Ra Rg).
      - destruct (BRh k Ik) as (BK & _ & _). destruct (ABK _ _ BK) as [[L1 L2]|[L1 L2]]; lia. }
    assert (NXA : forall k a, In k (ac_lb F ++ LA) -> ab3_addr k <= a < ab3_addr k + ab3_size k -> ~ X a).
    { intros k a Hk Ra Xa. pose proof (INAL LBL k Hk) as Ik.
      destruct (XG a Xa) as [(y & kg & Hy & Hkg & Rg)|Wa].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA_In _ _ _ _ Hkg) as KgL.
        assert (NE : k <> kg).
        { intros <-. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.nodup_app_neq _ _ _ _ NDB2
                              (in_map to_ablock _ _ Hk) (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ KgL)))).
          reflexivity. }
        exact (DJ k kg a Ik (INL _ KgL) NE Ra Rg).
      - destruct (BRh k Ik) as (BK & _ & _). destruct (ABK _ _ BK) as [[L1 L2]|[L1 L2]]; lia. }
     
    assert (LRM : forall k a1, In k (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA (GzStateS.gz_blks g) (d_blocks d) LBL) ->
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr k <= a1
                  < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr k
                    + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size k ->
                  exists x, ~ In x (GzStateS.gz_blks g)
                            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL x = Some k
                            /\ In k LBL /\ In k LBL').
    { intros k a1 Hk RaL. rewrite lremsA_eqA in Hk.
      destruct (lrems_bmapA _ _ _ k LR ND Hk) as (x & Hx & Hm).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA_In _ _ _ _ Hm) as KinL.
      exists x. split; [exact Hx|]. split; [exact Hm|]. split; [exact KinL|].
      destruct (KL k KinL) as [K|K]; [exact K|]. exfalso.
      assert (Ra : ab3_addr k <= a1 < ab3_addr k + ab3_size k) by exact RaL.
      exact (NXL x k a1 Hx Hm Ra (K a1 RaL)). }
    split.
    -  
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA. intros a Ha Pa.
      destruct Pa as [[Pa|(a' & Pa' & Ea)]|Ps].
      +  
        assert (HB : exists k, In k (ac_lb F ++ LA ++ LBL) /\ ab3_addr k <= a < ab3_addr k + ab3_size k /\ ~ X a).
        { destruct Pa as [(k & Hk & RaL)|(k & Hk & RaL)].
          - destruct (LRM k a Hk RaL) as (x & Hx & Hm & KinL & _).
            assert (Ra : ab3_addr k <= a < ab3_addr k + ab3_size k) by exact RaL.
            exists k. split; [exact (INL _ KinL)|]. split; [exact Ra|]. exact (NXL x k a Hx Hm Ra).
          - assert (Ra : ab3_addr k <= a < ab3_addr k + ab3_size k) by exact RaL.
            pose proof (INA k Hk) as Hk'.
            exists k. split; [exact (INAL LBL k Hk')|]. split; [exact Ra|]. exact (NXA k a Hk' Ra). }
        destruct HB as (k & Ik & Ra & NX).
        apply KPe; [exact Ha| | exact NX| ].
        * right; right; left. exists (to_ablock k). split; [apply in_or_app; left; apply in_map; exact Ik|].
          destruct k as [[p0 A0] n0]. unfold ab3_addr, ab3_size in Ra. unfold to_ablock. cbn in Ra |- *. lia.
        * intros Q. pose proof (OXS a Q). destruct (BRh k Ik) as (BK & _ & _).
          destruct (ABK _ _ BK) as [[L1 L2]|[L1 L2]]; lia.
      +  
        assert (HB : exists k, In k (ac_lb F ++ LA ++ LBL) /\ In k (ac_lb F ++ LA ++ LBL')
                               /\ ab3_addr k <= a' < ab3_addr k + ab3_size k).
        { destruct Pa' as [(k & Hk & RaL)|(k & Hk & RaL)].
          - destruct (LRM k a' Hk RaL) as (x & Hx & Hm & KinL & KL').
            exists k. split; [exact (INL _ KinL)|]. split; [exact (INL' _ KL')|]. exact RaL.
          - pose proof (INA k Hk) as Hk'.
            exists k. split; [exact (INAL LBL k Hk')|]. split; [exact (INAL LBL' k Hk')|]. exact RaL. }
        destruct HB as ([[p0 A0] n0] & Ik & Ik' & Ra). subst a.
        unfold ab3_addr, ab3_size in Ra. cbn in Ra.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 n0 a'
                    HP (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Ik)))
                    HP' (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ Ik'))) Ra) as [E W].
        split; [exact E| intros _; exact W].
      +  
        destruct (statics_offA a Ps) as (DS0 & IH0 & NW0 & NS0).
        apply KPe; [exact Ha| | | exact NS0].
        * right; left. destruct ACI_DSLC as (iv & IN & L1 & L2). exists iv. split; [exact IN| lia].
        * intros Xa. destruct (XG a Xa) as [(y & kg & Hy & Hkg & Rg)|Wa].
          -- pose proof (INL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA_In _ _ _ _ Hkg)) as Ig.
             destruct (BRh kg Ig) as (BK & _ & _). destruct (ABK _ _ BK) as [[L1 L2]|[L1 L2]]; lia.
          -- apply NW0. lia.
    -  
      intros a Ha.
       
      assert (HLEN : (N.to_nat i < length (d_h d))%nat) by (rewrite (vw_h_len _ WF); lia).
      assert (BX : forall b x, In b (GzStateS.gz_blks g') -> In x (map fst (d_blocks d)) -> ~ In x (GzStateS.gz_blks g) ->
                   b <> x).
      { intros b x Hb Hx Hn E. subst b.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN (d_h d) i
                      {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |} HLEN) as P.
        rewrite HPG in P.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some (ZO_gz g))) with (GzStateS.gz_blks g) in P.
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks
                  (h_p {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |}))
          with (GzStateS.gz_blks g') in P.
        set (H6 := set_nthN i (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN i (d_h d) h_empty) |}) in *.
        pose proof (proj1 (Permutation_count_occ N.eq_dec _ _) P x) as C.
        pose proof (count_occ_app N.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks H6)
                      (GzStateS.gz_blks g) x) as A1.
        pose proof (count_occ_app N.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d))
                      (GzStateS.gz_blks g') x) as A2.
        assert (C1 : (count_occ N.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d)) x > 0)%nat)
          by (apply count_occ_In; exact (Permutation_in _ PERM Hx)).
        assert (C2 : (count_occ N.eq_dec (GzStateS.gz_blks g') x > 0)%nat) by (apply count_occ_In; exact Hb).
        assert (C3 : (count_occ N.eq_dec (GzStateS.gz_blks g) x = 0)%nat) by (apply count_occ_not_In; exact Hn).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.gz_refile_h in PRM. fold H6 in PRM.
        pose proof (Permutation_NoDup PRM NDB) as NDS.
        pose proof (proj1 (NoDup_count_occ N.eq_dec _) NDS x) as C4. lia. }
       
      assert (Gb : exists b blk, In b (GzStateS.gz_blks g')
                                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d') LBL' b = Some blk
                                 /\ ((ab3_addr blk <= a < ab3_addr blk + ab3_size blk)
                                     \/ (exists a', ab3_addr blk <= a' < ab3_addr blk + ab3_size blk /\ a = shadow_of a'))).
      { destruct Ha as [(b & blk & Hb & Lb & Hr)|(a' & (b & blk & Hb & Lb & Hr) & Ea)].
        - exists b, blk. split; [exact Hb|]. split; [rewrite <- bmapA_eqA; exact Lb|]. left. exact Hr.
        - exists b, blk. split; [exact Hb|]. split; [rewrite <- bmapA_eqA; exact Lb|]. right. exists a'.
          split; [exact Hr| exact Ea]. }
      destruct Gb as (b & blk & Hb & Lb & Hr).
      pose proof (INL' _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA_In _ _ _ _ Lb)) as IB.
      pose proof (BRh' blk IB) as (BKb & _ & TBb). pose proof (ABK _ _ BKb) as CB.
      assert (AF : (AddrAUS.img_hi <= a /\ (a < SHB \/ SHB + 2 ^ 44 <= a)) \/ (SHB <= a < SHB + 2 ^ 44)).
      { destruct Hr as [Hr|(a' & Hr & ->)]; [left; lia| right; apply SHR; lia]. }
       
      assert (SEP' : forall k1 k2 a1 a2, In k1 (ac_lb F ++ LA ++ LBL') -> In k2 (ac_lb F ++ LA ++ LBL') -> k1 <> k2 ->
                     ab3_addr k1 <= a1 < ab3_addr k1 + ab3_size k1 -> ab3_addr k2 <= a2 < ab3_addr k2 + ab3_size k2 ->
                     a1 <> a2 /\ shadow_of a1 <> shadow_of a2 /\ a1 <> shadow_of a2 /\ shadow_of a1 <> a2).
      { intros k1 k2 a1 a2 I1 I2 NE R1 R2.
        pose proof (BRh' k1 I1) as (B1 & _ & _). pose proof (BRh' k2 I2) as (B2 & _ & _).
        pose proof (ABK _ _ B1) as C1. pose proof (ABK _ _ B2) as C2.
        pose proof (DJ' k1 k2 I1 I2 NE) as DJk.
        assert (S1 : SHB <= shadow_of a1 < SHB + 2 ^ 44) by (apply SHR; lia).
        assert (S2 : SHB <= shadow_of a2 < SHB + 2 ^ 44) by (apply SHR; lia).
        split; [intros E; lia|]. split; [exact (shadow_apart16A _ _ _ _ a1 a2 (A16' k1 I1) (A16' k2 I2) DJk R1 R2)|].
        split; [intros E; lia| intros E; lia]. }
      assert (SEPb : forall k a1, In k (ac_lb F ++ LA ++ LBL') -> k <> blk -> ab3_addr k <= a1 < ab3_addr k + ab3_size k ->
                     a <> a1 /\ a <> shadow_of a1).
      { intros k a1 Ik NE R1. destruct Hr as [Hr|(a' & Hr & ->)].
        - destruct (SEP' k blk a1 a Ik IB NE R1 Hr) as (S1 & S2 & S3 & S4).
          split; [intros E; apply S1; symmetry; exact E| intros E; apply S4; symmetry; exact E].
        - destruct (SEP' k blk a1 a' Ik IB NE R1 Hr) as (S1 & S2 & S3 & S4).
          split; [intros E; apply S3; symmetry; exact E| intros E; apply S2; symmetry; exact E]. }
      split; [| split].
      +  
        intros [(k & Hk & RaL)|(a1 & (k & Hk & RaL) & Ea1)].
        * destruct (LRM k a Hk RaL) as (x & Hx & Hm & KinL & KL').
          assert (Ra : ab3_addr k <= a < ab3_addr k + ab3_size k) by exact RaL.
          assert (NE : k <> blk).
          { intros <-.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzFpKeepSAU.bmapA_key _ _ _ _ Hm) as XIN0.
            assert (XF : ~ In x Fl) by (intros H; exact (Hx (INC x H))).
            pose proof (brems_keep_inA Fl _ x XIN0 XF) as XR'.
            assert (NDB3 : List.NoDup (map fst nb ++ map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremsA Fl (d_blocks d))))
              by (rewrite <- map_app, <- DB; exact NDB).
            assert (XNB : ~ In x (map fst nb))
              by (intros H; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_nodup_app_disj _ _ x NDB3 H XR')).
            assert (LK : ZHooksD.blk_lookup x (d_blocks d') = ZHooksD.blk_lookup x (d_blocks d)).
            { rewrite DB, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_lookup_app_notin x nb _ XNB).
              apply lookup_bremsA. exact XF. }
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapKeepA.bmapA_keep _ _ _ _ x k LR LBR' NDP' Hm LK KL')
              as Hm'.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzFpKeepSAU.bmapA_inj _ _ x b k LBR' NDB NDP' Hm' Lb) as Exb.
            exact (BX b x Hb XIN0 Hx (eq_sym Exb)). }
          destruct (SEPb k a (INL' _ KL') NE Ra) as [S1 _]. exact (S1 eq_refl).
        * destruct (LRM k a1 Hk RaL) as (x & Hx & Hm & KinL & KL').
          assert (Ra : ab3_addr k <= a1 < ab3_addr k + ab3_size k) by exact RaL.
          assert (NE : k <> blk).
          { intros <-.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzFpKeepSAU.bmapA_key _ _ _ _ Hm) as XIN0.
            assert (XF : ~ In x Fl) by (intros H; exact (Hx (INC x H))).
            pose proof (brems_keep_inA Fl _ x XIN0 XF) as XR'.
            assert (NDB3 : List.NoDup (map fst nb ++ map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bremsA Fl (d_blocks d))))
              by (rewrite <- map_app, <- DB; exact NDB).
            assert (XNB : ~ In x (map fst nb))
              by (intros H; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_nodup_app_disj _ _ x NDB3 H XR')).
            assert (LK : ZHooksD.blk_lookup x (d_blocks d') = ZHooksD.blk_lookup x (d_blocks d)).
            { rewrite DB, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.rf_lookup_app_notin x nb _ XNB).
              apply lookup_bremsA. exact XF. }
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapKeepA.bmapA_keep _ _ _ _ x k LR LBR' NDP' Hm LK KL')
              as Hm'.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzFpKeepSAU.bmapA_inj _ _ x b k LBR' NDB NDP' Hm' Lb) as Exb.
            exact (BX b x Hb XIN0 Hx (eq_sym Exb)). }
          destruct (SEPb k a1 (INL' _ KL') NE Ra) as [_ S2]. exact (S2 Ea1).
      +  
        intros [(k & Hk & RaL)|(a1 & (k & Hk & RaL) & Ea1)].
        * pose proof (INA k Hk) as Hk'.
          assert (Ra : ab3_addr k <= a < ab3_addr k + ab3_size k) by exact RaL.
          assert (NE : k <> blk).
          { intros <-. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.nodup_app_neq _ _ _ _ NDB2'
                                (in_map to_ablock _ _ Hk')
                                (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA_In _ _ _ _ Lb))))).
            reflexivity. }
          destruct (SEPb k a (INAL LBL' k Hk') NE Ra) as [S1 _]. exact (S1 eq_refl).
        * pose proof (INA k Hk) as Hk'.
          assert (Ra : ab3_addr k <= a1 < ab3_addr k + ab3_size k) by exact RaL.
          assert (NE : k <> blk).
          { intros <-. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.nodup_app_neq _ _ _ _ NDB2'
                                (in_map to_ablock _ _ Hk')
                                (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA_In _ _ _ _ Lb))))).
            reflexivity. }
          destruct (SEPb k a1 (INAL LBL' k Hk') NE Ra) as [_ S2]. exact (S2 Ea1).
      +  
        intros Ps. destruct (statics_offA a Ps) as (_ & IH0 & _ & _).
        destruct AF as [(A1 & _)|(A1 & _)]; lia.
  Qed.
End GzRefileMachA.
