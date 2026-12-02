(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA GzStateBlkA GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FwPf3U FwPf6U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FwPf7.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

Section FwPf8U.
  Context {rc : runConstT}.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation whinvA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_whinvA psegsAUS).

  Hypothesis C_APRES : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_HEAP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis A_OFFX :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_IDEQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.

  Lemma gzf8_whandle_errA : forall (L : alayout) (RNG RNG' : footprint) (s s' : astateA) (m1 m2 : mem) (d d2 : DSA)
      (LB LBL LBL2 : list ablk3) (FK : list ablock) (sp : Z) (tp : word) (p : Z) (g : gzst),
    tp = Z_to_bv 64 RATPA -> 0 <= p -> p + 248 <= ATOP ->
    AHEAPS L RNG s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA LB LBL FK) m1 ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL ->
    gz_mode g = GZ_WRITE -> gz_have g = 0 ->
    repA m1 (Lof d LBL) p g -> GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL -> whinvA m1 (Lof d LBL) p g ->
    AHEAPS L RNG' s' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA LB LBL2 FK) m2 ->
    LibBlkMapA.lbl_relA (DState.d_blocks d2) LBL2 ->
    apresS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA LB LBL FK) sp
      (fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzOpenSAU.gz_error_xA (Lof d LBL) p g a
                \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a) m1 m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_lkeepA d d2 LBL LBL2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzOpenSAU.gz_error_lookup_keepA g d d2 ->
    repA m2 (Lof d2 LBL2) p (gz_error_m g Z_OK None None) ->
    GzStateBlkA.gz_in_heapA (Lof d2 LBL2) (gz_error_m g Z_OK None None) LBL2 ->
    gz_mode (gz_error_m g Z_OK None None) = GZ_WRITE /\ repA m2 (Lof d2 LBL2) p (gz_error_m g Z_OK None None)
    /\ gz_have (gz_error_m g Z_OK None None) = 0 /\ whinvA m2 (Lof d2 LBL2) p (gz_error_m g Z_OK None None)
    /\ GzStateBlkA.gz_in_heapA (Lof d2 LBL2) (gz_error_m g Z_OK None None) LBL2.
  Proof.
    intros L RNG RNG' s s' m1 m2 d d2 LB LBL LBL2 FK sp tp p g Etp P0 P1 AH1 R1 MW HV Hrep HIH HW AH2 R2 AP LKL LKU
      Hrep2 HIH2.
    destruct (GzErrorRun.gz_error_m_errmsg g Z_OK None None) as (e & mg & E & _ & _).
    assert (Em : gz_mode (gz_error_m g Z_OK None None) = gz_mode g) by (rewrite E; reflexivity).
    assert (Eh : gz_have (gz_error_m g Z_OK None None) = gz_have g) by (rewrite E; reflexivity).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap & _).
    pose proof HIH as (ND & _ & _).
    pose proof HIH2 as (_ & HIN2 & _).
    pose proof (@ATOP_hi rc) as AHI.
    destruct Hs as (kS & HkS & HaS & HnS).
    assert (INS : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.to_ablockS kS)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA LB LBL FK)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map.
      apply in_or_app. right. exact (LibBlkMapA.bmapA_In _ _ _ _ HkS). }
     
    assert (KEEP : forall a, p + 136 <= a < p + 144 ->
              m2 (Mem.wa a) = m1 (Mem.wa a)
              /\ (wview psegsAUS m1 (Mem.wa a) <> None -> wview psegsAUS m2 (Mem.wa a) <> None)).
    { intros a Ha.
      apply (FwPf3U.gzf3_heap_keepA AHEAPS apresS sched_fp errno_addrA sys_fpA RATPA aclientS C_APRES C_HEAP A_OFFX
               L RNG s _ m1 m2 sp tp _ kS a Etp AH1 INS AP); [lia | lia |].
      intros [Hx | [Hx | (b & Hb & (b0 & k & Hin & Lk & Hka))]]; [lia | lia |].
      destruct Hin as [-> | []].
      assert (HO : In b0 (GzStateBlkA.gz_ownedA g)).
      { unfold gz_msg_freed in Hb. destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate|].
        destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection Hb as <-.
        exact (GzStateP.in_owned_msg g bm sm EM). }
      destruct (Hap b0 k HO Lk); lia. }
     
    assert (LK : forall b s0 k, gz_in g = Some (b, s0) -> Lof d LBL b = Some k -> Lof d2 LBL2 b = Some k).
    { intros b s0 k Hi Hk.
      pose proof (FwPf6U.gzf6_bmap_lookupA _ _ _ _ Hk R1) as E1.
      assert (E2 : ZHooksD.blk_lookup b (DState.d_blocks d2) = Some (fst (fst k), LibBlkMapA.ab3_size k)).
      { apply LKU; [exact E1 |].
        intros Hf. unfold gz_msg_freed in Hf. destruct (gz_msg g) as [|bm sm] eqn:EM; [discriminate|].
        destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection Hf as Ef.
        exact (FwPf7.gzf7_in_not_msgA g b bm s0 sm ND Hi EM (eq_sym Ef)). }
      apply (FwPf6U.gzf6_bmap_keepA AHEAPS A_IDEQ L RNG' s' LB LBL LBL2 FK m2 _ _ b k AH2 R1 R2 Hk).
      - rewrite E2, E1. reflexivity.
      - exact (LKL b _ k E1 E2 Hk).
      - destruct (HIN2 b (FwPf7.gzf7_in_blks_errA g b s0 Z_OK None None Hi)) as (k' & Hk' & _).
        exists k'. exact Hk'. }
    split; [rewrite Em; exact MW |].
    split; [exact Hrep2 |].
    split; [rewrite Eh; exact HV |].
    split; [| exact HIH2].
    apply (FwPf3U.gzf3_whinv_errA m1 m2 (Lof d LBL) (Lof d2 LBL2) p g Z_OK None None HW LK).
    - intros a Ha HWv. exact (proj2 (KEEP a Ha) HWv).
    - intros a Ha. exact (proj1 (KEEP a Ha)).
  Qed.
End FwPf8U.
