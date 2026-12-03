(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzWriteRun LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a CalleeIF6a.
Import ListNotations.
Open Scope Z_scope.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU GzDpostSeqAU GzWriteDSAU GzVprintfSAU GzPrintfSwAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA FrameOccA Segs6a.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
Local Notation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
Local Notation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Local Notation shadow_of := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
Local Notation stk_shz0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0.
Local Notation stk_shw := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.stk_shw.
Local Notation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
Local Notation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
Local Notation nshz := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz.
Local Notation shbase_ok := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok.
Local Notation shz := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz.
Local Notation in_block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block.
Local Notation in_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake.
Local Notation lb_remove := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.lb_remove.
Local Notation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
Local Notation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
Local Notation zapart := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart.
Local Notation amem_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng.
Local Notation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
 
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AHeapP AInstance AFake_arep AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzPrintfFkAU.

Section FkwrAheapSA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Lemma gzv_aheap_fkwr_SA : GzPrintfFkAU.GZA_AHEAP_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AInstanceFSAU.AI_SA).
  Proof.
    unfold GzPrintfFkAU.GZA_AHEAP_FKWR. intros L RNG s LBs m m' lo sp W H LA S47 MU WM WR.
    pose proof H as (_ & _ & _ & HFK).
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AInstanceFSAU.AI_SA L RNG s LBs m m' W H MU WM _).
    unfold GzPrintfFkAU.gz_fkl_okA in WR. unfold GzCallAU.GZA_PAGE in LA.
    eapply Forall_impl; [|exact WR]. intros [l h] OK. cbn [fst snd] in OK |- *.
    destruct OK as [[O1 O2] | (c & F & N & Hin & [[O1 O2] | [O1 O2]])].
    - left. left. lia.
    - left. right. right. exists c, F, N. split; [exact Hin| lia].
    - right. right. right. right. exists c, F, N. split; [exact Hin|].
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_lb L LBs m c F N HFK Hin) as (Hc & HN & HNp & HF64 & _).
      assert (N8 : N = 8 * (8 * 2 ^ c)).
      { rewrite HN. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. rewrite Z.pow_add_r by lia. change (2 ^ 6) with 64. lia. }
      rewrite !GzCallInstSAU.gzc_shadow_of_shad in O1, O2.
      unfold AsanEmbed.shad in O1, O2. rewrite !Z.shiftr_div_pow2 in O1, O2 by lia. change (2 ^ 3) with 8 in O1, O2.
      rewrite N8 in O2 |- *. Z.div_mod_to_equations. lia.
  Qed.
End FkwrAheapSA.

Section FkFlagSA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  #[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.

   
  Lemma gzv_fake_flag_SA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a.
    intros L RNG s LBs m c F N H Hin.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_E in H.
    pose proof H as (_ & ARNG & _ & HFK).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_lb L LBs m c F N HFK Hin) as (Hc & Hn & Npos & F64 & FLO & FHI & FK & FC & pos & Hp & HF & EF & FR).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_flag L LBs m c F N HFK Hin) as FLG.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AHI_fake_geo L RNG s LBs m H) as (G1 & G2 & G3 & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4).
    destruct ARNG as (_ & _ & _ & _ & _ & _ & RF & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *.
    split; [exact FLG|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact RF| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_sub; [exact G2| lia| lia]|].
    split; [lia|].
    split.
    - intros b Hb. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AHI_blk_fake L RNG s LBs m b H Hb). lia.
    - split.
      + intros (iv & Hiv & IR). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_of_CI_OK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AHI_free iv Hiv) as (I0 & I3).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in I3. lia.
      + split; [lia|]. split; lia.
  Qed.

   
  Lemma gzv_fflag_SA : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (c F N : Z),
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA) L RNG s LBs m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F N) LBs ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)]
    /\ rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F) 1
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP
    /\ (forall b, In b LBs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                              \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 4096 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 36864 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 36864 <= F
    /\ F + N <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
  Proof.
    intros L RNG s LBs m c F N H Hin.
    destruct (gzv_fake_flag_SA L RNG s LBs m c F N H Hin) as (X1 & X2 & X3 & X4 & X5 & _ & X7).
    exact (conj X1 (conj X2 (conj X3 (conj X4 (conj X5 X7))))).
  Qed.

   
  Lemma gzv_frel_SA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a.
    intros L RNG st LB m m' c F HA AG MP F0.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_E in HA |- *.
    pose proof HA as (_ & _ & _ & HFK).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_lb L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c) :: LB) m c F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c) HFK (or_introl eq_refl))
      as (Hc & Hn & Npos & F64 & FLO & FHI & FK & FC & pos & Hp & HF & EF & FR).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AHI_fake_geo L RNG st _ m HA) as (G1 & G2 & G3 & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ G2) as (GL1 & GL2 & GL3 & GL4).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ FK) as (FL1 & FL2 & FL3 & FL4).
    assert (FS8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c = 8 * (8 * 2 ^ c)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize. rewrite Z.pow_add_r by lia. change (2 ^ 6) with 64. lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
     
    assert (SWA : forall z, shadow_of F <= z < shadow_of F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c / 8 -> ~ (al_fake L <= z < al_fake L + 11571200)).
    { intros z Hz HZ.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.shad_in_band F ltac:(lia)) as S1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.shad_in_band (F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c - 8) ltac:(lia)) as S2.
      refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_clear_band _ _ z G2 _ HZ).
      rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_shadow_of_shad in Hz.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad in S1, S2, Hz. rewrite !Z.shiftr_div_pow2 in S1, S2, Hz by lia.
      change (2 ^ 3) with 8 in S1, S2, Hz. Z.div_mod_to_equations. lia. }
     
    assert (AH1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AHeapP.AHEAP_P OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstance.AHI L RNG st LB (write_to_mem m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)) [Z_to_bv 8 0])).
    { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstance.AHI_eq. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_arep.fake_release_P. all: first [exact HA | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstance.AH_laws]. }
    assert (M1F : (write_to_mem m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)) [Z_to_bv 8 0]) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)) = Some (Z_to_bv 8 0)).
    { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.write_to_mem_spec by first [lia | change (Z.of_nat (length [Z_to_bv 8 0])) with 1; lia].
      change (Z.of_nat (length [Z_to_bv 8 0])) with 1.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia. rewrite Z.leb_refl, Z.sub_diag.
      replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1) with true by (symmetry; apply Z.ltb_lt; lia).
      reflexivity. }
     
    assert (MW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(F, F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c); (shadow_of F, shadow_of F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c / 8); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1)] m (write_to_mem m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)) [Z_to_bv 8 0])).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_write; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl | lia | change (Z.of_nat (length [Z_to_bv 8 0])) with 1; lia |].
      change (Z.of_nat (length [Z_to_bv 8 0])) with 1.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.inside]. right. right. left. lia. }
    assert (MU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(F, F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c); (shadow_of F, shadow_of F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c / 8); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1)] (write_to_mem m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)) [Z_to_bv 8 0]) m').
    { intros x Hx. rewrite (MW x Hx). apply AG.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hx. destruct Hx as (O1 & O2 & O3 & _).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges]. intros [I | [I | [I | []]]]; lia. }
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AHI_frame_sh L RNG st LB (write_to_mem m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)) [Z_to_bv 8 0]) m' [(F, F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c); (shadow_of F, shadow_of F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c / 8); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1)] AH1 MU _ _ _ _).
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.wmono_grow. intros x Hx. revert Hx.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.write_to_mem_spec by first [lia | change (Z.of_nat (length [Z_to_bv 8 0])) with 1; lia].
      change (Z.of_nat (length [Z_to_bv 8 0])) with 1.
      destruct (Z.leb_spec0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F) (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F + 1)); cbn [andb]; intro Hx.
      + assert (Ex : x = Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)).
        { apply bv_eq. change (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)).
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia. lia. }
        rewrite Ex, F0. discriminate.
      + exact (MP x Hx).
      + exact (MP x Hx).
      + exact (MP x Hx).
    - apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]];
        right; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.fscr_iv; cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
      + left. lia.
      + right. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_shadow_of_shad. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + left. lia.
    - intros a Ha. apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [lia|]. split; [intro HS; apply (SWA a HS); lia|]. split; [lia| exact I].
    - intros c' pos' Hc' Hp'.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_flag_range L c' pos' Hc' Hp') as FR'.
      destruct (Z.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_flag L c' pos') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L c F)) as [E | E].
      + rewrite E, M1F. exact F0.
      + apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [lia|]. split; [intro HS; apply (SWA _ HS); lia|]. split; [lia| exact I].
  Qed.
End FkFlagSA.
