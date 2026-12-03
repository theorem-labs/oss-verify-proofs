(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDeflateAtAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader DeflateGz.
Import -(notations) DeflateApi2 GzHeader DeflateGz.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzDinvDef GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqDeflate2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA ShzHeapA StderrW0A GzCallAU GzCallInstSAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Segs6a Callee6a CalleeF6a DeflKitA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FakeOkA DeflBlkApiF6a TreesApiF6a DeflPremA FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobTabsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA ZdStmtA ZdDeflW4A ZdDeflNiA ZdDeflHkzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzAheapFakeApartA GzDeflCallSAU.
Import ListNotations.
Open Scope Z_scope.

About GzipDeflateAtAU.gz_deflate_stmtSAU.



Lemma asan_win_rwinA : forall m P n, 0 < n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6a.rwin m P n.
Proof.
  intros m P n Hn (Ha & Hl & RLO & RHI & M1 & M2 & H1 & H2 & HW).
  assert (B : 0 <= P /\ P + n + 8 <= 2 ^ 47).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Ha.
    change (2 ^ 47) with 140737488355328 in *. lia. }
  split; [exact Ha|].
  exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
  split; [Z.div_mod_to_equations; lia|].
  split; [Z.div_mod_to_equations; lia|].
  split; [split; Z.div_mod_to_equations; lia|].
  split; [split; change (2 ^ 47) with 140737488355328 in *; Z.div_mod_to_equations; lia|].
  split; [Z.div_mod_to_equations; lia|].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StderrW0A.shw_subN; [| | | exact HW];
    Z.div_mod_to_equations; lia.
Qed.

Section GzDeflCallPfA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  

  Lemma zs_slice_okA : forall L RNG st LBk m p A n pv,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LBk m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) LBk ->
    A <= pv -> pv + 112 <= A + n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m pv 112.
  Proof.
    intros L RNG st LBk m p A n pv H Hin H1 H2.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG st LBk m p A n H Hin)
      as (_ & Hrange & Hrng & _ & Hsh & _).
    destruct Hrange as (Hablk & _ & _ & H16).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ Hablk) as (_ & A0 & _ & A47).
    

    assert (LOC : 0 <= 0 /\ 0 + 48 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI).
    { split; [lia|]. vm_compute. discriminate. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_aheap_winA AI 0 LOC) as WIN.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_AHEAP_WIN in WIN.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA.
    intros P k HP1 HP2 Hk.
    destruct (WIN L RNG st LBk m (p, A, n) P k H Hin ltac:(cbn; lia) ltac:(cbn; lia) Hk) as (W1 & W2).
    split; [| split; [exact W1 | split; [| exact W2]]].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any;
        [exact Hsh | lia | lia | clear - H16; Z.div_mod_to_equations; lia | lia | lia | exact Hk].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact Hrng | lia | lia].
  Qed.

  

  Lemma lbk_ablkA : forall L RNG st LBk m,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LBk m ->
    forall b, In b LBk ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
         + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b).
  Proof.
    intros L RNG st LBk m H b Hb.
    destruct b as [[p|c] A n];
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
    - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG st LBk m p A n H Hb)
        as (_ & Hr & _).
      destruct Hr as (Hr & _). exact Hr.
    - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_zone AI L RNG st LBk m H) as (_ & Hz).
      destruct (Hz c A n Hb) as (Z1 & Z2 & _).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG st LBk m H)
        as (_ & _ & _ & _ & _ & _ & Y1 & Y2).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_fakez AI L RNG st LBk m H) as F.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.sclr in F.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
      lia.
  Qed.

   
  Lemma slice_full_factsA : forall RNG (m : word -> option byte) P n, 0 < n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m P n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6a.rwin m P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n.
  Proof.
    intros RNG m P n Hn S.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA in S.
    destruct (S P n ltac:(lia) ltac:(lia) Hn) as (_ & W & R & SR).
    split; [exact (asan_win_rwinA m P n Hn W)|].
    split; [exact SR | exact R].
  Qed.

  Hypothesis HKZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflHkzA.HKZ_stmtA AI.
  Hypothesis HNZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflHkzA.HNZ_stmtA AI.
  Hypothesis FAP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzAheapFakeApartA.GZA_AHEAP_FAKE_APART AI.

  Theorem gz_deflate_callA :
    GzipDeflateAtAU.gz_deflate_stmtSAU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP
      GlobTabsSAU.trees_tab_shzSAU GlobTabsSAU.ck_tabs_shz0SAU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcDeflStmtA.DEFL_STACK_A.
  Proof.
    unfold GzipDeflateAtAU.gz_deflate_stmtSAU.
    intros L RNG st LBk m BL FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv flush inp outp out_cap inb z ds junk
      Hrep Hdinv G0 Hblks Hzsb Hheap Hfrng Hfam Hfmod Hmem Hrt Hstk Hpage Hstkd Hsptop Hspal Hshz0 Hshw Htp Hra Hfc
      Htrees Hdcfg Hck Hpv Hpvlo Hstrm Hcur Hbytes Hinb256 Hinblen Hout Hocap Houtp
      Hinp1 Hinp0 Houtimg Hinp47 Hout47 Hinsp Houtsp Hinstrm Houtstrm Hinfake Houtfake Hslin Hslout Houtblk
      Hr1 Hr2 Hr3 Hr4 Hflush.
     
    destruct Hrep as [HA Hsrep].
    pose proof Hsrep as Hsrep0.
    destruct Hsrep0 as (dsq & _ & _ & _ & _ & _ & RDI).
     
    pose proof Hdinv as Hdinv0.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv in Hdinv0.
    destruct Hdinv0 as (DI0 & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
     
    destruct Hzsb as (p & A & n & Hin & HA1 & HA2).
    pose proof (zs_slice_okA L RNG st LBk m p A n pv Hheap Hin HA1 HA2) as Gsl.
    pose proof (lbk_ablkA L RNG st LBk m Hheap) as Gablk.
    assert (Gzb : exists b, In b LBk
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= pv
                  /\ pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b
                                 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b).
    { exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
      split; [exact Hin|]. split; [exact HA1 | exact HA2]. }
    assert (Gfk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FakeOkA.fake_okA L LBk (pv, 112)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FakeOkA.fake_okA. cbn [fst snd].
      destruct (FAP L RNG st LBk m p A n Hheap Hin) as [F|F]; [left; lia | right; left; lia]. }
     
    assert (Gblk : Forall (fun r => fst r + snd r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
                              \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
                                 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ <= fst r)
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflW4A.blk_rngsA BL ds)).
    { apply Forall_forall. intros r Hr.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflW4A.blk_rngsA in Hr.
      apply in_flat_map in Hr. destruct Hr as (b & Hb & Hr). cbv beta in Hr.
      revert Hr. destruct (BL b) as [blk|] eqn:EB; intros Hr; [|destruct Hr].
      destruct Hr as [Hr|Hr]; [|destruct Hr].
      subst r. cbn [fst snd].
      exact (FAP L RNG st LBk m (fst (fst blk)) (snd (fst blk)) (snd blk) Hheap (Hblks b blk Hb EB)). }
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdNoGuardU.rdi_window_bad_false ds z RDI) as Gwin.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdNoGuardU.rdi_deflate_bad_false
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds z (zlength inb) out_cap flush
                  RDI) as Gdbad.
     
    assert (Htp' : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A).
    { rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA_eq in Htp. exact Htp. }
     
    assert (Zin_of : inb <> [] -> 0 < zlength inb).
    { intros Hne. destruct inb as [|x l]; [congruence|]. unfold zlength. cbn [length]. lia. }
     
    assert (Dsplit : (inb <> [] /\ 0 < out_cap) \/ (inb = [] \/ out_cap = 0)).
    { destruct (Z.eq_dec out_cap 0) as [Eo|Eo]; [right; right; exact Eo|].
      destruct inb as [|x l]; [right; left; reflexivity|]. left. split; [discriminate | lia]. }
    destruct Dsplit as [(Hne & Zout) | Hscope].
    -  
      pose proof (Zin_of Hne) as Zin.
      destruct (slice_full_factsA RNG m inp (zlength inb) Zin (Hslin Zin)) as (WI1 & WI2 & WI3).
      destruct (slice_full_factsA RNG m outp out_cap Zout (Hslout Zout)) as (WO1 & WO2 & WO3).
      destruct (Hinp1 Hne) as (Pin1 & Pin2).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflHkzA.HKZ_stmtA,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflW4A.deflate_hkA1 in HKZ.
      pose proof (HKZ L RNG st LBk m BL HA FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    lo pv flush inp outp out_cap inb z ds junk) as K.
      specialize (K Hsrep G0 Hblks Gzb Hheap Gablk Hfrng Hfam Hfmod).
      specialize (K Hmem Hrt Hstk Hpage Hstkd Hsptop Hspal Hshz0 Hshw).
      specialize (K Htp' Hra Hfc Htrees Hdcfg Hck Hpv Hpvlo Hstrm).
      specialize (K Hcur Hbytes Hinb256 Hinblen Hout Hocap Pin1 Houtp Pin2 Houtimg).
      specialize (K (Hinp47 Hne) Hout47 (Hinsp Hne) Houtsp (Hinstrm Hne)).
      specialize (K (fun a Ha => conj (proj1 (Houtstrm a Ha)) (proj2 (Houtstrm a Ha) Hne))).
      specialize (K (Hinfake Hne) Houtfake Hslin Hslout).
      specialize (K WI1 WO1 WI2 WO2 WI3 WO3 Gsl (or_intror (Houtblk Zout)) Gblk Gfk).
      specialize (K Hr1 Hr2 Hr3 Hr4 Hflush Gwin).
       
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqDeflate2U.deflate_gm_m
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds (mkZCall inb out_cap z) flush
                 G0 N1 N2 N3 N4).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [exact K|].
      intros ms' Hp. cbv beta in Hp |- *.
      revert Hp.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflate_m ds (mkZCall inb out_cap z) flush)
        as [ds' zr].
      intros Hp. cbv beta iota in Hp |- *.
      destruct Hp as (t0' & t1' & t2' & a1 & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc'
                      & m' & junk' & E & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14
                      & C15 & C16 & C17 & C18 & C19 & C20 & C21).
      exists t0', t1', t2', a1, a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', junk'.
      split; [exact E|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|].
      split; [exact C6|]. split; [exact C7|]. split; [exact C8|]. split; [exact C9|]. split; [exact C10|].
      split; [exact C11|]. split; [exact C12|]. split; [exact C13|]. split; [exact C14|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA; exists HA; exact C15|].
      split; [exact C16|]. split; [exact C17|]. split; [exact C18|]. split; [exact C19|]. split; [exact C20|].
      exact C21.
    -  
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflHkzA.HNZ_stmtA,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflNiA.deflate_hkNiA in HNZ.
      assert (Hflush' : Z_NO_FLUSH <= flush <= Z_TREES).
      { unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in Hflush |- *. lia. }
      pose proof (HNZ L RNG st LBk m BL HA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_init []
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero FR fc
                    ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    lo pv flush inp outp out_cap inb z ds junk) as K.
      specialize (K Hscope Hsrep G0 eq_refl I (fun _ _ _ => I)).
      specialize (K (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.HDRP_of_DI ds DI0)).
      specialize (K (fun Hg => False_ind _ (Hg G0))).
      specialize (K (fun blk Hb => False_ind _ Hb) (fun blk Hb => False_ind _ Hb) ltac:(constructor)).
      specialize (K Hblks Gzb Hheap Gablk Hfrng Hfam Hfmod).
      specialize (K Hmem Hrt Hstk Hpage Hstkd Hsptop Hspal Hshz0 Hshw).
      specialize (K Htp' Hra Hfc Htrees Hdcfg Hck Hpv Hpvlo Hstrm).
      specialize (K Hcur Hbytes Hinb256 Hinblen Hout Hocap Hinp0 Houtp ltac:(lia)).
      specialize (K Hinp47 Hout47 Hinsp Houtsp Houtstrm Houtfake Hslin Hslout).
      specialize (K (fun Zo => slice_full_factsA RNG m outp out_cap Zo (Hslout Zo))).
      specialize (K (fun Hne => or_intror (conj (proj1 (Hinp1 Hne)) (conj (proj2 (Hinp1 Hne))
                       (conj (Hinstrm Hne) (conj (Hinfake Hne)
                          (slice_full_factsA RNG m inp (zlength inb) (Zin_of Hne) (Hslin (Zin_of Hne))))))))).
      specialize (K Gsl ltac:(destruct (Z.eq_dec out_cap 0) as [Eo|Eo]; [left; exact Eo | right; apply Houtblk; lia])).
      specialize (K Gblk Gfk Hr1 Hr2 Hr3 Hr4 Hflush' Gdbad).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [exact K|].
      intros ms' Hp. cbv beta in Hp |- *.
      revert Hp.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds (mkZCall inb out_cap z) flush)
        as [ds' zr].
      intros Hp. cbv beta iota in Hp |- *.
      destruct Hp as (t0' & t1' & t2' & a1 & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc'
                      & m' & junk' & E & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14
                      & C15 & C16 & C17 & C18 & C19 & C20 & C21 & C22).
      exists t0', t1', t2', a1, a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc', m', junk'.
      split; [exact E|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|].
      split; [exact C6|]. split; [exact C7|]. split; [exact C8|]. split; [exact C9|]. split; [exact C10|].
      split; [exact C11|]. split; [exact C12|]. split; [exact C13|]. split; [exact C14|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA; exists HA; exact C15|].
      split; [rewrite C16; exact G0|]. split; [exact C18|]. split; [exact C19|]. split; [exact C20|].
      split; [exact C21|].
      exact C22.
  Qed.
End GzDeflCallPfA.

About gz_deflate_callA.
Print Assumptions gz_deflate_callA.
