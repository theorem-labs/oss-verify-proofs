(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA ASpPresSA A_minvA ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpCloseSA A_hsiteS A_hinsRawPendA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A27_minv SA_A27_fw_stmt SA_A27_cpy SA_A27_close.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section Cl27.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis FW27 : SA_A27_fw_stmt.FW27_stmt librep hp AI.

  

  Lemma minvo_step27A : forall F RNG (d d' : DS) st m m' (c c' : vmc) LA LBL errv W LOW,
    actx_siteA F -> MemInvAo librep hp AI F RNG d st m c LA LBL errv ->
    munch W m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) ->
    win_vs F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_sp F ->
    VAT psegsAS m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    (forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g) ->
    MemInvAo librep hp AI F RNG d' st m' c' LA LBL errv.
  Proof.
    intros F RNG d d' st m m' c c' LA LBL errv W LOW AOK MO MU WM MI' ST' HW HL1 HL2 V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN GZ.
    pose proof (SA_A27_minv.vlo_site27A F AOK) as VLO.
    pose proof AOK as (Q1 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RV & VIM
                       & VAB & AT).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & MREST).
    pose proof (ASpCloseSA.warmA_of_vsSA _ _ _ HW HL1) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : win_amem W) by (eapply win_vs_amem; [exact HW| exact RV| unfold HIGHMEM_LO; lia| lia]).
    assert (DJ : forall A n, A + n <= ac_lo F -> (A + n <= V_A F \/ V_A F + SA_V_SIZE <= A) -> disjoint_from W A n).
    { intros A n H1 H2. eapply disjoint_from_vs; [exact HW| exact H2| lia]. }
    assert (DJI : forall A n, A + n <= V_A F -> disjoint_from W A n).
    { intros A n H1. apply DJ; [unfold SA_V_SIZE in VLO; lia| left; exact H1]. }
    first [ (refine (minvo_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d' st st m m'
                      W [] c c' LA LBL errv MO AOK MU WM WA SI MI' ST' _ eq_refl _ _ V' REL' WF'
                      EAR EHV EA EH ET EB EP EC ES EN _ _ GZ)) ].
    all: first [ solve [ eapply stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI]; unfold V_A, SA_V_OFF in *; lia ]
               | solve [ unfold stk_shz0 in *; eapply shz0_munch_band; [exact SZ0| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia ]
               | solve [ eapply scratch_okA_munchD; [exact SCR| exact ET| exact MU| apply DJI; unfold V_A, SA_V_OFF in *; lia..|];
                         intros b Hb; assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb);
                         pose proof (V_apart_blk AI F 0 RNG st LA LBL m HP AOK b HbL) as VB;
                         pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA LBL m b HP HbL) as (_ & _ & BR);
                         apply DJ; lia ]
               | solve [ rewrite ET; eapply sys_cells_imgSA; [exact SYSC| exact MU|]; apply DJI; lia ]
               | solve [ eapply sbufs_cellsA_img; [exact SBUF| exact MU|]; apply DJI; lia ] ].
  Qed.

  

  Lemma lr_frame_stk27A : forall F LOW W (m m' : mem) (d : DS) ps (LA0 LBL : list ablk3) (p : aptrA) (A k : Z) RNG st,
    actx_siteA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st)
      (LBa F ((p, A, k) :: LA0) LBL) m ->
    win_vs F LOW W -> ac_lo F + 4096 <= LOW -> LOW <= ac_sp F ->
    munch W m m' -> wmono psegsAS m m' ->
    librep m d ps LA0 LBL -> arena_blocks_ofA d LA0 -> librep m' d ps LA0 LBL.
  Proof.
    intros F LOW W m m' d ps LA0 LBL p A k RNG st AOK HP HW HL1 HL2 MU WM LR ABO.
    pose proof (SA_A27_minv.vlo_site27A F AOK) as VLO.
    pose proof AOK as (Q1 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RV & VIM
                       & VAB & AT).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (ASpCloseSA.warmA_of_vsSA _ _ _ HW HL1) as WA.
    assert (SI : scr_ivsA ((p, A, k) :: LA0) []) by (intros iv []).
    assert (FBK : false = true -> In (ds_fkblkA 0) (ac_fk F) /\ 0 mod 32 = 0 /\ 0 <> ac_fr F)
      by (intros X; discriminate X).
    assert (DJ : forall a n, a + n <= ac_lo F -> (a + n <= V_A F \/ V_A F + SA_V_SIZE <= a) -> disjoint_from W a n).
    { intros a n H1 H2. eapply disjoint_from_vs; [exact HW| exact H2| lia]. }
    assert (BLK : forall b, In b (LA0 ++ LBL) ->
                    ab3_addr b + ab3_size b <= ATOP
                    /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + SA_V_SIZE <= ab3_addr b)).
    { intros b Hb.
      assert (HbL : In b (ac_lb F ++ ((p, A, k) :: LA0) ++ LBL)) by (apply in_or_app; right; cbn [app]; right; exact Hb).
      pose proof (V_apart_blk AI F 0 RNG st ((p, A, k) :: LA0) LBL m HP AOK b HbL) as VB.
      pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F ((p, A, k) :: LA0) LBL m b HP HbL) as (_ & _ & BR).
      split; [exact BR| exact VB]. }
    apply (LR_FRAME m m' d ps LA0 LBL LR); [| exact ABO].
    intros a Ha HAD. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia.
    destruct HAD as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
    - first [ solve [ destruct (BLK b ltac:(apply in_or_app; right; exact Hb)) as (B1 & B2);
                      apply (disjoint_outside W a 1 a); [apply DJ; lia| lia] ] ].
    - first [ solve [ destruct (BLK b ltac:(apply in_or_app; left; apply In_lib_arenaA; exact Hb)) as (B1 & B2);
                      apply (disjoint_outside W a 1 a); [apply DJ; lia| lia] ] ].
    - first [ solve [ destruct ACI_DSLC as (iv & IN & L & H);
                      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI;
                      apply (disjoint_outside W a 1 a); [apply DJ; unfold SA_V_SIZE in VLO; lia| lia] ] ].
    - first [ solve [
                assert (HB : exists b, In b (LA0 ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                  by (destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply in_or_app;
                      [right; exact Hb| left; apply In_lib_arenaA; exact Hb]);
                destruct HB as (b & Hb & Hr);
                destruct (BLK b Hb) as (B1 & B2);
                assert (HbL : In b (ac_lb F ++ ((p, A, k) :: LA0) ++ LBL)) by (apply in_or_app; right; cbn [app]; right; exact Hb);
                pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F ((p, A, k) :: LA0) LBL m b HP HbL) as (R1 & R2 & R3);
                assert (I0 : 0 <= AddrAS.img_hi) by (intro X; vm_compute in X; discriminate X);
                assert (I1 : 0 <= addr! OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH) by (intro X; vm_compute in X; discriminate X);
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1;
                eapply warmA_outside_shadow;
                first [ eassumption | (intros X; discriminate X) | lia ] ] ].
  Qed.

   
  Lemma close27A : forall F RNG (d d0 : DS) st (m m' : mem) (c : vmc) (LA0 LBL : list ablk3) errv
      (p : aptrA) (A k : Z) (W1 W2 : list (Z * Z)) LOW (copy' : list Z),
    actx_siteA F ->
    MemInvAo librep hp AI F RNG d st m c ((p, A, k) :: LA0) LBL errv ->
    librep m d0 (pws c) LA0 LBL ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (p, k) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d0 ->
    d_h d = d_h d0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d0 ->
    Forall (fun iv : Z * Z => A + 16 <= fst iv /\ fst iv <= snd iv /\ snd iv <= A + k) W1 ->
    win_vs F LOW W2 -> ac_lo F + 4096 <= LOW -> LOW <= ac_sp F ->
    munch (W1 ++ W2) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m -> mem_inv psegsAS m' ->
    stk psegsAS m' (ac_lo F) (ac_sp F) -> VAT psegsAS m' (V_A F) c ->
    (4 <= length LA0)%nat -> 16 + zlength copy' <= k ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at psegsAS m' (A + 16) (to_bytes copy') ->
    (forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j (pws c) 0 <> A + 16) ->
    MemInvAo (A_hinsRawPendA.keep_viewA librep copy' (A + 16)) hp AI F RNG d st m' c ((p, A, k) :: LA0) LBL errv.
  Proof.
    intros F RNG d d0 st m m' c LA0 LBL errv p A k W1 W2 LOW copy' AOK MO LR0 EA EH ET EB HW1 HW2 HL1 HL2 MU WM MI MI'
           ST' V' L4 LN BA SW.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW0 & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & MREST).
    destruct (SA_A27_cpy.munch_split27 psegsAS W1 W2 m m' MU WM MI MI') as (MU1 & MU2 & WM1 & WM2 & MIX).
    set (mX := SA_A27_cpy.msplit27 W1 m m') in *.
     
    destruct (FW27 F RNG d d0 st m mX c LA0 LBL errv p A k W1 MO AOK LR0 EA EH ET EB HW1 MU1 WM1 MIX) as (MOX & LRX).

    pose proof MOX as (_ & _ & _ & _ & _ & HPX & _).
     
    assert (MO' : MemInvAo librep hp AI F RNG d st m' c ((p, A, k) :: LA0) LBL errv).
    { first [ exact (minvo_step27A F RNG d d st mX m' c c ((p, A, k) :: LA0) LBL errv W2 LOW AOK MOX MU2 WM2 MI' ST' HW2 HL1 HL2
                       V' REL WF eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl GZB) ]. }
    assert (ABO0 : arena_blocks_ofA d0 LA0).
    { first [ solve [ pose proof (arena_chain_blocks_ofA _ _ _ _ CH) as X;
                      unfold arena_blocks_ofA in X |- *; rewrite EA in X; cbn [map fst] in X; injection X as E; exact E ] ]. }
    assert (LR' : librep m' d0 (pws c) LA0 LBL).
    { first [ exact (lr_frame_stk27A F LOW W2 mX m' d0 (pws c) LA0 LBL p A k RNG st AOK HPX HW2 HL1 HL2 MU2 WM2 LRX ABO0) ]. }
    pose proof MO' as (_ & _ & _ & _ & _ & HP' & _).

     
    first [ (apply (SA_A27_close.minvo_view27A hp AI librep); [exact MO'|])
          | (eapply SA_A27_close.minvo_view27A; [exact MO'|]) ].
    first [ solve [ eapply (SA_A27_close.keep_view27A librep AI ACI_DSLC);
                    [exact EA| exact EH| exact ET| exact EB| exact LR'| exact L4| exact LN| exact BA| exact HP'| exact SW] ]
          | solve [ eapply SA_A27_close.keep_view27A;
                    [exact ACI_DSLC| exact EA| exact EH| exact ET| exact EB| exact LR'| exact L4| exact LN| exact BA| exact HP'| exact SW] ] ].
  Qed.
End Cl27.
