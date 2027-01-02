(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation ablk3 := (aptrA*Z*Z)%type.
Lemma spine_strs_below_ihdrA :
  Forall (fun p : Z * list Z => fst p + zlength (snd p) + 1 <= AddrAUS.d_ihdr)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.A_SPINE_STRS.
Proof.
  apply Forall_forall. intros p Hp.
  assert (E : forallb (fun p : Z * list Z => fst p + zlength (snd p) + 1 <=? AddrAUS.d_ihdr)
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.A_SPINE_STRS = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in E. apply Z.leb_le. exact (E p Hp).
Qed.
Section MinvI.
  Context {rc : runConstT}.
  Lemma minvo_ihdrA : forall F RNG (d : DS) s m m' c LA LBL errv id,
    actx_siteA F -> MemInvAo LR HP AI F RNG d s m c LA LBL errv ->
    munch [(AddrAUS.d_ihdr, AddrAUS.d_ihdr + 48)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    LR m' (sd_t d (zt_set_ihdr (d_t d) id)) (pws c) LA LBL ->
    MemInvAo LR HP AI F RNG (sd_t d (zt_set_ihdr (d_t d) id)) s m' c LA LBL errv
    /\ presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv id AOK MO MU WM MI' LR'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr) & ERRV & SYS & SBUF & GZ).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (W := [(AddrAUS.d_ihdr, AddrAUS.d_ihdr + 48)]) in MU.
    assert (DJ : forall A n, A + n <= AddrAUS.d_ihdr \/ AddrAUS.d_ihdr + 48 <= A -> disjoint_from W A n).
    { intros A n H. unfold W. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HB : forall b, In b (ac_lb F ++ LA ++ LBL) -> AddrAUS.d_ihdr + 48 <= ab3_addr b).
    { intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & _ & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in R1. lia. }
    assert (VB : AddrAUS.d_ihdr + 48 <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKk.
      unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *. lia. }
    assert (SHV : forall x, 0 <= x -> AddrAUS.d_ihdr + 48 <= shadow_of x).
    { intros x X. rewrite shadow_of_div. unfold SHB. pose proof (Z.div_pos x 8 X ltac:(lia)). lia. }
    split.
    { split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. apply DJ. right. exact VB. }
      split; [exact REL|]. split; [destruct WF; constructor; assumption|].
      split.
      { assert (ACH : forall head ar LA', (forall b, In b LA' -> In b (ac_lb F ++ LA ++ LBL)) ->
                  arena_chain psegsAUS m head ar LA' -> arena_chain psegsAUS m' head ar LA').
        { intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head LA' SUB0 CH0;
            destruct LA' as [|[[b' A] sz] LA']; cbn in CH0 |- *; try exact CH0.
          destruct CH0 as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
          exists next. split.
          - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. apply DJ. right.
            pose proof (HB _ (SUB0 _ (or_introl eq_refl))) as X. unfold ab3_addr in X. cbn in X. lia.
          - apply IH; [| exact CH']. intros b0 Hb0. apply SUB0. right. exact Hb0. }
        apply ACH; [| exact CH]. intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb. }
      split.
      { assert (SCR' : scratch_okA m' d LA).
        { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.scratch_okA_munchA W m m' d d LA); [exact SCR| reflexivity| exact MU| exact WM| | | | |];
            try (apply DJ; lia).
          intros b Hb. apply DJ. right. apply HB. apply in_or_app; right; apply in_or_app; left; exact Hb. }
        exact SCR'. }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
        constructor; [| constructor]. cbn [fst snd].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range.
        left. right. left. assert (cover:exists iv,In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv) by OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell. destruct cover as (iv & I1 & I2 & I3). exists iv. split; [exact I1|].
        unfold A_DSLC_LO, A_DSLC_HI in *. lia. }
      split; [exact LR'|].
      split.
      { assert (AEF' : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d).
        { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
          split; [| split; [| split]].
          - eapply rw_cells_transport; [exact A1| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia].
          - eapply rw_cells_transport; [exact A2| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia].
          - eapply rw_cells_transport; [exact A3| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia].
          - exists rest. split; [exact LRr|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia]. }
        exact AEF'. }
      split. { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| |]; apply DJ; lia. }
      assert (BUF : AddrAUS.d_ihdr + 48 <= ab3_addr (ac_buf F)) by (apply HB; apply in_or_app; left; exact INB).
      split. { eapply bytes_at_transport; [exact PAY| exact MU|]. apply DJ. right. unfold zlength in *. lia. }
      split. { eapply bytes_at_transport; [exact CFG| exact MU|]. apply DJ. right. unfold zlength in *. lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { unfold RERRNO_A in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia]. }
      split. { destruct SPC as [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *.
               split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia]). }
      split; [exact MI'|].
      split. { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. apply DJ. right. unfold HIGHMEM_LO in *. lia. }
      split.
      { destruct AUX as (av & axvs & axr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, axvs, axr, rnd. split; [| split; [| split]].
        - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia].
        - eapply bytes_at_transport; [exact B1| exact MU| apply DJ; right; unfold HIGHMEM_LO in *; lia].
        - eapply bytes_at_transport; [exact B2| exact MU| apply DJ; right; unfold HIGHMEM_LO in *; lia].
        - repeat (split; [assumption|]). exact XS. }
      split.
      { revert RTC.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_asan_mem,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT,
          shbase_ok, uar_on, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR, A_UAR.
        intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
        split; [split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; first [left;vm_compute;reflexivity|right;vm_compute;reflexivity|cbn;lia]])|].
        split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; first [left;vm_compute;reflexivity|right;vm_compute;reflexivity|cbn;lia]]|].
        split; [eapply rw_cells_transport; [exact U2| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; first [left;vm_compute;reflexivity|right;vm_compute;reflexivity|cbn;lia]]|].
        split; [split; [| split; [| split]]; (eapply cell_munchA; [exact MU| apply DJ; first [left;vm_compute;reflexivity|right;vm_compute;reflexivity|cbn;lia]| lia| cbn; lia| eassumption])|].
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; first [left;vm_compute;reflexivity|right;vm_compute;reflexivity|cbn;lia]]). }
      split. { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. apply DJ. right.
               apply SHV. unfold HIGHMEM_LO in *. lia. }
      split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
      split. { unfold shz0 in *. eapply u8ro_transport; [exact SHZV| exact MU|]. apply DJ. right. apply SHV. lia. }
      split.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.gs_frame_AI_SA m m' GLOB). intros a (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI.
        split; [| intros X; apply WM; exact X]. apply MU.
        assert (SA : AddrAUS.d_ihdr + 48 <= shadow_of a) by (apply SHV; lia).
        assert (SB : shadow_of a < 2^64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
        rewrite Mem.wa_unsigned by lia. unfold W. cbn [outside]. split; [lia| exact I]. }
      split; [eapply vhull_okA_mono; [exact VH| exact WM| exact (fun _ _ x=>x)]|].
      split; [split; [| exact PENr]|].
      { revert PENm. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m.
        intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
        split; [| split; [| split]].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe. repeat split; apply DJ; lia.
        - exists can.
          split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
            cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard];
            apply DJ; lia.
        - split; [| exact LT].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
          let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
          in change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
            with v.
          let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
          in change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
            with v.
          apply DJ. lia.
        - apply Forall_forall. intros [a str] Hin.
          pose proof (proj1 (Forall_forall _ _) STRS _ Hin) as (B & FB & A1 & A2 & U & AW).
          pose proof (proj1 (Forall_forall _ _) spine_strs_below_ihdrA _ Hin) as SB. cbn [fst snd] in *.
          split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
          + eapply bytes_at_transport; [exact B| exact MU|].
            rewrite length_app. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_map.
            cbn [length]. unfold zlength in *. apply DJ. left. lia.
          + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
            rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
            apply DJ. right. unfold zlength in *. Z.div_mod_to_equations. lia.
          + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SWr). split; [exact AR|]. split; [exact AN|].
            exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SWr| exact WM]. }
      split;[exact ERRV|]. split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sys_cells_munchSAU;[exact SYS|exact MU|apply DJ;vm_compute;intuition congruence]|].
      split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sbufs_cellsA_munch;[exact SBUF|exact MU|apply DJ;lia|apply DJ;lia|apply DJ;lia|apply DJ;lia]|exact GZ]. }
    intros a Ra Hc. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
    unfold W. cbn [outside]. split; [| exact I]. intros Hih.
    destruct Hc as [(Hs & _)|[(b & Hb & Rb)|[(b & Hb & Rb & _)|[(Hr & NL)|(a' & Ha' & _ & ->)]]]].
    - clear - Hs Hih ALS ALO AL. unfold ARM_STACK_A in *. lia.
    - pose proof (HB b ltac:(apply in_or_app; left; exact Hb)). lia.
    - pose proof (FKA _ Hb) as FKk.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKk. lia.
    - apply NL. left. unfold A_DSLC_LO, A_DSLC_HI. lia.
    - assert (A0 : 0 <= a').
      { destruct Ha' as [X|(b & Hb & Rb)]; [clear - X ALS ALO AL; unfold ARM_STACK_A in *; lia|].
        pose proof (FKA _ Hb) as FKk.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKk. lia. }
      pose proof (SHV a' A0). lia.
  Qed.
End MinvI.
