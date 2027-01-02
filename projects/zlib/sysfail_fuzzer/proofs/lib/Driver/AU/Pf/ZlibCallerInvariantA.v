(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA ShadowWrA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU LibRepFullA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFake_iface AFpZone Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA KillKitSA A_zallocA AFpZoneSAU KillKeepSA RelroCellsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ZlibCallerBytesA GlobalShadowAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_post_hook ::= Z.to_euclidean_division_equations.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation FKBa c p := (ABase.mkABlock (ABase.ABFake c) p (AFake_iface.fk_fsize c)).
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Bytes := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ZlibCallerBytesA.
Module Cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.
Module Cov := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation CI := (Alloc.aci AI).
#[local] Abbreviation segs := psegsAUS.
Local Ltac coverage := rewrite AInstanceFSAU.AI_SA_aci; apply Cov.covb_ok; vm_compute; reflexivity.
Local Ltac range_cell := rewrite AInstanceFSAU.AI_SA_aci; eapply Cov.covb_in_ranges; [eassumption|vm_compute;reflexivity].
Section Restore.
  Context {rc : runConstT}.
  Lemma stdout_shadow (m m' : mem) :
    (forall x, Block.in_ranges CI x -> Bytes.kept m m' (shadow_of x)) ->
    forall x, AsanEmbed.shad (Stdio_kit.r_rlo Stdio_kit.RBstdout) <= x < AsanEmbed.shad (Stdio_kit.r_rhi Stdio_kit.RBstdout) ->
      Bytes.kept m m' x.
  Proof.
    intros known x bound. set (a := 8*(x-SHB)).
    assert (inside : Stdio_kit.r_rlo Stdio_kit.RBstdout <= a < Stdio_kit.r_rhi Stdio_kit.RBstdout).
    { unfold a, SHB.
      match type of bound with ?l <= _ < ?h => let lo := eval vm_compute in l in let hi := eval vm_compute in h in change (lo <= x < hi) in bound end.
      match goal with |- ?l <= _ < ?h => let lo := eval vm_compute in l in let hi := eval vm_compute in h in change (lo <= 8*(x-2147450880) < hi) end. lia. }
    replace x with (shadow_of a) by (unfold a;rewrite shadow_of_div;replace (8*(x-SHB)) with ((x-SHB)*8) by ring; rewrite Z.div_mul by lia;lia).
    apply known. range_cell.
  Qed.
  Lemma opened_with_blocks (F : actxA) R R' (d d' : DS) s s' m m' c LA LBL LBL' er er' (sp : Z) :
    actx_siteA F -> MemInvAo LR HP AI F R d s m c LA LBL er ->
    ac_lo F <= sp -> sp <= ac_sp F -> AFpZone.fpk (ac_L F) R R' ->
    (forall x, sp <= x < 2^47 -> Bytes.kept m m' x) ->
    (forall x, Block.in_ranges CI x -> ~ A_hookStmt.hook_XA x -> ~ (RERRNO_A<=x<RERRNO_A+4) -> Bytes.kept m m' x) ->
    (forall a, ATOP<=a<2^47 \/ Block.in_ranges CI a \/ Block.in_fake (LBa F LA LBL) a -> Bytes.kept m m' (shadow_of a)) ->
    (forall x, V_A F <= x < V_A F+SAU_V_SIZE -> Bytes.kept m m' x) ->
    (forall x, ab3_addr (ac_buf F)<=x<ab3_addr (ac_buf F)+ab3_size (ac_buf F) -> Bytes.kept m m' x) ->
    (forall b x, In b LA -> 16<=ab3_size b -> ab3_addr b<=x<ab3_addr b+16 -> Bytes.kept m m' x) ->
    Alloc.AHEAP AI (ac_L F) R' (psa_m s') (LBa F LA LBL') m' -> psa_so s' = psa_so s ->
    aef_cells segs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv segs m' -> RtCellsA.rt_cellsA m' -> stk segs m' (ac_lo F) sp ->
    vm_rel HP (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    (forall i g, (i < 16)%N -> DslState.h_p (DslBytes.nthN i (d_h d') DslState.h_empty) = Some (ZO_gz g) ->
       GzBoundS.gz_runU (d_steps d') g) -> zt_sys (d_t d') = zt_sys (d_t d) ->
    scratch_okA m' d' LA -> LR m' d' (pws c) LA LBL' -> rw_cells segs m' RERRNO_A [C4 er'] -> er' = wz (zt_errno (d_t d')) ->
    MemInvAo LR HP AI F R' d' s' m' c LA LBL' er'.
  Proof.
    intros AOK MO SPL SPS FPLE stack image shadow vm buffer header HP' SOE AEF' MI' RT' ST' REL' WF' EAR EP EC GZ' SYS SCR' LR' ERR' ER'.
    pose proof MO as (V & REL & WF & CH & SCR & HP0 & old_rep & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYSTEM & SBUFF & tail).
    first [destruct tail as [GZIP ASTR]|rename tail into GZIP].
    fold (LBa F LA LBL) in HP0.
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof (@ATOP_range rc) as (AL & AH). unfold ATOP_MIN,ATOP_MAX in AL,AH.
    destruct VFK as (cf & INF & VSZ).
    assert (INFL : In (FKBa cf (ac_fr F)) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (Alloc.AI_block_bounds AI _ _ _ _ _ _ HP0 INFL) as (VB0 & _ & VBB).
    cbn [Block.ab_addr Block.ab_size] in VB0,VBB. unfold Block.AIMG_HI in VB0.
    assert (KS : forall x, sp<=x<2^47 -> Cells.rd_keep segs m m' x) by (intros; apply Bytes.read,stack;assumption).
    assert (KH : forall a, ATOP<=a<2^47 \/ Block.in_ranges CI a \/ Block.in_fake (LBa F LA LBL) a -> Cells.rd_keep segs m m' (shadow_of a))
      by (intros; apply Bytes.read,shadow;assumption).
    assert (KBUF : forall x, ab3_addr (ac_buf F)<=x<ab3_addr (ac_buf F)+ab3_size (ac_buf F) -> Cells.rd_keep segs m m' x)
      by (intros;apply Bytes.read,buffer;assumption).
    set (LW := ac_sp F - ARM_STACK_A) in *.
    assert (LW8 : LW mod 8 = 0) by (unfold LW, ARM_STACK_A; clear - A32; Z.div_mod_to_equations; lia).
    assert (LWA : ATOP <= LW) by (unfold LW, ARM_STACK_A in *; lia).
    assert (NW : Z.of_nat (nshz LW ARM_STACK_A) = ARM_STACK_A / 8).
    { rewrite nshz_val by (unfold LW, ARM_STACK_A in *; lia). unfold ARM_STACK_A. Z.div_mod_to_equations. lia. }
    assert (KW : forall i, 0 <= i < Z.of_nat (nshz LW ARM_STACK_A) -> Cells.rd_keep segs m m' (shadow_of LW + i)).
    { intros i Hi. rewrite NW in Hi.
      replace (shadow_of LW + i) with (shadow_of (LW + 8 * i))
        by (unfold shadow_of; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shr3_add by lia; ring).
      apply KH. left. unfold LW, ARM_STACK_A in *. lia. }

    split.
    { unfold VAT in *. eapply Bytes.cells;[exact V|]. intros x range. rewrite vcells_size in range; apply vm;exact range. }
    split; [exact REL'|]. split; [exact WF'|]. split.
    { rewrite EAR. eapply ZdKillCloseAS.arena_chain_keepHA; [|exact CH]. intros b x Hb HS Hx.
      apply Bytes.read; exact (header b x Hb HS Hx). }
    split; [exact SCR'|]. split; [exact HP'|]. split; [exact LR'|]. split; [exact AEF'|].
    split.
    { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes.
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact F1|]|].
      { intros x Hx. change (RSTDOUT <= x < RSTDOUT + 232) in Hx. apply Bytes.read,image;[range_cell|unfold A_hookStmt.hook_XA,PAEF_BLOCK;lia|unfold RERRNO_A;lia]. }
      split; [exact F2|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact F3|]|].
      { intros x Hx. change (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) in Hx. apply Bytes.read,image;[range_cell|unfold A_hookStmt.hook_XA,PAEF_BLOCK;lia|unfold RERRNO_A;lia]. }
      split; [exact F4|]. split; [exact F5| exact F6]. }
    assert (TB : forall A0 bs, bytes_at segs m A0 bs -> ab3_addr (ac_buf F) <= A0 ->
                 A0 + Z.of_nat (length bs) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> bytes_at segs m' A0 bs).
    { intros A0 bs H B1 B2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact H|].
      intros i Hi. apply (proj1 (KBUF (A0 + Z.of_nat i) ltac:(lia))). }
    rewrite EP, EC.
    split. { apply (TB _ _ PAY); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold Prelim.zlength in *; lia| unfold to_bytes; rewrite length_map; unfold Prelim.zlength in *; lia]. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split.
    { split; [apply RelroCellsAS.got_std_lawA_ok|apply RelroCellsAS.stdc_lawA_ok]; exact (Alloc.AI_relro AI _ _ _ _ _ HP'). }
    split; [exact MI'|].
    split.
    { pose proof STK as (S0 & S1 & SS). pose proof ST' as (_ & _ & SS'). split; [exact S0|]. split; [exact S1|].
      intros a Ha. destruct (Z.lt_ge_cases a sp) as [Hl|Hg]; [apply SS'; lia|].
      destruct (KS a ltac:(lia)) as [RD WV]. destruct (SS a Ha) as [W1 (b0 & R1)].
      split; [apply WV; exact W1| exists b0; rewrite RD; exact R1]. }
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact C1|].
        intros x Hx. change (RAUXV_CELL <= x < RAUXV_CELL + 8) in Hx. apply Bytes.read,image;[range_cell|unfold RAUXV_CELL,A_hookStmt.hook_XA,PAEF_BLOCK in *;lia|unfold RAUXV_CELL,RERRNO_A in *;lia].
      - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
      - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
        rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
      - repeat (split; [assumption|]). exact XS. }
    split; [exact RT'|].
    split.
    { unfold stk_shz0, shz0, u8ro in *. fold LW in SZS0 |- *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact SZS0|]. intros i Hi.
      rewrite repeat_length in Hi. apply (proj1 (KW (Z.of_nat i) ltac:(lia))). }
    split.
    { unfold stk_shw, shw in *. fold LW in SW0 |- *. eapply KillKitSA.wr_at_keepA; [exact SW0|]. intros x Hx.
      replace x with (shadow_of LW + (x - shadow_of LW)) by ring. apply KW. lia. }
    split.
    { unfold shz0, u8ro in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact SZV|].
      intros i Hi. rewrite repeat_length in Hi.
      assert (Hi' : Z.of_nat i < Z.of_nat (nshz (V_A F) SAU_V_SIZE)) by lia.
      rewrite nshz_val in Hi' by (unfold V_A, SAU_V_OFF, SAU_V_SIZE in *; lia).
      replace (shadow_of (V_A F) + Z.of_nat i) with (shadow_of (8 * (V_A F / 8) + 8 * Z.of_nat i)).
      - assert (INF' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake (LBa F LA LBL) (8 * (V_A F / 8) + 8 * Z.of_nat i)).
        { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
          split; [exact INFL|]. unfold V_A, SAU_V_OFF, SAU_V_SIZE in *. Z.div_mod_to_equations. lia. }
        apply (proj1 (KH _ (or_intror (or_intror INF')))).
      - unfold shadow_of. rewrite !Z.shiftr_div_pow2 by (unfold V_A, SAU_V_OFF in *; Z.div_mod_to_equations; lia).
        change (2 ^ 3) with 8. unfold V_A, SAU_V_OFF in *. Z.div_mod_to_equations. lia. }
    split.
    { eapply GlobalShadowAU.gs_frame_AI_SA;[exact GS|]. intros x Hx. apply shadow. right;left;exact Hx. }
    split.
    { destruct VH as (VHW & VHR).
      split; [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact FPLE| exact VHR| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.vhull_zapart AI F _ _ _ _ AOK HP')]].
      assert (FS : 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
        by (apply fk_fsize_1024; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
      pose proof (vhullA_in_frame1 (ac_fr F) _ FR32 ltac:(lia) FS) as (HL1 & HL64 & HH64 & HLH & HH1).
      fold (V_A F) in HL1, HL64, HH64, HLH, HH1.
      set (HL := vhullA_lo (V_A F)) in *. set (HH := vhullA_hi (V_A F)) in *.
      unfold shw in *. eapply KillKitSA.wr_at_keepA; [exact VHW|]. intros x Hx.
      destruct (vhull_shadow_byte HL HH x ltac:(lia) HL64 HH64 HLH Hx) as (RA & EX). rewrite <- EX.
      apply KH. right; right. exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
      split; [exact INFL| lia]. }
    destruct PEN as [PENm PENr]. split; [split|].
    - eapply (ZdKillCloseAS.penvA_m_keepXA AI); first [exact HP0|exact HP'|exact PENm|solve [coverage]|solve [eapply stdout_shadow; intros a Ha;apply shadow;right;left;exact Ha]|idtac].
      + intros x [bound|bound];(apply image;[range_cell|clear - bound; unfold A_hookStmt.hook_XA,PAEF_BLOCK in *;lia|clear - bound;unfold RERRNO_A in *;lia]).
      + intros a Ha. apply shadow. right;left;exact Ha.
    - eapply AFpZoneSAU.penvA_rng_fpk;[exact FPLE|exact PENr].
    - split; [exact ER'|]. split.
      + rewrite SYS. eapply KillKeepSA.sys_cells_agreeSA;[exact SYSTEM|].
        intros a loc. pose proof loc as covered. match type of loc with ?l <= _ < ?h => let lo := eval vm_compute in l in let hi := eval vm_compute in h in change (lo <= a < hi) in loc end. apply (proj1 (image a ltac:(range_cell) ltac:(clear - loc;unfold A_hookStmt.hook_XA,PAEF_BLOCK;lia) ltac:(clear - loc;unfold RERRNO_A;lia))).
      + split.
        * eapply KillKeepSA.sbufs_cellsA_agree;[exact SBUFF|].
          intros a [loc|[loc|[loc|loc]]]; exact (proj1 (image a ltac:(range_cell) ltac:(clear - loc;unfold A_hookStmt.hook_XA,PAEF_BLOCK;lia) ltac:(clear - loc;unfold RERRNO_A;lia))).
        * first [solve [exact GZ']|split; [exact GZ'|]]. all: destruct ASTR as (bytes & saved & ok); exists bytes; split; [|exact ok].
          all: eapply Bytes.cells; [exact saved|]; intros a loc;
            change (AddrAUS.d_sc_astr <= a < AddrAUS.d_sc_astr+40001) in loc;
            apply image; [range_cell|clear - loc; unfold A_hookStmt.hook_XA,PAEF_BLOCK;lia|clear - loc;unfold RERRNO_A;lia].
  Qed.

  Definition opened_with_gzip F R R' d d' s s' m m' c LA LBL er er' sp :=
    opened_with_blocks F R R' d d' s s' m m' c LA LBL LBL er er' sp.
  Lemma opened (F : actxA) R R' (d d' : DS) s s' m m' c LA LBL er er' (sp : Z) :
    actx_siteA F -> MemInvAo LR HP AI F R d s m c LA LBL er ->
    ac_lo F <= sp -> sp <= ac_sp F -> AFpZone.fpk (ac_L F) R R' ->
    (forall x, sp <= x < 2^47 -> Bytes.kept m m' x) ->
    (forall x, Block.in_ranges CI x -> ~ A_hookStmt.hook_XA x -> ~ (RERRNO_A<=x<RERRNO_A+4) -> Bytes.kept m m' x) ->
    (forall a, ATOP<=a<2^47 \/ Block.in_ranges CI a \/ Block.in_fake (LBa F LA LBL) a -> Bytes.kept m m' (shadow_of a)) ->
    (forall x, V_A F <= x < V_A F+SAU_V_SIZE -> Bytes.kept m m' x) ->
    (forall x, ab3_addr (ac_buf F)<=x<ab3_addr (ac_buf F)+ab3_size (ac_buf F) -> Bytes.kept m m' x) ->
    (forall b x, In b LA -> 16<=ab3_size b -> ab3_addr b<=x<ab3_addr b+16 -> Bytes.kept m m' x) ->
    Alloc.AHEAP AI (ac_L F) R' (psa_m s') (LBa F LA LBL) m' -> psa_so s' = psa_so s ->
    aef_cells segs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv segs m' -> RtCellsA.rt_cellsA m' -> stk segs m' (ac_lo F) sp ->
    vm_rel HP (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    d_h d' = d_h d -> d_steps d' = d_steps d -> zt_sys (d_t d') = zt_sys (d_t d) ->
    scratch_okA m' d' LA -> LR m' d' (pws c) LA LBL -> rw_cells segs m' RERRNO_A [C4 er'] -> er' = wz (zt_errno (d_t d')) ->
    MemInvAo LR HP AI F R' d' s' m' c LA LBL er'.
  Proof.
    intros AOK MO SPL SPS FPLE stack image shadow vm buffer header HP' SOE AEF' MI' RT' ST' REL' WF' EAR EP EC EH ES SYS SCR' LR' ERR' ER'.
    eapply opened_with_gzip; first [eassumption|idtac].
    rewrite EH, ES. pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
      & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & tail).
    first [exact tail|exact (proj1 tail)].
  Qed.
End Restore.
