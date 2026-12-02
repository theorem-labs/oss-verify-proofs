(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA RTlsA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowWrA ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA FrameA DeflPremA TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdDeflRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require ZSLayout DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_1_free DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a DS6a DKBase6a DeflBlkApi6a DeflKit6a DeflKitA6a DeflKitF6a DeflBlkApiF6a DeflApiF6a BtFrameFk6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr SymEx2Tac.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflZtA ZdDeflW4KeepA ZdDeflW4PreA ZdDeflW4KitA A_ckitF ZdDeflW4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdLiftKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdLiftKit2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcC2KeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsModelU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHdrpU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiDeflU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflW4F6A.

Section BadFlush.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).

  Lemma hnz_badflush : forall hk : ZRepA.hook_kindA,
    0 < ZRepA.hka_za hk < 2^64 -> 0 < ZRepA.hka_zf hk < 2^64 -> 0 <= ZRepA.hka_hdr hk ->
    forall (L : alayout) (RNG : footprint) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LBk : list ablock) (m : mem)
           (BL : N -> option ablk3) (HA : Z -> option Z) (gzh : GzHeader.gz_header)
           (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m BL HA pv z ds ->
      ds_gzhead ds = 0 ->
      DeflateHdrpDef.HDRP gzh ds ->
      (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk ->
         In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock blk) LBk) ->
      AHEAPa L RNG st LBk m ->
      Mem.mem_inv psegsAS m -> RtCellsA.rt_cellsA m ->
      stk psegsAS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo + ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegsAS m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      frm0 fc ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      AddrAS.img_hi <= pv -> pv + 112 <= lo ->
      Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) ->
      ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp out_cap ->
      Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegsAS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      ZdStmtA.slice_okA RNG m pv 112 ->
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) ->
      rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      flush = Z_TREES ->
      evtF psegsAS RNG
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm gzh ds (mkZCall inb out_cap z) flush in

           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc' None m' (seg_rom psegsAS)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ agree_out (ZcDeflStmtA.strm_rngsA BL pv ds
                             ++ [(outp, out_cap); (bv_unsigned sp - ZcDeflStmtA.DEFL_STACK_A, ZcDeflStmtA.DEFL_STACK_A)]
                           ++ FrameA.fake_out L) m m'
             /\ FrameA.fk_keep_out (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
             /\ (forall x : word, m x <> None -> m' x <> None)
             /\ Mem.mem_inv psegsAS m' /\ RtCellsA.rt_cellsA m' /\ stk psegsAS m' lo (bv_unsigned sp)
             /\ stk_shz0 psegsAS m' (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A /\ AHEAPa L RNG st LBk m'
             /\ TreesApiF6a.trees_tab_shz m' /\ DeflPremA.dcfg_okA m' /\ Ck6aStmt.ck_tabs_shz0 m'
             /\ ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m' BL HA pv (zr_strm zr) ds'
             /\ ds_gzhead ds' = ds_gzhead ds

             /\ DeflateHdrpDef.HDRP gzh ds'
             /\ ZdDeflRepA.zs_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                  (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
             /\ rw_cells psegsAS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                         CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAS.f_deflate) fc None m (seg_rom psegsAS)).
  Proof.
    intros hk ZA ZF H0.
    intros L RNG st LBk m BL HA gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
           s11 t3 t4 t5 t6 lo pv flush inp outp out_cap inb z ds junk
           SR GZERO HDP LBK HP MI RTC STK LOA LOK SPT SP16 SSH FRM TT DC CKT PVI PVL SAP
           CUR BYR IL OUT OC OSP PSL RSTK RIMG F6.
    subst flush.
    set (za := ZRepA.hka_za hk) in *. set (zf := ZRepA.hka_zf hk) in *. set (hdr := ZRepA.hka_hdr hk) in *.
    unfold ZcDeflStmtA.DEFL_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStackDepthsSA.DEFL_STACK_SA in LOK, SSH.
    set (spz := bv_unsigned sp) in *.
    assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite ZdDeflW4F6A.gm_f6. cbv beta iota.

    pose proof SR as SR0. destruct SR0 as (X & DQ & (S & p & gh & SA) & R4).
    pose proof R4 as (_ & (CHK & _) & _).
    pose proof R4 as (R4a & R4b & R4c & RD).
    assert (EST : ds_status X = ds_status ds) by ZdTwinU.deq_eq DQ.
    pose proof (ZdDeflW4KeepA.def_blksA_deqW ds X DQ) as EDB.
    assert (CHKX : Deflate.deflateStateCheck X = false)
      by (unfold Deflate.deflateStateCheck; rewrite EST; exact CHK).
    pose proof (proj1 (ZdModelU.deflateStateCheck_false X) CHKX) as SOK.

    pose proof SA as SA0.
    destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BLs & WR & AP & DI & SH).
    pose proof ZS as ZS0. destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & PV0 & PV8 & PVH).
    pose proof DI as DI0.
    destruct DI0 as (_ & LVR & BVR & _ & POR & POP & _ & _ & _ & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM & P16 & PIH
                     & P47 & PAM & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & _ & _).
    rewrite PS in STI, STA.
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
    pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
    change ZdRepA.DS_SIZE_A with 5968 in AP0.
    cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & _).
    apply Forall_cons_iff in AV as [AVS _]. cbn [fst snd] in AVS.

    pose proof (ZdDeflW4PreA.ds_regionsA za zf hdr m BL HA pv z X S p gh SA H0) as RG5.
    pose proof (ZdDeflW4KitA.rngs_forall _ BL pv ds SAP) as (_ & SBK). cbv beta in SBK.
    assert (SIDE : forall R, In R [(S, ZdRepA.DS_SIZE_A); (DSLayout.p_window p, arr_len (ds_window X));
                    (DSLayout.p_prev p, 2 * arr_len (ds_prev X)); (DSLayout.p_head p, 2 * arr_len (ds_head X));
                    (DSLayout.p_pending_buf p, arr_len (ds_pending_buf X))] ->
                    fst R + snd R <= lo \/ spz <= fst R).
    { intros R HR. destruct (RG5 R HR) as (b & blk & Hb & Eb & B1 & B2 & _).
      rewrite EDB in Hb. pose proof (SBK b blk Hb Eb) as Sb. cbn [fst snd] in Sb. clear - Sb B1 B2. lia. }
    pose proof (SIDE _ (or_introl eq_refl)) as KS.
    pose proof (SIDE _ (or_intror (or_introl eq_refl))) as KW.
    pose proof (SIDE _ (or_intror (or_intror (or_introl eq_refl)))) as KP.
    pose proof (SIDE _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as KH.
    pose proof (SIDE _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as KB.
    cbn [fst snd] in KS, KW, KP, KH, KB. change ZdRepA.DS_SIZE_A with 5968 in KS.

    destruct (RG5 (S, ZdRepA.DS_SIZE_A) ltac:(left; reflexivity)) as (bS & blkS & HbS & EbS & _ & _ & GS).
    cbn [fst snd] in GS. change ZdRepA.DS_SIZE_A with 5968 in GS.
    rewrite EDB in HbS.
    pose proof (ZdDeflW4KitA.grant_sliceLB AI L RNG st LBk m hdr BL ds bS S 5968 HP H0 HbS GS LBK) as SLS.
    destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
    destruct (ZdLiftKit2A.slice_atA RNG m pv 112 PSL ltac:(clear; lia)) as (_ & _ & RgV & WsV).
    destruct WR as (WRS & _ & _ & _ & _ & _).
    change ZdRepA.DS_SIZE_A with 5968 in WRS.
    assert (MSm : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
    assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
    pose proof (ZdDeflW4PreA.pre_layout AI L RNG st LBk m HP) as (_ & _ & T47 & _).
    pose proof (@RunConst.ATOP_range rc) as AR0. unfold RunConst.ATOP_MIN, RunConst.ATOP_MAX in AR0.

    assert (GEO : ZdDeflZtA.adzA_geo spz lo pv S).
    { unfold ZdDeflZtA.adzA_geo. pose proof STA as STAu.
      unfold amem_rng, SHB in SAM, STAu |- *.
      split; [clear - LOK; lia|]. split; [exact SP16|]. split; [clear - SPT T47; lia|].
      split; [unfold HIGHMEM_LO; clear - LOA LOK AR0; lia|].
      split; [exact PV0|]. split; [exact PV8|]. split; [exact STAu|]. split; [left; exact PVL|].
      split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [exact KS|].
      split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact PVI|].
      clear - LOA AR0. lia. }
    assert (FP : ZdDeflZtA.adzA_fp RNG spz pv S).
    { unfold ZdDeflZtA.adzA_fp.
      split; [exact RIMG|].
      split; [apply (rng_sub RNG lo _ (spz - 352) 352 RSTK); [clear - LOK; lia | clear - SPT; lia]|].
      split; [exact RgV|].
      split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
      split; [exact RgS|].
      exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
    assert (ZSc : rw_cells psegsAS m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
    { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
      apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
      eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
    pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
    rewrite PS in C0.
    assert (SCc : rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]).
    { apply A_ckitF.rw_cons.
      - rewrite <- (Z.add_0_r S) at 1.
        apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                  | clear - S0; lia | clear - SB0; lia].
      - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
          [exact C8s | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia. }
    pose proof SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.

    pose proof (ZdRdiDeflU.rdi_deflate_ok gzh ds z inb out_cap Z_TREES (conj R4a (conj R4b R4c)) RD TI TO DT BYR IL OC
                  ltac:(unfold Z_NO_FLUSH, Z_TREES; clear; lia)
                  ltac:(match goal with |- ?f _ _ _ _ _ = false => unfold f end;
                        match goal with |- (if ?b then _ else _) = false => destruct b; reflexivity end)
                  HDP (fun NZ => False_ind _ (NZ GZERO)) (fun NZ => False_ind _ (NZ GZERO))) as RDI6.
    rewrite ZdDeflW4F6A.gm_f6 in RDI6. cbn [fst snd zr_strm zret_of_cs] in RDI6. rewrite ZdDeflW4F6A.zs_call in RDI6.

    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdDeflZtA.adz_badflushA RNG FR fc spz lo pv S QQ m za zf (ds_status X) Z_TREES
             ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             GEO FP STK MI RTC ZSc SCc SHZ SHS ZA ZF SOK ltac:(unfold Z_TREES; clear; lia)
             ltac:(right; unfold Z_TREES; clear; lia)).
    intros m1 y13 y14 y15 MU1 WM1 MI1 RT1 ST1.
    unfold QQ. cbv beta.
    assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 352, spz)] x).
    { intros x Hx. cbn [outside]. unfold HIGHMEM_LO in Hx. clear - Hx LOA LOK AR0. split; [lia | exact I]. }
    assert (LOW1 : forall x, 0 <= x < AddrAS.img_hi -> outside [(spz - 352, spz)] x).
    { intros x Hx. cbn [outside]. clear - Hx LOA LOK AR0. split; [lia | exact I]. }
    assert (AG1 : MemRel.agree_out [(spz - 352, 352)] m m1).
    { pose proof (ZdLiftKitA.munch_agreeA _ m m1 MU1) as A. cbn [ZdLiftKitA.fr_of] in A.
      replace (spz - (spz - 352)) with 352 in A by (clear; lia). exact A. }
    assert (IO1 : forall x, SHB <= x < shadow_of AddrAS.img_hi -> ~ MemRel.in_franges [(spz - 352, 352)] x).
    { intros x Hx Hin. cbn [MemRel.in_franges] in Hin.

      let v := eval vm_compute in (shadow_of AddrAS.img_hi) in
      assert (E : shadow_of AddrAS.img_hi = v) by (vm_compute; reflexivity). rewrite E in Hx.
      unfold SHB in Hx. clear - Hx Hin LOA LOK AR0. lia. }
    exists t0, t1, t2, (Z_to_bv 64 Z_TREES), (Z_to_bv 64 pv), y13, y14, y15, a6, a7, t3, t4, t5, t6, fc, m1, junk.
    split; [rewrite ESP; reflexivity|].
    split; [exact FRM|].
    split; [cbn [zr_rc zret_of_cs]; unfold Z_STREAM_ERROR; clear; lia|].
    split.
    {
      apply (MemRel.agree_out_weaken _ _ m m1 AG1). intros x Hx. cbn [MemRel.in_franges] in Hx.
      destruct Hx as [Hx|[]].
      apply ZdDeflW4KeepA.in_franges_app_intro. right. cbn [app MemRel.in_franges]. right. left.
      unfold ZcDeflStmtA.DEFL_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStackDepthsSA.DEFL_STACK_SA. clear - Hx. lia. }
    split.
    {
      intros a Ha NI KB'. apply MU1. rewrite unsigned_lit by exact Ha. cbn [outside]. split; [|exact I].
      intros Hs. exact (ZdDeflW4KeepA.stack_not_kept AI L RNG st LBk m lo spz 352 a HP LOA
                          ltac:(clear - LOK; lia) ltac:(clear - Hs; lia) KB'). }
    split; [exact (ZdDeflW4F6A.grows_frame m m1 (spz - 352) spz MU1 WM1 ltac:(clear - LOA LOK AR0; lia))|].
    split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|].
    split.
    { unfold stk_shz0 in SSH |- *. unfold ZcDeflStmtA.DEFL_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStackDepthsSA.DEFL_STACK_SA.
      exact (A_u32.shz0_munch psegsAS _ m m1 (spz - 45056) 45056
               ltac:(clear - LOA LOK AR0; lia) ltac:(clear - SPT T47; lia) ltac:(clear; lia) BAND1 SSH MU1). }
    split.
    { apply (AMalloc_iface.AI_frame AI L RNG st LBk m m1 _ HP MU1 WM1).
      unfold AMalloc_iface.aclient_range. apply Forall_cons; [|apply Forall_nil]. cbn [fst snd].
      left. unfold AMalloc_iface.aclient_app_range. left. clear - SPT T47 LOA LOK. split; lia. }
    split; [exact (ZdDeflW4KeepA.trees_tab_agreeW _ m m1 AG1 IO1 TT)|].
    split; [exact (ZdDeflW4F6A.dcfg_munchF6 m m1 _ DC MU1 LOW1 BAND1)|].
    split; [exact (ZcC2KeepA.ck_tabs_agreeA _ m m1 AG1 IO1 CKT)|].
    split.
    {
      cbn [zr_strm zret_of_cs]. rewrite ZdDeflW4F6A.zs_call.
      assert (SA1 : ZdRepA.srep_defA_at_hz za zf hdr m1 BL HA pv z X S p gh).
      { apply (ZdLiftKitA.srep_keepA za zf hdr m m1 BL HA pv z X S p gh _ SA MU1 WM1);
          [..| exact (ZdLiftKitA.dsk_shA_munchA m m1 _ X X S p SH MU1 BAND1 DI DZ eq_refl eq_refl eq_refl eq_refl)];
          cbn [disjoint_from];
          first [ (clear - PVL LOK; split; [lia | exact I]) | (clear - KS LOK; split; [lia | exact I])
                | (clear - KW LOK; split; [lia | exact I]) | (clear - KP LOK; split; [lia | exact I])
                | (clear - KH LOK; split; [lia | exact I]) | (clear - KB LOK; split; [lia | exact I]) ]. }
      exists (set_strm X (cstrm_of_call (mkZCall inb out_cap z))).
      split; [exact (ZdParamsModelU.deqs_set_strm ds X _ DQ)|].
      split; [exists S, p, gh; exact SA1|].
      exact (conj R4a (conj R4b (conj R4c RDI6))). }
    split; [reflexivity|].
    split; [exact (ZdHdrpU.HDRP_hpk _ _ ds eq_refl HDP)|].
    cbn [zr_consumed zr_output zret_of_cs].
    replace (cs_next_in (cstrm_of_call (mkZCall inb out_cap z))) with 0 by reflexivity.
    replace (cs_output (cstrm_of_call (mkZCall inb out_cap z))) with (@nil Z) by reflexivity.
    change (zlength (@nil Z)) with 0. change (length (@nil Z)) with 0%nat. rewrite ?Z.add_0_r, ?Z.sub_0_r.
    assert (DJ1 : forall o n, 0 <= o -> o + n <= 112 -> disjoint_from [(spz - 352, spz)] (pv + o) n).
    { intros o n Ho Hn. cbn [disjoint_from]. clear - PVL LOK Ho Hn. split; [lia | exact I]. }
    split.
    { destruct CUR as (C1 & C2 & C3 & C4). split; [|split; [|split]].
      - exact (rw_cells_transport psegsAS _ m m1 _ _ C1 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegsAS _ m m1 _ _ C2 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegsAS _ m m1 _ _ C3 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegsAS _ m m1 _ _ C4 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)). }
    split.
    { apply ZdDeflW4F6A.CB0_consF6.
      apply (rw_cells_transport psegsAS _ m m1 _ _ OUT MU1 WM1).
      cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - OC; lia).
      clear - OSP OC LOK. split; [lia | exact I]. }
    split; [split; [clear; lia | apply zlength_nonneg]|].
    split; [clear - OC; lia|].
    constructor.
  Qed.
End BadFlush.
