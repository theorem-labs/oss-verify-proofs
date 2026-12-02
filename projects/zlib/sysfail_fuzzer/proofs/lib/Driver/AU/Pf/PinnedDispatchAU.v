(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedCloseSpecAU.


From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzEntryKitAU PinnedCloseSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Local Lemma word_of_unsignedA : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Local Lemma word_rangeA : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.

Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma land7_al8 : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a Ha H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.

 
Local Lemma nshz_248 : forall p, 0 <= p -> p mod 8 = 0 -> nshz p 248 = 31%nat.
Proof.
  intros p H0 H8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((p + 248 - 1) / 8 - p / 8 + 1) with 31 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

 
Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Section GzCloseDispPfAU.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
   
  Variable D : Z.
  Variable LOCPS : Z.

   
  Hypothesis L_SYS : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L_BELOW : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L_FP : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L_SHB : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis L_PRE : GzCallAU.GZA_PRE_FRAME psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                       errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L_PIN : GzipRuntimePinAU.stack_law psegsAUS RATPA LOCPS.
  Hypothesis L_ASTK : GzCallAU.GZA_APRES_STK psegsAUS apresS.
  Hypothesis L_ATR : GzCallAU.GZA_APRES_TRANS apresS.
  

  Hypothesis L_DEF : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis L_INF : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  Hypothesis L_RH : forall (m m' : mem) (Lm : N -> option ablk3) (p : Z) (g : gzst) (lo sp : Z),
    gz_rhinv m Lm p g -> ATOP <= lo -> GzCallAU.gz_stk_chgA psegsAUS lo sp m m' -> gz_rhinv m' Lm p g.
   
  Hypothesis D16 : 16 <= D.

   
  Local Lemma gzrepA_modeA : forall m L p g, GzLeafStateAU.gzrepA gz_defrep gz_infrep m L p g ->
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))] /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
    /\ gz_blkA m p.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP & BK).
    split; [| exact (conj MD BK)].
    unfold GzStateP.gz_cells in CL.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m p
                    [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx); c8 (gz_pos g)] _))
      in CL.
    destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
    replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))] _)) in CL.
    exact (proj1 CL).
  Qed.

  

  Local Lemma gzclose_disp_runA :
    forall (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (RNG : footprint) (m : mem) (p spz lo : Z) (md : Z),
      mem_inv psegsAUS m -> stk psegsAUS m lo spz -> lo + 16 <= spz -> ATOP <= lo -> 0 <= spz < 2 ^ 64 ->
      rng RNG lo (spz - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      0 < p -> 0 <= p < 2 ^ 64 ->
      rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 md)] -> (md = GZ_READ \/ md = GZ_WRITE) ->
      shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
      (p + 248 <= spz - 16 \/ spz <= p) ->
      evtF psegsAUS RNG
        (fun ms' => exists (a1' a2' a3' : word) (m' : mem),
           ms' = MS (mkR ra (Z_to_bv 64 spz) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6
                         s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (if md =? GZ_READ then AddrAUS.f_gzclose_r else AddrAUS.f_gzclose_w)) fc None m'
                    (seg_rom psegsAUS)
           /\ munch [(spz - 16, spz)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo spz)
        (MS (mkR ra (Z_to_bv 64 spz) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzclose) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc RNG m p spz lo md MI ST LO LOA SPR FSTK FIMG P0 PR CM MD (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(spz - 16, spz)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 16).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 16%nat ST. zstep. zstep. brF_f K0. clear K0.
     
    zstep. rewrite (land7_al8 p ltac:(lia) AL). zstep. brF_f Bal. clear Bal.
     
    zstep. zstep. zstep. zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3.
     
    zstep. zstep. if_false.
    destruct MD as [MO | MO]; subst md.
    - 

      unfold GZ_READ in CM.
      zstep. rewrite sx32_small by lia. zstep. zstep. zstep. brF_f Bm. clear Bm.
      zstep. zstep. release_frame FR ST spz. zstep.
      apply evtF_done. do 4 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
    -  
      unfold GZ_WRITE in CM.
      zstep. rewrite sx32_small by lia. zstep. zstep. zstep. brF_t Bm. clear Bm.
      zstep. zstep. release_frame FR ST spz. zstep.
      apply evtF_done. do 4 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
  Qed.

   
  Theorem gzclose_of_r_wAU :
    PinnedCloseSpecAU.gzclose_r_spec_sAU_stmt AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep gz_rhinv D LOCPS ->
    PinnedCloseSpecAU.gzclose_w_spec_sAU_stmt AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep gz_rhinv D LOCPS ->
    PinnedCloseSpecAU.gzclose_spec_sAU_stmt AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep gz_rhinv D LOCPS.
  Proof.
    intros HR HW. unfold PinnedCloseSpecAU.gzclose_spec_sAU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc L RNG m st d LB LBL FK p g lo B Ha P0 PIN (CP & (REP & RHI & WHI) & IH).
    set (Lm := PinnedCloseSpecAU.gzc_LA d LBL) in *.
     
    pose proof (GzEntryKitAU.gz_entryA _ _ _ _ _ _ _ _ _ _ _ _ _ _ L_SYS L_BELOW L_FP L_SHB D _ 16 L RNG m st d LB LBL
                  FK ra sp tp fc lo B p g ltac:(lia) CP REP IH)
      as (MI & ST & LO & LOA & LD & FSTK & FIMG & SHB0 & FPP & SEP & PB & BL).
    destruct (gzrepA_modeA m Lm p g REP) as (CM & MD & BK).
    pose proof CP as CP0. destruct CP0 as [DP0 (TPE & _)]. subst tp.
    destruct DP0 as (AH0 & _).
    pose proof (word_rangeA a0 p Ha) as PR. pose proof (word_of_unsignedA a0 p Ha) as A0. subst a0.
    pose proof (word_rangeA sp _ eq_refl) as SPR. pose proof (word_of_unsignedA sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz. subst sp.
    intros.
    unfold ImplA.implMDA in *.
    eapply ITreeAU2.implF_evtF.
    { exact (gzclose_disp_runA ra gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc RNG m p spz lo (gz_mode g) MI ST LO LOA SPR FSTK FIMG P0 PR CM MD SHB0 BK FPP
               SEP). }
    intros ms' (a1' & a2' & a3' & m' & -> & MU & WM & MI' & ST').
     
    assert (CHG : GzCallAU.gz_stk_chgA psegsAUS lo spz m m').
    { split; [exact WM|]. intros x Hx. apply MU. cbn [outside]. split; [lia | exact I]. }
    assert (CHG' : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned (Z_to_bv 64 spz)) m m') by (rewrite <- Espz; exact CHG).
     
    assert (CP' := L_PRE D _ L RNG m m' st d LB LBL FK ra (Z_to_bv 64 spz) (Z_to_bv 64 RATPA) fc lo B CP
                     ltac:(rewrite <- Espz; exact LD) MI' CHG').
    assert (PIN' := L_PIN m m' lo spz PIN LOA CHG).
    assert (BLL : forall k, In k LBL -> 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                                        /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP)
      by (intros k Hk; apply BL; apply in_or_app; right; exact Hk).
    assert (REP' := GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m' Lm p g LBL lo spz L_DEF L_INF REP IH BLL LOA WM
                      (proj2 CHG)).
    assert (HI' : GzLeafStateAU.gz_handle_invA gz_defrep gz_infrep gz_rhinv (GzCallAU.gz_whinvA psegsAUS) m' Lm p g).
    { split; [exact REP'|]. split.
      - intros E. exact (L_RH m m' Lm p g lo spz (RHI E) LOA CHG).
      - intros E. destruct (WHI E) as (HV & WK & CW). split; [exact HV|]. split; [exact WK|].
        intros SZ0. destruct (CW SZ0) as (b & s & k & E1 & E2 & C). exists b, s, k.
        split; [exact E1|]. split; [exact E2|].
        eapply Frame.rw_cells_transport; [exact C | exact MU | exact WM |].
        cbn. split; [lia | exact I]. }
     
    assert (AP0 : forall X : Z -> Prop, apresS (GzCallAU.gz_blocksA LB LBL FK) spz X m m').
    { intros X. apply (L_ASTK (GzCallAU.gz_blocksA LB LBL FK) lo spz X m m' LOA); [|exact CHG].
      intros b Hb. exact (proj2 (proj2 (L_BELOW _ _ _ _ _ b AH0 Hb))). }
     
    assert (POST : forall (x : (Z * DSA) * PStateA) (RNG' : footprint) (ms'' : machine_state),
              PinnedCloseSpecAU.gzclose_post_sA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS D ra (Z_to_bv 64 spz) gp (Z_to_bv 64 RATPA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                L RNG LB LBL FK lo m' Lm p g B (fst x) (snd x) RNG' ms'' ->
              PinnedCloseSpecAU.gzclose_post_sA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                rt_cellsS glob_shzS D ra (Z_to_bv 64 spz) gp (Z_to_bv 64 RATPA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                L RNG LB LBL FK lo m Lm p g B (fst x) (snd x) RNG' ms'').
    { intros [[r d'] st'] RNG' ms'' HP. cbn [fst snd] in HP |- *.
      unfold PinnedCloseSpecAU.gzclose_post_sA in HP |- *.
      destruct HP as (v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & v14 & F' & fc' & m''
                      & LBL' & E & CPo & KL).
      exists v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, F', fc', m'', LBL'.
      split; [exact E|]. split; [|exact KL].
      unfold PinnedCloseSpecAU.cpostA, GzCallAU.gz_call_postA, GzCallAU.gz_dpostA in CPo |- *.
      destruct CPo as ((D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8) & XPo).
      refine (conj (conj D1 (conj D2 (conj D3 (conj D4 (conj D5 (conj D6 (conj _ D8))))))) XPo).
      rewrite <- Espz in D7 |- *.
      exact (L_ATR _ _ _ m m' m'' (AP0 _) D7). }
    destruct MD as [MO | MO].
    -  
      rewrite MO. change (GZ_READ =? GZ_READ) with true. cbv iota.
      pose proof (HR ra (Z_to_bv 64 spz) gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2' a3' a4 a5 a6 a7 s2
                    s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L RNG m' st d LB LBL FK p g lo B Ha P0 MO PIN'
                    (conj CP' (conj HI' IH))) as K.
      unfold ImplA.implMDA in K.
      unfold PinnedCloseSpecAU.gzclose_zA, GzCloseM.gzclose_m.
      replace (gz_mode g =? GZ_READ) with true by (rewrite MO; reflexivity).
      eapply ITreeAU2.implF_epost_mono; [exact K|]. exact POST.
    -  
      rewrite MO. change (GZ_WRITE =? GZ_READ) with false. cbv iota.
      pose proof (HW ra (Z_to_bv 64 spz) gp (Z_to_bv 64 RATPA) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2' a3' a4 a5 a6 a7 s2
                    s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L RNG m' st d LB LBL FK p g lo B Ha P0 MO PIN'
                    (conj CP' (conj HI' IH))) as K.
      unfold ImplA.implMDA in K.
      unfold PinnedCloseSpecAU.gzclose_zA, GzCloseM.gzclose_m.
      replace (gz_mode g =? GZ_READ) with false by (rewrite MO; reflexivity).
      replace (gz_mode g =? GZ_WRITE) with true by (rewrite MO; reflexivity).
      eapply ITreeAU2.implF_epost_mono; [exact K|]. exact POST.
  Qed.

  

  Lemma gz_rhinv_pure_stkA : forall (rh : gzst -> Prop) (m m' : mem) (Lm : N -> option ablk3) (p : Z) (g : gzst)
      (lo sp : Z),
    (fun (_ : mem) (_ : N -> option ablk3) (_ : Z) (g0 : gzst) => rh g0) m Lm p g ->
    ATOP <= lo -> GzCallAU.gz_stk_chgA psegsAUS lo sp m m' ->
    (fun (_ : mem) (_ : N -> option ablk3) (_ : Z) (g0 : gzst) => rh g0) m' Lm p g.
  Proof. intros rh m m' Lm p g lo sp H _ _. exact H. Qed.
End GzCloseDispPfAU.
