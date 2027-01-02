                                                                                                                   
                                                                                                                                                                                                       
                                                                                                                   
                        
                                               
                                              
                                                                                                                        
                                                                                                                         
                                                                                                                      
                                                                                                           
                                                                                                                      
                                                                                                                     
                                                                                                      
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step Mem Frame Arr MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_sm0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_arep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepExt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstance. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require FsKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ALayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Sm6a_0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SmKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm0gP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm1g. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm1gP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm2g. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm2gP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm3g. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm3gP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm5g. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AFake_sm5gP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module CFk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeFk6a.
Module ARX := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepExt.
Module AFA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : runConstT}.

                                                                                                                        
Lemma fk_place_new : forall L RNG st LB (m : word -> option byte) c F,
  AHP.AHEAP_P AIN.AHI L RNG st (AB.mkABlock (AB.ABFake c) F (AFI.fk_fsize c) :: LB) m ->
  AB.al_fake L + 36864 <= F
  /\ F + AFI.fk_fsize c <= AB.al_fake L + AFI.FAKESZ
  /\ AB.al_fake L + 4096 <= AFI.fflag L c F < AB.al_fake L + 36864
  /\ (forall a, (F <= a < F + AFI.fk_fsize c \/ a = AFI.fflag L c F) -> ~ AB.in_block LB a)
  /\ Mem.wr_at s6a_segs m (AFI.fflag L c F) 1.
Proof.
  intros L RNG st LB m c F AH.
  pose proof AH as (ALO & _ & [X [AR (B1 & B2 & B3 & ND)]] & HFK).
  assert (AF : AFI.AFAKE L (AB.mkABlock (AB.ABFake c) F (AFI.fk_fsize c) :: LB) m) by exact HFK.
  pose proof (AFI.afake_lb L _ m c F (AFI.fk_fsize c) AF (or_introl eq_refl))
    as (Hc & _ & Hn & _ & P1 & P2 & _ & _ & pos & Hp & HF & EF & FR).
  apply NoDup_cons_iff in ND. destruct ND as [NIN _].
  split; [exact P1|]. split; [exact P2|]. split; [exact FR|]. split.
  - intros a Ha (b & Hb & Hr). destruct b as [[p|c'] A n]; cbn [AB.ab_addr AB.ab_size] in Hr.
    + pose proof (ARX.AHEAP_P_hb_fake _ _ _ _ _ _ p A n AH (or_intror Hb)) as D.
      unfold AFI.FAKESZ in *. lia.
    + pose proof (AFI.afake_lb L _ m c' A n AF (or_intror Hb)) as (_ & _ & _ & _ & Q1 & _).
      destruct Ha as [Ha | ->]; [| lia].
      assert (NE : AB.mkABlock (AB.ABFake c) F (AFI.fk_fsize c) <> AB.mkABlock (AB.ABFake c') A n)
        by (intros E; apply NIN; rewrite E; exact Hb).
      pose proof (AFI.afake_lb_disjoint L _ m c F (AFI.fk_fsize c) c' A n AF (or_introl eq_refl) (or_intror Hb) NE) as DJ.
      lia.
  - pose proof (AFI.afake_flag L _ m c F (AFI.fk_fsize c) AF (or_introl eq_refl)) as (_ & WR).
    exact WR.
Qed.

Theorem stack_malloc_run6aPFk_0 : stack_malloc_run6aPFk (AHP.AHEAP_P AIN.AHI) 0.
Proof.
  intros L RNG st LB m regs sp n ra Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn Hra R1 R2 R4 R10 RIMG RFK RSTK.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  unfold SM_STK in *.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp) by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
  pose proof (AFake_sm0gP.stack_malloc_0_gPw _ _ _ AIN.AHI_laws L RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@fp_regs fx) (@fp_csr fx) m st LB (sp - 4096) AHP0 MI) as K.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (sp - 4096) (bv_unsigned (reg_get regs 2))).
  { rewrite BSP. replace sp with (sp - 4096 + 4096) at 2 by lia. apply sm_mapped_stk; [exact MAP | lia | lia]. }
  specialize (K STK ltac:(lia) ltac:(rewrite BSP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.SM_STACK; lia)
                ltac:(rewrite BSP; lia)).
  specialize (K ltac:(rewrite R4; apply bv_eq; reflexivity)).
  specialize (K ltac:(rewrite BSP; replace (sp - (sp - 4096)) with 4096 by lia; exact RSTK) RIMG RFK).
                                                                                      
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_sm0.ASTKMALLOC0) m
                (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)) as E0.
  destruct K as (ms1 & RUNF & Q).
  destruct (CFk.mstepsF_eqv0F _ _ _ _ RUNF _ E0) as (ms2 & RUN & E1).
  unfold AFake_sm0gP.sm0g_postP in Q.
  destruct Q as (F & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & WM & GROW & MUB & FKK & BR).
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  rewrite sm_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
                                           
  pose proof HFK as (GE & _). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold AB.ablk, AB.KLS in G2.
  assert (SHE : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = shadow_of x) by (intros; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB; lia).
  exists (ms_regs ms2), m', F.
  split.
  { replace (zw (A_STKMALLOC 0)) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_sm0.ASTKMALLOC0) by (apply bv_eq; reflexivity).
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs).
    change s6a_segs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
    rewrite <- EQ. exact RUN. }
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !sm_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold AFI.FAKESZ in *. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, AFI.FAKESZ in *.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite BSP. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (sp - 4096) / 8 + 2147450880 + ((sp - 4096 + 4096 - 1) / 8 - (sp - 4096) / 8 + 1) <= sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : ABase.al_fake L / 8 + 1446400 <= (ABase.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (ABase.al_fake L + 11571200) / 8 <= (sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((sp - 4096) / 8) <= sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold AB.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  destruct BR as [(F0 & AH' & _) | (FP & F64 & FAB & AH' & FRM & SH')].
  - left. split; [exact F0| exact AH'].
  - right. split; [exact FP|]. split; [exact F64|]. split; [exact FAB|].
    split; [exact AH'|].
    assert (N8 : nshz F (AFI.fk_fsize 0) = 8%nat).
    { unfold nshz, AFI.fk_fsize. change (2 ^ (6 + 0)) with 64. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    destruct SH' as [[SWF SBA] SWR].
    split.
    { unfold shz0. rewrite N8, <- SHE.
      replace (repeat (Z_to_bv 8 0) 8) with (cells_bytes [C8 (Z_to_bv 64 0)]) by (vm_compute; reflexivity). exact SBA. }
    split.
    { unfold shw. rewrite N8, <- SHE. exact SWR. }
    split; [exact FRM|].
    exact (fk_place_new L RNG st LB m' 0 F AH').
Qed.

Theorem stack_malloc_run6aPFk_1 : stack_malloc_run6aPFk (AHP.AHEAP_P AIN.AHI) 1.
Proof.
  intros L RNG st LB m regs sp n ra Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn Hra R1 R2 R4 R10 RIMG RFK RSTK.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  unfold SM_STK in *.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp) by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
  pose proof (AFake_sm1gP.stack_malloc_1_gPw _ _ _ AIN.AHI_laws L RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@fp_regs fx) (@fp_csr fx) m st LB (sp - 4096) AHP0 MI) as K.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (sp - 4096) (bv_unsigned (reg_get regs 2))).
  { rewrite BSP. replace sp with (sp - 4096 + 4096) at 2 by lia. apply sm_mapped_stk; [exact MAP | lia | lia]. }
  specialize (K STK ltac:(lia) ltac:(rewrite BSP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.SM_STACK; lia)
                ltac:(rewrite BSP; lia)).
  specialize (K ltac:(rewrite R4; apply bv_eq; reflexivity)).
  specialize (K ltac:(rewrite BSP; replace (sp - (sp - 4096)) with 4096 by lia; exact RSTK) RIMG RFK).
                                                                                      
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sm1g.ASTKMALLOC1) m
                (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)) as E0.
  destruct K as (ms1 & RUNF & Q).
  destruct (CFk.mstepsF_eqv0F _ _ _ _ RUNF _ E0) as (ms2 & RUN & E1).
  unfold AFake_sm1gP.sm1g_postP in Q.
  destruct Q as (F & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & WM & GROW & MUB & FKK & BR).
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  rewrite sm_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
                                           
  pose proof HFK as (GE & _). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold AB.ablk, AB.KLS in G2.
  assert (SHE : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = shadow_of x) by (intros; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB; lia).
  exists (ms_regs ms2), m', F.
  split.
  { replace (zw (A_STKMALLOC 1)) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sm1g.ASTKMALLOC1) by (apply bv_eq; reflexivity).
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs).
    change s6a_segs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
    rewrite <- EQ. exact RUN. }
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !sm_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold AFI.FAKESZ in *. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, AFI.FAKESZ in *.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite BSP. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (sp - 4096) / 8 + 2147450880 + ((sp - 4096 + 4096 - 1) / 8 - (sp - 4096) / 8 + 1) <= sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : ABase.al_fake L / 8 + 1446400 <= (ABase.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (ABase.al_fake L + 11571200) / 8 <= (sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((sp - 4096) / 8) <= sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold AB.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  destruct BR as [(F0 & AH' & _) | (FP & F64 & FAB & AH' & FRM & SH')].
  - left. split; [exact F0| exact AH'].
  - right. split; [exact FP|]. split; [exact F64|]. split; [exact FAB|].
    split; [exact AH'|].
    assert (N8 : nshz F (AFI.fk_fsize 1) = 16%nat).
    { unfold nshz, AFI.fk_fsize. change (2 ^ (6 + 1)) with 128. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    destruct SH' as [[SWF SBA] SWR].
    split.
    { unfold shz0. rewrite N8, <- SHE.
      replace (repeat (Z_to_bv 8 0) 16) with (cells_bytes (map C8 (repeat (Z_to_bv 64 0) 2))) by (rewrite SmKit6a.cells_bytes_zeros6a; reflexivity). exact SBA. }
    split.
    { unfold shw. rewrite N8, <- SHE. exact SWR. }
    split; [exact FRM|].
    exact (fk_place_new L RNG st LB m' 1 F AH').
Qed.

Theorem stack_malloc_run6aPFk_2 : stack_malloc_run6aPFk (AHP.AHEAP_P AIN.AHI) 2.
Proof.
  intros L RNG st LB m regs sp n ra Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn Hra R1 R2 R4 R10 RIMG RFK RSTK.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  unfold SM_STK in *.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp) by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
  pose proof (AFake_sm2gP.stack_malloc_2_gPw _ _ _ AIN.AHI_laws L RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@fp_regs fx) (@fp_csr fx) m st LB (sp - 4096) AHP0 MI) as K.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (sp - 4096) (bv_unsigned (reg_get regs 2))).
  { rewrite BSP. replace sp with (sp - 4096 + 4096) at 2 by lia. apply sm_mapped_stk; [exact MAP | lia | lia]. }
  specialize (K STK ltac:(lia) ltac:(rewrite BSP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.SM_STACK; lia)
                ltac:(rewrite BSP; lia)).
  specialize (K ltac:(rewrite R4; apply bv_eq; reflexivity)).
  specialize (K ltac:(rewrite BSP; replace (sp - (sp - 4096)) with 4096 by lia; exact RSTK) RIMG RFK).
                                                                                      
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sm2g.ASTKMALLOC2) m
                (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)) as E0.
  destruct K as (ms1 & RUNF & Q).
  destruct (CFk.mstepsF_eqv0F _ _ _ _ RUNF _ E0) as (ms2 & RUN & E1).
  unfold AFake_sm2gP.sm2g_postP in Q.
  destruct Q as (F & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & WM & GROW & MUB & FKK & BR).
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  rewrite sm_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
                                           
  pose proof HFK as (GE & _). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold AB.ablk, AB.KLS in G2.
  assert (SHE : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = shadow_of x) by (intros; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB; lia).
  exists (ms_regs ms2), m', F.
  split.
  { replace (zw (A_STKMALLOC 2)) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sm2g.ASTKMALLOC2) by (apply bv_eq; reflexivity).
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs).
    change s6a_segs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
    rewrite <- EQ. exact RUN. }
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !sm_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold AFI.FAKESZ in *. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, AFI.FAKESZ in *.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite BSP. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (sp - 4096) / 8 + 2147450880 + ((sp - 4096 + 4096 - 1) / 8 - (sp - 4096) / 8 + 1) <= sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : ABase.al_fake L / 8 + 1446400 <= (ABase.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (ABase.al_fake L + 11571200) / 8 <= (sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((sp - 4096) / 8) <= sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold AB.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  destruct BR as [(F0 & AH' & _) | (FP & F64 & FAB & AH' & FRM & SH')].
  - left. split; [exact F0| exact AH'].
  - right. split; [exact FP|]. split; [exact F64|]. split; [exact FAB|].
    split; [exact AH'|].
    assert (N8 : nshz F (AFI.fk_fsize 2) = 32%nat).
    { unfold nshz, AFI.fk_fsize. change (2 ^ (6 + 2)) with 256. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    destruct SH' as [[SWF SBA] SWR].
    split.
    { unfold shz0. rewrite N8, <- SHE.
      replace (repeat (Z_to_bv 8 0) 32) with (cells_bytes (map C8 (repeat (Z_to_bv 64 0) 4))) by (rewrite SmKit6a.cells_bytes_zeros6a; reflexivity). exact SBA. }
    split.
    { unfold shw. rewrite N8, <- SHE. exact SWR. }
    split; [exact FRM|].
    exact (fk_place_new L RNG st LB m' 2 F AH').
Qed.

Theorem stack_malloc_run6aPFk_3 : stack_malloc_run6aPFk (AHP.AHEAP_P AIN.AHI) 3.
Proof.
  intros L RNG st LB m regs sp n ra Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn Hra R1 R2 R4 R10 RIMG RFK RSTK.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  unfold SM_STK in *.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp) by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
  pose proof (AFake_sm3gP.stack_malloc_3_gPw _ _ _ AIN.AHI_laws L RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@fp_regs fx) (@fp_csr fx) m st LB (sp - 4096) AHP0 MI) as K.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (sp - 4096) (bv_unsigned (reg_get regs 2))).
  { rewrite BSP. replace sp with (sp - 4096 + 4096) at 2 by lia. apply sm_mapped_stk; [exact MAP | lia | lia]. }
  specialize (K STK ltac:(lia) ltac:(rewrite BSP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.SM_STACK; lia)
                ltac:(rewrite BSP; lia)).
  specialize (K ltac:(rewrite R4; apply bv_eq; reflexivity)).
  specialize (K ltac:(rewrite BSP; replace (sp - (sp - 4096)) with 4096 by lia; exact RSTK) RIMG RFK).
                                                                                      
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sm3g.ASTKMALLOC3) m
                (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)) as E0.
  destruct K as (ms1 & RUNF & Q).
  destruct (CFk.mstepsF_eqv0F _ _ _ _ RUNF _ E0) as (ms2 & RUN & E1).
  unfold AFake_sm3gP.sm3g_postP in Q.
  destruct Q as (F & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & WM & GROW & MUB & FKK & BR).
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  rewrite sm_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
                                           
  pose proof HFK as (GE & _). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold AB.ablk, AB.KLS in G2.
  assert (SHE : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = shadow_of x) by (intros; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB; lia).
  exists (ms_regs ms2), m', F.
  split.
  { replace (zw (A_STKMALLOC 3)) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sm3g.ASTKMALLOC3) by (apply bv_eq; reflexivity).
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs).
    change s6a_segs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
    rewrite <- EQ. exact RUN. }
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !sm_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold AFI.FAKESZ in *. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, AFI.FAKESZ in *.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite BSP. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (sp - 4096) / 8 + 2147450880 + ((sp - 4096 + 4096 - 1) / 8 - (sp - 4096) / 8 + 1) <= sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : ABase.al_fake L / 8 + 1446400 <= (ABase.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (ABase.al_fake L + 11571200) / 8 <= (sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((sp - 4096) / 8) <= sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold AB.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  destruct BR as [(F0 & AH' & _) | (FP & F64 & FAB & AH' & FRM & SH')].
  - left. split; [exact F0| exact AH'].
  - right. split; [exact FP|]. split; [exact F64|]. split; [exact FAB|].
    split; [exact AH'|].
    assert (N8 : nshz F (AFI.fk_fsize 3) = 64%nat).
    { unfold nshz, AFI.fk_fsize. change (2 ^ (6 + 3)) with 512. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    destruct SH' as [[SWF SBA] SWR].
    split.
    { unfold shz0. rewrite N8, <- SHE.
      replace (repeat (Z_to_bv 8 0) 64) with (cells_bytes (map C8 (repeat (Z_to_bv 64 0) 8))) by (rewrite SmKit6a.cells_bytes_zeros6a; reflexivity). exact SBA. }
    split.
    { unfold shw. rewrite N8, <- SHE. exact SWR. }
    split; [exact FRM|].
    exact (fk_place_new L RNG st LB m' 3 F AH').
Qed.

Theorem stack_malloc_run6aPFk_5 : stack_malloc_run6aPFk (AHP.AHEAP_P AIN.AHI) 5.
Proof.
  intros L RNG st LB m regs sp n ra Hc AHP0 UAR SHBOK MI SPLO SPHI SHZ MAP Hn Hra R1 R2 R4 R10 RIMG RFK RSTK.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  unfold SM_STK in *.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp) by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
  pose proof (AFake_sm5gP.stack_malloc_5_gPw _ _ _ AIN.AHI_laws L RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@fp_regs fx) (@fp_csr fx) m st LB (sp - 4096) AHP0 MI) as K.
  assert (STK : Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m (sp - 4096) (bv_unsigned (reg_get regs 2))).
  { rewrite BSP. replace sp with (sp - 4096 + 4096) at 2 by lia. apply sm_mapped_stk; [exact MAP | lia | lia]. }
  specialize (K STK ltac:(lia) ltac:(rewrite BSP; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.SM_STACK; lia)
                ltac:(rewrite BSP; lia)).
  specialize (K ltac:(rewrite R4; apply bv_eq; reflexivity)).
  specialize (K ltac:(rewrite BSP; replace (sp - (sp - 4096)) with 4096 by lia; exact RSTK) RIMG RFK).
                                                                                      
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sm5g.ASTKMALLOC5) m
                (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs)) as E0.
  destruct K as (ms1 & RUNF & Q).
  destruct (CFk.mstepsF_eqv0F _ _ _ _ RUNF _ E0) as (ms2 & RUN & E1).
  unfold AFake_sm5gP.sm5g_postP in Q.
  destruct Q as (F & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & WM & GROW & MUB & FKK & BR).
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  rewrite sm_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
                                           
  pose proof HFK as (GE & _). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.AH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in GE.
  destruct GE as (G1 & G2 & G3 & _).
  unfold AB.ablk, AB.KLS in G2.
  assert (SHE : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = shadow_of x) by (intros; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB; lia).
  exists (ms_regs ms2), m', F.
  split.
  { replace (zw (A_STKMALLOC 5)) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AFake_sm5g.ASTKMALLOC5) by (apply bv_eq; reflexivity).
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs).
    change s6a_segs with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
    rewrite <- EQ. exact RUN. }
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !sm_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold fake_out, stk_out in Hx. cbn [app in_franges] in Hx.
    rewrite !SHE. unfold AFI.FAKESZ in *. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { intros a Ha Hf. apply FKK; [exact Ha|]. destruct Hf as [IF | (a' & IF & ->)]; [left; exact IF|].
    right. exists a'. split; [exact IF| rewrite SHE; reflexivity]. }
  split; [exact GROW|].
  split.
  { unfold stk_shz0, shz0 in SHZ |- *. eapply Arr.u8ro_transport; [exact SHZ | exact MUB |].
    rewrite repeat_length. cbn [Frame.disjoint_from]. rewrite !SHE. unfold shadow_of, SHB, nshz, AFI.FAKESZ in *.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen 11571200) with 1446400.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite BSP. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    assert (SPD : (sp - 4096) / 8 + 2147450880 + ((sp - 4096 + 4096 - 1) / 8 - (sp - 4096) / 8 + 1) <= sp / 8 + 2147450881)
      by (Z.div_mod_to_equations; lia).
    assert (FSD : ABase.al_fake L / 8 + 1446400 <= (ABase.al_fake L + 11571200) / 8) by (Z.div_mod_to_equations; lia).
    assert (FS8 : (ABase.al_fake L + 11571200) / 8 <= (sp - 4096) / 8) by (apply Z.div_le_mono; lia).
    assert (SP8 : sp / 8 <= 2 ^ 47 / 8) by (apply Z.div_le_mono; lia).
    assert (SPL : 8 * ((sp - 4096) / 8) <= sp - 4096) by (apply Z.mul_div_le; lia).
    change (2 ^ 47 / 8) with 17592186044416 in SP8.
    unfold AB.AIMG_HI in G2.
    repeat split; try exact I; lia. }
  split; [exact MI'|].
  destruct BR as [(F0 & AH' & _) | (FP & F64 & FAB & AH' & FRM & SH')].
  - left. split; [exact F0| exact AH'].
  - right. split; [exact FP|]. split; [exact F64|]. split; [exact FAB|].
    split; [exact AH'|].
    assert (N8 : nshz F (AFI.fk_fsize 5) = 256%nat).
    { unfold nshz, AFI.fk_fsize. change (2 ^ (6 + 5)) with 2048. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    destruct SH' as [[SWF SBA] SWR].
    split.
    { unfold shz0. rewrite N8, <- SHE.
      replace (repeat (Z_to_bv 8 0) 256) with (cells_bytes (map C8 (repeat (Z_to_bv 64 0) 32))) by (rewrite SmKit6a.cells_bytes_zeros6a; reflexivity). exact SBA. }
    split.
    { unfold shw. rewrite N8, <- SHE. exact SWR. }
    split; [exact FRM|].
    exact (fk_place_new L RNG st LB m' 5 F AH').
Qed.

                                          
Theorem stack_malloc_run6aPFk_all : forall c, stkm_class c -> stack_malloc_run6aPFk (AHP.AHEAP_P AIN.AHI) c.
Proof.
  intros c [-> | [-> | [-> | [-> | ->]]]].
  - exact stack_malloc_run6aPFk_0.
  - exact stack_malloc_run6aPFk_1.
  - exact stack_malloc_run6aPFk_2.
  - exact stack_malloc_run6aPFk_3.
  - exact stack_malloc_run6aPFk_5.
Qed.

Lemma ms_eqv0_refl6 : forall ms, RE.ms_eqv0 ms ms.
Proof. intros ms. split; [apply RE.regs_eqv0_refl | repeat split]. Qed.

Lemma getr_eqv0 : forall R R' r, RE.regs_eqv0 R R' -> getr R r = getr R' r.
Proof.
  intros R R' r H. unfold getr. destruct (bv_eqb r 0%bv) eqn:E; [reflexivity|].
  apply H. change (is_x0 r) with (bv_eqb r 0%bv). exact E.
Qed.

                                                                                                                    
                                                                                                                        
                               
Theorem stack_malloc_run6aP_all : forall c, stkm_class c -> stack_malloc_run6aP (AHP.AHEAP_P AIN.AHI) c.
Proof.
  intros c HC L RNG st LB m regs sp n ra Hc AHP0 UO SB MI S1 S2 SZ MP N RA R1 R2 R4 R10.
  pose proof AHP0 as (ALO & ARNG & REP & HFK).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.alayout_stack L ALO) as (SK1 & SK2 & SK3).
  pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.RunDraw.atop_range as ATR.
  assert (AHPF : AHP.AHEAP_P AIN.AHI L FPALL st LB m).
  { split; [exact ALO|]. split; [eapply AHP.arng_mono; [|exact ARNG]; intros b j _; exact I|]. split; [exact REP | exact HFK]. }
  pose proof AHPF as (_ & ARF & _).
  destruct ARF as (A1 & _ & _ & _ & _ & _ & A7 & A8 & A9 & _).
  unfold SM_STK in *.
  assert (RS : ExecF.rng FPALL (sp - 4096) 4096) by (split; [lia|]; split; [lia|]; intros; exact I).
  destruct (stack_malloc_run6aPFk_all c HC L FPALL st LB m regs sp n ra Hc AHPF UO SB MI S1 S2 SZ MP N RA R1 R2 R4 R10
              A1 (conj A7 (conj A8 A9)) RS)
    as (regs' & m' & F & RUN & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & BR).
                                                                                   
  destruct (RE.mstepsF_eqv0 _ _ _ _ RUN _ (ms_eqv0_refl6 _)) as (ms2 & RUN2 & E2).
  pose proof (RE.eqv0_MS_mkst fx regs' ra m' s6a_rom ms2 E2) as EQ.
  destruct E2 as (ER & _).
  exists (ms_regs ms2), m', F.
  split; [rewrite <- EQ; exact RUN2|].
  split; [rewrite <- (ER 10%bv eq_refl); exact K1|].
  split; [rewrite <- (ER 2%bv eq_refl); exact K2|].
  split; [intros r Hr; rewrite <- (getr_eqv0 _ _ r ER); exact (K3 r Hr)|].
  do 5 (split; [assumption|]).
  destruct BR as [(F0 & AH') | (P0 & P1 & P2 & AH' & REST)].
  - left. split; [exact F0|]. destruct AH' as (ALO' & _ & REP' & HFK'). exact (conj ALO' (conj ARNG (conj REP' HFK'))).
  - right. split; [exact P0|]. split; [exact P1|]. split; [exact P2|].
    split; [destruct AH' as (ALO' & _ & REP' & HFK'); exact (conj ALO' (conj ARNG (conj REP' HFK')))|].
    exact REST.
Qed.

End FXG.
