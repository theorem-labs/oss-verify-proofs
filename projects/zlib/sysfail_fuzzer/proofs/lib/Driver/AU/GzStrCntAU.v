(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS StackA ShadowWrA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU StrErrorStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation lsan_cnt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StrErrorStmtSAU.lsan_cnt.

Section GzStrCntAU.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.

  

  Definition GZA_STRCNT_KEEP : Prop :=
    forall (tp : word) (m m' : mem) (cnt : word),
      tp = Z_to_bv 64 RATPA ->
      Frame.munch [(lsan_cnt tp, lsan_cnt tp + 4)] m m' -> Frame.wmono psegsS m m' -> Mem.mem_inv psegsS m' ->
      Step.rw_cells psegsS m (lsan_cnt tp) [C4 cnt] -> Step.rw_cells psegsS m' (lsan_cnt tp) [C4 cnt] ->
      (forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock), AHEAPS L RNG s LBs m -> AHEAPS L RNG s LBs m')
      /\ (forall B : Z, rauxv_okA m B -> rauxv_okA m' B)
      /\ (forall d : DSA, sched_rep m d -> sched_rep m' d)
      /\ (forall s : SysState.sysS, sys_cellsA m s -> sys_cellsA m' s)
      /\ (rt_cellsS m -> rt_cellsS m')
      /\ (glob_shzS m -> glob_shzS m')
      /\ (forall (LBs : list ablock) (sp : Z) (X : Z -> Prop),
            lsan_cnt tp + 4 <= sp ->
            (forall b : ablock, In b LBs -> lsan_cnt tp + 4 <= ab_addr b) ->
            apresS LBs sp X m m').

  #[local] Abbreviation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).

  

  Lemma gz_strcnt_postA :
    GZA_STRCNT_KEEP -> GzCallAU.GZA_APRES_TRANS apresS -> GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS ->
    forall (D : Z) (sp tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3) (FK : list ablock)
           (X : Z -> Prop) (lo B : Z) (m0 m m' : mem) (st0 st : PStateA) (d : DSA) (fc : bv 32) (cnt : word),
      tp = Z_to_bv 64 RATPA ->
      lsan_cnt tp + 4 <= lo -> lsan_cnt tp + 4 <= bv_unsigned sp ->
      (errno_addrA tp + 4 <= lsan_cnt tp \/ lsan_cnt tp + 4 <= errno_addrA tp) ->
      lsan_cnt tp + 4 <= AddrAUS.img_hi -> 0 <= bv_unsigned sp - D ->
      AHEAPS L RNG (DUA.ModelA.psa_m st0) (GzCallAU.gz_blocksA LB LBL FK) m0 ->
      cpostA D sp tp L RNG LB LBL FK X lo m0 st d m LBL' fc B RNG' ->
      Frame.munch [(lsan_cnt tp, lsan_cnt tp + 4)] m m' -> Frame.wmono psegsS m m' -> Mem.mem_inv psegsS m' ->
      Step.rw_cells psegsS m (lsan_cnt tp) [C4 cnt] -> Step.rw_cells psegsS m' (lsan_cnt tp) [C4 cnt] ->
      cpostA D sp tp L RNG LB LBL FK X lo m0 st d m' LBL' fc B RNG'.
  Proof.
    intros KEEP TR ABV D sp tp L RNG RNG' LB LBL LBL' FK X lo B m0 m m' st0 st d fc cnt E PLO PSP PER PIM PD AH0
           ((FPK & MI & STK & RX & AH & LR & AP & SC & EC & SR & KP & RT & GL & SZ & SW) & XP & ND & IDS) MU WM MI' C C'.
    destruct (KEEP tp m m' cnt E MU WM MI' C C') as (KA & KR & KS & KY & KT & KG & KW).
    assert (ISH : AddrAUS.img_hi <= SHB) by (vm_compute; discriminate).
     
    assert (BLK : forall b : ablock, In b (GzCallAU.gz_blocksA LB LBL FK) -> lsan_cnt tp + 4 <= ab_addr b).
    { intros b Hb. pose proof (ABV L RNG (DUA.ModelA.psa_m st0) _ m0 b AH0 Hb) as HI. lia. }
    split; [| split; [exact XP | split; [exact ND | exact IDS]]].
    split; [exact FPK |]. split; [exact MI' |].
    split; [apply (Frame.stk_transport_disjoint psegsS _ m m' lo (bv_unsigned sp) STK MU WM); cbn; lia |].
    split; [exact (KR _ RX) |]. split; [exact (KA _ _ _ _ AH) |]. split; [exact LR |].
    split; [exact (TR _ _ _ m0 m m' AP (KW _ _ _ PSP BLK)) |].
    split; [exact (KY _ SC) |].
    split; [apply (Frame.rw_cells_transport psegsS _ m m' _ _ EC MU WM); cbn; lia |].
    split; [exact (KS _ SR) |]. split; [exact KP |]. split; [exact (KT RT) |]. split; [exact (KG GL) |].
    assert (S0 : 0 <= Z.shiftr (bv_unsigned sp - D) 3) by (apply Z.shiftr_nonneg; lia).
    split.
    - unfold StackA.stk_shz0, shz0, u8ro in SZ |- *.
      eapply GzHandleSAU.bytes_at_munch_out; [exact SZ | exact MU |].
      intros i Hi. cbn [Frame.outside]. split; [| exact I]. intros Hr.
      unfold shadow_of in Hr. lia.
    - unfold ShadowWrA.stk_shw, ShadowWrA.shw, Mem.wr_at in SW |- *.
      destruct SW as (W0 & W1 & W2). split; [exact W0 |]. split; [exact W1 |].
      intros k Hk. apply WM. exact (W2 k Hk).
  Qed.
End GzStrCntAU.
