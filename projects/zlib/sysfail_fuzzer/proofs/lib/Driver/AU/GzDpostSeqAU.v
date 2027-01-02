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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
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
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Section ShRuns.
  Variable segs : list Segment.

  Lemma u8ro_rep_sub : forall (m : mem) (A A' : Z) (z : byte) (n n' : nat),
    u8ro segs m A (repeat z n) -> A <= A' -> A' + Z.of_nat n' <= A + Z.of_nat n -> u8ro segs m A' (repeat z n').
  Proof.
    intros m A A' z n n' (H0 & H1 & H2) HA HB. rewrite repeat_length in H1, H2.
    unfold u8ro, Mem.bytes_at. rewrite repeat_length.
    split; [lia|]. split; [lia|].
    intros i Hi. specialize (H2 (Z.to_nat (A' - A) + i)%nat ltac:(lia)).
    replace (A + Z.of_nat (Z.to_nat (A' - A) + i)) with (A' + Z.of_nat i) in H2 by lia.
    rewrite H2. rewrite !nth_error_repeat by lia. reflexivity.
  Qed.

  Lemma u8ro_rep_join : forall (m : mem) (A : Z) (z : byte) (n1 n2 : nat),
    u8ro segs m A (repeat z n1) -> u8ro segs m (A + Z.of_nat n1) (repeat z n2) -> u8ro segs m A (repeat z (n1 + n2)).
  Proof.
    intros m A z n1 n2 (H0 & H1 & H2) (K0 & K1 & K2). rewrite repeat_length in H1, H2, K1, K2.
    unfold u8ro, Mem.bytes_at. rewrite repeat_length.
    split; [lia|]. split; [lia|].
    intros i Hi. rewrite nth_error_repeat by lia.
    destruct (Nat.ltb_spec i n1) as [L|L].
    - rewrite (H2 i L). apply nth_error_repeat. exact L.
    - specialize (K2 (i - n1)%nat ltac:(lia)).
      replace (A + Z.of_nat n1 + Z.of_nat (i - n1)) with (A + Z.of_nat i) in K2 by lia.
      rewrite K2. apply nth_error_repeat. lia.
  Qed.

  Lemma u8ro_agree : forall (m m' : mem) (A : Z) (bs : list byte),
    u8ro segs m A bs -> (forall i, 0 <= i < Z.of_nat (length bs) -> m' (Mem.wa (A + i)) = m (Mem.wa (A + i))) ->
    u8ro segs m' A bs.
  Proof.
    intros m m' A bs (H0 & H1 & H2) AG. split; [exact H0|]. split; [exact H1|].
    intros i Hi. rewrite <- (H2 i Hi). unfold Mem.mrd. rewrite (AG (Z.of_nat i)) by lia. reflexivity.
  Qed.

  Lemma wr_at_subA : forall (m : mem) a n a' n',
    Mem.wr_at segs m a n -> a <= a' -> a' + n' <= a + n -> Mem.wr_at segs m a' n'.
  Proof.
    intros m a n a' n' (H0 & H1 & H2) HA HB. split; [lia|]. split; [lia|].
    intros i Hi. replace (a' + i) with (a + (a' - a + i)) by lia. apply H2. lia.
  Qed.

  Lemma wr_at_joinA : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 ->
    Mem.wr_at segs m a n1 -> Mem.wr_at segs m (a + n1) n2 -> Mem.wr_at segs m a (n1 + n2).
  Proof.
    intros m a n1 n2 N1 N2 (H0 & H1 & H2) (K0 & K1 & K2). split; [lia|]. split; [lia|].
    intros i Hi. destruct (Z_lt_le_dec i n1) as [L|L]; [apply H2; lia|].
    replace (a + i) with (a + n1 + (i - n1)) by lia. apply K2. lia.
  Qed.

  Lemma wr_at_agree : forall (m m' : mem) a n, Mem.wr_at segs m a n ->
    (forall i, 0 <= i < n -> wview segs m (Mem.wa (a + i)) <> None -> wview segs m' (Mem.wa (a + i)) <> None) ->
    Mem.wr_at segs m' a n.
  Proof.
    intros m m' a n (H0 & H1 & H2) AG. split; [exact H0|]. split; [exact H1|].
    intros i Hi. exact (AG i Hi (H2 i Hi)).
  Qed.

  Lemma nshz_val : forall P len, 0 <= P -> 0 < len -> Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
  Proof.
    intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id; [reflexivity|]. Z.div_mod_to_equations. lia.
  Qed.

  Lemma shadow_of_val : forall x, shadow_of x = x / 8 + SHB.
  Proof. intros x. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

   
  Definition shok (m : mem) (a n : Z) : Prop := shz0 segs m a n /\ ShadowWrA.shw segs m a n.

  Lemma shok_sub : forall (m : mem) a n a' n',
    shok m a n -> 0 <= a -> a <= a' -> 0 < n' -> a' + n' <= a + n -> shok m a' n'.
  Proof.
    intros m a n a' n' [Z0 W0] HA HA' HN HB. unfold shok, shz0, ShadowWrA.shw in *.
    pose proof (nshz_val a n HA ltac:(lia)) as E1. pose proof (nshz_val a' n' ltac:(lia) HN) as E2.
    rewrite (shadow_of_val a) in Z0, W0. rewrite (shadow_of_val a').
    split.
    - apply (u8ro_rep_sub m (a / 8 + SHB) (a' / 8 + SHB) _ _ _ Z0); [Z.div_mod_to_equations; lia|].
      rewrite E1, E2. Z.div_mod_to_equations. lia.
    - apply (wr_at_subA m (a / 8 + SHB) _ (a' / 8 + SHB) _ W0); [Z.div_mod_to_equations; lia|].
      rewrite E1, E2. Z.div_mod_to_equations. lia.
  Qed.

  Lemma shok_join : forall (m : mem) a q e, 0 <= a -> a < q -> q < e -> q mod 8 = 0 ->
    shok m a (q - a) -> shok m q (e - q) -> shok m a (e - a).
  Proof.
    intros m a q e HA HQ HE HM [Z1 W1] [Z2 W2]. unfold shok, shz0, ShadowWrA.shw in *.
    pose proof (nshz_val a (q - a) HA ltac:(lia)) as E1. pose proof (nshz_val q (e - q) ltac:(lia) ltac:(lia)) as E2.
    pose proof (nshz_val a (e - a) HA ltac:(lia)) as E3.
    rewrite (shadow_of_val a) in *. rewrite (shadow_of_val q) in Z2, W2.
    assert (EQ : q / 8 + SHB = a / 8 + SHB + Z.of_nat (nshz a (q - a))) by (rewrite E1; Z.div_mod_to_equations; lia).
    assert (EN : nshz a (e - a) = (nshz a (q - a) + nshz q (e - q))%nat).
    { apply Nat2Z.inj. rewrite Nat2Z.inj_add, E1, E2, E3. Z.div_mod_to_equations. lia. }
    rewrite EN. rewrite EQ in Z2, W2. split.
    - apply u8ro_rep_join; assumption.
    - rewrite Nat2Z.inj_add. apply wr_at_joinA; try lia; assumption.
  Qed.

  Lemma shok_agree : forall (m m' : mem) a n, shok m a n ->
    (forall x, shadow_of a <= x < shadow_of a + Z.of_nat (nshz a n) ->
       m' (Mem.wa x) = m (Mem.wa x) /\ (wview segs m (Mem.wa x) <> None -> wview segs m' (Mem.wa x) <> None)) ->
    shok m' a n.
  Proof.
    intros m m' a n [Z0 W0] AG. unfold shok, shz0, ShadowWrA.shw in *. split.
    - apply (u8ro_agree m m' _ _ Z0). intros i Hi. rewrite repeat_length in Hi. apply AG. lia.
    - apply (wr_at_agree m m' _ _ W0). intros i Hi. apply AG. lia.
  Qed.

  Lemma shok_castA : forall (m : mem) a n a' n', a = a' -> n = n' -> shok m a n -> shok m a' n'.
  Proof. intros m a n a' n' -> -> H. exact H. Qed.

   
  Lemma shrun_rep : forall a n x, 0 <= a -> 0 < n -> shadow_of a <= x < shadow_of a + Z.of_nat (nshz a n) ->
    exists y, a <= y < a + n /\ x = shadow_of y.
  Proof.
    intros a n x HA HN Hx. rewrite (nshz_val a n HA HN) in Hx. rewrite (shadow_of_val a) in Hx.
    destruct (Z.eq_dec x (a / 8 + SHB)) as [J0|J0].
    - exists a. split; [lia|]. rewrite (shadow_of_val a). exact J0.
    - exists (8 * (x - SHB)). split.
      + Z.div_mod_to_equations. lia.
      + rewrite shadow_of_val. replace (8 * (x - SHB)) with ((x - SHB) * 8) by lia. rewrite Z.div_mul by lia. lia.
  Qed.
End ShRuns.

Section GzDpostSeqA.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variables (img_lo img_hi : Z).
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
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable LOCPS : Z.

  #[local] Abbreviation cpreA :=
    (@GzCallAU.gz_call_preA rc psegsS img_lo img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA
       rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsS).
  #[local] Abbreviation PRE_FRAME :=
    (@GzCallAU.GZA_PRE_FRAME rc psegsS img_lo img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA
       rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation SYS_PRE := (GzCallAU.GZA_SYS_PRE psegsS sys_preA sys_cellsA).
  #[local] Abbreviation ERRNO_CELL := (GzCallAU.GZA_ERRNO_CELL psegsS errno_preA errno_addrA).
  #[local] Abbreviation AHEAP_BELOW := (@GzCallAU.GZA_AHEAP_BELOW rc AHEAPS).
  #[local] Abbreviation APRES_STK := (@GzCallAU.GZA_APRES_STK rc psegsS apresS).

   
  Definition gz_call_post_frameA_stmt : Prop :=
    PRE_FRAME -> SYS_PRE -> ERRNO_CELL -> AHEAP_BELOW -> APRES_STK ->
    forall (D TICKS : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
           (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      chg lo (bv_unsigned sp) m m' -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
      cpostA D sp tp L RNG LB LBL FK X lo m st d m' LBL fc B RNG.

   
  Definition gz_call_pre_pushA_stmt : Prop :=
    PRE_FRAME -> SYS_PRE -> GzCallAU.GZA_SYS_PUSH psegsS sys_preA -> GzCallAU.GZA_ERRNO_PUSH errno_preA ->
    forall (D TICKS D' TICKS' : Z) (L : alayout) (RNG : footprint) (m m1 : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (ra ra' sp tp : word) (fc : bv 32) (q lo B : Z),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      0 < D' -> bv_unsigned sp - D <= q - D' -> q <= bv_unsigned sp -> lo <= q -> (bv_unsigned sp - q) mod 16 = 0 ->
      TICKS' <= TICKS -> bv_unsigned ra' mod 2 = 0 ->
      chg q (bv_unsigned sp) m m1 -> mem_inv psegsS m1 -> stk psegsS m1 lo q ->
      cpreA D' TICKS' L RNG m1 st d LB LBL FK ra' (Z_to_bv 64 q) tp fc lo B.

  Lemma gz_call_post_frameA : gz_call_post_frameA_stmt.
  Proof.
    intros HPF L1 L2 L3 L5 D TICKS L RNG m m' st d LB LBL FK ra sp tp fc lo B X Hpre CHG MI' ST'.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    pose proof (HPF D TICKS L RNG m m' st d LB LBL FK ra sp tp fc lo B Hpre LD MI' CHG) as Hpre'.
    destruct Hpre' as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16) _].
    unfold GzCallAU.GZA_PAGE in P9.
    unfold GzCallAU.gz_call_postA, GzCallAU.gz_xpostA, GzCallAU.gz_dpostA.
    split; [| split; [exact X4 | split; [exact P3 | exact X11]]].
    split; [apply AFpZone.fpk_refl|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact Q4|]. split; [exact Q1|]. split; [exact P2|].
    split; [apply (L5 _ lo (bv_unsigned sp) _ m m'); [lia | intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb))) | exact CHG]|].
    split; [exact (proj1 (L1 _ _ _ _ _ _ Q6))|].
    split; [exact (L2 _ _ _ _ _ Q7)|].
    split; [exact Q8|].
    split; [exact (fun k Hk => or_introl Hk)|].
    split; [exact Q11|]. split; [exact Q12|]. split; [exact Q13 | exact Q14].
  Qed.

  Lemma gz_call_pre_pushA : gz_call_pre_pushA_stmt.
  Proof.
    intros HPF L1 LSP LEP D TICKS D' TICKS' L RNG m m1 st d LB LBL FK ra ra' sp tp fc q lo B Hpre HD' HW HQ HLQ H16 HT
      HRA CHG MI1 ST1.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) _].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    assert (CHG0 : chg lo (bv_unsigned sp) m m1).
    { destruct CHG as [WM EQ]. split; [exact WM|]. intros x Hx. apply EQ. lia. }
    pose proof (HPF D TICKS L RNG m m1 st d LB LBL FK ra sp tp fc lo B Hpre LD MI1 CHG0) as Hpre'.
    destruct Hpre' as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16)
                       (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR. unfold GzCallAU.GZA_PAGE in Q9.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (BQ : bv_unsigned (Z_to_bv 64 q) = q) by (change (Z_to_bv 64 q) with (Mem.wa q); apply wa_unsigned; lia).
    assert (SK : shok psegsS m1 (bv_unsigned sp - D) D) by exact (conj Q13 Q14).
    destruct (shok_sub psegsS m1 (bv_unsigned sp - D) D (q - D') D' SK ltac:(lia) HW HD' ltac:(lia)) as [SZ SW].
    split.
    - unfold GzCallAU.gz_dpreA. rewrite BQ.
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [lia|].
      split; [exact (LSP D D' m1 _ sp tp lo q Q6 ltac:(lia) ltac:(lia) HW HQ HLQ ST1)|].
      split; [exact (LEP D D' m1 sp tp _ q Q7 ltac:(lia) HW HQ)|].
      split; [exact Q8|]. split; [exact Q9|]. split; [exact Q10|]. split; [exact Q11|]. split; [exact Q12|].
      split; [exact SZ|]. split; [exact SW|]. split; [exact Q15 | exact Q16].
    - unfold GzCallAU.gz_xpreA. rewrite BQ.
      split; [exact Y1|]. split; [Z.div_mod_to_equations; lia|]. split; [exact HRA|]. split; [exact Y4|].
      split; [exact Y5|]. split; [exact Y6|]. split; [exact Y7|]. split; [exact Y8|]. split; [lia|].
      split; [exact Y10|]. split; [exact Y11|]. split; [lia|]. split; [exact Y13 | exact Y14].
  Qed.

   
  Lemma chg_sameA : forall l h (m m' : mem) a, chg l h m m' -> 0 <= a < 2 ^ 64 -> ~ (l <= a < h) ->
    m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsS m (Mem.wa a) <> None -> wview psegsS m' (Mem.wa a) <> None).
  Proof.
    intros l h m m' a [WM EQ] Ha Hn. split; [| apply WM]. apply EQ. rewrite wa_unsigned by lia. exact Hn.
  Qed.

  Lemma chg_munchA : forall l h (m m' : mem), chg l h m m' -> Frame.munch [(l, h)] m m'.
  Proof. intros l h m m' [_ EQ] x Hx. cbn in Hx. apply EQ. tauto. Qed.

  Lemma chg_stk_belowA : forall l h (m m' : mem) lo hi, chg l h m m' -> stk psegsS m lo hi -> hi <= l ->
    stk psegsS m' lo hi.
  Proof.
    intros l h m m' lo hi CHG (S0 & S1 & S2) HL. split; [exact S0|]. split; [exact S1|].
    intros a Ha. destruct (S2 a Ha) as [Hw (b & Hb)].
    destruct (chg_sameA l h m m' a CHG ltac:(lia) ltac:(lia)) as [E W]. split; [exact (W Hw)|].
    exists b. unfold Mem.mrd in *. rewrite E. exact Hb.
  Qed.

   
  Lemma atop_hmA : HIGHMEM_LO <= ATOP + 4096.
  Proof. pose proof (@ATOP_lo rc) as H. unfold HIGHMEM_LO. lia. Qed.

   
  Lemma sh_addrA : forall y, 0 <= y < 2 ^ 47 -> 0 <= shadow_of y < 2 ^ 64.
  Proof. intros y Hy. rewrite shadow_of_val. unfold SHB. Z.div_mod_to_equations. lia. Qed.

  Lemma sh_off_hmA : forall l h y, HIGHMEM_LO <= l -> h <= 2 ^ 47 -> HIGHMEM_LO <= y < 2 ^ 47 ->
    ~ (l <= shadow_of y < h).
  Proof.
    intros l h y HL HH Hy Hs.
    apply (shadow_apart y 1 l (h - l) y); [right; lia | right; lia | lia | lia].
  Qed.

   
  Lemma shok_chgA : forall l h (m m' : mem) a n, chg l h m m' -> HIGHMEM_LO <= l -> h <= 2 ^ 47 ->
    HIGHMEM_LO <= a -> 0 < n -> a + n <= 2 ^ 47 -> shok psegsS m a n -> shok psegsS m' a n.
  Proof.
    intros l h m m' a n CHG HL HH HA HN HE SK. unfold HIGHMEM_LO in HA.
    apply (shok_agree psegsS m m' a n SK). intros x Hx.
    destruct (shrun_rep a n x ltac:(lia) HN Hx) as (y & Hy & ->).
    apply (chg_sameA l h m m' _ CHG (sh_addrA y ltac:(lia))).
    apply sh_off_hmA; [exact HL | exact HH | unfold HIGHMEM_LO; lia].
  Qed.

  #[local] Abbreviation AHEAP_FRAME := (@GzCallAU.GZA_AHEAP_FRAME rc psegsS AHEAPS).
  #[local] Abbreviation RAUXV_FRAME := (@GzCallAU.GZA_RAUXV_FRAME rc psegsS rauxv_okA).
  #[local] Abbreviation SCHED_FRAME := (@GzCallAU.GZA_SCHED_FRAME rc psegsS sched_rep).
  #[local] Abbreviation RT_FRAME := (@GzCallAU.GZA_RT_FRAME rc psegsS rt_cellsS).
  #[local] Abbreviation GLOB_FRAME := (@GzCallAU.GZA_GLOB_FRAME rc psegsS glob_shzS).
  #[local] Abbreviation SYS_WR := (@GzCallAU.GZA_SYS_WR rc psegsS AHEAPS sys_cellsA).
  #[local] Abbreviation ERRNO_WR := (@GzCallAU.GZA_ERRNO_WR rc psegsS AHEAPS errno_addrA RATPA).
  #[local] Abbreviation APRES_TRANS := (GzCallAU.GZA_APRES_TRANS apresS).
  #[local] Abbreviation APRES_MONO := (GzCallAU.GZA_APRES_MONO apresS).
  #[local] Abbreviation APRES_CLIENT := (GzCallAU.GZA_APRES_CLIENT psegsS apresS aclientS).
  #[local] Abbreviation ACLIENT_STKSH := (GzCallAU.GZA_ACLIENT_STKSH aclientS).
  #[local] Abbreviation XSYS_OFF_STKSH := (@GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA).
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation blocksA := GzCallAU.gz_blocksA.

  

  Definition gz_call_post_seqA_stmt : Prop :=
    AHEAP_FRAME -> AHEAP_BELOW -> APRES_STK -> RAUXV_FRAME -> SCHED_FRAME -> RT_FRAME -> GLOB_FRAME -> SYS_PRE ->
    SYS_WR -> ERRNO_WR -> APRES_TRANS -> APRES_MONO -> APRES_CLIENT -> ACLIENT_STKSH -> XSYS_OFF_STKSH ->
    forall (D Dk TICKS : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
           (FK : list ablock) (ra sp sp_k tp : word) (fc fc' : bv 32) (lo B : Z) (m1 m2 m' : mem)
           (Xk X : Z -> Prop) (st' : PStateA) (d' : DSA) (LBL' : list ablk3) (RNG' : footprint),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      bv_unsigned sp_k < bv_unsigned sp -> bv_unsigned sp_k - Dk = bv_unsigned sp - D -> 0 < Dk ->
      bv_unsigned sp_k mod 8 = 0 ->
      chg (bv_unsigned sp_k) (bv_unsigned sp) m m1 ->
      cpostA Dk sp_k tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL' fc' B RNG' ->
      chg (bv_unsigned sp_k) (bv_unsigned sp) m2 m' -> mem_inv psegsS m' ->
      stk psegsS m' (bv_unsigned sp_k) (bv_unsigned sp) ->
      (forall a, Xk a -> X a) -> (forall a, bv_unsigned sp_k <= a < bv_unsigned sp -> ~ Xk (shadow_of a)) ->
      cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.

  Lemma gz_call_post_seqA : gz_call_post_seqA_stmt.
  Proof.
    intros AHF AHB APS RXF SCF RTF GLF L1 SYW ERW TR MO CL CS XO
      D Dk TICKS L RNG m st d LB LBL FK ra sp sp_k tp fc fc' lo B m1 m2 m' Xk X st' d' LBL' RNG'
      Hpre HK HDK HD0 H8 CHG1 Hpost CHG2 MI' STF XS XSH.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    unfold GzCallAU.GZA_PAGE in *. pose proof atop_hmA as HM.
    set (spk := bv_unsigned sp_k) in *. set (spz := bv_unsigned sp) in *.
    assert (R1 : lo <= spk /\ spz <= 2 ^ 47 /\ HIGHMEM_LO <= spk - Dk /\ ATOP + 4096 <= spk) by lia.
    destruct R1 as (LK & S47 & HMK & APK).
    assert (BLW : forall b, In b (blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (AHB _ _ _ _ _ _ P1 Hb)))).
    pose proof (chg_munchA _ _ _ _ CHG2) as MU2.
    assert (WOK : GzCallAU.gz_wr_okA (blocksA LB LBL' FK) spk spz [(spk, spz)]).
    { constructor; [| constructor]. left. cbn [fst snd]. lia. }
     
    assert (SKA : shok psegsS m' (spk - Dk) Dk).
    { apply (shok_chgA spk spz m2 m' (spk - Dk) Dk CHG2); [unfold HIGHMEM_LO in *; lia | exact S47 | exact HMK
                                                          | exact HD0 | lia | exact (conj SZ2 SW2)]. }
    assert (SKB : shok psegsS m' spk (spz - spk)).
    { assert (SK0 : shok psegsS m (spz - D) D) by exact (conj P13 P14).
      assert (SK1 : shok psegsS m spk (spz - spk))
        by (apply (shok_sub psegsS m (spz - D) D spk (spz - spk) SK0); unfold HIGHMEM_LO in *; lia).
      assert (SK2 : shok psegsS m1 spk (spz - spk))
        by (apply (shok_chgA spk spz m m1 spk (spz - spk) CHG1); unfold HIGHMEM_LO in *; try lia; exact SK1).
      assert (SK3 : shok psegsS m2 spk (spz - spk)).
      { apply (shok_agree psegsS m1 m2 spk (spz - spk) SK2). intros x Hx.
        destruct (shrun_rep spk (spz - spk) x ltac:(unfold HIGHMEM_LO in *; lia) ltac:(lia) Hx) as (y & Hy & ->).
        apply (CL _ spk _ m1 m2 (shadow_of y) AP2 (sh_addrA y ltac:(unfold HIGHMEM_LO in *; lia))).
        - apply CS; lia.
        - intros [HX | HX]; [exact (XSH y ltac:(lia) HX)|].
          rewrite X1 in HX. apply (XO _ y HX); [unfold HIGHMEM_LO in *; lia | reflexivity]. }
      apply (shok_chgA spk spz m2 m' spk (spz - spk) CHG2); unfold HIGHMEM_LO in *; try lia; exact SK3. }
    assert (SKJ : shok psegsS m' (spz - D) D).
    { assert (EJ : shok psegsS m' (spk - Dk) (spz - (spk - Dk))).
      { apply (shok_join psegsS m' (spk - Dk) spk spz); [unfold HIGHMEM_LO in *; lia | lia | lia | exact H8 | |exact SKB].
        replace (spk - (spk - Dk)) with Dk by lia. exact SKA. }
      assert (E1 : spz - D = spk - Dk) by lia. assert (E2 : D = spz - (spk - Dk)) by lia.
      rewrite E1. rewrite E2. exact EJ. }
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact FPK|]. split; [exact MI'|].
    split.
    { apply (Frame.stk_merge psegsS m' lo spk spz); [| exact STF | lia].
      apply (chg_stk_belowA spk spz m2 m' lo spk CHG2 STK2). lia. }
    split; [apply (RXF m2 m' B spk spz RX2); [lia | lia | exact CHG2]|].
    split; [apply (AHF L RNG' _ _ m2 m' spk spz AH2); [unfold GzCallAU.GZA_PAGE; lia | exact S47 | exact CHG2]|].
    split; [exact LR2|].
    split.
    { apply (TR _ _ _ m m1 m').
      - apply (APS _ spk spz _ m m1); [lia | exact BLW | exact CHG1].
      - apply (TR _ _ _ m1 m2 m').
        + apply (MO _ spk spz _ _ m1 m2 AP2); [lia|].
          intros a [Ha | Ha]; [left; exact (XS a Ha) | right; exact Ha].
        + apply (APS _ spk spz _ m2 m'); [lia | exact BLW | exact CHG2]. }
    split; [apply (SYW L RNG' _ _ m2 m' spk spz [(spk, spz)] _ SC2 AH2); [unfold GzCallAU.GZA_PAGE; lia | exact S47 | exact MU2 | exact (proj1 CHG2) | exact WOK]|].
    split; [apply (ERW L RNG' _ _ m2 m' spk spz [(spk, spz)] tp _ EC2 AH2); [unfold GzCallAU.GZA_PAGE; lia | exact S47 | exact X1 | exact MU2 | exact (proj1 CHG2) | exact WOK]|].
    split; [apply (SCF m2 m' d' spk spz SR2); [lia | exact CHG2]|].
    split; [intros k Hk; destruct (KP2 k Hk) as [H | H]; [left; exact H | right; intros a Ha; exact (XS a (H a Ha))]|].
    split; [apply (RTF m2 m' spk spz RT2); [lia | exact CHG2]|].
    split; [apply (GLF m2 m' spk spz GL2); [lia | exact CHG2]|].
    exact SKJ.
  Qed.

  #[local] Abbreviation SYS_NEXT := (GzCallAU.GZA_SYS_NEXT psegsS sys_preA sys_cellsA).
  #[local] Abbreviation ERRNO_NEXT := (GzCallAU.GZA_ERRNO_NEXT psegsS errno_preA errno_addrA).
  #[local] Abbreviation LOCPIN_APRES := (GzCallAU.GZA_LOCPIN_APRES psegsS apresS RATPA LOCPS).
  #[local] Abbreviation LOCPIN_XSYS := (GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS).
  #[local] Abbreviation lpinA := (GzCallAU.gz_locale_pinA psegsS LOCPS).
  #[local] Abbreviation lfpA := (GzCallAU.gz_locale_fpA LOCPS).
  #[local] Abbreviation ERRNO_ZAPART := (@GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA).
  #[local] Abbreviation APRES_LIST := (GzCallAU.GZA_APRES_LIST apresS).

   
  Lemma shad_shadow_ofA : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad x = shadow_of x.
  Proof.
    intros x. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB. lia.
  Qed.

  Lemma shadow_of_monoA : forall x y, x <= y -> shadow_of x <= shadow_of y.
  Proof. intros x y H. rewrite !shadow_of_val. apply Z.add_le_mono_r. apply Z.div_le_mono; lia. Qed.

  Lemma gz_fp0A_fpkA : forall (L : alayout) (RNG RNG' : footprint) lo,
    img_lo <= img_hi -> img_hi <= ABase.AIMG_HI -> ATOP <= lo ->
    AFpZone.fpk L RNG RNG' -> GzCallAU.gz_fp0A img_lo img_hi L RNG lo -> GzCallAU.gz_fp0A img_lo img_hi L RNG' lo.
  Proof.
    intros L RNG RNG' lo HI0 HI HL FPK (F1 & F2 & F3 & F4).
    split; [apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK F1); apply AFpZone.zapart_atop; exact HL|].
    split.
    { apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK F2). apply AFpZone.zapart_hi.
      rewrite shad_shadow_ofA. apply shadow_of_monoA. exact HL. }
    split; [apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK F3); apply AFpZone.zapart_img; lia|].
    apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK F4). apply AFpZone.zapart_low.
    rewrite shad_shadow_ofA. pose proof (shadow_of_monoA img_hi ABase.AIMG_HI HI). lia.
  Qed.

   
  Definition gz_call_post_pinA_stmt : Prop :=
    LOCPIN_APRES -> LOCPIN_XSYS ->
    forall (D : Z) (sp tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3) (FK : list ablock)
           (X : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32),
      tp = Z_to_bv 64 RATPA -> lpinA m tp ->
      cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
      (forall a, lfpA tp a -> ~ X a) ->
      lpinA m' tp.

  Lemma gz_call_post_pinA : gz_call_post_pinA_stmt.
  Proof.
    intros LPA LPX D sp tp L RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc' HT PIN Hpost HX.
    destruct Hpost as ((_ & _ & _ & _ & _ & _ & AP2 & _) & _).
    subst tp. apply (LPA _ _ _ m m' PIN AP2).
    intros a Ha [H | H]; [exact (HX a Ha H) | exact (LPX a Ha H)].
  Qed.

  

  Definition gz_call_pre_nextA_stmt : Prop :=
    SYS_PRE -> SYS_NEXT -> ERRNO_NEXT -> LOCPIN_APRES -> LOCPIN_XSYS -> ERRNO_ZAPART ->
    img_lo <= img_hi -> img_hi <= ABase.AIMG_HI ->
    forall (D TICKS D2 TICKS2 : Z) (L : alayout) (RNG RNG' : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
           (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      lpinA m tp ->
      cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
      (forall a, lfpA tp a -> ~ X a) ->
      0 < D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + TICKS2 < 2 ^ 31 ->
      cpreA D2 TICKS2 L RNG' m' st' d' LB LBL' FK ra2 sp tp fc' lo B /\ lpinA m' tp.

  Lemma gz_call_pre_nextA : gz_call_pre_nextA_stmt.
  Proof.
    intros L1 LSN LEN LPA LPX LEZ HI0 HI D TICKS D2 TICKS2 L RNG RNG' m st d LB LBL FK ra ra2 sp tp fc lo B X st' d' m' LBL' fc'
      Hpre PIN Hpost HX HD2 HRA HS32 HCFG HAN HANT.
    assert (PIN' : lpinA m' tp).
    { destruct Hpre as [_ (X1 & _)].
      exact (gz_call_post_pinA LPA LPX D sp tp L RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc' X1 PIN Hpost HX). }
    split; [| exact PIN'].
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    unfold GzCallAU.GZA_PAGE in *. pose proof atop_hmA as HM. unfold HIGHMEM_LO in HM.
    destruct (shok_sub psegsS m' (bv_unsigned sp - D) D (bv_unsigned sp - D2) D2 (conj SZ2 SW2)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [SZ SW].
    assert (LOC : GzLocaleP.LOCALE_OK psegsS m' tp) by exact (GzCallAU.gz_locale_pin_okA psegsS LOCPS m' tp PIN').
    split.
    - split; [exact AH2|]. split; [exact LR2|]. split; [exact ND|]. split; [exact RX2|]. split; [exact P5|].
      split; [exact (LSN D D2 m m' _ _ sp tp lo P6 SC2 STK2 MI2 ltac:(lia))|].
      split; [exact (LEN D D2 m m' sp tp _ _ P7 EC2 ltac:(lia))|].
      split; [exact SR2|]. split; [exact P9|]. split; [exact MI2|]. split; [exact RT2|]. split; [exact GL2|].
      split; [exact SZ|]. split; [exact SW|].
      split; [exact (gz_fp0A_fpkA L RNG RNG' lo HI0 HI ltac:(lia) FPK P15)|].
      apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK P16). rewrite X1. apply LEZ.
    - split; [exact X1|]. split; [exact X2|]. split; [exact HRA|]. split; [exact XP|]. split; [exact X5|].
      split; [exact LOC|]. split; [rewrite HS32; exact X7|]. split; [lia|]. split; [exact HANT|].
      split; [rewrite HCFG; exact X10|]. split; [exact IDS|]. split; [exact X12|]. split; [exact X13 | exact X14].
  Qed.

   
  Definition gz_call_post_transA_stmt : Prop :=
    APRES_TRANS -> APRES_MONO -> APRES_LIST ->
    forall (D : Z) (sp tp : word) (L : alayout) (RNG RNG1 RNG2 : footprint) (LB LBL LBL1 LBL2 : list ablk3)
           (FK : list ablock) (X1 X2 : Z -> Prop) (lo B : Z) (m m1 m2 : mem) (st1 st2 : PStateA) (d1 d2 : DSA)
           (fc1 fc2 : bv 32),
      cpostA D sp tp L RNG LB LBL FK X1 lo m st1 d1 m1 LBL1 fc1 B RNG1 ->
      cpostA D sp tp L RNG1 LB LBL1 FK X2 lo m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
      cpostA D sp tp L RNG LB LBL FK (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 fc2 B RNG2.

  Lemma gz_call_post_transA : gz_call_post_transA_stmt.
  Proof.
    intros TR MO LS D sp tp L RNG RNG1 RNG2 LB LBL LBL1 LBL2 FK X1 X2 lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 Q1 Q2.
    destruct Q1 as ((FPK1 & _ & _ & _ & _ & _ & AP1 & _ & _ & _ & KP1 & _) & _).
    destruct Q2 as ((FPK2 & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                    & XP & ND & IDS).
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact (AFpZone.fpk_trans L RNG RNG1 RNG2 FPK1 FPK2)|].
    split; [exact MI2|]. split; [exact STK2|]. split; [exact RX2|]. split; [exact AH2|]. split; [exact LR2|].
    split.
    { apply (TR _ _ _ m m1 m2).
      - apply (MO _ _ _ _ _ m m1 AP1); [lia|]. intros a [Ha | Ha]; [left; left; exact Ha | right; exact Ha].
      - apply (LS (blocksA LB LBL1 FK) (blocksA LB LBL FK) _ _ m1 m2).
        + apply (MO _ _ _ _ _ m1 m2 AP2); [lia|]. intros a [Ha | Ha]; [left; right; exact Ha | right; exact Ha].
        + intros b Hb. unfold GzCallAU.gz_blocksA in *. apply in_app_or in Hb.
          destruct Hb as [Hb | Hb]; [| left; apply in_or_app; right; exact Hb].
          apply in_map_iff in Hb. destruct Hb as (k & <- & Hk). apply in_app_or in Hk.
          destruct Hk as [Hk | Hk]; [left; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hk|].
          destruct (KP1 k Hk) as [H | H].
          * left. apply in_or_app. left. apply in_map. apply in_or_app. right. exact H.
          * right. exists k. split; [reflexivity|]. intros a Ha. left. left. exact (H a Ha). }
    split; [exact SC2|]. split; [exact EC2|]. split; [exact SR2|].
    split.
    { intros k Hk. destruct (KP1 k Hk) as [H1 | H1].
      - destruct (KP2 k H1) as [H2 | H2]; [left; exact H2 | right; intros a Ha; right; exact (H2 a Ha)].
      - right. intros a Ha. left. exact (H1 a Ha). }
    split; [exact RT2|]. split; [exact GL2|]. split; [exact SZ2 | exact SW2].
  Qed.
  

  #[local] Abbreviation AHEAP_WR := (@GzCallAU.GZA_AHEAP_WR rc psegsS AHEAPS).
  #[local] Abbreviation RAUXV_WR := (@GzCallAU.GZA_RAUXV_WR rc psegsS AHEAPS rauxv_okA).
  #[local] Abbreviation SCHED_WR := (@GzCallAU.GZA_SCHED_WR rc psegsS AHEAPS sched_rep).
  #[local] Abbreviation RT_WR := (@GzCallAU.GZA_RT_WR rc psegsS AHEAPS rt_cellsS).
  #[local] Abbreviation GLOB_WR := (@GzCallAU.GZA_GLOB_WR rc psegsS AHEAPS glob_shzS).
  #[local] Abbreviation STKSH_WR := (@GzCallAU.GZA_STKSH_WR rc psegsS AHEAPS).
  #[local] Abbreviation APRES_WR := (@GzCallAU.GZA_APRES_WR rc psegsS apresS).
  #[local] Abbreviation APRES_SHIFT := (@GzCallAU.GZA_APRES_SHIFT rc apresS).

  

  Definition gz_wfx_okA (LBs : list ablock) (spk sp : Z) (X : Z -> Prop) (W : list (Z * Z)) : Prop :=
    Forall (fun iv => (spk <= fst iv /\ snd iv <= sp)
                      \/ ((exists k : ablk3, In (GzCallAU.to_ablockS k) LBs
                              /\ LibBlkMapA.ab3_addr k <= fst iv
                              /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                          /\ (forall a, fst iv <= a < snd iv -> X a))) W.

  Lemma wfx_wr_okA : forall LBs lo spk sp X W, lo <= spk -> gz_wfx_okA LBs spk sp X W -> GzCallAU.gz_wr_okA LBs lo sp W.
  Proof.
    intros LBs lo spk sp X W HL H. unfold gz_wfx_okA in H. unfold GzCallAU.gz_wr_okA.
    induction H as [| iv W' OK _ IH]; constructor; [| exact IH].
    destruct OK as [[O1 O2] | [O _]]; [left; split; lia | right; exact O].
  Qed.

  Lemma wfx_apres_okA : forall LBs spk sp (X X' : Z -> Prop) W, (forall a, X a -> X' a) -> gz_wfx_okA LBs spk sp X W ->
    Forall (fun iv => (spk <= fst iv /\ snd iv <= sp) \/ (forall a, fst iv <= a < snd iv -> X' a)) W.
  Proof.
    intros LBs spk sp X X' W HX H. unfold gz_wfx_okA in H.
    induction H as [| iv W' OK _ IH]; constructor; [| exact IH].
    destruct OK as [O | [_ O]]; [left; exact O | right; intros a Ha; exact (HX a (O a Ha))].
  Qed.

  Lemma wfx_outsideA : forall LBs spk sp X W a, gz_wfx_okA LBs spk sp X W ->
    (forall b, In b LBs -> ABase.ab_addr b + ABase.ab_size b <= ATOP) -> ATOP <= a < spk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
  Proof.
    intros LBs spk sp X W a H HB Ha. unfold gz_wfx_okA in H. induction H as [| iv W' OK _ IH]; [exact I|].
    destruct iv as [l h]. cbn [fst snd] in OK. cbn. split; [| exact IH].
    destruct OK as [[O1 O2] | [(k & Hk & K1 & K2) _]]; [lia|].
    specialize (HB _ Hk). unfold GzCallAU.to_ablockS in HB. cbn in HB.
    unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in K1, K2. lia.
  Qed.

  Definition gz_call_post_seq_wfA_stmt : Prop :=
    AHEAP_WR -> AHEAP_BELOW -> APRES_WR -> RAUXV_WR -> SCHED_WR -> RT_WR -> GLOB_WR -> STKSH_WR -> SYS_PRE ->
    SYS_WR -> ERRNO_WR -> APRES_TRANS -> APRES_SHIFT -> APRES_CLIENT -> ACLIENT_STKSH -> XSYS_OFF_STKSH ->
    forall (D Dk TICKS : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
           (FK : list ablock) (ra sp sp_k tp : word) (fc fc' : bv 32) (lo B : Z) (m1 m2 m' : mem)
           (Xk X : Z -> Prop) (st' : PStateA) (d' : DSA) (LBL' : list ablk3) (RNG' : footprint) (W1 W2 : list (Z * Z)),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      bv_unsigned sp_k < bv_unsigned sp -> bv_unsigned sp_k - Dk = bv_unsigned sp - D -> 0 < Dk ->
      bv_unsigned sp_k mod 8 = 0 ->
      Frame.munch W1 m m1 -> Frame.wmono psegsS m m1 ->
      gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sp_k) (bv_unsigned sp) X W1 ->
      cpostA Dk sp_k tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL' fc' B RNG' ->
      Frame.munch W2 m2 m' -> Frame.wmono psegsS m2 m' ->
      gz_wfx_okA (blocksA LB LBL' FK) (bv_unsigned sp_k) (bv_unsigned sp) X W2 ->
      mem_inv psegsS m' -> stk psegsS m' (bv_unsigned sp_k) (bv_unsigned sp) ->
      (forall a, Xk a -> X a \/ (bv_unsigned sp_k <= a < bv_unsigned sp)) ->
      (forall a, bv_unsigned sp_k <= a < bv_unsigned sp -> ~ Xk (shadow_of a)) ->
      cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.

  Lemma gz_call_post_seq_wfA : gz_call_post_seq_wfA_stmt.
  Proof.
    intros AHW AHB APW RXW SCW RTW GLW SKW L1 SYW ERW TR SH CL CS XO
      D Dk TICKS L RNG m st d LB LBL FK ra sp sp_k tp fc fc' lo B m1 m2 m' Xk X st' d' LBL' RNG' W1 W2
      Hpre HK HDK HD0 H8 MU1 WM1 OK1 Hpost MU2 WM2 OK2 MI' STF XS XSH.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    pose proof atop_hmA as HM. unfold HIGHMEM_LO in HM.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR.
    assert (PG : ATOP + 4096 <= lo) by exact P9.
    set (spk := bv_unsigned sp_k) in *. set (spz := bv_unsigned sp) in *.
    assert (S47 : spz <= 2 ^ 47) by lia.
    assert (PGK : ATOP + GzCallAU.GZA_PAGE <= spk) by (unfold GzCallAU.GZA_PAGE; lia).
    assert (BLW : forall b, In b (blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (AHB _ _ _ _ _ _ P1 Hb)))).
    assert (BLW2 : forall b, In b (blocksA LB LBL' FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (AHB _ _ _ _ _ _ AH2 Hb)))).
    pose proof (wfx_wr_okA _ spk spk spz X W1 ltac:(lia) OK1) as WO1.
    pose proof (wfx_wr_okA _ spk spk spz X W2 ltac:(lia) OK2) as WO2.
    pose proof (wfx_wr_okA _ lo spk spz X W2 ltac:(lia) OK2) as WO2L.
     
    assert (SK0 : shok psegsS m (spz - D) D) by exact (conj P13 P14).
    assert (SK1 : shok psegsS m (spz - (spz - spk)) (spz - spk))
      by (apply (shok_sub psegsS m (spz - D) D (spz - (spz - spk)) (spz - spk) SK0); lia).
    destruct SK1 as [A1 A2].
    destruct (SKW L RNG _ _ m m1 spk spz W1 (spz - spk) A1 A2 P1 PGK S47 ltac:(lia) MU1 WM1 WO1) as [B1 B2].
    assert (SK2 : shok psegsS m1 spk (spz - spk))
      by (apply (shok_castA psegsS m1 (spz - (spz - spk)) (spz - spk) spk (spz - spk)); [lia | reflexivity | exact (conj B1 B2)]).
    assert (SK3 : shok psegsS m2 spk (spz - spk)).
    { apply (shok_agree psegsS m1 m2 spk (spz - spk) SK2). intros x Hx.
      destruct (shrun_rep spk (spz - spk) x ltac:(lia) ltac:(lia) Hx) as (y & Hy & ->).
      apply (CL _ spk _ m1 m2 (shadow_of y) AP2 (sh_addrA y ltac:(lia))).
      - apply CS; lia.
      - intros [HX | HX]; [exact (XSH y ltac:(lia) HX)|].
        rewrite X1 in HX. apply (XO _ y HX); [lia | reflexivity]. }
     
    assert (EJ : shok psegsS m2 (spk - Dk) (spz - (spk - Dk))).
    { apply (shok_join psegsS m2 (spk - Dk) spk spz); [lia | lia | lia | exact H8 | | exact SK3].
      apply (shok_castA psegsS m2 (spk - Dk) Dk (spk - Dk) (spk - (spk - Dk))); [reflexivity | lia | exact (conj SZ2 SW2)]. }
    assert (SJ : shok psegsS m2 (spz - D) D)
      by (apply (shok_castA psegsS m2 (spk - Dk) (spz - (spk - Dk)) (spz - D) D); [lia | lia | exact EJ]).
    destruct SJ as [C1 C2].
    destruct (SKW L RNG' _ _ m2 m' lo spz W2 D C1 C2 AH2 P9 S47 LD MU2 WM2 WO2L) as [E1 E2].
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact FPK|]. split; [exact MI'|].
    split.
    { apply (Frame.stk_merge psegsS m' lo spk spz); [| exact STF | lia].
      destruct STK2 as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|].
      intros a Ha. destruct (S2 a Ha) as [Hw (b & Hb)].
      pose proof (wfx_outsideA _ spk spz X W2 a OK2 BLW2 ltac:(lia)) as OUT.
      assert (E : m' (Mem.wa a) = m2 (Mem.wa a)) by (apply MU2; rewrite wa_unsigned by lia; exact OUT).
      split; [apply WM2; exact Hw|]. exists b. unfold Mem.mrd in *. rewrite E. exact Hb. }
    split; [exact (RXW L RNG' _ _ m2 m' spk spz W2 B RX2 AH2 PGK S47 ltac:(lia) MU2 WM2 WO2)|].
    split; [exact (AHW L RNG' _ _ m2 m' spk spz W2 AH2 PGK S47 MU2 WM2 WO2)|].
    split; [exact LR2|].
    split.
    { apply (TR _ _ _ m m1 m').
      - apply (APW _ spk spz _ W1 m m1); [lia | exact BLW | exact MU1 | exact WM1 |].
        apply (wfx_apres_okA (blocksA LB LBL FK) spk spz X (fun a => X a \/ xsysA tp a) W1); [intros a Ha; left; exact Ha | exact OK1].
      - apply (TR _ _ _ m1 m2 m').
        + apply (SH (blocksA LB LBL FK) lo spk spz (fun a => Xk a \/ xsysA tp a) (fun a => X a \/ xsysA tp a) m1 m2); [lia | lia | exact BLW | exact AP2 |].
          intros a [Ha | Ha]; [destruct (XS a Ha) as [H | H]; [left; left; exact H | right; exact H] | left; right; exact Ha].
        + apply (APW _ spk spz _ W2 m2 m'); [lia | exact BLW | exact MU2 | exact WM2 |].
          apply (wfx_apres_okA (blocksA LB LBL' FK) spk spz X (fun a => X a \/ xsysA tp a) W2); [intros a Ha; left; exact Ha | exact OK2]. }
    split; [exact (SYW L RNG' _ _ m2 m' spk spz W2 _ SC2 AH2 PGK S47 MU2 WM2 WO2)|].
    split; [exact (ERW L RNG' _ _ m2 m' spk spz W2 tp _ EC2 AH2 PGK S47 X1 MU2 WM2 WO2)|].
    split; [exact (SCW L RNG' _ _ m2 m' spk spz W2 d' SR2 AH2 PGK S47 MU2 WM2 WO2)|].
    split.
    { intros k Hk. destruct (KP2 k Hk) as [H | H]; [left; exact H | right]. intros a Ha.
      destruct (XS a (H a Ha)) as [HX | HX]; [exact HX|]. exfalso.
      assert (INB : In (GzCallAU.to_ablockS k) (blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
      specialize (BLW _ INB). unfold GzCallAU.to_ablockS in BLW. cbn in BLW.
      unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Ha. lia. }
    split; [exact (RTW L RNG' _ _ m2 m' spk spz W2 RT2 AH2 PGK S47 MU2 WM2 WO2)|].
    split; [exact (GLW L RNG' _ _ m2 m' spk spz W2 GL2 AH2 PGK S47 MU2 WM2 WO2)|].
    exact (conj E1 E2).
  Qed.

  

  #[local] Abbreviation LOCALE_WR := (@GzCallAU.GZA_LOCALE_WR rc psegsS AHEAPS RATPA).
  #[local] Abbreviation SYS_PUSH := (GzCallAU.GZA_SYS_PUSH psegsS sys_preA).
  #[local] Abbreviation ERRNO_PUSH := (GzCallAU.GZA_ERRNO_PUSH errno_preA).

  Definition gz_call_post_wrA_stmt : Prop :=
    AHEAP_WR -> AHEAP_BELOW -> APRES_WR -> RAUXV_WR -> SCHED_WR -> RT_WR -> GLOB_WR -> STKSH_WR -> SYS_PRE ->
    ERRNO_CELL -> SYS_WR -> ERRNO_WR ->
    forall (D TICKS : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
           (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B spk : Z) (X : Z -> Prop) (W : list (Z * Z)),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      lo <= spk <= bv_unsigned sp ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' ->
      gz_wfx_okA (blocksA LB LBL FK) spk (bv_unsigned sp) X W ->
      mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
      cpostA D sp tp L RNG LB LBL FK X lo m st d m' LBL fc B RNG.

  Lemma gz_call_post_wrA : gz_call_post_wrA_stmt.
  Proof.
    intros AHW AHB APW RXW SCW RTW GLW SKW L1 L2 SYW ERW
      D TICKS L RNG m m' st d LB LBL FK ra sp tp fc lo B spk X W Hpre HK MU WM OK MI' ST'.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    pose proof (L2 _ _ _ _ _ P7) as EC.
    assert (PG : ATOP + 4096 <= lo) by exact P9.
    set (spz := bv_unsigned sp) in *.
    assert (S47 : spz <= 2 ^ 47) by lia.
    assert (BLW : forall b, In b (blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (AHB _ _ _ _ _ _ P1 Hb)))).
    pose proof (wfx_wr_okA _ lo spk spz X W ltac:(lia) OK) as WO.
    destruct (SKW L RNG _ _ m m' lo spz W D P13 P14 P1 P9 S47 LD MU WM WO) as [E1 E2].
    unfold GzCallAU.gz_call_postA, GzCallAU.gz_xpostA, GzCallAU.gz_dpostA.
    split; [| split; [exact X4 | split; [exact P3 | exact X11]]].
    split; [apply AFpZone.fpk_refl|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [exact (RXW L RNG _ _ m m' lo spz W B P4 P1 P9 S47 P5 MU WM WO)|].
    split; [exact (AHW L RNG _ _ m m' lo spz W P1 P9 S47 MU WM WO)|].
    split; [exact P2|].
    split.
    { apply (APW _ spk spz _ W m m'); [lia | exact BLW | exact MU | exact WM |].
      apply (wfx_apres_okA (blocksA LB LBL FK) spk spz X (fun a => X a \/ xsysA tp a) W);
        [intros a Ha; left; exact Ha | exact OK]. }
    split; [exact (SYW L RNG _ _ m m' lo spz W _ SC P1 P9 S47 MU WM WO)|].
    split; [exact (ERW L RNG _ _ m m' lo spz W tp _ EC P1 P9 S47 X1 MU WM WO)|].
    split; [exact (SCW L RNG _ _ m m' lo spz W d P8 P1 P9 S47 MU WM WO)|].
    split; [exact (fun k Hk => or_introl Hk)|].
    split; [exact (RTW L RNG _ _ m m' lo spz W P11 P1 P9 S47 MU WM WO)|].
    split; [exact (GLW L RNG _ _ m m' lo spz W P12 P1 P9 S47 MU WM WO)|].
    exact (conj E1 E2).
  Qed.

  Definition gz_call_pre_push_wA_stmt : Prop :=
    AHEAP_WR -> RAUXV_WR -> SCHED_WR -> RT_WR -> GLOB_WR -> STKSH_WR -> LOCALE_WR -> SYS_PRE -> ERRNO_CELL ->
    SYS_WR -> ERRNO_WR -> SYS_NEXT -> ERRNO_NEXT -> SYS_PUSH -> ERRNO_PUSH ->
    forall (D TICKS D' TICKS' : Z) (L : alayout) (RNG : footprint) (m m1 : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (ra ra' sp tp : word) (fc : bv 32) (q lo B : Z) (X : Z -> Prop)
           (W : list (Z * Z)),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      0 < D' -> bv_unsigned sp - D <= q - D' -> q <= bv_unsigned sp -> lo <= q -> (bv_unsigned sp - q) mod 16 = 0 ->
      TICKS' <= TICKS -> bv_unsigned ra' mod 2 = 0 ->
      Frame.munch W m m1 -> Frame.wmono psegsS m m1 ->
      gz_wfx_okA (blocksA LB LBL FK) q (bv_unsigned sp) X W ->
      mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp) ->
      cpreA D' TICKS' L RNG m1 st d LB LBL FK ra' (Z_to_bv 64 q) tp fc lo B.

  Lemma gz_call_pre_push_wA : gz_call_pre_push_wA_stmt.
  Proof.
    intros AHW RXW SCW RTW GLW SKW LCW L1 L2 SYW ERW LSN LEN LSP LEP
      D TICKS D' TICKS' L RNG m m1 st d LB LBL FK ra ra' sp tp fc q lo B X W
      Hpre HD' HW HQ HLQ H16 HT HRA MU WM OK MI1 ST1.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    pose proof (L2 _ _ _ _ _ P7) as EC.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (PG : ATOP + 4096 <= lo) by exact P9.
    set (spz := bv_unsigned sp) in *.
    assert (S47 : spz <= 2 ^ 47) by lia.
    assert (BQ : bv_unsigned (Z_to_bv 64 q) = q) by (change (Z_to_bv 64 q) with (Mem.wa q); apply wa_unsigned; lia).
    pose proof (wfx_wr_okA _ lo q spz X W HLQ OK) as WO.
    destruct (SKW L RNG _ _ m m1 lo spz W D P13 P14 P1 P9 S47 LD MU WM WO) as [E1 E2].
    destruct (shok_sub psegsS m1 (spz - D) D (q - D') D' (conj E1 E2) ltac:(lia) HW HD' ltac:(lia)) as [SZ SW].
    assert (ST1q : stk psegsS m1 lo q).
    { destruct ST1 as (S0 & S1 & S2). split; [exact S0|]. split; [lia|]. intros a Ha. apply S2. lia. }
    assert (SC1 : sys_cellsA m1 (DslZlibS.zt_sys (DState.d_t d)))
      by exact (SYW L RNG _ _ m m1 lo spz W _ SC P1 P9 S47 MU WM WO).
    assert (EC1 : rw_cells psegsS m1 (errno_addrA tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))])
      by exact (ERW L RNG _ _ m m1 lo spz W tp _ EC P1 P9 S47 X1 MU WM WO).
    assert (LOC1 : GzLocaleP.LOCALE_OK psegsS m1 tp).
    { rewrite X1 in *. exact (LCW L RNG _ _ m m1 lo spz W X6 P1 P9 S47 MU WM WO). }
    split.
    - unfold GzCallAU.gz_dpreA. rewrite BQ.
      split; [exact (AHW L RNG _ _ m m1 lo spz W P1 P9 S47 MU WM WO)|]. split; [exact P2|]. split; [exact P3|].
      split; [exact (RXW L RNG _ _ m m1 lo spz W B P4 P1 P9 S47 P5 MU WM WO)|]. split; [lia|].
      split; [exact (LSP D D' m1 _ sp tp lo q (LSN D D m m1 _ _ sp tp lo P6 SC1 ST1 MI1 ltac:(lia))
                       ltac:(lia) ltac:(lia) HW HQ HLQ ST1q)|].
      split; [exact (LEP D D' m1 sp tp _ q (LEN D D m m1 sp tp _ _ P7 EC1 ltac:(lia)) ltac:(lia) HW HQ)|].
      split; [exact (SCW L RNG _ _ m m1 lo spz W d P8 P1 P9 S47 MU WM WO)|]. split; [exact P9|]. split; [exact MI1|].
      split; [exact (RTW L RNG _ _ m m1 lo spz W P11 P1 P9 S47 MU WM WO)|].
      split; [exact (GLW L RNG _ _ m m1 lo spz W P12 P1 P9 S47 MU WM WO)|].
      split; [exact SZ|]. split; [exact SW|]. split; [exact P15 | exact P16].
    - unfold GzCallAU.gz_xpreA. rewrite BQ.
      split; [exact X1|]. split; [Z.div_mod_to_equations; lia|]. split; [exact HRA|]. split; [exact X4|].
      split; [exact X5|]. split; [exact LOC1|]. split; [exact X7|]. split; [exact X8|]. split; [lia|].
      split; [exact X10|]. split; [exact X11|]. split; [lia|]. split; [exact X13 | exact X14].
  Qed.

  

  Definition gz_call_post_depthA_stmt : Prop :=
    APRES_CLIENT -> ACLIENT_STKSH -> XSYS_OFF_STKSH ->
    forall (Dk Dk' : Z) (sp tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3)
           (FK : list ablock) (X : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32),
      0 < Dk' -> Dk' <= Dk -> (bv_unsigned sp - Dk') mod 8 = 0 ->
      ATOP + 4096 <= bv_unsigned sp - Dk -> bv_unsigned sp <= 2 ^ 47 -> tp = Z_to_bv 64 RATPA ->
      (Dk' < Dk -> shok psegsS m (bv_unsigned sp - Dk) (Dk - Dk')) ->
      cpostA Dk' sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
      (forall a, bv_unsigned sp - Dk <= a < bv_unsigned sp - Dk' -> ~ X (shadow_of a)) ->
      cpostA Dk sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.

  Lemma gz_call_post_depthA : gz_call_post_depthA_stmt.
  Proof.
    intros CL CS XO Dk Dk' sp tp L RNG RNG' LB LBL LBL' FK X lo B m m' st' d' fc'
      HD0 HLE H8 HAT S47 HT SK0 Hpost XSH.
    destruct (Z.eq_dec Dk' Dk) as [E | NE]; [subst Dk'; exact Hpost|].
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    pose proof atop_hmA as HM. unfold HIGHMEM_LO in HM.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR.
    set (spz := bv_unsigned sp) in *.
    specialize (SK0 ltac:(lia)).
    assert (SK1 : shok psegsS m' (spz - Dk) (Dk - Dk')).
    { apply (shok_agree psegsS m m' (spz - Dk) (Dk - Dk') SK0). intros x Hx.
      destruct (shrun_rep (spz - Dk) (Dk - Dk') x ltac:(lia) ltac:(lia) Hx) as (y & Hy & ->).
      apply (CL _ spz _ m m' (shadow_of y) AP2 (sh_addrA y ltac:(lia))).
      - apply CS; lia.
      - intros [HX | HX]; [exact (XSH y ltac:(lia) HX)|].
        rewrite HT in HX. apply (XO _ y HX); [lia | reflexivity]. }
    assert (SJ : shok psegsS m' (spz - Dk) (spz - (spz - Dk))).
    { apply (shok_join psegsS m' (spz - Dk) (spz - Dk') spz); [lia | lia | lia | exact H8 | |].
      - apply (shok_castA psegsS m' (spz - Dk) (Dk - Dk') (spz - Dk) (spz - Dk' - (spz - Dk)));
          [reflexivity | lia | exact SK1].
      - apply (shok_castA psegsS m' (spz - Dk') Dk' (spz - Dk') (spz - (spz - Dk')));
          [reflexivity | lia | exact (conj SZ2 SW2)]. }
    destruct (shok_castA psegsS m' (spz - Dk) (spz - (spz - Dk)) (spz - Dk) Dk eq_refl ltac:(lia) SJ) as [E1 E2].
    split; [| exact (conj XP (conj ND IDS))].
    exact (conj FPK (conj MI2 (conj STK2 (conj RX2 (conj AH2 (conj LR2 (conj AP2 (conj SC2 (conj EC2 (conj SR2
            (conj KP2 (conj RT2 (conj GL2 (conj E1 E2)))))))))))))).
  Qed.

  

  #[local] Abbreviation ACLIENT_ABOVE := (GzCallAU.GZA_ACLIENT_ABOVE aclientS).

  Definition gz_call_post_stk_sameA_stmt : Prop :=
    APRES_CLIENT -> ACLIENT_ABOVE ->
    forall (Dk : Z) (sp_k tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3) (FK : list ablock)
           (Xk : Z -> Prop) (lo B : Z) (m1 m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32) (a : Z),
      cpostA Dk sp_k tp L RNG LB LBL FK Xk lo m1 st' d' m' LBL' fc' B RNG' ->
      bv_unsigned sp_k <= a -> a < 2 ^ 47 -> ~ Xk a -> ~ xsysA tp a ->
      m' (Mem.wa a) = m1 (Mem.wa a) /\ (wview psegsS m1 (Mem.wa a) <> None -> wview psegsS m' (Mem.wa a) <> None).

  Lemma gz_call_post_stk_sameA : gz_call_post_stk_sameA_stmt.
  Proof.
    intros CL CA Dk sp_k tp L RNG RNG' LB LBL LBL' FK Xk lo B m1 m' st' d' fc' a Hpost HA H47 HX HS.
    destruct Hpost as ((_ & _ & _ & _ & _ & _ & AP2 & _) & _).
    pose proof (bv_unsigned_in_range _ sp_k) as SPR. unfold bv_modulus in SPR.
    apply (CL _ (bv_unsigned sp_k) _ m1 m' a AP2 ltac:(lia) (CA _ _ a HA H47)).
    intros [H | H]; [exact (HX H) | exact (HS H)].
  Qed.
End GzDpostSeqA.
