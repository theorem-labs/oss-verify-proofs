(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzBoundS GzSeekM GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameHU F_memcpy AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadCallKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeU GzReadLen0U GzReadLoopInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation wz := (Z_to_bv 64).

Lemma rtc_zlift_ext : forall (A : Type) (ma mb : GH -> SMG A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  ma (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = mb (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mb d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 ma d) st Q ms.
Proof.
  intros A ma mb d st Q ms E H. unfold ZHooksS.zliftS in *.
  apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
Qed.

Lemma rtc_cb_split : forall (m : mem) (a : Z) (n k : nat) (junk : list byte),
  rw_cells psegsUS m a [CB n junk] -> (k <= n)%nat ->
  rw_cells psegsUS m a [CB k (firstn k junk)] /\ rw_cells psegsUS m (a + Z.of_nat k) [CB (n - k) (skipn k junk)].
Proof.
  intros m a n k junk H Hk. pose proof H as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as [LJ _].
  assert (H2 : rw_cells psegsUS m a ([CB k (firstn k junk)] ++ [CB (n - k) (skipn k junk)])).
  { eapply GzReadBridgeU.rw_cells_rebytes; [exact H| |].
    - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, LJ. repeat split; lia.
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
  apply GzReadBridgeU.rw_cells_split2 in H2. cbn [cells_size csize] in H2. rewrite Nat.add_0_r in H2. exact H2.
Qed.

Lemma rtc_cb_join : forall (m : mem) (a : Z) (n1 n2 : nat) (b1 b2 : list byte),
  rw_cells psegsUS m a [CB n1 b1] -> rw_cells psegsUS m (a + Z.of_nat n1) [CB n2 b2] ->
  rw_cells psegsUS m a [CB (n1 + n2) (b1 ++ b2)].
Proof.
  intros m a n1 n2 b1 b2 H1 H2. pose proof H1 as [[W1 _] _]. pose proof H2 as [[W2 _] _].
  cbn [cells_wf cell_wf] in W1, W2. destruct W1 as [E1 _]. destruct W2 as [E2 _].
  eapply GzReadBridgeU.rw_cells_rebytes; [apply (GzReadBridgeU.rw_cells_join2 m a [CB n1 b1] [CB n2 b2] H1) | |].
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2.
  - cbn [cells_wf cell_wf]. rewrite length_app. split; [lia | exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

Lemma rtc_buf_join : forall (b len : Z) (m : mem) (acc : list Z),
  GzReadLoopInvU.BUFR b len m acc -> exists junk, rw_cells psegsUS m b [CB (Z.to_nat len) junk].
Proof.
  intros b len m acc (HB & (junk & HJ) & HL). unfold GzReadP.buf_bytes in HB.
  eexists.
  replace (Z.to_nat len) with (length acc + Z.to_nat (len - Z.of_nat (length acc)))%nat by (clear - HL; lia).
  exact (rtc_cb_join m b _ _ _ _ HB HJ).
Qed.

Lemma rtc_stk_store : forall (m m' : mem) (lo hi a e : Z) (bs : list byte),
  stk psegsUS m lo hi -> e = a + Z.of_nat (length bs) -> munch [(a, e)] m m' -> wmono psegsUS m m' ->
  bytes_at psegsUS m' a bs -> stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi a e bs (H1 & H2 & H) -> MU WM (Ba & Bl & Bb). split; [exact H1|]. split; [exact H2|].
  intros x Hx. destruct (H x Hx) as [Hw (b0 & Hb)]. split; [apply WM; exact Hw|].
  destruct (Z_lt_ge_dec x a) as [L|L]; [| destruct (Z_lt_ge_dec x (a + Z.of_nat (length bs))) as [L2|L2]].
  - exists b0. unfold mrd in *.
    rewrite (GzReadLen0U.rl0_munch1_word m m' a (a + Z.of_nat (length bs)) (wa x) MU); [exact Hb|].
    rewrite wa_unsigned by lia. lia.
  - specialize (Bb (Z.to_nat (x - a)) ltac:(lia)). replace (a + Z.of_nat (Z.to_nat (x - a))) with x in Bb by lia.
    rewrite Bb. destruct (nth_error bs (Z.to_nat (x - a))) eqn:E; [eexists; reflexivity|].
    apply nth_error_None in E. lia.
  - exists b0. unfold mrd in *.
    rewrite (GzReadLen0U.rl0_munch1_word m m' a (a + Z.of_nat (length bs)) (wa x) MU); [exact Hb|].
    rewrite wa_unsigned by lia. lia.
Qed.

Lemma rtc_src_bytes : forall (m : mem) (L : N -> option block) (bo : N) (oo : list Z) (oa lo hi k : Z),
  buf_ok psegsUS m L (Some (bo, oo)) oa lo hi -> 0 <= k <= hi - lo ->
  bytes_at psegsUS m (oa + lo) (zbytes (firstn (Z.to_nat k) (skipn (Z.to_nat lo) oo))).
Proof.
  intros m L bo oo oa lo hi k (Hblk & Hlo & Hhi & j1 & j2 & Hc) Hk.
  pose proof Hc as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as (LJ1 & _).
  apply rw_cells_bytes_at in Hc. cbn [cells_bytes cbytes] in Hc.
  apply bytes_at_app in Hc. destruct Hc as [_ Hc]. rewrite LJ1 in Hc.
  apply bytes_at_app in Hc. destruct Hc as [Hc _].
  rewrite Z2Nat.id in Hc by lia. unfold gz_slice in Hc.
  assert (E1 : firstn (Z.to_nat k) (firstn (Z.to_nat (hi - lo)) (skipn (Z.to_nat lo) oo))
               = firstn (Z.to_nat k) (skipn (Z.to_nat lo) oo)) by (rewrite firstn_firstn; f_equal; lia).
  rewrite <- (firstn_skipn (Z.to_nat k) (firstn (Z.to_nat (hi - lo)) (skipn (Z.to_nat lo) oo))) in Hc.
  rewrite E1 in Hc. unfold zbytes in Hc. rewrite map_app in Hc. apply bytes_at_app in Hc. exact (proj1 Hc).
Qed.

Definition rtc_g2 (k : Z) (g : gzst) : gzst :=
  let g1 := GzReadM.gz_set_xfer (gz_have g - k) (gz_next g + k) (gz_pos g) (gz_skip g) g in
  GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + k)) (gz_skip g1) g1.

Definition rtc_bytes (k : Z) (g : gzst) : list Z :=
  match gz_out g with
  | Some (_, oo) => firstn (Z.to_nat k) (skipn (Z.to_nat (gz_next g)) oo)
  | None => []
  end.

Lemma rtc_loop_have : forall (f fuel : nat) (lenl : Z) (acc : list Z) (g : gzst) (gh : ZHooksS.zgS),
  gz_have g <> 0 -> lenl <= 4294967295 ->
  GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) (S fuel) f lenl acc g gh
  = (if (lenl - Z.min lenl (gz_have g) =? 0) || negb (gz_err g =? ZIface.Z_OK)
     then ZIface.sret (acc ++ rtc_bytes (Z.min lenl (gz_have g)) g, rtc_g2 (Z.min lenl (gz_have g)) g)
     else GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
            (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) fuel f
            (lenl - Z.min lenl (gz_have g)) (acc ++ rtc_bytes (Z.min lenl (gz_have g)) g)
            (rtc_g2 (Z.min lenl (gz_have g)) g)) gh.
Proof.
  intros f fuel lenl acc g gh HV HL. cbn [GzReadM.gz_read_loop]. cbv beta iota zeta.
  destruct (negb (gz_have g =? 0)) eqn:NH; [| apply negb_false_iff, Z.eqb_eq in NH; contradiction].
  rewrite (Z.min_l lenl 4294967295) by lia. unfold rtc_bytes, rtc_g2. cbv zeta.
  destruct ((lenl - Z.min lenl (gz_have g) =? 0) || negb (gz_err g =? ZIface.Z_OK)); reflexivity.
Qed.

Lemma rtc_g2_have : forall k g, gz_have (rtc_g2 k g) = gz_have g - k.
Proof. reflexivity. Qed.
Lemma rtc_g2_pos : forall k g, gz_pos (rtc_g2 k g) = SysState.s64 (gz_pos g + k).
Proof. reflexivity. Qed.
Lemma rtc_g2_next : forall k g, gz_next (rtc_g2 k g) = gz_next g + k.
Proof. reflexivity. Qed.
Lemma rtc_g2_skip : forall k g, gz_skip (rtc_g2 k g) = gz_skip g.
Proof. reflexivity. Qed.

Lemma rtc_ranges_sel : forall g, gz_ranges g -> gz_s64 (gz_pos g) /\ gz_s32 (gz_err g) /\ gz_posbound g.
Proof. intros g H. unfold gz_ranges in H. tauto. Qed.

Lemma rtc_ranges2 : forall k g, gz_ranges g -> 0 <= k <= gz_have g -> gz_ranges (rtc_g2 k g).
Proof.
  intros k g H Hk. destruct (rtc_ranges_sel g H) as (RP & _ & (PB1 & PB2)).
  assert (E : SysState.s64 (gz_pos g + k) = gz_pos g + k).
  { apply GzSeekM.s64_id. unfold gz_s64, GZ_OFF_MAX in *. lia. }
  unfold gz_ranges in H.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19
                 & A20 & A21 & A22 & A23).
  unfold gz_ranges.
  split; [rewrite rtc_g2_have; unfold gz_u32 in *; lia|].
  split; [rewrite rtc_g2_pos, E; unfold gz_s64, GZ_OFF_MAX in *; lia|].
  split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|].
  split; [exact A8|]. split; [exact A9|]. split; [exact A10|]. split; [exact A11|]. split; [exact A12|].
  split; [exact A13|]. split; [exact A14|]. split; [exact A15|]. split; [exact A16|]. split; [exact A17|].
  split; [exact A18|]. split; [exact A19|]. split; [exact A20|]. split; [exact A21|]. split; [exact A22|].
  unfold gz_posbound. rewrite rtc_g2_have, rtc_g2_pos, rtc_g2_skip, E. unfold GZ_OFF_MAX in *. lia.
Qed.

Lemma rtc_rhinv2 : forall k g, GzReadM.gz_rhinv g -> 0 <= k <= gz_have g -> GzReadM.gz_rhinv (rtc_g2 k g).
Proof.
  intros k g RH Hk. unfold rtc_g2. cbv zeta.
  pose proof (GzReadFuelSPf.xfer_rhinv g k (gz_pos g) RH Hk) as R1.
  set (g1 := GzReadM.gz_set_xfer (gz_have g - k) (gz_next g + k) (gz_pos g) (gz_skip g) g) in *.
  assert (H0 : 0 <= 0 <= gz_have g1) by (change (gz_have g1) with (gz_have g - k); lia).
  pose proof (GzReadFuelSPf.xfer_rhinv g1 0 (SysState.s64 (gz_pos g1 + k)) R1 H0) as R2.
  rewrite Z.sub_0_r, Z.add_0_r in R2. exact R2.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRocDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadWalkU GzReadLoopInv1bU GzReadDcNU.

Lemma rtcu_ret_a0 : ret_pc (wz GzReadWalkU.GR_a0) = wz GzReadWalkU.GR_a0.
Proof.
  apply ret_pc_even; [unfold GzReadWalkU.GR_a0; cbv; split; [discriminate | reflexivity] | reflexivity].
Qed.

 
Lemma rtcu_swap02 : forall (m m' : mem) (A : Z) (c0 c1 c2 c0' c2' : cell) (tl : list cell),
  rw_cells psegsUS m A (c0 :: c1 :: c2 :: tl) -> Frame.wmono psegsUS m m' ->
  Frame.munch [(A, A + 4); (A + 8, A + 16)] m m' ->
  cells_size [c0] = 4%nat -> cells_size [c1] = 4%nat -> cells_size [c2] = 8%nat ->
  cells_size [c0'] = 4%nat -> cells_size [c2'] = 8%nat ->
  rw_cells psegsUS m' A [c0'] -> rw_cells psegsUS m' (A + 8) [c2'] ->
  rw_cells psegsUS m' A (c0' :: c1 :: c2' :: tl).
Proof.
  intros m m' A c0 c1 c2 c0' c2' tl H WM MU S0 S1 S2 S0' S2' H0 H2.
  change (c0 :: c1 :: c2 :: tl) with ([c0] ++ ([c1] ++ ([c2] ++ tl))) in H.
  destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H) as [_ Ha]. rewrite S0 in Ha.
  destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ Ha) as [H1 Hb]. rewrite S1 in Hb.
  destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ Hb) as [_ HT]. rewrite S2 in HT.
  assert (H1' : rw_cells psegsUS m' (A + Z.of_nat 4) [c1]).
  { apply (Frame.rw_cells_transport _ _ m m' _ _ H1 MU WM). rewrite S1. cbn [Frame.disjoint_from].
    repeat split; lia. }
  assert (HT' : rw_cells psegsUS m' (A + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8) tl).
  { apply (Frame.rw_cells_transport _ _ m m' _ _ HT MU WM). cbn [Frame.disjoint_from]. repeat split; lia. }
  change (c0' :: c1 :: c2' :: tl) with ([c0'] ++ ([c1] ++ ([c2'] ++ tl))).
  apply GzReadBridgeU.rw_cells_join2; [exact H0|]. rewrite S0'.
  apply GzReadBridgeU.rw_cells_join2; [exact H1'|]. rewrite S1.
  apply GzReadBridgeU.rw_cells_join2.
  - replace (A + Z.of_nat 4 + Z.of_nat 4) with (A + 8) by lia. exact H2.
  - rewrite S2'. exact HT'.
Qed.

Section ReadTurnCopy.
  Context {rc : runConstT}.

  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation INVR :=
    (@GzReadLoopInvU.INVR rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation INVK :=
    (@GzReadLoopInvU.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation MAINMS := (GzReadLoopInvU.MAINMS sp gp tp p s7 s8 s9 s10 s11).
  #[local] Abbreviation EXITMS := (GzReadLoopInvU.EXITMS sp gp tp p s7 s8 s9 s10 s11).
  #[local] Abbreviation LL acc := (len - Z.of_nat (length acc)).
  #[local] Abbreviation KK acc g := (Z.min (len - Z.of_nat (length acc)) (gz_have g)).

  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_NSTORE : @GzReadLoopInvU.INV_NSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_STORE : @GzReadLoopInvU.INV_STORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                         s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_BSTORE : @GzReadLoopInvU.INV_BSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  

  Lemma rtcu_machine : forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem)
      (ms : machine_state),
    INVR m st d LBL fc g acc -> 0 < LL acc -> gz_have g <> 0 ->
    MAINMS ms (LL acc) (b + Z.of_nat (length acc)) (Z.of_nat (length acc)) m fc ->
    evt psegsUS (fun ms' => exists m' : mem,
        INVR m' st d LBL fc (rtc_g2 (KK acc g) g) (acc ++ rtc_bytes (KK acc g) g)
        /\ Z.of_nat (length (rtc_bytes (KK acc g) g)) = KK acc g
        /\ (if (LL acc - KK acc g =? 0) || negb (gz_err g =? ZIface.Z_OK)
            then EXITMS ms' (LL acc - KK acc g) (b + Z.of_nat (length acc) + KK acc g)
                   (Z.of_nat (length acc) + KK acc g) m' fc
            else MAINMS ms' (LL acc - KK acc g) (b + Z.of_nat (length acc) + KK acc g)
                   (Z.of_nat (length acc) + KK acc g) m' fc)) ms.
  Proof using H_ENTRY H_NSTORE H_STORE H_BSTORE.
    intros acc g d st LBL fc m ms HI Hlen HC HMS.
    pose proof H_ENTRY as (Ep & PM8 & Eplo & Eimg & Elo & Esp & Elen & Eb & Ebl & Ebp & BNX & BNT & BCL & BNF
                           & HFU & HD1 & HD2 & HD3 & HD4 & HD5 & BNSTK & HTW & BLTB).
    unfold GzReadM.GZ_RD_LEN_MAX in Elen.
    pose proof HI as (HK & HR & HB & HP & HA).
    destruct HR as (Hrep & Hheap & (RH & MO) & HrdW & Hcp & Hf2s & HEA).
    destruct HB as (HBb & (junk & HBj) & HBl).
    destruct HP as ((LU1 & LU2) & HPB).
    unfold GzReadLoopInvU.BAPART in HA. unfold GzReadP.buf_bytes in HBb.
    set (lenl := len - Z.of_nat (length acc)) in *.
    set (bufc := b + Z.of_nat (length acc)) in *.
    set (L := LibBlkMap.bmap (DState.d_blocks d) LBL) in *.
    set (k := Z.min lenl (gz_have g)) in *.
    assert (Ebufc : bufc = b + Z.of_nat (length acc)) by reflexivity.
    assert (Elenl : lenl = len - Z.of_nat (length acc)) by reflexivity.
    assert (Hlenl : 0 < lenl <= len /\ bufc + lenl = b + len /\ b <= bufc /\ 0 <= Z.of_nat (length acc) <= len)
      by (clear - Hlen HBl Ebufc Elenl; lia).

    pose proof RH as (R1 & _ & R3 & R4 & R5 & _).
    assert (Hhv : 0 < gz_have g) by (clear - R4 HC; lia).
    destruct (R5 Hhv) as (Rn0 & Rn1).
    pose proof (GzReadFuelSPf.size_bound g RH) as Hsz. unfold GzReadM.GZ_RD_BUF_MAX in Hsz.
    destruct R3 as [(Z0 & _)|(Hsp & bi & ii & bo & oo & Hin & Hil & Hout & Hol)]; [clear - Z0 Hhv Rn0 Rn1; lia|].
    assert (Hk : 1 <= k <= lenl /\ k <= gz_have g) by (unfold k; clear - Hhv Hlen; lia).
    assert (N1 : 0 < k <= gz_have g) by (clear - Hk; lia).
    assert (N2 : 0 < gz_have g < 2^31) by (clear - Hhv Rn0 Rn1 Hsz; lia).
    assert (N3 : k <= lenl < 2^31) by (clear - Hk Hlenl Elen; lia).
    assert (N3l : 0 < lenl < 2^31) by (clear - Hlenl Elen; lia).
    assert (N9 : 0 <= bufc) by (clear - Hlenl Eb; lia).
    assert (N10 : bufc + lenl < 2^64) by (clear - Hlenl Ebl; lia).
    assert (N11 : 0 <= Z.of_nat (length acc) < 2^31) by (clear - Hlenl Elen; lia).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    assert (Csp : 0 <= bv_unsigned sp + -80 < 2^64) by (clear - Ep Eplo Elo SPR; lia).

     
    assert (D0 : 0 <= GzRocDSU.GZFETCH_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (HT0 : DState.d_alloc_n d + 0 < 2^31).
    { apply (GzReadLoopInv1bU.rl1_inv_tick Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
               m st d LBL fc g _ HK HTW).
      unfold GzReadPW2.GZFETCH_TICKS_W. lia. }
    pose proof (GzReadLoopInv1bU.rl1_inv_pre Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                  m st d LBL fc g 0 0 (Z_to_bv 64 0) HK ltac:(lia) ltac:(lia) ltac:(lia) HT0
                  ltac:(vm_compute; reflexivity)) as CP.
    destruct CP as [DPc _]. destruct DPc as (_ & _ & _ & _ & _ & _ & _ & _ & HAT & _).

    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcells & L1 & L2 & L3 & L4 & Hrg & Hrest & Hnb & Hmode & Hap).
    destruct (rtc_ranges_sel g Hrg) as (RGpos & RGerr & (_ & PB2)).
    unfold gz_s64 in RGpos. unfold gz_s32 in RGerr. unfold GZ_OFF_MAX in PB2.
    pose proof Hrest as (_ & _ & _ & Hbuf & _).
    assert (Ebufs : gz_bufs g = true) by (unfold gz_bufs; destruct (Z.eqb_spec (gz_size g) 0); [lia| reflexivity]).
    destruct (Hbuf Ebufs) as (_ & Hbo).
    assert (Erd : gz_rd g = true) by (unfold gz_rd; rewrite R1; apply Z.eqb_refl).
    assert (Elive : gz_out_live g = (gz_next g, gz_next g + gz_have g)).
    { unfold gz_out_live. rewrite R1, Z.eqb_refl. destruct (Z.ltb_spec 0 (gz_have g)); [reflexivity| lia]. }
    rewrite Elive, Hout in Hbo. cbn [fst snd] in Hbo.
    pose proof Hbo as ((ko & Hko & Hka & Hks) & _).
    assert (Hbo_own : In bo (gz_owned g)) by exact (in_owned_out g bo oo Hout).
    assert (Hbo_in : In bo (gz_blks g)).
    { pose proof Hbo_own as X. unfold gz_owned in X. destruct (gz_blks g); [exact X | right; exact X]. }
    assert (Hbo_ns : bo <> gz_self g) by exact (owned_not_self L g p bo Hap Hself Hbo_own).

    destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g HK) as (HMI & HRH & _ & HSTK).
    rewrite (unsigned_lit (bv_unsigned sp + -80)) in HSTK by exact Csp.
    assert (HoA : 0 < oa /\ oa + Z.of_nat (length oo) < 2^63 /\ oa + Z.of_nat (length oo) <= lo).
    { destruct Hheap as (_ & HIN & _). destruct (HIN bo Hbo_in) as (k0 & Hk0 & Hin0).
      rewrite Hko in Hk0. injection Hk0 as <-.
      pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m ko HRH Hin0) as (A0 & A1 & A2).
      pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m ko HRH Hin0) as AP.
      pose proof (@ATOP_hi rc) as AH. clear - A0 A1 A2 AP AH Hka Hks HAT. lia. }
    assert (N5 : 0 <= oa + gz_next g) by (clear - HoA Rn0; lia).
    assert (N6 : oa + gz_next g + gz_have g < 2^64) by (clear - HoA Rn1 Hol; lia).
    assert (N7 : - 2^63 <= gz_pos g) by (clear - RGpos; lia).
    assert (N8 : gz_pos g + gz_have g < 2^63) by (clear - PB2 LU1; lia).
    assert (N4 : - 2^31 <= gz_err g < 2^31) by exact RGerr.
    assert (Cblk : oa <= oa + gz_next g /\ oa + gz_next g + gz_have g <= blk_addr ko + blk_size ko /\ blk_addr ko = oa)
      by (clear - Hka Hks Rn0 Rn1 Hol; lia).

    destruct (GzReadBridgeU.gz_cells_view m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hcells)
      as (Hhead & Hcur).
    assert (Enl : gz_next_live g = true).
    { unfold gz_next_live. rewrite Erd. destruct (Z.ltb_spec 0 (gz_have g)); [reflexivity| lia]. }
    rewrite Enl, Erd in Hhead. cbn [negb pick] in Hhead. unfold GzReadBridgeU.rd_head in Hhead.
    pose proof Hhead as HHV. apply GzReadBridgeHeadU.gzh_have in HHV. rewrite Z.add_0_r in HHV.
    pose proof Hhead as HNX. apply GzReadBridgeHeadU.gzh_next in HNX.
    pose proof Hhead as HER. apply GzReadBridgeHeadU.gzh_err in HER.

    set (bytes := firstn (Z.to_nat k) (skipn (Z.to_nat (gz_next g)) oo)).
    assert (Ebytes : rtc_bytes k g = bytes) by (unfold rtc_bytes; rewrite Hout; reflexivity).
    assert (Lb : length bytes = Z.to_nat k)
      by (unfold bytes; rewrite length_firstn, length_skipn; clear - Hk Rn0 Rn1 Hol; lia).
    assert (Lzb : Z.of_nat (length (zbytes bytes)) = k)
      by (unfold zbytes; rewrite length_map, Lb; clear - Hk; lia).
    assert (Ck0 : 0 <= k <= gz_next g + gz_have g - gz_next g) by (clear - Hk; lia).
    pose proof (rtc_src_bytes m L bo oo oa (gz_next g) (gz_next g + gz_have g) k Hbo Ck0) as HSRC.
    fold bytes in HSRC.
    assert (Ckn : (Z.to_nat k <= Z.to_nat lenl)%nat) by (clear - Hk; lia).
    assert (Ua0 : bv_unsigned (wz bufc) = bufc) by (apply unsigned_lit; clear - N9 N10 N3l; lia).
    assert (Ua1 : bv_unsigned (wz (oa + gz_next g)) = oa + gz_next g)
      by (apply unsigned_lit; clear - N5 N6 N2; lia).
    assert (Ua2 : bv_unsigned (wz k) = k) by (apply unsigned_lit; clear - N1 N2; lia).
    assert (SEP : oa + gz_next g + k <= bufc \/ bufc + k <= oa + gz_next g).
    { destruct (Z_le_gt_dec (oa + gz_next g + k) bufc) as [|G1]; [left; assumption|].
      destruct (Z_le_gt_dec (bufc + k) (oa + gz_next g)) as [|G2]; [right; assumption|]. exfalso.
      destruct (Z_le_gt_dec bufc (oa + gz_next g)) as [G3|G3].
      - apply (HA (oa + gz_next g)); [unfold GzReadP.in_buf; clear - G2 G3 Hlenl Hk; lia|].
        right. exists bo, ko. split; [exact Hbo_in|]. split; [exact Hbo_ns|]. split; [exact Hko|].
        clear - Cblk N1. lia.
      - apply (HA bufc); [unfold GzReadP.in_buf; clear - Hlenl; lia|].
        right. exists bo, ko. split; [exact Hbo_in|]. split; [exact Hbo_ns|]. split; [exact Hko|].
        clear - Cblk N1 G1 G3. lia. }
    assert (Dp : p + 248 <= b \/ b + len <= p).
    { destruct (Z_le_gt_dec (p + 248) b) as [|G1]; [left; assumption|].
      destruct (Z_le_gt_dec (b + len) p) as [|G2]; [right; assumption|]. exfalso.
      destruct (Z_le_gt_dec b p) as [G3|G3].
      - apply (Ebp p); [unfold GzReadP.in_buf|]; clear - G2 G3; lia.
      - apply (Ebp b); [unfold GzReadP.in_buf|]; clear - G1 G3 Hlenl; lia. }
    assert (Dk : p + 136 <= bufc \/ bufc + k <= p) by (clear - Dp Hlenl Hk; lia).
    assert (Dk2 : p + 248 <= bufc \/ bufc + lenl <= p) by (clear - Dp Hlenl; lia).
     
    assert (BS : bufc + lenl <= lo \/ bv_unsigned sp <= bufc).
    { destruct (Z_lt_ge_dec bufc lo) as [G1|G1].
      - left. destruct (Z_le_gt_dec (bufc + lenl) lo) as [G2|G2]; [exact G2|]. exfalso.
        apply (BNSTK lo); [unfold GzReadP.in_buf; clear - G1 G2 Hlenl; lia | clear - Elo Csp; lia].
      - right. destruct (Z_lt_ge_dec bufc (bv_unsigned sp)) as [G2|G2]; [|clear - G2; lia]. exfalso.
        apply (BNSTK bufc); [unfold GzReadP.in_buf; clear - Hlenl; lia | clear - G1 G2; lia]. }
     
    assert (FPR : forall a, gzfp L p g a -> 0 <= a < lo).
    { intros a [Ha | (b1 & k1 & Hb1 & _ & Hk1 & Ha)]; [clear - Ha Ep Eplo; lia|].
      destruct Hheap as (_ & HIN & _). destruct (HIN b1 Hb1) as (k' & Hk' & Hin'). rewrite Hk1 in Hk'.
      injection Hk' as <-.
      pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k1 HRH Hin') as (A0 & A1 & A2).
      clear - A0 A1 A2 HAT Ha. lia. }

    destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ems).
    subst ms.
    match goal with |- evt _ ?Q _ => set (POST := Q) end.

    destruct (GzReadLen0U.rtu_ncell_inv Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g HK) as (w12 & N12).

     
    assert (CONT : forall (m' : mem) (n : Z), n = k ->
      Frame.munch [(bv_unsigned sp + -80 + 12, bv_unsigned sp + -80 + 16)] m m' ->
      Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
      rw_cells psegsUS m' (bv_unsigned sp + -80 + 12) [C4 (wz n)] ->
      evt psegsUS POST
        (MS (mkR (wz GzReadWalkU.GR_a0) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz p) (wz (Z.of_nat (length acc)))
                 (wz bufc) (wz (oa + gz_next g)) (wz n) a3 a4 a5 a6 a7 (wz lenl) (wz bufc) (wz (-1)) (wz 4294967295)
                 (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (wz AddrUS.f_memcpy) fc None m' (seg_rom psegsUS))).
    { intros m' n En MU WM MI' NK. subst n.
      assert (STK' : stk psegsUS m' lo (bv_unsigned sp + -80)).
      { eapply Frame.stk_transport; [exact HSTK | exact MU | exact WM |].
        intros x Hx. left. cbn [Frame.outside]. split; [clear - Hx; lia | exact I]. }
      assert (HI' : INVR m' st d LBL fc g acc).
      { apply (GzReadLen0U.rtu_nstore_invr Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f
                 H_ENTRY H_NSTORE m m' st d LBL fc g acc (wz k) HI WM MI').
        - intros x Hx. apply MU. cbn [Frame.outside]. split; [clear - Hx; lia | exact I].
        - replace (bv_unsigned sp - 68) with (bv_unsigned sp + -80 + 12) by ring. exact NK. }
      pose proof HI' as (HK' & _ & (HBb' & (junk' & HBj') & _) & _).
      unfold GzReadP.buf_bytes in HBb'.
      assert (KeepN : forall A cs, rw_cells psegsUS m A cs ->
                A + Z.of_nat (cells_size cs) <= bv_unsigned sp + -80 + 12 -> rw_cells psegsUS m' A cs).
      { intros A cs Hc Hd. apply (Frame.rw_cells_transport _ _ m m' A cs Hc MU WM). cbn [Frame.disjoint_from].
        split; [clear - Hd; lia | exact I]. }
      assert (HSRC' : bytes_at psegsUS m' (oa + gz_next g) (zbytes bytes)).
      { apply (Frame.bytes_at_transport _ _ m m' _ _ HSRC MU). rewrite Lzb. cbn [Frame.disjoint_from].
        split; [clear - HoA Rn0 Rn1 Hol Hk Elo; lia | exact I]. }
      destruct (rtc_cb_split m' bufc (Z.to_nat lenl) (Z.to_nat k) junk' HBj' Ckn) as (Hd1 & Hd2).
      eapply evt_cut.
      { refine (F_memcpy.memcpy_spec (wz GzReadWalkU.GR_a0) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz p)
                  (wz (Z.of_nat (length acc))) (wz bufc) (wz (oa + gz_next g)) (wz k) a3 a4 a5 a6 a7 (wz lenl) (wz bufc)
                  (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6 F' fc m' (zbytes bytes)
                  (firstn (Z.to_nat k) junk') _ _ _ _ MI').
        - rewrite Ua1. exact HSRC'.
        - rewrite Ua2. unfold zbytes. rewrite length_map. exact Lb.
        - rewrite Ua0, Ua2. exact Hd1.
        - rewrite Ua0, Ua1, Ua2. exact SEP. }
      intros ms2 (t0b & t1b & t2b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & mb & E2 & MUb & WMb
                  & MIb & HDb & HSb).
      subst ms2. rewrite Ua0, Ua2 in MUb, HDb. rewrite rtcu_ret_a0.

      assert (Ub : forall x : word, bv_unsigned x < bufc \/ bufc + k <= bv_unsigned x -> mb x = m' x)
        by (intros x Hx; exact (GzReadLen0U.rl0_munch1_word m' mb bufc (bufc + k) x MUb Hx)).
      assert (UbZ : forall a, 0 <= a < 2^64 -> a < bufc \/ bufc + k <= a -> mb (wa a) = m' (wa a))
        by (intros a Hr Ha; apply Ub; rewrite wa_unsigned by exact Hr; exact Ha).
      assert (Keep : forall A cs, rw_cells psegsUS m' A cs -> A + Z.of_nat (cells_size cs) <= bufc \/ bufc + k <= A ->
                     rw_cells psegsUS mb A cs).
      { intros A cs Hc Hd. pose proof (rw_cells_bound psegsUS m' A cs Hc) as Bd.
        apply (rw_cells_agree psegsUS m' mb A cs Hc WMb). intros a Ha. apply UbZ; clear - Hd Bd Ha; lia. }
      assert (HDbytes : bytes_at psegsUS mb bufc (zbytes bytes)).
      { pose proof (rw_cells_bytes_at psegsUS mb bufc _ HDb) as X. cbn [cells_bytes cbytes] in X.
        rewrite app_nil_r in X. exact X. }
      assert (STKb : stk psegsUS mb lo (bv_unsigned sp + -80))
        by exact (rtc_stk_store m' mb lo (bv_unsigned sp + -80) bufc (bufc + k) (zbytes bytes) STK'
                    (f_equal (Z.add bufc) (eq_sym Lzb)) MUb WMb HDbytes).
      assert (Cb1 : b <= bufc) by (clear - Hlenl; lia).
      assert (Cb2 : bufc + k <= b + len) by (clear - Hlenl Hk; lia).
      assert (HKb : INVK mb st d LBL fc g).
      { apply (H_BSTORE m' mb st d LBL fc g bufc (bufc + k) HK' WMb MIb STKb Cb1 Cb2).
        intros x Hx. apply Ub. clear - Hx. lia. }
       
      assert (Hheadb : rw_cells psegsUS mb p
                (RehostTac.gz_head (gz_have g) (oa + gz_next g) (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g)
                   (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g)
                   (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
                   (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn)))).
      { apply (Keep p _ (KeepN p _ Hhead ltac:(unfold RehostTac.gz_head; cbn [cells_size csize]; clear - Eplo Elo; lia))).
        unfold RehostTac.gz_head. cbn [cells_size csize]. clear - Dk. lia. }
      assert (Hcurb : rw_cells psegsUS mb (p + 136)
                (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) (gz_avail_in g)
                   (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no)
                   (pick (gz_has_def g) (gz_avail_out g) ao) zr1 zr2)).
      { apply (Keep (p + 136) _
                 (KeepN (p + 136) _ Hcur
                    ltac:(unfold GzReadBridgeU.zs_cur; cbn [cells_size csize c8 c4]; clear - Eplo Elo; lia))).
        unfold GzReadBridgeU.zs_cur. cbn [cells_size csize c8 c4]. clear - Dp Hlenl Hk. lia. }
      assert (NKb : rw_cells psegsUS mb (bv_unsigned sp + -80 + 12) [C4 (wz k)]).
      { apply (Keep _ _ NK). cbn [cells_size csize]. clear - BS Hk Csp Elo. lia. }
      pose proof Hheadb as HHVb. apply GzReadBridgeHeadU.gzh_have in HHVb. rewrite Z.add_0_r in HHVb.
      pose proof Hheadb as HNXb. apply GzReadBridgeHeadU.gzh_next in HNXb.
      pose proof Hheadb as HERb. apply GzReadBridgeHeadU.gzh_err in HERb.
      assert (UFP : forall a, gzfp L p g a -> mb (wa a) = m (wa a)).
      { intros a Ha. pose proof (FPR a Ha) as Hr.
        assert (Hr64 : 0 <= a < 2^64) by (clear - Hr Elo Csp; lia).
        rewrite (UbZ a Hr64).
        - apply MU. rewrite wa_unsigned by exact Hr64. cbn [Frame.outside]. split; [clear - Hr Elo; lia | exact I].
        - destruct (Z_lt_ge_dec a b) as [G0|G1]; [left; clear - G0 Hlenl; lia|].
          destruct (Z_lt_ge_dec a (b + len)) as [G2|G3]; [|right; clear - G3 Hlenl Hk; lia].
          exfalso. apply (HA a); [unfold GzReadP.in_buf; clear - G1 G2; lia | exact Ha]. }

      

      assert (FIN : forall (m2 : mem) (fl : Z) (y12 y13 : word), fl = (if gz_err g =? 0 then 0 else -1) ->
        Frame.munch [(p, p + 4); (p + 8, p + 16)] mb m2 -> Frame.wmono psegsUS mb m2 -> mem_inv psegsUS m2 ->
        rw_cells psegsUS m2 p [C4 (wz (gz_have g - k))] -> rw_cells psegsUS m2 (p + 8) [C8 (wz (oa + gz_next g + k))] ->
        evt psegsUS POST
          (MS (mkR (wz GzReadWalkU.GR_a0) (wz (bv_unsigned sp + -80)) gp tp t0b t1b t2b (wz p)
                   (wz (Z.of_nat (length acc))) (wz fl) (wz k) y12 y13 a4b a5b a6b a7b (wz lenl) (wz bufc) (wz (-1))
                   (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3b t4b t5b t6b)
              F' (wz GzReadWalkU.GR_dc) fc None m2 (seg_rom psegsUS))).
      { intros m2 fl y12 y13 Efl MU2 WM2 MI2 HV2 HN2.
        assert (Keep2 : forall A cs, rw_cells psegsUS mb A cs -> A + Z.of_nat (cells_size cs) <= p \/ p + 16 <= A ->
                        rw_cells psegsUS m2 A cs).
        { intros A cs Hc Hd. apply (Frame.rw_cells_transport _ _ mb m2 A cs Hc MU2 WM2). cbn [Frame.disjoint_from].
          repeat split; clear - Hd; lia. }
        assert (Hhead2 : rw_cells psegsUS m2 p
                  (RehostTac.gz_head (gz_have g - k) (oa + gz_next g + k) (gz_pos g) (gz_mode g) (gz_fd g) pa
                     (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g)
                     (gz_level g) (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
                     (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn)))).
        { unfold RehostTac.gz_head in Hheadb |- *.
          apply (rtcu_swap02 mb m2 p _ _ _ _ _ _ Hheadb WM2 MU2);
            [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | exact HV2 | exact HN2]. }
        pose proof Hhead2 as HPS2. apply GzReadBridgeHeadU.gzh_pos in HPS2.
        assert (B0c : 0 < bufc) by (clear - Eb Hlenl; lia).
        apply (GzReadDcNU.gr_dcN _ p k bufc (gz_pos g) lenl (Z.of_nat (length acc)) m2 F' fc
                 (wz GzReadWalkU.GR_a0) (wz (bv_unsigned sp + -80)) gp tp t0b t1b t2b (wz fl) (wz 0) y12 y13
                 a4b a5b a6b a7b (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11 t3b t4b t5b t6b);
          [clear - Ep; lia | clear - Eplo Elo Csp; lia | clear - N1 N2; lia | exact B0c | clear - N10 N3; lia
          | clear - N7; lia | clear - N8 N1; lia | clear - N3 N3l; lia | clear - N11; lia | clear - N11 N3; lia
          | exact MI2 | exact HPS2 |].
        intros m3 y11 y12' y13' y14 y15 MU3 WM3 MI3 HP3.
        set (g2 := rtc_g2 k g).
        assert (Epos : SysState.s64 (gz_pos g + k) = gz_pos g + k)
          by (apply GzSeekM.s64_id; clear - N7 N8 N1; lia).
        assert (Keep3 : forall A cs, rw_cells psegsUS m2 A cs -> A + Z.of_nat (cells_size cs) <= p + 16 \/ p + 24 <= A ->
                        rw_cells psegsUS m3 A cs).
        { intros A cs Hc Hd. apply (Frame.rw_cells_transport _ _ m2 m3 A cs Hc MU3 WM3). cbn [Frame.disjoint_from].
          repeat split; clear - Hd; lia. }
        assert (Keep23 : forall A cs, rw_cells psegsUS mb A cs -> A + Z.of_nat (cells_size cs) <= p \/ p + 24 <= A ->
                         rw_cells psegsUS m3 A cs).
        { intros A cs Hc Hd. apply Keep3; [apply Keep2; [exact Hc | clear - Hd; lia] | clear - Hd; lia]. }
        assert (U3 : forall x : word, bv_unsigned x < p \/ p + 24 <= bv_unsigned x -> m3 x = mb x).
        { intros x Hx. rewrite (MU3 x ltac:(cbn [Frame.outside]; split; [clear - Hx; lia | exact I])).
          apply MU2. cbn [Frame.outside]. split; [clear - Hx; lia | split; [clear - Hx; lia | exact I]]. }
        assert (WM3t : Frame.wmono psegsUS mb m3) by exact (wmono_trans psegsUS mb m2 m3 WM2 WM3).
        assert (ST3 : stk psegsUS m3 lo (bv_unsigned sp + -80)).
        { apply (Frame.stk_transport _ [(p, p + 24)] mb m3 lo _ STKb); [| exact WM3t |].
          - intros x Hx. apply U3. cbn [Frame.outside] in Hx. destruct Hx as [Hx _]. clear - Hx. lia.
          - intros x Hx. left. cbn [Frame.outside]. split; [clear - Hx Eplo; lia | exact I]. }
        assert (Hhead3 : rw_cells psegsUS m3 p
                  (RehostTac.gz_head (gz_have g - k) (oa + gz_next g + k) (gz_pos g + k) (gz_mode g) (gz_fd g) pa
                     (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g)
                     (gz_level g) (gz_strategy g) rs (gz_skip g) 0 (gz_err g) ma
                     (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn)))).
        { pose proof Hhead2 as X. apply GzReadBridgeHeadU.gz_head_pos_split in X. destruct X as (HA3 & _ & HT3).
          apply GzReadBridgeHeadU.gz_head_pos_join.
          - apply (Keep3 _ _ HA3). cbn [cells_size csize]. clear - Ep. lia.
          - exact HP3.
          - apply (Keep3 _ _ HT3). right. clear - Ep. lia. }
        assert (OFP : forall a, gz_blks_fp L (gz_owned g) a -> gzfp L p g a).
        { intros a (b1 & k1 & Hb1 & Hk1 & Hr). right. exists b1, k1.
          split; [pose proof Hb1 as X; unfold gz_owned in X; destruct (gz_blks g); [exact X | right; exact X]|].
          split; [exact (owned_not_self L g p b1 Hap Hself Hb1)|]. split; [exact Hk1 | exact Hr]. }
        assert (Hrep2 : gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 L p g2).
        { apply (GzStateRebuildP.gzrep_rebuild psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m3 L p g g2 pa ma ia oa
                   (oa + (gz_next g + k)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                   GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame Hrep).
          - unfold GzStateRebuildP.gz_same_blocks. repeat (split; [reflexivity|]). left; reflexivity.
          - apply (gzrest_rewin_out psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g g2 pa ma ia oa Hrest);
              try reflexivity.
            assert (Elive2 : gz_out_live g2
                             = if 0 <? gz_have g - k then (gz_next g + k, gz_next g + k + (gz_have g - k)) else (0, 0)).
            { unfold gz_out_live. change (gz_mode g2) with (gz_mode g). rewrite R1, Z.eqb_refl. reflexivity. }
            rewrite Elive, Elive2. unfold gz_win_in.
            destruct (Z.ltb_spec 0 (gz_have g - k)) as [G0|G0];
              [right; cbn [fst snd]; clear - G0 N1; lia | left; reflexivity].
          - exact (rtc_ranges2 k g Hrg (conj (Z.lt_le_incl _ _ (proj1 N1)) (proj2 N1))).
          - exact Hnb.
          - exact Hmode.
          - exact L1.
          - exact L2.
          - exact L3.
          - exact L4.
          - exact (wmono_trans psegsUS m mb m3 (wmono_trans psegsUS m m' mb WM WMb) WM3t).
          - intros a Ha Hw.
            assert (Hfp : gzfp L p g a) by (destruct Ha as [Ha|Ha]; [left; exact Ha | exact (OFP a Ha)]).
            pose proof (FPR a Hfp) as Hr.
            assert (Hr64 : 0 <= a < 2^64) by (clear - Hr Elo Csp; lia).
            rewrite <- (UFP a Hfp). apply U3. rewrite wa_unsigned by exact Hr64.
            destruct Ha as [Ha | (b1 & k1 & Hb1 & Hk1 & Hr1)]; [unfold gz_state_w in Hw; clear - Ha Hw; lia|].
            pose proof (Hap b1 k1 Hb1 Hk1) as Hq. clear - Hq Hr1. lia.
          - pose proof (Keep23 (p + 136) _ Hcurb) as Hcur3.
            assert (D24 : p + 24 <= p + 136) by (clear - Ep; lia).
            specialize (Hcur3 (or_intror D24)).
            replace (oa + gz_next g + k) with (oa + (gz_next g + k)) in Hhead3 by (clear; lia).
            pose proof (GzReadBridgeU.gz_cells_unview m3 p (gz_have g - k) (oa + (gz_next g + k)) (gz_pos g + k)
                          (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g) (gz_how g) (gz_start g)
                          (gz_eof g) (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g) (gz_err g) ma (gz_junk g)
                          (gz_again g) fn pad1 pad2 _ L1 L2 Hhead3 Hcur3) as CE.
            unfold gz_cells.
            replace (gz_rd g2) with true by (symmetry; exact Erd).
            replace (gz_pos g2) with (gz_pos g + k) by (symmetry; exact Epos).
            replace (if gz_next_live g2 then oa + gz_next g2 else oa + (gz_next g + k)) with (oa + (gz_next g + k))
              by (destruct (gz_next_live g2); reflexivity).
            cbn [pick negb]. unfold GzReadBridgeU.zs_cur in CE. cbn [app] in CE. exact CE. }
        assert (HI3 : INVR m3 st d LBL fc g2 (acc ++ bytes)).
        { unfold GzReadLoopInvU.INVR. split; [| split; [| split; [| split]]].
          - apply (H_STORE mb m3 st d LBL fc g g2 HKb); [| exact WM3t | exact MI3 | exact ST3 | | reflexivity | reflexivity].
            + unfold GzReadLoopInvU.RHND. split.
              * exact (gzrep_agree psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m mb L L p g
                         GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame Hrep
                         (wmono_trans psegsUS m m' mb WM WMb) (fun _ _ => eq_refl) UFP).
              * exact (conj Hheap (conj (conj RH MO) (conj HrdW (conj Hcp (conj Hf2s HEA))))).
            + intros x Hx. apply U3. clear - Hx. lia.
          - unfold GzReadLoopInvU.RHND. split; [exact Hrep2|]. split; [exact Hheap|].
            split; [split; [exact (rtc_rhinv2 k g RH (conj (Z.lt_le_incl _ _ (proj1 N1)) (proj2 N1))) | exact MO]|].
            split; [exact HrdW|]. split; [exact Hcp|]. split; [exact Hf2s | exact HEA].
          - unfold GzReadLoopInvU.BUFR, GzReadP.buf_bytes. split; [| split].
            + rewrite length_app, map_app, Lb. apply Keep23; [| cbn [cells_size csize]; clear - Dp Hlenl Hk Ebufc; lia].
              apply rtc_cb_join; [apply (Keep b _ HBb'); cbn [cells_size csize]; clear - Ebufc; lia | exact HDb].
            + exists (skipn (Z.to_nat k) junk').
              replace (b + Z.of_nat (length (acc ++ bytes))) with (bufc + Z.of_nat (Z.to_nat k))
                by (rewrite length_app, Lb; clear - Ebufc; lia).
              replace (Z.to_nat (len - Z.of_nat (length (acc ++ bytes)))) with (Z.to_nat lenl - Z.to_nat k)%nat
                by (rewrite length_app, Lb; clear - Elenl Hk; lia).
              apply Keep23; [apply (Keep _ _ Hd2)|]; cbn [cells_size csize]; clear - Dp Hlenl Hk; lia.
            + rewrite length_app, Lb. clear - Hlenl Hk Elenl. lia.
          - unfold GzReadLoopInvU.POSR, GzBoundS.gz_lowU, g2.
            rewrite rtc_g2_have, rtc_g2_pos, rtc_g2_skip, Epos, length_app, Nat2Z.inj_add, Lb.
            unfold GzBoundS.GZ_BND in HPB |- *. clear - LU1 LU2 HPB Hk. lia.
          - exact HA. }
        subst fl.
        destruct ((lenl - k =? 0) || negb (gz_err g =? ZIface.Z_OK)) eqn:Ec.
        - destruct (Z.eq_dec (lenl - k) 0) as [L0|L0].
          + rewrite L0. apply GzReadWalkU.gr_120z.
            apply Exec.evt_done. subst POST. cbv beta. exists m3. rewrite Ebytes, L0.
            split; [exact HI3|]. split; [rewrite Lb; clear - Hk; lia|].
            unfold GzReadLoopInvU.EXITMS. do 20 eexists. reflexivity.
          + assert (HE : gz_err g <> 0).
            { apply orb_true_iff in Ec. destruct Ec as [E|E]; [apply Z.eqb_eq in E; contradiction|].
              apply negb_true_iff, Z.eqb_neq in E. exact E. }
            replace (gz_err g =? 0) with false by (symmetry; apply Z.eqb_neq; exact HE).
            apply (GzReadWalkU.gr_120s _ (lenl - k) (-1)); [clear - L0 Hk N3l; lia | clear - Ep; lia | clear - Ep; lia |].
            apply Exec.evt_done. subst POST. cbv beta. exists m3. rewrite Ebytes.
            split; [exact HI3|]. split; [rewrite Lb; clear - Hk; lia|].
            unfold GzReadLoopInvU.EXITMS. do 20 eexists. reflexivity.
        - apply orb_false_iff in Ec as (Ec1 & Ec2). apply Z.eqb_neq in Ec1.
          apply negb_false_iff, Z.eqb_eq in Ec2.
          replace (gz_err g =? 0) with true by (symmetry; apply Z.eqb_eq; exact Ec2).
          apply (GzReadWalkU.gr_120l _ (lenl - k)); [clear - Ec1 Hk N3l; lia|].
          apply Exec.evt_done. subst POST. cbv beta. exists m3. rewrite Ebytes.
          split; [exact HI3|]. split; [rewrite Lb; clear - Hk; lia|].
          unfold GzReadLoopInvU.MAINMS. do 17 eexists. reflexivity. }

      assert (NXP : 0 < oa + gz_next g) by (clear - HoA Rn0; lia).
      destruct (Z.eq_dec (gz_err g) 0) as [EZ|EZ].
      - rewrite EZ in HERb.
        apply (GzReadWalkU.gr_a0z _ p (bv_unsigned sp + -80) k (gz_have g) (oa + gz_next g));
          [clear - Ep; lia | clear - Eplo Elo Csp; lia | clear - Csp; lia | clear - SPR; lia | clear - Eplo Elo; lia
          | clear - N1; lia | clear - N2; lia | exact NXP | clear - N6 N1; lia | exact MIb | exact NKb | exact HHVb
          | exact HNXb | exact HERb |].
        intros m2 y12 y13 MU2 WM2 MI2 HV2 HN2.
        apply (FIN m2 0 y12 y13); [rewrite EZ; reflexivity | exact MU2 | exact WM2 | exact MI2 | exact HV2 | exact HN2].
      - apply (GzReadWalkU.gr_a0e _ p (bv_unsigned sp + -80) k (gz_have g) (oa + gz_next g) (gz_err g));
          [clear - Ep; lia | clear - Eplo Elo Csp; lia | clear - Csp; lia | clear - SPR; lia | clear - Eplo Elo; lia
          | clear - N1; lia | clear - N2; lia | exact NXP | clear - N6 N1; lia | exact N4 | exact EZ | exact MIb
          | exact NKb | exact HHVb | exact HNXb | exact HERb |].
        intros m2 y12 y13 MU2 WM2 MI2 HV2 HN2.
        apply (FIN m2 (-1) y12 y13); [| exact MU2 | exact WM2 | exact MI2 | exact HV2 | exact HN2].
        destruct (Z.eqb_spec (gz_err g) 0); [contradiction | reflexivity]. }

     
    apply (GzReadWalkU.gr_64a _ lenl); [clear - N3l; lia|].
    destruct (Z_le_gt_dec lenl (gz_have g)) as [GE|LT].
    - assert (Ek : lenl = k) by (unfold k; clear - GE; lia).
      apply (GzReadWalkU.gr_70ge _ p (bv_unsigned sp + -80) lenl (gz_have g) bufc (oa + gz_next g) w12);
        [clear - Ep; lia | clear - Eplo Elo Csp; lia | clear - Csp; lia | clear - SPR; lia | clear - Eplo Elo; lia
        | clear - N3l; lia | clear - N2; lia | exact GE | clear - N9 N10 N3l; lia | clear - N5 N6 N2; lia | exact HMI
        | exact HHV | exact HNX | exact N12 |].
      intros m' y12 MU WM MI' NK.
      exact (CONT m' lenl Ek MU WM MI' NK).
    - assert (Ek : gz_have g = k) by (unfold k; clear - LT; lia).
      apply (GzReadWalkU.gr_70lt _ p (bv_unsigned sp + -80) lenl (gz_have g) bufc (oa + gz_next g) w12);
        [clear - Ep; lia | clear - Eplo Elo Csp; lia | clear - Csp; lia | clear - SPR; lia | clear - Eplo Elo; lia
        | clear - N3l; lia | clear - N2; lia | clear - LT; lia | clear - N9 N10 N3l; lia | clear - N5 N6 N2; lia
        | exact HMI | exact HHV | exact HNX | exact N12 |].
      intros m' MU WM MI' NK.
      apply (CONT m' (gz_have g) Ek); [| exact WM | exact MI' | exact NK].
      intros x Hx. apply MU. cbn [Frame.outside] in Hx |- *. destruct Hx as [Hx _].
      split; [exact Hx | split; [exact Hx | exact I]].
  Qed.

  Theorem gz_read_turn_haveU :
    @GzReadLoopInvU.TURN_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
      GzReadLoopInvU.C_HAVE.
  Proof using H_ENTRY H_NSTORE H_STORE H_BSTORE.
    unfold GzReadLoopInvU.TURN_stmt. intros fuel IH acc g d st LBL fc m ms HI Hlen HF HT HC HMS.
    unfold GzReadLoopInvU.C_HAVE in HC. unfold GzReadLoopInvU.LOOP_OK_stmt in IH.
    pose proof H_ENTRY as (_ & _ & _ & _ & _ & _ & Elen & _). unfold GzReadM.GZ_RD_LEN_MAX in Elen.
    pose proof (rtcu_machine acc g d st LBL fc m ms HI Hlen HC HMS) as HM.
    pose proof HI as (_ & _ & (_ & _ & HBl) & _).
    set (lenl := len - Z.of_nat (length acc)) in *.
    set (k := Z.min lenl (gz_have g)) in *.
    assert (Elenl : lenl = len - Z.of_nat (length acc)) by reflexivity.
    assert (Hk : k <= lenl /\ k <= gz_have g) by (unfold k; lia).
    apply (rtc_zlift_ext _ _
             (fun hk => if (lenl - k =? 0) || negb (gz_err g =? ZIface.Z_OK)
                        then ZIface.sret (acc ++ rtc_bytes k g, rtc_g2 k g)
                        else GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
                               (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
                               hk fuel f (lenl - k) (acc ++ rtc_bytes k g) (rtc_g2 k g)) d st _ ms).
    { exact (rtc_loop_have f fuel lenl acc g (ZHooksS.gs0 d) HC ltac:(lia)). }
    destruct ((lenl - k =? 0) || negb (gz_err g =? ZIface.Z_OK)) eqn:Ec.
    - apply GzReadLen0U.rl0_implM with (r := (acc ++ rtc_bytes k g, rtc_g2 k g)); [reflexivity|].
      eapply evt_mono; [exact HM|]. intros ms' (m' & HI' & Lb & HX).
      unfold GzReadLoopInvU.QEXIT. exists m', LBL, fc.
      assert (EG : Z.of_nat (length (acc ++ rtc_bytes k g)) = Z.of_nat (length acc) + k)
        by (rewrite length_app, Nat2Z.inj_add, Lb; reflexivity).
      rewrite EG. split; [exact HI'|].
      replace (len - (Z.of_nat (length acc) + k)) with (lenl - k) by lia.
      replace (b + (Z.of_nat (length acc) + k)) with (b + Z.of_nat (length acc) + k) by lia.
      left. exact HX.
    - eapply implM_evt; [exact HM|]. intros ms' (m' & HI' & Lb & HX).
      pose proof (rtc_loop_have f fuel lenl acc g (ZHooksS.gs0 d) HC ltac:(lia)) as EQ.
      change (Z.min lenl (gz_have g)) with k in EQ. rewrite Ec in EQ.
      apply orb_false_iff in Ec. destruct Ec as (Ec1 & Ec2). apply Z.eqb_neq in Ec1.
      assert (KH : k = gz_have g) by (unfold k in Ec1 |- *; lia).
      assert (EG : Z.of_nat (length (acc ++ rtc_bytes k g)) = Z.of_nat (length acc) + k)
        by (rewrite length_app, Nat2Z.inj_add, Lb; reflexivity).
      assert (HF' : GzReadLoopInvU.FUELR fuel (lenl - k) (rtc_g2 k g) d).
      { destruct HF as (J & M). split.
        - unfold rtc_g2. cbv zeta. apply GzReadFuelSPf.xfer_pos_fj. apply GzReadFuelSPf.xfer_fj; [exact J | lia].
        - assert (HZ0 : GzReadFuelSPf.hz g = 0)
            by (unfold GzReadFuelSPf.hz; destruct (Z.eqb_spec (gz_have g) 0); [contradiction | reflexivity]).
          assert (F2 : GzReadFuelSPf.fm (rtc_g2 k g) (ZHooksS.gs0 d) = GzReadFuelSPf.fm g (ZHooksS.gs0 d))
            by reflexivity.
          assert (E2 : GzReadFuelSPf.ez (rtc_g2 k g) = GzReadFuelSPf.ez g) by reflexivity.
          assert (H2 : GzReadFuelSPf.hz (rtc_g2 k g) = 1)
            by (unfold GzReadFuelSPf.hz; rewrite rtc_g2_have, KH, Z.sub_diag; reflexivity).
          unfold GzReadFuelSPf.rphi in M |- *. rewrite F2, E2, H2. rewrite HZ0 in M. lia. }
      pose proof (IH (acc ++ rtc_bytes k g) (rtc_g2 k g) d st LBL fc m' ms' HI') as IH'.
      rewrite EG in IH'.
      replace (len - (Z.of_nat (length acc) + k)) with (lenl - k) in IH' by lia.
      replace (b + (Z.of_nat (length acc) + k)) with (b + Z.of_nat (length acc) + k) in IH' by lia.
      refine (IH' ltac:(lia) HF' _ HX).
      unfold GzReadLoopInvU.TICKB in HT |- *. destruct HT as (r & gh & E & T). exists r, gh.
      split; [| exact T]. cbv beta in E. rewrite EQ in E. exact E.
  Qed.
End ReadTurnCopy.
