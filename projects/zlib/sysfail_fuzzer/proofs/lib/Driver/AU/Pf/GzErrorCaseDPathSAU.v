(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg StackA GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_strlenA A_mnBrB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a CalleeI6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorMsgRouteKit2SAU GzErrorMsgRouteKit3SAU GzErrorStrlenKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StderrW0A.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation memA := (word -> option byte).
#[local] Abbreviation psegsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.

 
Lemma gecdo_zb_nonulA : forall s : list Z,
  Forall (fun c => 0 < c < 256) s -> ~ In (Z_to_bv 8 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes s).
Proof.
  intros s H Hin. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes in Hin.
  apply in_map_iff in Hin as (c & Hc & Hcs).
  rewrite Forall_forall in H. specialize (H c Hcs).
  apply (f_equal (@bv_unsigned 8)) in Hc. rewrite !Z_to_bv_unsigned in Hc.
  unfold bv_wrap, bv_modulus in Hc. change (2 ^ Z.of_N 8) with 256 in Hc.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma gecdo_path_bytesA : forall g : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_ranges g ->
  Forall (fun c => 0 < c < 256) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_path g).
Proof.
  intros g (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (H & _) & _).
  exact H.
Qed.

 
Lemma gecdo_str_bytesA : forall (segs : list Segment) (m : memA) (a : Z) (l : list Z),
  bytes_at segs m a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes (l ++ [0])) ->
  bytes_at segs m a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes l ++ [Z_to_bv 8 0]).
Proof.
  intros segs m a l H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes in *.
  rewrite map_app in H. exact H.
Qed.

 
Lemma gecdo_bytes_firstnA : forall (segs : list Segment) (m : memA) (a : Z) (bs : list byte) (k : nat),
  bytes_at segs m a bs -> bytes_at segs m a (firstn k bs).
Proof.
  intros segs m a bs k H. rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

 
Lemma gecdo_cells_str_bytesA : forall (segs : list Segment) (m : memA) (a : Z) (l : list Z),
  rw_cells segs m a [CB (length l + 1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes (l ++ [0]))] ->
  bytes_at segs m a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes l ++ [Z_to_bv 8 0]).
Proof.
  intros segs m a l [[_ Hb] _]. apply gecdo_str_bytesA.
  cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
Qed.

 
Lemma gecdo_shz_transportA : forall (W : list (Z * Z)) (m m' : memA) (a n : Z),
  0 <= a -> 0 < n ->
  shz psegsA m a n -> munch W m m' ->
  disjoint_from W (shadow_of a) (Z.of_nat (nshz a n)) -> shz psegsA m' a n.
Proof.
  intros W m m' a n Ha Hn (r & Hr & Hu) MU Hd. exists r. split; [exact Hr|].
  eapply u8ro_transport; [exact Hu | exact MU |].
  pose proof (nshz_pos a n Ha Hn) as Hp.
  unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  destruct (nshz a n) as [|k] eqn:E; [lia|]. try rewrite E in Hd. cbn [Nat.pred].
  replace (k + 1)%nat with (S k) by lia. exact Hd.
Qed.



Lemma gecdo_stk_shz0_atqA : forall (W : list (Z * Z)) (m m2 : memA) (sp D q STK : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsA m sp D -> munch W m m2 ->
  disjoint_from W (shadow_of (sp - D)) (Z.of_nat (nshz (sp - D) D)) ->
  0 <= sp - D -> sp - D <= q - STK -> 0 < STK -> q <= sp -> sp <= 2 ^ 60 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsA m2 q STK.
Proof.
  intros W m m2 sp D q STK H MU Hd H0 H1 H2 H3 H4.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in *.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsA m2 (sp - D) D (q - STK) STK);
    try lia.
  unfold shz0 in *. eapply u8ro_transport; [exact H | exact MU |]. rewrite repeat_length. exact Hd.
Qed.

 
Lemma gecdo_stk_definedA : forall (m m' : memA) (lo hi : Z),
  stk psegsA m lo hi -> wmono psegsA m m' -> (forall x, m x <> None -> m' x <> None) -> AddrAUS.img_hi <= lo ->
  stk psegsA m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) WM DEF HI. split; [exact H0|]. split; [exact H1|].
  intros a Ha. destruct (H a Ha) as [Hw (b & Hb)]. split; [apply WM; exact Hw|].
  assert (HX : AddrAUS.img_hi <= bv_unsigned (wa a)) by (rewrite wa_unsigned by lia; lia).
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.ref_mrd_overlay m' (wa a) (or_intror HX)).
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.ref_mrd_overlay m (wa a) (or_intror HX)) in Hb.
  destruct (m' (wa a)) as [b'|] eqn:E; [exists b'; reflexivity|].
  exfalso. apply (DEF (wa a)); [rewrite Hb; discriminate | exact E].
Qed.

 
Lemma gecdo_chg_munchA : forall (m m' : memA) (lo q : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_stk_chgA psegsA lo q m m' -> munch [(lo, q)] m m'.
Proof. intros m m' lo q (WM & EQ) x Hx. apply EQ. destruct Hx as [Hx _]. exact Hx. Qed.

 
Lemma gecdo_munch_appA : forall (W1 W2 : list (Z * Z)) (m m1 m2 : memA),
  munch W1 m m1 -> munch W2 m1 m2 -> munch (W1 ++ W2) m m2.
Proof.
  intros W1 W2 m m1 m2 H1 H2 x Hx.
  assert (OA : forall (V V' : list (Z * Z)) (y : Z), outside (V ++ V') y -> outside V y /\ outside V' y).
  { induction V as [|[lo hi] V IH]; cbn; intros V' y H; [split; [exact I | exact H]|].
    destruct H as [Ha Hb]. destruct (IH V' y Hb) as [A B]. split; [split; [exact Ha | exact A] | exact B]. }
  destruct (OA W1 W2 _ Hx) as [A B]. rewrite (H2 x B). exact (H1 x A).
Qed.

 
Lemma gecdo_shadow_apartA : forall a n lo hi,
  amem_rng a n -> amem_rng lo (hi - lo) -> 0 < n -> lo <= hi ->
  disjoint_from [(lo, hi)] (shadow_of a) (Z.of_nat (nshz a n)).
Proof.
  intros a n lo hi Ha Hw Hn Hl. cbn [disjoint_from]. split; [|exact I].
  assert (A0 : 0 <= a) by (unfold amem_rng, HIGHMEM_LO in Ha; lia).
  unfold nshz, shadow_of.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  unfold amem_rng, SHB, HIGHMEM_LO in *.
  Z.div_mod_to_equations. lia.
Qed.

Section GzErrorCaseDPathSAU.
  Context {rc : runConstT}.
  Variable AI : AMallocIface.
  Hypothesis HT8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMallocTail.ablock_tail8 AI.

  

  Lemma gecdo_path_okA :
    forall L RNG st LBs (m m2 : memA) (kp : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z))
           (pa q : Z) (str : list byte) (W : list (Z * Z)),
      AHEAP AI L RNG st LBs m2 ->
      In (GzCallAU.to_ablockS kp) LBs -> LibBlkMapA.ab3_addr kp = pa ->
      Z.of_nat (length str) + 1 <= LibBlkMapA.ab3_size kp ->
      bytes_at psegsA m pa (str ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) str ->
      shz psegsA m pa (Z.of_nat (length str) + 1) ->
      munch W m m2 -> disjoint_from W pa (Z.of_nat (length str) + 1) ->
      disjoint_from W (shadow_of pa) (Z.of_nat (nshz pa (Z.of_nat (length str) + 1))) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m2 ->
      mem_inv psegsA m2 ->
      HIGHMEM_LO <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
      q <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsA m2 q
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m2
        (q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
      ATOP + 8 <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
      rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      rng RNG (q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
      0 <= pa ->
      exists slack : list byte, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m2 q pa str slack.
  Proof.
    intros L RNG st LBs m m2 kp pa q str W HAH INB Ak Sk BY NN SH MU D1 D2 RTC RRS MI HL S47 SZ0 MAP HLQ FIMG FSTK A0.
    assert (BY2 : bytes_at asegs m2 pa (str ++ [Z_to_bv 8 0])).
    { change asegs with psegsA.
      eapply bytes_at_transport; [exact BY | exact MU |].
      rewrite length_app. cbn [length]. replace (Z.of_nat (length str + 1)) with (Z.of_nat (length str) + 1) by lia.
      exact D1. }
    pose proof (gecdo_shz_transportA W m m2 pa (Z.of_nat (length str) + 1) A0 ltac:(lia) SH MU D2) as SH2.
    exact (GzErrorMsgRouteKit3SAU.gemr_strlen_heap2A AI HT8 L RNG st LBs m2 (fst (fst kp)) pa
             (LibBlkMapA.ab3_size kp) q str HAH ltac:(rewrite <- Ak; exact INB) Sk BY2 NN SH2 RTC RRS MI HL S47 SZ0
             MAP HLQ FIMG FSTK A0).
  Qed.

  

  Lemma gecdo_skp_atm2A :
    forall L RNG st LBs (m m1 m2 : memA) (kp : (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z))
           (sp p pa lo D : Z) (str : list byte),
      AHEAP AI L RNG st LBs m2 ->
      In (GzCallAU.to_ablockS kp) LBs -> LibBlkMapA.ab3_addr kp = pa ->
      Z.of_nat (length str) + 1 <= LibBlkMapA.ab3_size kp ->
      (LibBlkMapA.ab3_addr kp + LibBlkMapA.ab3_size kp <= p \/ p + 248 <= LibBlkMapA.ab3_addr kp) ->
      bytes_at psegsA m pa (str ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) str ->
      shz psegsA m pa (Z.of_nat (length str) + 1) -> amem_rng pa (Z.of_nat (length str) + 1) ->
      amem_rng p 248 ->
      munch [(sp - 80, sp)] m m1 -> munch [(p + 120, p + 124)] m1 m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m2 ->
      mem_inv psegsA m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsA m sp D ->
      stk psegsA m2 lo (sp - 80) ->
      HIGHMEM_LO <= lo -> ATOP + 8 <= lo -> AddrAUS.img_hi <= lo ->
      lo <= sp - D -> 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK <= D -> sp <= 2 ^ 47 ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
      pa + Z.of_nat (length str) + 1 <= lo ->
      rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (sp - lo) -> 0 <= pa ->
      exists slack : list byte,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m2 (sp - 80) pa str slack.
  Proof.
    intros L RNG st LBs m m1 m2 kp sp p pa lo D str HAH INB Ak Sk APk BY NN SH AMp AMs MU1 MU2 RTC RRS MI SZ ST2
           HHL HAT HIM HLD HD S47 AMS0 PEND FIMG FSTK A0.
    pose proof ST2 as (LO0 & _ & _).
    pose proof (gecdo_munch_appA _ _ m m1 m2 MU1 MU2) as MU. cbn [app] in MU.
    assert (AW1 : amem_rng (sp - 80) (sp - (sp - 80))) by (unfold amem_rng; right; lia).
    assert (AW2 : amem_rng (p + 120) (p + 124 - (p + 120))) by (unfold amem_rng in *; lia).
    assert (AMd : amem_rng (sp - D) D) by (unfold amem_rng; right; lia).
    apply (gecdo_path_okA L RNG st LBs m m2 kp pa (sp - 80) str [(sp - 80, sp); (p + 120, p + 124)]
             HAH INB Ak Sk BY NN SH MU).
    - cbn [disjoint_from]. split; [lia | split; [lia | exact I]].
    - pose proof (gecdo_shadow_apartA pa (Z.of_nat (length str) + 1) (sp - 80) sp AMp AW1 ltac:(lia) ltac:(lia))
        as (X1 & _).
      pose proof (gecdo_shadow_apartA pa (Z.of_nat (length str) + 1) (p + 120) (p + 124) AMp AW2 ltac:(lia) ltac:(lia))
        as (X2 & _).
      cbn [disjoint_from]. tauto.
    - exact RTC.
    - exact RRS.
    - exact MI.
    - lia.
    - lia.
    - apply (gecdo_stk_shz0_atqA [(sp - 80, sp); (p + 120, p + 124)] m m2 sp D); try lia; [exact SZ | exact MU |].
      pose proof (gecdo_shadow_apartA (sp - D) D (sp - 80) sp AMd AW1 ltac:(lia) ltac:(lia)) as (X1 & _).
      pose proof (gecdo_shadow_apartA (sp - D) D (p + 120) (p + 124) AMd AW2 ltac:(lia) ltac:(lia)) as (X2 & _).
      cbn [disjoint_from]. tauto.
    - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrB.mapped_of_stk m2 lo (sp - 80)); [exact ST2 | lia | lia |].
      exact HIM.
    - lia.
    - exact FIMG.
    - apply (rng_sub RNG lo (sp - lo)); [exact FSTK | lia | lia].
    - exact A0.
  Qed.
End GzErrorCaseDPathSAU.



Lemma gecdo_msg_keep_disjA : forall (q STK a n n' : Z),
  amem_rng a n -> 0 < n' -> n' <= n -> a + n + 8 <= q - STK -> AddrAUS.img_hi <= q - STK ->
  HIGHMEM_LO <= q - STK -> q <= 2 ^ 47 -> 0 < STK ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out q STK)
    a n
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out q STK) (shadow_of a) (Z.of_nat (nshz a n'))
  /\ (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out q STK) x ->
                ~ (AddrAUS.img_lo <= x < AddrAUS.img_hi)).
Proof.
  intros q STK a n n' AMa Hn' Hnn Hend HIM HHL S47 HS.
  assert (A0 : 0 <= a) by (unfold amem_rng, HIGHMEM_LO in AMa; lia).
  assert (AMs : amem_rng (q - STK) STK) by (unfold amem_rng; right; lia).
  assert (AMw : amem_rng a (a + n - a)) by (replace (a + n - a) with n by lia; exact AMa).
  assert (AMa' : amem_rng a n') by (unfold amem_rng in *; lia).
  assert (AMq : amem_rng (q - STK) (q - (q - STK))) by (replace (q - (q - STK)) with STK by lia; exact AMs).
  assert (IHS : AddrAUS.img_hi <= SHB) by (apply Z.leb_le; vm_compute; reflexivity).
  pose proof (gecdo_shadow_apartA (q - STK) STK a (a + n) AMs AMw HS ltac:(lia)) as (X1 & _).
  pose proof (gecdo_shadow_apartA a n' (q - STK) q AMa' AMq Hn' ltac:(lia)) as (X2 & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out.
  split; [| split].
  - intros x Hx. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges]. lia.
  - intros y Hy. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges].
    unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
    rewrite !Z2Nat.id in * by (Z.div_mod_to_equations; lia).
    Z.div_mod_to_equations. lia.
  - intros x Hx Himg. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in Hx.
    unfold shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
    assert (0 <= (q - STK) / 8) by (apply Z.div_pos; lia). lia.
Qed.

Section GzErrorCaseDMsgSA.
  Context {rc : runConstT}.

  Lemma gecdo_msg_okA :
    forall RNG (m m1 m2 : memA) (sp p a lo D : Z) (bs slack : list byte),
      bytes_at psegsA m a (bs ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) bs ->
      bytes_at psegsA m (a + Z.of_nat (length bs) + 1) slack ->
      (- (a + Z.of_nat (length bs) + 1)) mod 8 <= Z.of_nat (length slack) ->
      shz psegsA m a (Z.of_nat (length bs) + 1) ->
      amem_rng a (Z.of_nat (length bs) + 1 + Z.of_nat (length slack)) ->
      rng RNG a (Z.of_nat (length bs) + 1 + Z.of_nat (length slack)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (Z.of_nat (length bs) + 1) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG a (Z.of_nat (length bs) + 1) ->
      0 < a -> a + Z.of_nat (length bs) + 1 + Z.of_nat (length slack) <= lo ->
      (forall x, a <= x < a + Z.of_nat (length bs) + 1 + Z.of_nat (length slack) -> ~ (p + 120 <= x < p + 124)) ->
      amem_rng p 248 ->
      munch [(sp - 80, sp)] m m1 -> munch [(p + 120, p + 124)] m1 m2 ->
      wmono psegsA m m1 -> wmono psegsA m1 m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m2 ->
      mem_inv psegsA m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsA m sp D ->
      stk psegsA m2 lo (sp - 80) ->
      HIGHMEM_LO <= lo -> AddrAUS.img_hi <= lo ->
      lo <= sp - D -> 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK <= D -> sp <= 2 ^ 47 ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
      rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (sp - lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m2 (sp - 80) a bs slack.
  Proof.
    intros RNG m m1 m2 sp p a lo D bs slack BY NN SLB SLM SH AMN FSTR AW FWIN A0 AEND AVX AMs MU1 MU2 WM1 WM2 RTC RRS
           MI SZ ST2 HHL HIM HLD HD S47 AMS0 FIMG FSTK.
    pose proof ST2 as (LO0 & _ & _).
    pose proof (gecdo_munch_appA _ _ m m1 m2 MU1 MU2) as MU. cbn [app] in MU.
    assert (AW1 : amem_rng (sp - 80) (sp - (sp - 80))) by (unfold amem_rng; right; lia).
    assert (AW2 : amem_rng (p + 120) (p + 124 - (p + 120))) by (unfold amem_rng in *; lia).
    assert (AMd : amem_rng (sp - D) D) by (unfold amem_rng; right; lia).
    assert (AMa : amem_rng a (Z.of_nat (length bs) + 1)) by (unfold amem_rng in *; lia).
    assert (DW : forall c n, a <= c -> c + n <= a + Z.of_nat (length bs) + 1 + Z.of_nat (length slack) -> 0 < n ->
                 disjoint_from [(sp - 80, sp); (p + 120, p + 124)] c n).
    { intros c n H1 H2 H3. cbn [disjoint_from]. split; [lia|]. split; [|exact I].
      destruct (Z_le_gt_dec (c + n) (p + 120)) as [G1|G1]; [left; exact G1|].
      destruct (Z_le_gt_dec (p + 124) c) as [G2|G2]; [right; exact G2|].
      exfalso. apply (AVX (Z.max c (p + 120))); lia. }
    assert (B1 : bytes_at asegs m2 a (bs ++ [Z_to_bv 8 0])).
    { change asegs with psegsA. eapply bytes_at_transport; [exact BY | exact MU |].
      rewrite length_app. cbn [length]. apply DW; lia. }
    assert (B2 : bytes_at asegs m2 (a + Z.of_nat (length bs) + 1) slack).
    { change asegs with psegsA. destruct slack as [|b0 sl].
      - destruct SLB as (X0 & X1 & _). split; [exact X0|]. split; [exact X1|]. intros i Hi. cbn [length] in Hi. lia.
      - eapply bytes_at_transport; [exact SLB | exact MU |]. apply DW; cbn [length] in *; lia. }
    assert (SH2 : shz psegsA m2 a (Z.of_nat (length bs) + 1)).
    { apply (gecdo_shz_transportA [(sp - 80, sp); (p + 120, p + 124)] m m2 a (Z.of_nat (length bs) + 1)
               ltac:(lia) ltac:(lia) SH MU).
      pose proof (gecdo_shadow_apartA a (Z.of_nat (length bs) + 1) (sp - 80) sp AMa AW1 ltac:(lia) ltac:(lia))
        as (X1 & _).
      pose proof (gecdo_shadow_apartA a (Z.of_nat (length bs) + 1) (p + 120) (p + 124) AMa AW2 ltac:(lia) ltac:(lia))
        as (X2 & _).
      cbn [disjoint_from]. tauto. }
    assert (AW' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m2 a (Z.of_nat (length bs) + 1)).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StderrW0A.asan_win_wmonoA m m2 a _ AW
               (wmono_trans psegsA m m1 m2 WM1 WM2)). }
    assert (SZ0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsA m2 (sp - 80)
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK).
    { apply (gecdo_stk_shz0_atqA [(sp - 80, sp); (p + 120, p + 124)] m m2 sp D); try lia; [exact SZ | exact MU |].
      pose proof (gecdo_shadow_apartA (sp - D) D (sp - 80) sp AMd AW1 ltac:(lia) ltac:(lia)) as (X1 & _).
      pose proof (gecdo_shadow_apartA (sp - D) D (p + 120) (p + 124) AMd AW2 ltac:(lia) ltac:(lia)) as (X2 & _).
      cbn [disjoint_from]. tauto. }
    assert (MAP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m2
                    (sp - 80 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrB.mapped_of_stk m2 lo (sp - 80));
        [exact ST2 | lia | lia | exact HIM]. }
    assert (FSTK2 : rng RNG (sp - 80 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK).
    { apply (rng_sub RNG lo (sp - lo)); [exact FSTK | lia | lia]. }
    exact (GzErrorMsgRouteKit2SAU.gemr_strlen_okA RNG m2 (sp - 80) a bs slack B1 NN B2 SLM ltac:(lia) ltac:(lia) SH2 AW'
             RTC RRS MI ltac:(lia) ltac:(lia) SZ0 MAP ltac:(left; lia) FIMG FSTK2 FSTR FWIN).
  Qed.

  

  Lemma gecdo_skm_atm2A :
    forall RNG (m m1 m2 : memA) (sp p a lo D : Z) (s : list Z) (slack : list byte),
      bytes_at psegsA m a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes (s ++ [0])) ->
      Forall (fun c => 0 < c < 256) s ->
      bytes_at psegsA m (a + Z.of_nat (length s) + 1) slack ->
      (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack) ->
      shz psegsA m a (Z.of_nat (length s) + 1) ->
      amem_rng a (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) ->
      rng RNG a (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (Z.of_nat (length s) + 1) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG a (Z.of_nat (length s) + 1) ->
      0 < a -> a + Z.of_nat (length s) + 16 <= lo ->
      (forall x, a <= x < a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) -> ~ (p + 120 <= x < p + 124)) ->
      amem_rng p 248 ->
      munch [(sp - 80, sp)] m m1 -> munch [(p + 120, p + 124)] m1 m2 ->
      wmono psegsA m m1 -> wmono psegsA m1 m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m2 ->
      mem_inv psegsA m2 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsA m sp D ->
      stk psegsA m2 lo (sp - 80) ->
      HIGHMEM_LO <= lo -> AddrAUS.img_hi <= lo ->
      lo <= sp - D -> 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK <= D -> sp <= 2 ^ 47 ->
      0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
      rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (sp - lo) ->
      exists slack' : list byte,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m2 (sp - 80) a
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes s) slack'
        /\ amem_rng a (Z.of_nat (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes s)) + 1
                       + Z.of_nat (length slack'))
        /\ a + Z.of_nat (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes s)) + 1
             + Z.of_nat (length slack') + 8 <= lo.
  Proof.
    intros RNG m m1 m2 sp p a lo D s slack BY HF SLB SLM SH AMN FSTR AW FWIN A0 AEND AVX AMs MU1 MU2 WM1 WM2 RTC RRS
           MI SZ ST2 HHL HIM HLD HD S47 AMS0 FIMG FSTK.
    assert (LZ : length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes s) = length s)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes; apply length_map).
    set (k := Z.to_nat ((- (a + Z.of_nat (length s) + 1)) mod 8)).
    assert (K8 : 0 <= (- (a + Z.of_nat (length s) + 1)) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
    assert (LK : length (firstn k slack) = k) by (apply firstn_length_le; subst k; lia).
    assert (ZK : Z.of_nat k = (- (a + Z.of_nat (length s) + 1)) mod 8) by (subst k; rewrite Z2Nat.id; lia).
    exists (firstn k slack).
    rewrite LZ, LK, ZK.
    split; [| split; [unfold amem_rng in *; lia | lia]].
    pose proof (gecdo_msg_okA RNG m m1 m2 sp p a lo D (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes s)
                  (firstn k slack)) as G.
    rewrite LZ, LK, ZK in G.
    apply G; clear G.
    - exact (gecdo_str_bytesA psegsA m a s BY).
    - exact (gecdo_zb_nonulA s HF).
    - exact (gecdo_bytes_firstnA psegsA m _ slack k SLB).
    - lia.
    - exact SH.
    - unfold amem_rng in *; lia.
    - apply (rng_sub RNG a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))); [exact FSTR | lia | lia].
    - exact AW.
    - exact FWIN.
    - exact A0.
    - lia.
    - intros x Hx. apply AVX. lia.
    - exact AMs.
    - exact MU1.
    - exact MU2.
    - exact WM1.
    - exact WM2.
    - exact RTC.
    - exact RRS.
    - exact MI.
    - exact SZ.
    - exact ST2.
    - exact HHL.
    - exact HIM.
    - exact HLD.
    - exact HD.
    - exact S47.
    - exact AMS0.
    - exact FIMG.
    - exact FSTK.
  Qed.

   
  Lemma gecdo_skm_atm3A : forall RNG (m2 m3 : memA) (q a : Z) (bs slack : list byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m2 q a bs slack ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_keptA m2 m3 q ->
    amem_rng a (Z.of_nat (length bs) + 1 + Z.of_nat (length slack)) ->
    a + Z.of_nat (length bs) + 1 + Z.of_nat (length slack) + 8
      <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    AddrAUS.img_hi <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    HIGHMEM_LO <= q - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK -> q <= 2 ^ 47 ->
    0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m3 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m3 q a bs slack.
  Proof.
    intros RNG m2 m3 q a bs slack SK KP AMN HEND HIM HHL S47 HS RRS.
    destruct (gecdo_msg_keep_disjA q OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK a
                (Z.of_nat (length bs) + 1 + Z.of_nat (length slack)) (Z.of_nat (length bs) + 1)
                AMN ltac:(lia) ltac:(lia) ltac:(lia) HIM HHL S47 HS) as (D1 & D2 & D3).
    apply (GzErrorStrlenKeepSAU.gea_strlen_ok_keepA RNG m2 m3 q a bs slack SK KP); [| exact D2 | exact D3 | exact RRS].
    replace (Z.of_nat (length bs + S (length slack))) with (Z.of_nat (length bs) + 1 + Z.of_nat (length slack)) by lia.
    exact D1.
  Qed.

  


End GzErrorCaseDMsgSA.
