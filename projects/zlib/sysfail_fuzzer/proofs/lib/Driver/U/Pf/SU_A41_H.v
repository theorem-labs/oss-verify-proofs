(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState GzReadM GzRdOpsM.
Import -(notations) DslZlibS.
Import -(notations) GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import HStoreKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzRefileMachSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma s64_small41U : forall x, -2^63 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x R. unfold SysState.s64, SysState.m64.
  destruct (Z.ltb_spec (x mod 2^64) (2^63)); Z.div_mod_to_equations; lia.
Qed.

 
Lemma take1_blks41U : forall g, gz_blks (GzRdOpsM.gz_take1 g) = gz_blks g.
Proof. intros g. reflexivity. Qed.

 
Lemma rhinv_take1_41U : forall g, GzReadM.gz_rhinv g -> 0 < gz_have g -> GzReadM.gz_rhinv (GzRdOpsM.gz_take1 g).
Proof.
  intros g H P. unfold GzReadM.gz_rhinv in *. cbn -[GzPathS.gz_path_ok SysState.s64 Z.mul] in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6). split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [lia|]. split; [intros _; specialize (H5 P); lia|]. exact H6.
Qed.

 
Lemma wq_take1_41U : forall g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ (GzRdOpsM.gz_take1 g).
Proof. intros g H. exact H. Qed.

 
Lemma ranges_take1_41U : forall g, gz_ranges g -> 0 < gz_have g -> gz_ranges (GzRdOpsM.gz_take1 g).
Proof.
  intros g R P. unfold gz_ranges, gz_posbound in *. cbn -[gz_u32 gz_s64 gz_s32 gz_bytes_ok SysState.s64] in *.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19
                 & R20 & R21 & R22 & (S0 & S1) & S2).
  unfold gz_u32, gz_s64 in R1, R2. unfold GZ_OFF_MAX in S2.
  rewrite s64_small41U by lia.
  split; [unfold gz_u32; lia|]. split; [unfold gz_s64; lia|].
  do 20 (split; [assumption|]).
  unfold GZ_OFF_MAX. split; [split; lia | lia].
Qed.

 
Lemma flat_map_set_nth41U : forall {A B : Type} (f : A -> list B) (l : list A) i v d,
  (i < length l)%nat -> f v = f (nth i l d) -> flat_map f (set_nth i l v) = flat_map f l.
Proof.
  intros A B f l. induction l as [|x l IH]; intros i v d Hi Hf; [cbn in Hi; lia|].
  destruct i as [|i]; cbn [set_nth flat_map nth length] in *; [rewrite Hf; reflexivity|].
  rewrite (IH i v d); [reflexivity | lia | exact Hf].
Qed.

 
Lemma set_nth_nth41U : forall {A : Type} (l : list A) i d, (i < length l)%nat -> set_nth i l (nth i l d) = l.
Proof.
  intros A l. induction l as [|x l IH]; intros i d Hi; [cbn in Hi; lia|].
  destruct i as [|i]; cbn [set_nth nth]; [reflexivity|]. rewrite IH by (cbn in Hi; lia). reflexivity.
Qed.

 
Lemma handle_gz_eta41U : forall (e : handle DslZlibS.zobj) g,
  h_kind e = K_GZ -> h_p e = Some (ZO_gz g) -> {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := h_n e |} = e.
Proof. intros e g Hk Hp. destruct e as [k p n]. cbn in *. subst. reflexivity. Qed.

 
Lemma skipn_cons41U : forall (l : list Z) n, (n < length l)%nat -> skipn n l = nth n l 0 :: skipn (S n) l.
Proof.
  induction l as [|x l IH]; intros n H; [cbn in H; lia|].
  destruct n as [|n]; [reflexivity|]. cbn [skipn nth]. apply IH. cbn in H. lia.
Qed.

 
Lemma ranges_bytes41U : forall g, gz_ranges g -> gz_bytes_ok g.
Proof.
  intros g H. unfold gz_ranges in H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & _). exact B.
Qed.
Lemma out_byte41U : forall g i, gz_bytes_ok g -> 0 <= GzRdOpsM.gz_out_at g i < 256.
Proof.
  intros g i (_ & _ & _ & BO). unfold GzRdOpsM.gz_out_at. revert BO.
  destruct (gz_out g) as [[b o]|]; intros BO; [|lia].
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length o)) as [L|L].
  - exact (proj1 (Forall_forall _ _) BO _ (nth_In o 0 L)).
  - rewrite nth_overflow by exact L. lia.
Qed.
Lemma u8_small41U : forall x, 0 <= x < 256 -> bv_unsigned (Z_to_bv 8 x) = x.
Proof.
  intros x R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  apply Z.mod_small. exact R.
Qed.

 
Lemma have_cell41U : forall (gd : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop)
    (gi : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop) m L p g,
  GzStateP.gzrep psegsUS gd gi m L p g -> rw_cells psegsUS m p [C4 (Z_to_bv 64 (gz_have g))].
Proof.
  intros gd gi m L p g GR.
  pose proof GR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & _).
  change (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    with ([GzStateP.c4 (gz_have g)] ++ skipn 1 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
    in Hc.
  destruct (rw_cells_split37U m p _ _ Hc) as [Hc1 _]. exact Hc1.
Qed.



Lemma mac41U_rep : forall (gd : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop)
    (gi : (word -> option byte) -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop) m L p g,
  GzStateP.GZ_DEFREP_HEAP_FRAME psegsUS gd -> GzStateP.GZ_INFREP_HEAP_FRAME psegsUS gi ->
  GzStateP.gzrep psegsUS gd gi m L p g -> GzReadM.gz_rhinv g -> 0 < gz_have g ->
  (forall b k, In b (gz_blks g) -> L b = Some k -> 0 < blk_addr k /\ blk_addr k + blk_size k < 2^64) ->
  gz_have g < 2^31
  /\ - 2^63 <= gz_pos g < 2^63 - 1
  /\ rw_cells psegsUS m p [C4 (Z_to_bv 64 (gz_have g))]
  /\ rw_cells psegsUS m (p + 16) [C8 (Z_to_bv 64 (gz_pos g))]
  /\ exists nxv,
       rw_cells psegsUS m (p + 8) [C8 (Z_to_bv 64 nxv)]
       /\ rw_cells psegsUS m nxv [CB 1 [Z_to_bv 8 (GzRdOpsM.gz_out_at g (gz_next g))]]
       /\ (nxv + 1 <= p \/ p + 24 <= nxv)
       /\ 0 < nxv < 2^64 - 1
       /\ (forall m', munch [(p, p + 4); (p + 8, p + 24)] m m' -> wmono psegsUS m m' ->
            rw_cells psegsUS m' p [C4 (Z_to_bv 64 (gz_have g + -1))] ->
            rw_cells psegsUS m' (p + 8) [C8 (Z_to_bv 64 (nxv + 1))] ->
            rw_cells psegsUS m' (p + 16) [C8 (Z_to_bv 64 (gz_pos g + 1))] ->
            GzStateP.gzrep psegsUS gd gi m' L p (GzRdOpsM.gz_take1 g)).
Proof.
  intros gd gi m L p g FDH FIH GR RH P HR.
  pose proof GR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
  pose proof RH as (RM & _ & RB & _ & RN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RS & _).
  specialize (RN P) as [RN0 RN1].
  destruct RB as [(S0 & _ & _)|(SP & bi & ii & bo & oo & Ei & Li & Eo & Lo)]; [lia|].
  pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [B0 B1].
  cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in B1.
  assert (NL : GzStateP.gz_next_live g = true).
  { unfold GzStateP.gz_next_live, GzStateP.gz_rd. rewrite RM, Z.eqb_refl. apply Z.ltb_lt. exact P. }
   
  change (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    with ([GzStateP.c4 (gz_have g); CB 4 pad1;
           GzStateP.c8 (if GzStateP.gz_next_live g then oa + gz_next g else nx); GzStateP.c8 (gz_pos g)]
          ++ skipn 4 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) in Hc.
  rewrite NL in Hc.
  destruct (rw_cells_split37U m p _ _ Hc) as [Hc4 Hc24].
  cbn [cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hc24.
  pose proof (rw_cells_mid37U m p [] _ _ Hc4) as CH. cbn [cells_size Z.of_nat] in CH. rewrite Z.add_0_r in CH.
  pose proof (rw_cells_mid37U m p [_] _ _ Hc4) as CP1.
  pose proof (rw_cells_mid37U m p [_; _] _ _ Hc4) as CN.
  pose proof (rw_cells_mid37U m p [_; _; _] _ _ Hc4) as CP.
  cbn [cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in CP1, CN, CP.
  unfold GzStateP.c4, GzStateP.c8 in CH, CN, CP.
   
  pose proof Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
  assert (BF : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
  destruct (Hbuf BF) as [Hbi Hbo].
  assert (OL : gz_out_live g = (gz_next g, gz_next g + gz_have g)).
  { unfold gz_out_live. rewrite RM, Z.eqb_refl, (proj2 (Z.ltb_lt 0 (gz_have g)) P). reflexivity. }
  rewrite OL, Eo in Hbo. cbn [fst snd] in Hbo.
  destruct Hbo as (Hblk & [N0 N1] & N2 & j1 & j2 & Cb).
  pose proof (rw_cells_mid37U m oa [CB (Z.to_nat (gz_next g)) j1] _ _ Cb) as Cmid.
  cbn [cells_size csize] in Cmid. rewrite Nat.add_0_r, Z2Nat.id in Cmid by lia.
  replace (gz_next g + gz_have g - gz_next g) with (gz_have g) in Cmid by lia.
  assert (SL : gz_slice oo (gz_next g) (gz_next g + gz_have g)
               = nth (Z.to_nat (gz_next g)) oo 0 :: gz_slice oo (gz_next g + 1) (gz_next g + gz_have g)).
  { unfold gz_slice. rewrite (skipn_cons41U oo (Z.to_nat (gz_next g))) by lia.
    replace (Z.to_nat (gz_next g + gz_have g - gz_next g)) with (S (Z.to_nat (gz_next g + gz_have g - (gz_next g + 1))))
      by lia.
    cbn [firstn]. f_equal. replace (Z.to_nat (gz_next g + 1)) with (S (Z.to_nat (gz_next g))) by lia. reflexivity. }
  pose proof Cmid as [[Wf0 _] _]. cbn [cells_wf cell_wf] in Wf0.
  rewrite SL in Wf0. unfold GzStateP.zbytes in Wf0. cbn [map length] in Wf0.
  assert (C2 : rw_cells psegsUS m (oa + gz_next g)
                 [CB 1 [Z_to_bv 8 (nth (Z.to_nat (gz_next g)) oo 0)];
                  CB (Z.to_nat (gz_have g) - 1) (GzStateP.zbytes (gz_slice oo (gz_next g + 1) (gz_next g + gz_have g)))]).
  { apply (InitMem.rw_cells_recast psegsUS m _ _ _ Cmid).
    - cbn [cells_wf cell_wf length]. unfold GzStateP.zbytes. split; [reflexivity|]. split; [lia | exact I].
    - cbn [cells_bytes cbytes]. rewrite SL. unfold GzStateP.zbytes. cbn [map app]. rewrite !app_nil_r. reflexivity.
    - cbn [cells_size csize]. lia. }
  destruct (rw_cells_split37U m _ [_] [_] C2) as [CB1 _].
  assert (OAT : GzRdOpsM.gz_out_at g (gz_next g) = nth (Z.to_nat (gz_next g)) oo 0)
    by (unfold GzRdOpsM.gz_out_at; rewrite Eo; reflexivity).
   
  destruct Hblk as (k & Hk & HA & Hn).
  pose proof (Hap bo k (GzStateP.in_owned_out g bo oo Eo) Hk) as HAP.
  assert (BOB : In bo (gz_blks g)).
  { change (gz_blks g) with (gz_self g :: GzStateP.gz_owned g). right. exact (GzStateP.in_owned_out g bo oo Eo). }
  pose proof (HR bo k BOB Hk) as [HK1 HK2].
  assert (PSR : - 2^63 <= gz_pos g < 2^63 - 1).
  { destruct Hr as (_ & R2 & RT). unfold gz_s64 in R2.
    repeat (match type of RT with _ /\ ?r => clear - R2 RN0 P RT; destruct RT as [_ RT] end); idtac.
    unfold gz_posbound, GZ_OFF_MAX in RT. lia. }
  split; [lia|]. split; [exact PSR|]. split; [exact CH|]. split; [exact CP|].
  exists (oa + gz_next g). split; [exact CN|]. split; [rewrite OAT; exact CB1|]. split; [lia|].
  split; [lia|].
   
  intros m' MU WM H1 H2 H3.
  assert (AG : forall a, 0 <= a < 2^64 -> ~ (p <= a < p + 4) -> ~ (p + 8 <= a < p + 24) -> m' (wa a) = m (wa a)).
  { intros a R N3 N4. apply MU. rewrite wa_unsigned by lia. cbn. split; [exact N3 | split; [exact N4 | exact I]]. }
  assert (EB : forall b0, In b0 (GzStateP.gz_owned g) -> In b0 (gz_blks g)).
  { intros b0 H0. change (gz_blks g) with (gz_self g :: GzStateP.gz_owned g). right. exact H0. }
  assert (AW : forall b0 k0 a, In b0 (GzStateP.gz_owned g) -> L b0 = Some k0 ->
               blk_addr k0 <= a < blk_addr k0 + blk_size k0 -> m' (wa a) = m (wa a)).
  { intros b0 k0 a H0 Hk0 Hr2. pose proof (Hap b0 k0 H0 Hk0) as HA0. pose proof (HR b0 k0 (EB b0 H0) Hk0) as [R1 R2].
    apply AG; lia. }
   
  assert (GRm : GzStateP.gzrest psegsUS gd gi m' L p g pa ma ia oa).
  { split; [exact Hpb|].
    split.
    { destruct Hpb as (k0 & Hk0 & HA0 & Hn0). apply (GzStateP.rw_cells_agree psegsUS m m' pa _ Hpc WM). intros a Hr2.
      apply (AW _ k0 a (GzStateP.in_owned_path g) Hk0). cbn [cells_size csize] in Hr2. lia. }
    split.
    { unfold GzStateP.msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k0 & Hk0 & HA0 & Hn0) & Hc2). split; [exact He|]. split; [exists k0; auto|].
      apply (GzStateP.rw_cells_agree psegsUS m m' ma _ Hc2 WM). intros a Hr2.
      apply (AW b k0 a (GzStateP.in_owned_msg g b s Em) Hk0). cbn [cells_size csize] in Hr2. lia. }
    split.
    { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
      - apply (GzStateP.buf_ok_agree psegsUS m m' L _ _ _ _ Hi WM). intros b s k0 a E Hk0 Hr2.
        exact (AW b k0 a (GzStateP.in_owned_in g b s E) Hk0 Hr2).
      - apply (GzStateP.buf_ok_agree psegsUS m m' L _ _ _ _ Ho WM). intros b s k0 a E Hk0 Hr2.
        exact (AW b k0 a (GzStateP.in_owned_out g b s E) Hk0 Hr2). }
    { unfold GzStateP.gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
      - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
        apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity | exact WM |].
        intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)].
        + apply AG; unfold GzStateP.gz_zs_kept in Hz; lia.
        + assert (Ho : In b0 (GzStateP.gz_owned g)) by (apply GzStateP.in_owned_strm; rewrite Es; exact Hb0).
          exact (AW b0 k0 a Ho Hk2 Hr2).
      - apply (FIH m m' L L (p + 136) z st0 Hst); [intros; reflexivity | exact WM |].
        intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)].
        + apply AG; unfold GzStateP.gz_zs_kept in Hz; lia.
        + assert (Ho : In b0 (GzStateP.gz_owned g)) by (apply GzStateP.in_owned_strm; rewrite Es; exact Hb0).
          exact (AW b0 k0 a Ho Hk2 Hr2). } }
  assert (GRt : GzStateP.gzrest psegsUS gd gi m' L p (GzRdOpsM.gz_take1 g) pa ma ia oa).
  { eapply GzStateP.gzrest_rewin_out; [exact GRm | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                                       | reflexivity | reflexivity | reflexivity | reflexivity |].
    unfold GzStateP.gz_win_in. rewrite OL. unfold gz_out_live. cbn [GzRdOpsM.gz_take1 gz_set_x gz_set_pos gz_set_next
      gz_set_have gz_mode gz_have gz_next fst snd].
    rewrite RM, Z.eqb_refl.
    match goal with |- context [if ?c then _ else _] => destruct c eqn:EC end;
      [apply Z.ltb_lt in EC; right; cbn [fst snd]; lia | left; reflexivity]. }
   
  pose proof (rw_cells_bound psegsUS _ _ _ Hc24) as [B2 B3].
  assert (TP : rw_cells psegsUS m' (p + 4) [CB 4 pad1]).
  { eapply rw_cells_transport; [exact CP1 | exact MU | exact WM |]. cbn [cells_size csize disjoint_from Z.of_nat].
    split; [lia | split; [lia | exact I]]. }
  assert (TR : rw_cells psegsUS m' (p + 24) (skipn 4 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))).
  { eapply rw_cells_transport; [exact Hc24 | exact MU | exact WM |]. cbn [disjoint_from].
    split; [lia | split; [lia | exact I]]. }
  assert (XN : (if GzStateP.gz_next_live (GzRdOpsM.gz_take1 g) then oa + (gz_next g + 1) else oa + gz_next g + 1)
               = oa + gz_next g + 1) by (destruct (GzStateP.gz_next_live (GzRdOpsM.gz_take1 g)); lia).
  assert (PS : SysState.s64 (gz_pos g + 1) = gz_pos g + 1).
  { apply s64_small41U. destruct Hr as (_ & R2 & RT). unfold gz_s64 in R2.
    repeat (match type of RT with _ /\ ?r => clear - R2 RN0 P RT; destruct RT as [_ RT] end); idtac.
    unfold gz_posbound, GZ_OFF_MAX in RT. lia. }
  exists pa, ma, ia, oa, (oa + gz_next g + 1), st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split; [exact Hs|].
  split.
  { change (GzStateP.gz_cells (GzRdOpsM.gz_take1 g) pa ma ia oa (oa + gz_next g + 1) st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      with ([GzStateP.c4 (gz_have g - 1); CB 4 pad1;
             GzStateP.c8 (if GzStateP.gz_next_live (GzRdOpsM.gz_take1 g) then oa + (gz_next g + 1) else oa + gz_next g + 1);
             GzStateP.c8 (SysState.s64 (gz_pos g + 1))]
            ++ skipn 4 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    rewrite XN, PS.
    apply rw_cells_join37U; [| exact TR].
    change [GzStateP.c4 (gz_have g - 1); CB 4 pad1; GzStateP.c8 (oa + gz_next g + 1); GzStateP.c8 (gz_pos g + 1)]
      with ([GzStateP.c4 (gz_have g - 1)] ++ [CB 4 pad1; GzStateP.c8 (oa + gz_next g + 1); GzStateP.c8 (gz_pos g + 1)]).
    apply rw_cells_join37U; [exact H1|].
    change [CB 4 pad1; GzStateP.c8 (oa + gz_next g + 1); GzStateP.c8 (gz_pos g + 1)]
      with ([CB 4 pad1] ++ [GzStateP.c8 (oa + gz_next g + 1); GzStateP.c8 (gz_pos g + 1)]).
    apply rw_cells_join37U; [exact TP|].
    change [GzStateP.c8 (oa + gz_next g + 1); GzStateP.c8 (gz_pos g + 1)]
      with ([GzStateP.c8 (oa + gz_next g + 1)] ++ [GzStateP.c8 (gz_pos g + 1)]).
    cbn [cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    replace (p + 4 + 4) with (p + 8) by lia.
    apply rw_cells_join37U; [exact H2|].
    cbn [cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    replace (p + 8 + 8) with (p + 16) by lia. exact H3. }
  do 4 (split; [assumption|]).
  split; [exact (ranges_take1_41U g Hr P)|].
  split; [exact GRt|].
  split; [exact Hb|]. split; [exact Hm | exact Hap].
Qed.



Section Apart41U.
  Context {rc : runConstT}.
  Lemma refile41U_apart : forall s (LB LA LBL : list block) m (bl : list (N * (bptr * Z))) p g,
    RHEAP s (LB ++ LA ++ LBL) m -> LibBlkMap.lbl_rel bl LBL -> List.NoDup (map fst bl) ->
    GzStateP.blk_is (LibBlkMap.bmap bl LBL) (gz_self g) p 248 ->
    forall a, GzStateP.gzfp (LibBlkMap.bmap bl LBL) p g a ->
      ~ in_block (LibBlkMap.lrems (gz_blks g) bl LBL) a /\ ~ in_block (lib_arena LA) a
      /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88).
  Proof using.
    intros s LB LA LBL m bl p g HP LR ND BIS a Ha.
    destruct BIS as (k0 & K0 & A0 & S0).
    assert (BR : forall b, In b (LB ++ LA ++ LBL) -> rblock_range (blk_addr b) (blk_size b))
      by (intros b Hb; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb)).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (NDL : List.NoDup (map blk_id LBL))
      by (rewrite !map_app in NDH; exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDH))).
    assert (DJ : forall k1 k2 a', In k1 (LB ++ LA ++ LBL) -> In k2 (LB ++ LA ++ LBL) -> blk_id k1 <> blk_id k2 ->
                 blk_addr k1 <= a' < blk_addr k1 + blk_size k1 -> blk_addr k2 <= a' < blk_addr k2 + blk_size k2 -> False).
    { intros k1 k2 a' I1 I2 NE R1 R2. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I1 I2 NE); lia. }
    assert (INL : forall k, In k LBL -> In k (LB ++ LA ++ LBL))
      by (intros k Hk; apply in_or_app; right; apply in_or_app; right; exact Hk).
    assert (INA : forall k, In k (lib_arena LA) -> In k (LB ++ LA))
      by (intros k Hk; apply in_or_app; right; exact (GzRefileMachSU.in_lib_arena _ _ Hk)).
    assert (SELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; apply in_or_app; left; left; reflexivity).
    assert (XG : exists x kg, In x (gz_blks g) /\ LibBlkMap.bmap bl LBL x = Some kg
                              /\ blk_addr kg <= a < blk_addr kg + blk_size kg).
    { unfold GzStateP.gzfp in Ha. destruct Ha as [Ha|(b & kb & Hb & _ & Lb & Hr)].
      - exists (gz_self g), k0. split; [exact SELF|]. split; [exact K0| lia].
      - exists b, kb. split; [exact Hb|]. split; [exact Lb| exact Hr]. }
    destruct XG as (y & kg & Hy & Hkg & Hrg).
    pose proof (INL _ (LibBlkMap.bmap_In _ _ _ _ Hkg)) as Ig.
    split; [| split].
    - intros (k & Hk & Hrk). destruct (GzRefileMachSU.lrems_bmap _ _ _ _ LR ND Hk) as (x & Hx & Hm).
      assert (NE : blk_id k <> blk_id kg)
        by (eapply GzRefileMachSU.bmap_ids_apart; [exact ND| exact NDL| exact Hm| exact Hkg| intros ->; exact (Hx Hy)]).
      exact (DJ k kg a (INL _ (LibBlkMap.bmap_In _ _ _ _ Hm)) Ig NE Hrk Hrg).
    - intros (k & Hk & Hrk).
      rewrite app_assoc in NDH.
      assert (NE : blk_id k <> blk_id kg)
        by exact (GzArmCallSUf.nodup_app_ids _ _ _ _ NDH (INA _ Hk) (LibBlkMap.bmap_In _ _ _ _ Hkg)).
      assert (IK : In k (LB ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact (INA _ Hk)).
      exact (DJ k kg a IK Ig NE Hrk Hrg).
    - intros Hs. destruct (BR kg Ig) as (_ & _ & _ & _ & R5). unfold PDSL_STATICS in Hs. lia.
  Qed.

  Lemma refile41U_range : forall s (LB LA LBL : list block) m (bl : list (N * (bptr * Z))) g a,
    RHEAP s (LB ++ LA ++ LBL) m -> LibBlkMap.lbl_rel bl LBL ->
    in_block (LibBlkMap.lrems (gz_blks g) bl LBL) a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) ->
    0 <= a < 2^64.
  Proof using.
    intros s LB LA LBL m bl g a HP LR [(k & Hk & Hr)|[(k & Hk & Hr)|Hs]].
    - pose proof (HStoreKitSU.lrems_incl37U _ _ _ _ Hk) as KL.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KL))))) as (R1 & _ & R3 & R4 & _).
      pose proof (@ATOP_hi rc). lia.
    - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (GzRefileMachSU.in_lib_arena _ _ Hk))))))
        as (R1 & _ & R3 & R4 & _).
      pose proof (@ATOP_hi rc). lia.
    - unfold PDSL_STATICS in Hs. lia.
  Qed.
End Apart41U.
