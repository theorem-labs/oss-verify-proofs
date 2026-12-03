(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec ZBridge Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel GzReadRun GzBoundS GzSeekM GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzStateRebuildP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzRepsC RMalloc_iface GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadWalkU GzReadDcNU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInv1bU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 



Lemma rpgU_step : forall (Q : machine_state -> Prop) (p k bufc pos lenl got fl : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 -> 0 <= k < 2^31 -> 0 < bufc -> bufc + k < 2^64 -> -2^63 <= pos -> pos + k < 2^63 ->
  k <= lenl < 2^64 -> 0 <= got -> got + k < 2^64 -> (fl = 0 \/ fl = -1) -> mem_inv psegsUS m ->
  rw_cells psegsUS m (p + 16) [C8 (wz pos)] ->
  (forall (m' : word -> option byte) (y11 y12 y13 y14 y15 : word),
     munch [(p + 16, p + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (p + 16) [C8 (wz (pos + k))] ->
     evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz (got + k)) (wz fl) y11 y12 y13 y14 y15 x16 x17
                           (wz (lenl - k)) (wz (bufc + k)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz (if (lenl - k =? 0) || (fl =? -1) then GzReadWalkU.GR_1bc else GzReadWalkU.GR_64))
            fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) (wz got) (wz fl) (wz k) x12 x13 x14 x15 x16 x17 (wz lenl)
                        (wz bufc) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz GzReadWalkU.GR_dc) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros P0 PB NR B0 BB S0 SB LR G0 GB FL MI CS K.
  apply (GzReadDcNU.gr_dcN Q p k bufc pos lenl got m F fc); try assumption.
  intros m' y11 y12 y13 y14 y15 MU WM MI' CS'. specialize (K m' y11 y12 y13 y14 y15 MU WM MI' CS').
  destruct (Z.eqb_spec (lenl - k) 0) as [E|E].
  - rewrite E in K |- *. apply GzReadWalkU.gr_120z. exact K.
  - cbn [orb] in K. destruct FL as [-> | ->]; cbn [Z.eqb Pos.eqb] in K.
    + apply (GzReadWalkU.gr_120l Q (lenl - k)); [lia | exact K].
    + apply (GzReadWalkU.gr_120s Q (lenl - k) (-1)); [lia | lia | lia | exact K].
Qed.

 
Lemma rpgU_munch1 : forall (m m' : mem) l h (x : word), munch [(l, h)] m m' ->
  (bv_unsigned x < l \/ h <= bv_unsigned x) -> m' x = m x.
Proof. intros m m' l h x MU Hx. apply MU. cbn [outside]. split; [lia | exact I]. Qed.

Lemma rpgU_stk_agree : forall (m m' : mem) (lo hi : Z), stk PS m lo hi -> wmono PS m m' ->
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a)) -> stk PS m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) WM AG. split; [exact H1|]. split; [exact H2|].
  intros a Ha. destruct (H a Ha) as [Hw (b0 & Hb)]. split; [apply WM; exact Hw|].
  exists b0. unfold mrd in *. rewrite (AG a Ha). exact Hb.
Qed.

 
Lemma rpgU_implM : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt PS (Q (r, d) st) ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free PS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM PS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                      (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

 
Definition rpgU_g2 (k : Z) (g : gzst) : gzst :=
  GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g + k) (gz_skip g) g.

Lemma rpgU_g2_have : forall k g, gz_have (rpgU_g2 k g) = gz_have g.
Proof. reflexivity. Qed.
Lemma rpgU_g2_pos : forall k g, gz_pos (rpgU_g2 k g) = gz_pos g + k.
Proof. reflexivity. Qed.
Lemma rpgU_g2_skip : forall k g, gz_skip (rpgU_g2 k g) = gz_skip g.
Proof. reflexivity. Qed.

Lemma rpgU_ranges_sel : forall g, gz_ranges g -> gz_s64 (gz_pos g).
Proof. intros g H. unfold gz_ranges in H. tauto. Qed.

Lemma rpgU_ranges2 : forall k g, gz_ranges g -> - 2^63 <= gz_pos g + k < 2^63 ->
  gz_pos g + k + gz_skip g + gz_have g <= GZ_OFF_MAX -> 0 <= gz_pos g + k + gz_have g -> gz_ranges (rpgU_g2 k g).
Proof.
  intros k g H HR HS HL. unfold gz_ranges in H.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19
                 & A20 & A21 & A22 & A23).
  unfold gz_ranges.
  split; [exact A1|].
  split; [rewrite rpgU_g2_pos; unfold gz_s64; exact HR|].
  split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|].
  split; [exact A8|]. split; [exact A9|]. split; [exact A10|]. split; [exact A11|]. split; [exact A12|].
  split; [exact A13|]. split; [exact A14|]. split; [exact A15|]. split; [exact A16|]. split; [exact A17|].
  split; [exact A18|]. split; [exact A19|]. split; [exact A20|]. split; [exact A21|]. split; [exact A22|].
  unfold gz_posbound in A23 |- *. rewrite rpgU_g2_have, rpgU_g2_pos, rpgU_g2_skip.
  destruct A23 as ((S0 & _) & _). clear - S0 HS HL. lia.
Qed.

Lemma rpgU_rhinv2 : forall k g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (rpgU_g2 k g).
Proof.
  intros k g RH. pose proof RH as (_ & _ & _ & R4 & _).
  pose proof (GzReadFuelSPf.xfer_rhinv g 0 (gz_pos g + k) RH (conj (Z.le_refl 0) R4)) as X.
  rewrite Z.sub_0_r, Z.add_0_r in X. exact X.
Qed.

 
Section HeadPosU.
  Variables (m : mem) (p have nxt mode fd path size want inp outp direct how start eof past level strategy reset skip
             seek err msg : Z) (pad0 pad1 : list byte).
  #[local] Notation HD x := (RehostTac.gz_head have nxt x mode fd path size want inp outp direct how start eof past level
                              strategy reset skip seek err msg pad0 pad1).
  #[local] Notation HD3 := [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt)].
  Lemma rpgU_head_pos_eq : forall x, HD x = HD3 ++ [C8 (wz x)] ++ skipn 4 (HD 0).
  Proof. intros x. reflexivity. Qed.
  Lemma rpgU_head_pos_split : forall x, rw_cells psegsUS m p (HD x) ->
    rw_cells psegsUS m p HD3 /\ rw_cells psegsUS m (p + 16) [C8 (wz x)] /\ rw_cells psegsUS m (p + 24) (skipn 4 (HD 0)).
  Proof.
    intros x H. rewrite rpgU_head_pos_eq in H.
    destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H) as [H1 H2].
    destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H2) as [H3 H4].
    split; [exact H1|]. split.
    - replace (p + 16) with (p + Z.of_nat (cells_size HD3)) by (cbn; lia). exact H3.
    - replace (p + 24) with (p + Z.of_nat (cells_size HD3) + Z.of_nat (cells_size [C8 (wz x)])) by (cbn; lia). exact H4.
  Qed.
  Lemma rpgU_head_pos_join : forall x, rw_cells psegsUS m p HD3 -> rw_cells psegsUS m (p + 16) [C8 (wz x)] ->
    rw_cells psegsUS m (p + 24) (skipn 4 (HD 0)) -> rw_cells psegsUS m p (HD x).
  Proof.
    intros x H1 H3 H4. rewrite rpgU_head_pos_eq. apply GzReadBridgeU.rw_cells_join2; [exact H1|].
    replace (p + Z.of_nat (cells_size HD3)) with (p + 16) by (cbn; lia). apply GzReadBridgeU.rw_cells_join2; [exact H3|].
    replace (p + 16 + Z.of_nat (cells_size [C8 (wz x)])) with (p + 24) by (cbn; lia). exact H4.
  Qed.
End HeadPosU.

Section ReadPgrpU.
  Context {rc : runConstT}.
   
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation INVR :=
    (@GzReadLoopInvU.INVR rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation INVK :=
    (@GzReadLoopInvU.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation PGRPINV :=
    (@GzReadLoopInvU.PGRPINV rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation MAINMS := (GzReadLoopInvU.MAINMS sp gp tp p s7 s8 s9 s10 s11).
  #[local] Abbreviation EXITMS := (GzReadLoopInvU.EXITMS sp gp tp p s7 s8 s9 s10 s11).
  #[local] Abbreviation PGRPMS := (GzReadLoopInvU.PGRPMS sp gp tp p s7 s8 s9 s10 s11).
  #[local] Abbreviation LL acc := (len - Z.of_nat (length acc)).
  #[local] Abbreviation KB bytes := (Z.of_nat (length bytes)).

   
  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_STORE :
    @GzReadLoopInvU.INV_STORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1.

   
  Lemma rpgU_facts : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g1 : gzst)
      (acc bytes : list Z),
    PGRPINV m st d LBL fc g1 acc bytes ->
    0 <= KB bytes <= LL acc
    /\ - 2^63 <= gz_pos g1
    /\ - 2^63 <= gz_pos g1 + KB bytes < 2^63
    /\ gz_pos g1 + KB bytes + gz_skip g1 + gz_have g1 <= GZ_OFF_MAX
    /\ 0 <= gz_pos g1 + KB bytes + gz_have g1.
  Proof using H_ENTRY.
    intros m st d LBL fc g1 acc bytes HI.
    destruct H_ENTRY as (_ & _ & _ & _ & _ & _ & Elen & _). unfold GzReadM.GZ_RD_LEN_MAX in Elen.
    destruct HI as (_ & HR & HB & HP & _).
    destruct HR as (Hrep & _ & (RH & _) & _).
    destruct HB as (_ & _ & HBl).
    destruct HP as ((LU1 & LU2) & HPB).
    unfold GzBoundS.GZ_BND in HPB. rewrite length_app, Nat2Z.inj_add in HBl.
    pose proof RH as (_ & _ & _ & R4 & R5 & _).
    pose proof (GzReadFuelSPf.size_bound g1 RH) as Hsz. unfold GzReadM.GZ_RD_BUF_MAX in Hsz.
    assert (Hhv : 0 <= gz_have g1 <= 131072).
    { destruct (Z_le_gt_dec (gz_have g1) 0) as [G|G]; [clear - G R4; lia|].
      assert (G' : 0 < gz_have g1) by (clear - G; lia). destruct (R5 G') as (Rn0 & Rn1).
      clear - G Rn0 Rn1 Hsz. lia. }
    unfold GzReadP.rep, gzrep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & _ & _ & _ & _ & _ & Hrg & _).
    pose proof (rpgU_ranges_sel g1 Hrg) as RGpos. unfold gz_s64 in RGpos. unfold GZ_OFF_MAX.
    clear - Elen HBl LU1 LU2 HPB Hhv RGpos. lia.
  Qed.

   
  Lemma rpgU_machine : forall (acc bytes : list Z) (rc1 : Z) (g1 : gzst) (d : DS) (st : PState) (LBL : list block)
      (fc : bv 32) (m : mem) (ms : machine_state),
    PGRPINV m st d LBL fc g1 acc bytes -> 0 < LL acc -> (rc1 = 0 \/ rc1 = -1) ->
    PGRPMS ms (LL acc) (b + Z.of_nat (length acc)) (Z.of_nat (length acc)) (KB bytes) rc1 m fc ->
    evt PS (fun ms' => exists m' : mem,
        INVR m' st d LBL fc (rpgU_g2 (KB bytes) g1) (acc ++ bytes)
        /\ (if (LL acc - KB bytes =? 0) || (rc1 =? -1)
            then EXITMS ms' (LL acc - KB bytes) (b + Z.of_nat (length acc) + KB bytes)
                   (Z.of_nat (length acc) + KB bytes) m' fc
            else MAINMS ms' (LL acc - KB bytes) (b + Z.of_nat (length acc) + KB bytes)
                   (Z.of_nat (length acc) + KB bytes) m' fc)) ms.
  Proof using H_ENTRY H_STORE.
    intros acc bytes rc1 g1 d st LBL fc m ms HI Hlen Hrc HMS.
    destruct (rpgU_facts m st d LBL fc g1 acc bytes HI) as (N1 & N7 & NR1 & NR2 & NR3).
    destruct H_ENTRY as (Ep & _ & Eplo & _ & Elo & Esp & Elen & Eb & Ebl & Ebp & _).
    unfold GzReadM.GZ_RD_LEN_MAX in Elen.
    destruct HI as (HK & HR & HB & HP & HA).
    pose proof HR as (Hrep & Hheap & (RH & MO) & HRest).
    destruct HB as (HBb & (junk & HBj) & HBl).
    destruct HP as ((LU1 & LU2) & HPB).
    unfold GzReadP.buf_bytes in HBb. unfold GzBoundS.GZ_BND in HPB.
    set (lenl := len - Z.of_nat (length acc)) in *.
    set (bufc := b + Z.of_nat (length acc)) in *.
    set (k := Z.of_nat (length bytes)) in *.
    set (L := GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL) in *.
    assert (Ebufc : bufc = b + Z.of_nat (length acc)) by reflexivity.
    assert (Elenl : lenl = len - Z.of_nat (length acc)) by reflexivity.
    assert (Ek : k = Z.of_nat (length bytes)) by reflexivity.
    assert (HBl' : Z.of_nat (length acc) + k <= len)
      by (rewrite length_app, Nat2Z.inj_add in HBl; clear - HBl Ek; lia).
    assert (Dp : p + 248 <= b \/ b + len <= p).
    { destruct (Z_le_gt_dec (p + 248) b) as [|G1]; [left; assumption|].
      destruct (Z_le_gt_dec (b + len) p) as [|G2]; [right; assumption|]. exfalso.
      destruct (Z_le_gt_dec b p) as [G3|G3].
      - apply (Ebp p); [unfold GzReadP.in_buf|]; clear - G2 G3; lia.
      - apply (Ebp b); [unfold GzReadP.in_buf|]; clear - G1 G3 Hlen Elenl; lia. }
     
    pose proof RH as (R1 & _).
    assert (Erd : gz_rd g1 = true) by (unfold gz_rd; rewrite R1; apply Z.eqb_refl).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcells & L1 & L2 & L3 & L4 & Hrg & Hrest & Hnb & Hmode & Hap).
     
    destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g1 HK) as (HMI & HRH & _ & HSTK).
    assert (Espk : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80)
      by (apply unsigned_lit; clear - Ep Eplo Elo Esp; lia).
    rewrite Espk in HSTK.
     
    destruct (GzReadBridgeU.gz_cells_view m p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2
                Hcells) as (Hhead & Hcur).
    rewrite Erd in Hhead. cbn [negb pick] in Hhead. unfold GzReadBridgeU.rd_head in Hhead.
    destruct (rpgU_head_pos_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hhead)
      as (HD0 & HDP & HD1).
     
    destruct HMS as (F' & ra' & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ems).
    subst ms.
    apply evt_cut with (P := fun ms' => exists m2 : mem,
        (if (lenl - k =? 0) || (rc1 =? -1)
         then EXITMS ms' (lenl - k) (bufc + k) (Z.of_nat (length acc) + k) m2 fc
         else MAINMS ms' (lenl - k) (bufc + k) (Z.of_nat (length acc) + k) m2 fc)
        /\ rw_cells psegsUS m2 (p + 16) [C8 (wz (gz_pos g1 + k))]
        /\ munch [(p + 16, p + 24)] m m2 /\ wmono psegsUS m m2 /\ mem_inv psegsUS m2).
    { apply (rpgU_step _ p k bufc (gz_pos g1) lenl (Z.of_nat (length acc)) rc1 m F' fc);
        try (clear - Ep Eplo Elo Esp N1 Elen Elenl Eb Ebl Ebufc N7 NR1 HBl' Hlen; lia); try assumption.
      intros m' y11 y12 y13 y14 y15 MU WM MI' CS'.
      destruct ((lenl - k =? 0) || (rc1 =? -1)); apply evt_done; exists m'.
      - split; [| split; [exact CS'| split; [exact MU| split; [exact WM | exact MI']]]].
        exists F', ra', t0, t1, t2, (wz rc1), y11, y12, y13, y14, y15, a6, a7, (wz (-1)), (wz 4294967295), (wz 1),
          t3, t4, t5, t6.
        reflexivity.
      - split; [| split; [exact CS'| split; [exact MU| split; [exact WM | exact MI']]]].
        exists F', ra', t0, t1, t2, (wz rc1), y11, y12, y13, y14, y15, a6, a7, t3, t4, t5, t6.
        reflexivity. }
    intros ms' (m2 & HX & HP2 & MU2 & WM2 & MI2). apply evt_done. exists m2.
    split; [| exact HX].
    set (g2 := rpgU_g2 k g1).
    assert (U2 : forall x : word, bv_unsigned x < p + 16 \/ p + 24 <= bv_unsigned x -> m2 x = m x)
      by (intros x Hx; exact (rpgU_munch1 m m2 (p + 16) (p + 24) x MU2 Hx)).
    assert (Keep2 : forall A cs, rw_cells psegsUS m A cs -> A + Z.of_nat (cells_size cs) <= p + 16 \/ p + 24 <= A ->
                    rw_cells psegsUS m2 A cs).
    { intros A cs Hc Hd. pose proof (rw_cells_bound psegsUS m A cs Hc) as Bd.
      apply (ZdLawsU.rw_cells_agree m m2 A cs Hc). intros a Ha. apply U2.
      rewrite wa_unsigned by (clear - Bd Ha; lia). clear - Hd Ha. lia. }
     
    assert (ST2 : stk PS m2 lo (bv_unsigned sp + -80)).
    { apply (rpgU_stk_agree m m2 lo _ HSTK WM2). intros a Ha. apply U2.
      rewrite wa_unsigned by (destruct HSTK as (S1 & S2 & _); clear - S1 S2 Ha; lia). clear - Ha Eplo. lia. }
    assert (HH2 := rpgU_head_pos_join m2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (gz_pos g1 + k)
                     (Keep2 _ _ HD0 ltac:(left; cbn; lia)) HP2 (Keep2 _ _ HD1 ltac:(right; lia))).
    assert (FPR : forall a, gzfp L p g1 a -> 0 <= a < 2^64).
    { intros a [Ha | (b1 & k1 & Hb1 & _ & Hk1 & Ha)]; [clear - Ha Ep Eplo Elo Esp; lia|].
      destruct Hheap as (_ & HIN & _). destruct (HIN b1 Hb1) as (k' & Hk' & Hin'). rewrite Hk1 in Hk'.
      injection Hk' as <-.
      pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k1 HRH Hin') as (A0 & A1 & A2).
      pose proof (@ATOP_hi rc) as AH. clear - A0 A1 A2 AH Ha. lia. }
    assert (OFP : forall a, gz_blks_fp L (gz_owned g1) a -> gzfp L p g1 a).
    { intros a (b1 & k1 & Hb1 & Hk1 & Hr). right. exists b1, k1.
      split; [pose proof Hb1 as X; unfold gz_owned in X; destruct (gz_blks g1); [exact X | right; exact X]|].
      split; [exact (owned_not_self L g1 p b1 Hap Hself Hb1)|]. split; [exact Hk1 | exact Hr]. }
    assert (Hrep2 : gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2 L p g2).
    { apply (GzStateRebuildP.gzrep_rebuild psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m2 L p g1 g2 pa ma ia oa
               nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame Hrep).
      - unfold GzStateRebuildP.gz_same_blocks. repeat (split; [reflexivity|]). left; reflexivity.
      - exact Hrest.
      - exact (rpgU_ranges2 k g1 Hrg NR1 NR2 NR3).
      - exact Hnb.
      - exact Hmode.
      - exact L1.
      - exact L2.
      - exact L3.
      - exact L4.
      - exact WM2.
      - intros a Ha Hw.
        assert (Hfp : gzfp L p g1 a) by (destruct Ha as [Ha|Ha]; [left; exact Ha | exact (OFP a Ha)]).
        pose proof (FPR a Hfp) as Hr. apply U2. rewrite wa_unsigned by exact Hr.
        destruct Ha as [Ha | (b1 & k1 & Hb1 & Hk1 & Hr1)]; [unfold gz_state_w in Hw; clear - Ha Hw; lia|].
        pose proof (Hap b1 k1 Hb1 Hk1) as Hq. clear - Hq Hr1. lia.
      - pose proof (Keep2 (p + 136) _ Hcur ltac:(right; lia)) as Hcur2.
        pose proof (GzReadBridgeU.gz_cells_unview m2 p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                      pad1 pad2 _ L1 L2 HH2 Hcur2) as CE.
        unfold gz_cells.
        replace (gz_rd g2) with true by (symmetry; exact Erd).
        cbn [pick negb]. unfold GzReadBridgeU.zs_cur in CE. cbn [app] in CE. exact CE. }
    unfold GzReadLoopInvU.INVR. split; [| split; [| split; [| split]]].
    -  
      apply (H_STORE m m2 st d LBL fc g1 g2 HK HR WM2 MI2 ST2); [| reflexivity | reflexivity].
      intros x Hx. apply U2. clear - Hx. lia.
    -  
      unfold GzReadLoopInvU.RHND. split; [exact Hrep2|]. split; [exact Hheap|].
      split; [split; [exact (rpgU_rhinv2 k g1 RH) | exact MO]|].
      exact HRest.
    -  
      unfold GzReadLoopInvU.BUFR, GzReadP.buf_bytes. split; [| split].
      + apply (Keep2 b _ HBb). cbn [cells_size csize]. clear - Dp HBl' HBl. rewrite length_app, Nat2Z.inj_add in *. lia.
      + exists junk. apply (Keep2 _ _ HBj). cbn [cells_size csize]. clear - Dp HBl. rewrite length_app, Nat2Z.inj_add in *. lia.
      + exact HBl.
    -  
      unfold GzReadLoopInvU.POSR, GzBoundS.gz_lowU, g2.
      rewrite rpgU_g2_have, rpgU_g2_pos, rpgU_g2_skip, length_app, Nat2Z.inj_add.
      unfold GzBoundS.GZ_BND. clear - LU1 LU2 HPB N1 Ek. lia.
    -  
      exact HA.
  Qed.

   
  Theorem gz_read_pgrpU :
    @GzReadLoopInvU.PGRP_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
  Proof using H_ENTRY H_STORE.
    unfold GzReadLoopInvU.PGRP_stmt. intros fuel IH acc bytes rc1 g1 d st LBL fc m ms HI Hlen Hrc HMS HFU HT.
    unfold GzReadLoopInvU.LOOP_OK_stmt in IH.
    destruct (rpgU_facts m st d LBL fc g1 acc bytes HI) as (N1 & _ & NR1 & _).
    pose proof (rpgU_machine acc bytes rc1 g1 d st LBL fc m ms HI Hlen Hrc HMS) as HM.
    set (lenl := len - Z.of_nat (length acc)) in *.
    set (k := Z.of_nat (length bytes)) in *.
    assert (Elenl : lenl = len - Z.of_nat (length acc)) by reflexivity.
    assert (EG : Z.of_nat (length (acc ++ bytes)) = Z.of_nat (length acc) + k)
      by (rewrite length_app, Nat2Z.inj_add; reflexivity).
    assert (Epos : SysState.s64 (gz_pos g1 + k) = gz_pos g1 + k) by (apply GzSeekM.s64_id; exact NR1).
    unfold GzReadLoopInvU.PROG. cbv zeta. rewrite Epos.
    change (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1 + k) (gz_skip g1) g1) with (rpgU_g2 k g1).
    unfold GzReadLoopInvU.TICKB, GzReadLoopInvU.PROG in HT. cbv beta zeta in HT. rewrite Epos in HT.
    change (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1 + k) (gz_skip g1) g1) with (rpgU_g2 k g1) in HT.
    destruct HT as (rT & ghT & ET & TT).
    destruct ((lenl - k =? 0) || (rc1 =? -1)) eqn:Ec.
    -  
      apply rpgU_implM with (r := (acc ++ bytes, rpgU_g2 k g1)); [reflexivity|].
      eapply evt_mono; [exact HM|]. intros ms' (m' & HI' & HX).
      unfold GzReadLoopInvU.QEXIT. exists m', LBL, fc. rewrite EG. split; [exact HI'|].
      replace (len - (Z.of_nat (length acc) + k)) with (lenl - k) by (clear - Elenl; lia).
      replace (b + (Z.of_nat (length acc) + k)) with (b + Z.of_nat (length acc) + k) by (clear; lia).
      left. exact HX.
    -  
      eapply implM_evt; [exact HM|]. intros ms' (m' & HI' & HX).
      apply orb_false_iff in Ec. destruct Ec as (Ec1 & Ec2). apply Z.eqb_neq in Ec1. apply Z.eqb_neq in Ec2.
      assert (E0 : rc1 = 0) by (clear - Hrc Ec2; lia).
      assert (N1m : k < lenl) by (clear - N1 Ec1; lia).
      pose proof (HFU N1m E0) as HF'.
      pose proof (IH (acc ++ bytes) (rpgU_g2 k g1) d st LBL fc m' ms' HI') as IH'.
      rewrite EG in IH'.
      replace (len - (Z.of_nat (length acc) + k)) with (lenl - k) in IH' by (clear - Elenl; lia).
      replace (b + (Z.of_nat (length acc) + k)) with (b + Z.of_nat (length acc) + k) in IH' by (clear; lia).
      assert (Hl' : 0 < lenl - k) by (clear - N1m; lia).
      refine (IH' Hl' HF' _ HX).
      unfold GzReadLoopInvU.TICKB. exists rT, ghT. split; [exact ET | exact TT].
  Qed.
End ReadPgrpU.
