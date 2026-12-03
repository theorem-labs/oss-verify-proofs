(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzRunFacts GzRunS GzReadFuelSPf LibBlkMap GzReadFacts GzReadRunPf GzReadF2Keep GzReadCP0 GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzKeepSeqP GzBmapLawsInstP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzRocDSU AddrUS PrelroKitSU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadWalkU GzReadBridgeU GzReadBridgeHeadU GzReadCallKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU GzReadLoopInv1bU GzReadLen0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation H0G := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation LOADM hk g n := (GzReadM.gz_load_m strerr gzerr hk g n).

 
Definition cdu_mix (lo hi : Z) (m' m : mem) : mem :=
  fun x => if (lo <=? bv_unsigned x) && (bv_unsigned x <? hi) then m' x else m x.

Lemma cdu_mix_in : forall lo hi m' m x, lo <= bv_unsigned x < hi -> cdu_mix lo hi m' m x = m' x.
Proof.
  intros lo hi m' m x H. unfold cdu_mix.
  replace ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) with true; [reflexivity|].
  symmetry. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma cdu_mix_out : forall lo hi m' m x, ~ (lo <= bv_unsigned x < hi) -> cdu_mix lo hi m' m x = m x.
Proof.
  intros lo hi m' m x H. unfold cdu_mix.
  destruct ((lo <=? bv_unsigned x) && (bv_unsigned x <? hi)) eqn:E; [|reflexivity].
  exfalso. apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply H. lia.
Qed.

Lemma cdu_mix_wview : forall segs lo hi m' m x,
  wview segs (cdu_mix lo hi m' m) x = if (lo <=? bv_unsigned x) && (bv_unsigned x <? hi) then wview segs m' x
                                       else wview segs m x.
Proof. intros segs lo hi m' m x. unfold wview, cdu_mix. destruct (_ && _); reflexivity. Qed.

Lemma cdu_mix_mem_inv : forall segs lo hi m' m, mem_inv segs m' -> mem_inv segs m -> mem_inv segs (cdu_mix lo hi m' m).
Proof.
  intros segs lo hi m' m H1 H2 a b0 E. unfold cdu_mix in E.
  destruct (_ && _); [exact (H1 a b0 E) | exact (H2 a b0 E)].
Qed.

 
Lemma cdu_cells_local : forall segs m m' A cs, rw_cells segs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) -> rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[Hwf (H0 & H1 & Hb)] (W0 & W1 & Hw)] E.
  pose proof (cells_bytes_length cs Hwf) as LB.
  split; [split; [exact Hwf| split; [exact H0| split; [exact H1|]]]|].
  - intros i Hi. rewrite <- (Hb i Hi). unfold mrd. rewrite (E (A + Z.of_nat i)) by (rewrite LB in Hi; lia). reflexivity.
  - split; [exact W0| split; [exact W1|]]. intros i Hi. unfold wview. rewrite (E (A + i)) by lia. exact (Hw i Hi).
Qed.

 
Lemma cdu_runL_add : forall {A : Type} (n j : Z) (garb : Z -> Z -> Z) (m : GH -> SMG A) (own : list N)
    (R : A -> list N -> Prop) (P : A -> Prop),
  GzRunFacts.gz_runL n j garb m own R ->
  (forall gh a gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') -> P a) ->
  GzRunFacts.gz_runL n j garb m own (fun a kept => R a kept /\ P a).
Proof.
  intros A n j garb m own R P H HP gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N0 & Q & PK & SW' & R0).
  exists a, gh', es. repeat (split; [eassumption|]). exact (HP _ _ _ E).
Qed.

 
Ltac cdu_keep_arith :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch T with
      | _ <= _ => fail
      | _ < _ => fail
      | _ <= _ < _ => fail
      | _ <= _ <= _ => fail
      | _ < _ < _ => fail
      | @eq Z _ _ => fail
      | ~ (_ <= _ < _) => fail
      | _ \/ _ => fail
      | _ => clear H
      end
  end.
Ltac clia := cdu_keep_arith; lia.

Lemma cdu_ret_17c : ret_pc (wz GzReadWalkU.GR_17c) = wz GzReadWalkU.GR_17c.
Proof.
  apply ret_pc_even; [unfold GzReadWalkU.GR_17c; cbv; split; [discriminate | reflexivity] | reflexivity].
Qed.

Lemma cdu_wa_bv : forall x : word, wa (bv_unsigned x) = x.
Proof.
  intros x. apply bv_eq. rewrite wa_unsigned; [reflexivity|].
  pose proof (bv_unsigned_in_range _ x) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

 
Lemma cdu_cells_wview : forall segs m A cs, rw_cells segs m A cs ->
  forall a, A <= a < A + Z.of_nat (cells_size cs) -> wview segs m (wa a) <> None.
Proof.
  intros segs m A cs [_ (W0 & W1 & Hw)] a Ha.
  replace a with (A + (a - A)) by lia. apply Hw. lia.
Qed.

 
Lemma cdu_cb_merge2 : forall m A (k1 k2 : nat) x y, rw_cells PS m A [CB k1 x; CB k2 y] ->
  rw_cells PS m A [CB (k1 + k2) (x ++ y)].
Proof.
  intros m A k1 k2 x y H. pose proof H as [[Hwf _] _].
  cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (W1 & W2 & _).
  apply (GzReadBridgeU.rw_cells_rebytes m A _ _ H).
  - cbn [cells_wf cell_wf]. rewrite length_app, W1, W2. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

 
Definition cdu_krun {B : Type} (n : Z) (mm : GH -> SMG B) : Prop :=
  forall gh, SysState.sys_wf (ZHooksS.gs_sys gh) ->
    exists a gh' es, mm H0G gh = Prog.MRet (a, gh')
      /\ ZHooksS.gs_log gh' = rev es ++ ZHooksS.gs_log gh
      /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
      /\ ZHooksS.gs_tick gh' = GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh) es
      /\ Z.of_nat (GzRunS.gz_ntick es) <= n
      /\ SysState.sys_wf (ZHooksS.gs_sys gh').

Lemma cdu_krun_of_runL : forall {B : Type} (n j : Z) (mm : GH -> SMG B) (own : list N) (R : B -> list N -> Prop),
  GzRunFacts.gz_runL n j ZHooksD.G0 mm own R -> cdu_krun n mm.
Proof.
  intros B n j mm own R H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & _ & T & N0 & _ & _ & SW' & _).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|].
  split; [exact T|]. split; [exact N0 | exact SW'].
Qed.

Lemma cdu_seq : forall (A B : Type) (m1 : GH -> SMG A) (m2 : A -> GH -> SMG B) (d : DS) (n1 j1 n2 : Z)
    (own1 : list N) (R1 : A -> list N -> Prop) (s : PState) (Q1 : A * DS -> PState -> machine_state -> Prop)
    (Q : B * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  GzRunFacts.gz_runL n1 j1 ZHooksD.G0 m1 own1 R1 ->
  (forall a1 kept, R1 a1 kept -> cdu_krun n2 (m2 a1)) ->
  (forall a1, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a1)) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) s Q1 ms ->
  (forall a1 d1 s1 ms1, Q1 (a1, d1) s1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a1) d1) s1 Q ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
Proof.
  intros A B m1 m2 d n1 j1 n2 own1 R1 s Q1 Q ms SW RL1 RL2 LF2 H1 H2.
  destruct (RL1 (ZHooksS.gs0 d) SW) as (a1 & g1 & es1 & E1 & L1 & S1 & C1 & _ & _ & _ & _ & _ & SW1 & HR1).
  destruct g1 as [t1 sc1 cf1 sy1 er1 lg1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log ZHooksS.gs_sys ZHooksS.gs0] in S1, C1, L1, SW1. subst sc1 cf1.
  destruct (RL2 a1 _ HR1 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []) SW1)
    as (a2 & g2 & es2 & E2 & L2 & S2 & C2 & _).
  destruct g2 as [t2 sc2 cf2 sy2 er2 lg2].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log] in S2, C2, L2. subst sc2 cf2.
  apply (@ZliftSKitP.zliftS_seq _ _ raw_malloc raw_free PS A B ZHooksD.G0 m1 m2 d a1 t1 sy1 er1 lg1 a2 t2 sy2 er2 lg2
           s Q1 Q ms E1); [| exact H1 | exact (H2 a1)].
  intros l. pose proof (LF2 a1 _ _ _ E2 l) as E. unfold GzRunFacts.gs_app, ZHooksS.gs_with in E.
  cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log app] in E.
  exact E.
Qed.

 
Lemma cdu_error_m_pos : forall g e msg a, gz_pos (gz_error_m g e msg a) = gz_pos g.
Proof.
  intros g e msg a. unfold gz_error_m.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

Lemma cdu_load_pos : forall (garb : Z -> Z -> Z) g n gh r gh',
  LOADM (ZHooksS.hooksS garb) g n gh = Prog.MRet (r, gh') -> gz_pos (snd r) = gz_pos g.
Proof.
  intros garb g n gh r gh' H. unfold GzReadM.gz_load_m in H.
  apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
  apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
  destruct (ret <? 0).
  - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H).
    match type of H with context [if ?c then _ else _] => destruct c end.
    + match type of H with context [if ?c then _ else _] => destruct c end.
      * apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
      * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        cbn. destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ E4) as (a & ->).
        rewrite cdu_error_m_pos. reflexivity.
    + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
      cbn. destruct (GzReadFacts.gz_error_h_shape _ _ _ _ _ _ _ _ E4) as (a & ->).
      rewrite cdu_error_m_pos. reflexivity.
  - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
Qed.

Lemma cdu_rdw_core : forall g1 g, GzReadRunPf.core_eq g1 g -> GzReadRun.gz_rdW g -> GzReadRun.gz_rdW g1.
Proof.
  intros g1 g (_ & _ & _ & _ & _ & EI & _ & ES & _) RW.
  unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in *. rewrite ES, EI. exact RW.
Qed.

Section ReadCopyD.
  Context {rc : runConstT}.
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation spk := (wz (bv_unsigned sp + -80)).
  #[local] Abbreviation INVR :=
    (@GzReadLoopInvU.INVR rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation INVK :=
    (@GzReadLoopInvU.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation RHND := (GzReadLoopInvU.RHND LB p).
  #[local] Abbreviation BAPART := (GzReadLoopInvU.BAPART p b len).
  #[local] Abbreviation XSYS := (GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp).
   
  #[local] Abbreviation NLO := (bv_unsigned sp - 68).
  #[local] Abbreviation NHI := (bv_unsigned sp - 64).

  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
   
  Hypothesis H_SPB : bv_unsigned sp <= B.
   
  Hypothesis H_PRL : forall ma mb : mem, GzCallConcU.gzc_prelro0U ma ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcU.gzc_prelro0U mb.
   
  Hypothesis H_BUFCL : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst),
    INVK m st d LBL fc g ->
    forall a, GzReadP.in_buf b len a -> GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) a.
  Hypothesis H_LOADK : @GzReadLoopInvU.LOADK_HYP_U rc.
  Hypothesis H_CALLEE : @GzReadLoopInvU.INV_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_BAPART : @GzReadLoopInvU.BAPART_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_NSTORE : @GzReadLoopInvU.INV_NSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.

   
  Lemma cdu_head : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst) (acc : list Z),
    INVR m st d LBL fc g acc ->
    exists (pa ma ia oa nxw rs fn : Z) (pad1 pad2 : list byte) (ni no ao : Z) (zr1 zr2 : list byte),
      rw_cells PS m p
        (RehostTac.gz_head (gz_have g) nxw (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa
           (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g) (gz_strategy g) rs (gz_skip g) 0
           (gz_err g) ma (GzReadBridgeU.pad0_of pad1 (gz_junk g) (gz_again g) pad2) (le4 (wz fn)))
      /\ rw_cells PS m (p + 136) (GzReadBridgeU.zs_cur ni (gz_avail_in g) no ao zr1 zr2)
      /\ length zr1 = 12%nat /\ length zr2 = 76%nat.
  Proof using Type.
    intros m st d LBL fc g acc HI. destruct HI as (_ & HR & _).
    destruct HR as (Hrep & _ & (RH & _) & _).
    unfold GzReadP.rep, gzrep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & Hcells & L1 & L2 & L3 & L4 & _).
    destruct (GzReadBridgeU.gz_cells_view m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hcells)
      as (Hhead & Hcur).
    assert (Erd : gz_rd g = true) by (unfold gz_rd; rewrite (proj1 RH); apply Z.eqb_refl).
    unfold GzReadBridgeU.rd_head in Hhead. rewrite Erd in Hhead. cbn [negb pick] in Hhead.
    exists pa, ma, ia, oa, (if gz_next_live g then oa + gz_next g else nx), rs, fn, pad1, pad2.
    exists (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)),
           (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no), (pick (gz_has_def g) (gz_avail_out g) ao),
           zr1, zr2.
    split; [exact Hhead|]. split; [exact Hcur|]. split; [exact L3 | exact L4].
  Qed.

  

  Lemma cdu_post_split : forall (LBL : list block) (X Y : Z -> Prop) (m m' : mem) (st' : PState) (d' : DS)
      (LBL' : list block) (fc' : bv 32),
    (forall k, In k LBL -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> ~ (NLO <= a < NHI)) ->
    (forall a, Y a -> X a \/ (NLO <= a < NHI)) ->
    GzReadLoopInvU.ZCPOSTCU spk tp LB LBL Y lo m st' d' m' LBL' fc' B ->
    GzReadLoopInvU.ZCPOSTCU spk tp LB LBL X lo (cdu_mix NLO NHI m' m) st' d' m' LBL' fc' B.
  Proof using Type.
    intros LBL X Y m m' st' d' LBL' fc' HBN HY CP.
    unfold GzReadLoopInvU.ZCPOSTCU, GzCallP.gz_call_post, GzCallP.gz_dpost in CP |- *.
    destruct CP as ((MI & STK & RA & RH & LR & RP & SC & EC & SCH & BL) & XP & ND & IDS).
    refine (conj (conj MI (conj STK (conj RA (conj RH (conj LR (conj _ (conj SC (conj EC (conj SCH _))))))))) (conj XP (conj ND IDS))).
    - intros a Ha HC NX.
      destruct (Z_le_gt_dec NLO a) as [L1|L1]; [destruct (Z_lt_ge_dec a NHI) as [L2|L2]|].
      + rewrite (cdu_mix_in NLO NHI m' m (wa a)) by (rewrite wa_unsigned by exact Ha; lia).
        split; [reflexivity | intros W; rewrite cdu_mix_wview in W;
                               rewrite wa_unsigned in W by exact Ha;
                               replace ((NLO <=? a) && (a <? NHI)) with true in W
                                 by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia);
                               exact W].
      + assert (NX' : ~ (Y a \/ XSYS a)).
        { intros [Hy|Hs]; [destruct (HY a Hy) as [Hx|Hn]; [apply NX; left; exact Hx| lia] | apply NX; right; exact Hs]. }
        destruct (RP a Ha HC NX') as [E1 W1].
        rewrite (cdu_mix_out NLO NHI m' m (wa a)) by (rewrite wa_unsigned by exact Ha; lia).
        split; [exact E1|]. intros W. apply W1. rewrite cdu_mix_wview in W. rewrite wa_unsigned in W by exact Ha.
        replace ((NLO <=? a) && (a <? NHI)) with false in W
          by (symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia). exact W.
      + assert (NX' : ~ (Y a \/ XSYS a)).
        { intros [Hy|Hs]; [destruct (HY a Hy) as [Hx|Hn]; [apply NX; left; exact Hx| lia] | apply NX; right; exact Hs]. }
        destruct (RP a Ha HC NX') as [E1 W1].
        rewrite (cdu_mix_out NLO NHI m' m (wa a)) by (rewrite wa_unsigned by exact Ha; lia).
        split; [exact E1|]. intros W. apply W1. rewrite cdu_mix_wview in W. rewrite wa_unsigned in W by exact Ha.
        replace ((NLO <=? a) && (a <? NHI)) with false in W
          by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia). exact W.
    - intros k Hk. destruct (BL k Hk) as [I|AX]; [left; exact I|]. right. intros a Ha.
      destruct (HY a (AX a Ha)) as [Hx|Hn]; [exact Hx| exfalso; exact (HBN k Hk a Ha Hn)].
  Qed.

  

  Lemma cdu_self_kept : forall (d d1 : DS) (LBL1 : list block) (g g1 : gzst) (k : block) (x : N) (e : bptr * Z),
    LibBlkMap.lbl_rel (DState.d_blocks d1) LBL1 -> Lof d1 LBL1 (gz_self g1) = Some k -> gz_self g1 = gz_self g ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d) = Some e \/ DState.d_alloc_n d <= Z.of_N x) ->
    (forall y, In y (DState.d_blocks d) -> Z.of_N (fst y) < DState.d_alloc_n d) ->
    x = gz_self g -> ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e.
  Proof using Type.
    intros d d1 LBL1 g g1 k x e LR1 Ek ES FRESH IDS -> Lx.
    rewrite ES in Ek.
    destruct (GzReadLoopInv1bU.rl1_bmap_lookup _ LBL1 (gz_self g) k LR1 Ek) as (e' & L1 & _).
    destruct (FRESH _ _ L1) as [L0|HB].
    - rewrite Lx in L0. injection L0 as <-. exact L1.
    - exfalso. pose proof (IDS _ (GzKeepSeqP.lookup_some_mem_k _ _ _ Lx)) as HI. cbn [fst] in HI. lia.
  Qed.

  

  Lemma cdu_load_step : forall (Bt : Type) (K : Z * list Z * gzst -> GH -> SMG Bt)
      (Q : Bt * DS -> PState -> machine_state -> Prop) (n2 j2 : Z) (own2 : Z * list Z * gzst -> list N)
      (R2 : Z * list Z * gzst -> Bt -> list N -> Prop),
    (forall r, GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K r) (own2 r) (R2 r)) ->
    (forall r, GzRunFacts.gz_lfr ZHooksD.G0 (K r)) ->
    n2 <= 2^31 ->
    forall (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem)
           (t0 t1 t2 x9 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F0 : bvmap 5 word),
      INVR m st d LBL fc g acc -> 0 < len - Z.of_nat (length acc) ->
      GzReadLoopInvU.C_COPYD (len - Z.of_nat (length acc)) g ->
      GzReadLoopInvU.TICKB d0 (fun hk => ZIface.sbind (LOADM hk g (len - Z.of_nat (length acc))) (fun r => K r hk)) d ->
      (forall (rc1 : Z) (bytes : list Z) (g1 : gzst) (gh1 : ZHooksS.zgS) (d1 : DS) (st1 : PState) (LBL1 : list block)
              (fc1 : bv 32) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
              (F1 : bvmap 5 word),
         LOADM H0G g (len - Z.of_nat (length acc)) (ZHooksS.gs0 d) = Prog.MRet ((rc1, bytes, g1), gh1) ->
         DState.d_alloc_n d1 = ZHooksS.gs_tick gh1 -> DState.d_sched32 d1 = ZHooksS.gs_sched32 gh1 ->
         DState.d_cfg d1 = ZHooksS.gs_cfg gh1 -> DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
         DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
         @GzReadLoopInvU.PGRPINV rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
           m' st1 d1 LBL1 fc1 g1 acc bytes ->
         rw_cells PS m' NLO [C4 (wz (Z.of_nat (length bytes)))] ->
         GzReadLoopInvU.TICKB d0 (K (rc1, bytes, g1)) d1 ->
         implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (rc1, bytes, g1)) d1) st1 Q
           (MS (mkR (wz GzReadWalkU.GR_17c) spk gp tp t0' t1' t2' (wz p) x9 (wz rc1) a1' a2' a3' a4' a5' a6' a7'
                    (wz (len - Z.of_nat (length acc))) (wz (b + Z.of_nat (length acc))) (wz (-1)) (wz 4294967295) (wz 1)
                    s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F1 (wz GzReadWalkU.GR_17c) fc1 None m' (seg_rom PS))) ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => ZIface.sbind (LOADM hk g (len - Z.of_nat (length acc))) (fun r => K r hk)) d) st Q
        (MS (mkR (wz GzReadWalkU.GR_17c) spk gp tp t0 t1 t2 (wz p) x9 (wz p) (wz (b + Z.of_nat (length acc)))
                 (wz (len - Z.of_nat (length acc))) (wz (bv_unsigned sp + -80 + 12)) a4 a5 a6 a7
                 (wz (len - Z.of_nat (length acc))) (wz (b + Z.of_nat (length acc))) (wz (-1)) (wz 4294967295) (wz 1)
                 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F0 (wz AddrUS.f_gz_load) fc None m (seg_rom PS)).
  Proof using H_ENTRY H_SPB H_PRL H_BUFCL H_LOADK H_CALLEE H_BAPART H_NSTORE.
    intros Bt K Q n2 j2 own2 R2 HKrun HKlfr HN2 acc g d st LBL fc m t0 t1 t2 x9 a4 a5 a6 a7 t3 t4 t5 t6 F0
      INV HL HC TB HCONT.
    set (lenl := len - Z.of_nat (length acc)) in *.
    set (bufc := b + Z.of_nat (length acc)) in *.
    assert (Elenl : lenl = len - Z.of_nat (length acc)) by reflexivity.
    assert (Ebufc : bufc = b + Z.of_nat (length acc)) by reflexivity.
    pose proof INV as (IK & RH & BU & PO & BA).
    pose proof RH as (REP & HEAP & RHE & RW & CPY & F2 & EA & HSZ).
    pose proof RHE as (RHI & MOK).
    pose proof F2 as (F2a & SW & ER).
    pose proof H_ENTRY as (P0 & PM8 & P248 & IMG & LOSP & SP63 & (LEN0 & LENM) & B0 & B64 & BNS & BNX & BNT & BCL & BNF
                           & HFU & HD1 & HD2 & HD3 & HD4 & HD5 & BNSTK & HTW & BLTB).
    pose proof HC as (HV0 & NE & HNL & HSZ2 & HCOPY).
    pose proof BU as (BB & (junk & JR) & LE).
    unfold GzReadM.GZ_RD_LEN_MAX in LENM.
    assert (LL : 0 < lenl < 2^31) by (unfold lenl in *; clia).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    assert (Espk : bv_unsigned spk = bv_unsigned sp + -80) by (apply unsigned_lit; clia).
     
    destruct (GzReadLoopInv1bU.rl1_inv_ticks Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g IK) as (TK0 & TK1).
    destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g IK) as (MI & RHP & LR & STK).
    assert (HT1 : DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S < 2^31).
    { apply (GzReadLoopInv1bU.rl1_inv_tick Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
               m st d LBL fc g _ IK HTW).
      unfold GzReadP.GZAVAIL_TICKS_S, GzReadPW2.GZFETCH_TICKS_W. clia. }
    assert (CPRE : GzReadLoopInvU.ZCPREU GzRocDSU.GZLOAD_DEPTH_U GzReadP.GZAVAIL_TICKS_S m st d LB LBL
                     (wz GzReadWalkU.GR_17c) spk tp fc lo B).
    { apply (GzReadLoopInv1bU.rl1_inv_pre Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
               m st d LBL fc g _ _ _ IK);
        [apply Z.leb_le; vm_compute; reflexivity | exact HD5 | unfold GzReadP.GZAVAIL_TICKS_S; clia | exact HT1
        | vm_compute; reflexivity]. }
    pose proof CPRE as ((_ & _ & NDB & _ & _ & _ & _ & _ & HAT & _) & (ETP & SP16 & _ & _ & _ & _ & _ & _ & AL0 & _ & _ & IDS)).
    destruct (GzReadCallKitU.zcpre_memU GzRocDSU.GZLOAD_DEPTH_U GzReadP.GZAVAIL_TICKS_S m st d LB LBL
                (wz GzReadWalkU.GR_17c) spk tp fc lo B CPRE) as (_ & _ & HloD).
    assert (IDS' : forall y, In y (DState.d_blocks d) -> Z.of_N (fst y) < DState.d_alloc_n d).
    { intros y Hy. destruct IDS as (IDF & _). rewrite Forall_forall in IDF. exact (IDF y Hy). }
    assert (D0 : 0 <= GzRocDSU.GZLOAD_DEPTH_U) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (@ATOP_lo rc) as ALO.
     
    destruct (GzReadLen0U.rtu_ncell_inv Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g IK) as (w12 & N12).
    replace (bv_unsigned sp + -80 + 12) with NLO in N12 by clia.
    assert (XSB : forall a, XSYS a -> a < ATOP).
    { intros a Hx. destruct Hx as [Hx|[Hx|Hx]].
      - apply (GzCallConcU.gzc_tsys_belowU a). left. exact Hx.
      - apply (GzCallConcU.gzc_tsys_belowU a). right. rewrite <- ETP. exact Hx.
      - exact (proj2 (GzCallConcU.gzc_sched_belowU a Hx)). }
    pose proof GzRpresLawsU.gz_tls_belowU as TLB. unfold GzDpostSeqP.GZ_TLS_BELOW in TLB. rewrite <- ETP in TLB.
    assert (HBLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP).
    { intros k Hk. destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k RHP Hk) as (_ & _ & H2). clia. }
    assert (FPB : forall a, gzfp (Lof d LBL) p g a -> a < lo).
    { intros a [Hp|(b0 & k & _ & _ & Ek & Ha)]; [clia|].
      pose proof (HBLW k (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Ek)))). clia. }
    assert (NFA : forall a, NLO <= a < NLO + 4 -> lo + 12 <= a /\ a < bv_unsigned sp) by (intros a Ha; clia).
     
    pose proof H_LOADK as HLK. unfold GzReadLoopInvU.LOADK_HYP_U, GzReadSUW.gz_load_B2K_stmtSU in HLK.
    specialize (HLK p g (wz bufc) (wz lenl) (wz (bv_unsigned sp + -80 + 12)) bufc lenl NLO).
    specialize (HLK ltac:(apply unsigned_lit; unfold bufc; clia)
                    ltac:(rewrite unsigned_lit by clia; apply Z.mod_small; clia)
                    ltac:(symmetry; apply USpTac.sx32_small; clia)
                    ltac:(rewrite unsigned_lit by clia; clia) (proj1 LL)).
    unfold GzReadPW2.rdo_contractBKDH in HLK.
    specialize (HLK d st LB LBL m (wz GzReadWalkU.GR_17c) spk gp tp t0 t1 t2 (wz p) x9 (wz p) (wz bufc) (wz lenl)
                  (wz (bv_unsigned sp + -80 + 12)) a4 a5 a6 a7 (wz lenl) (wz bufc) (wz (-1)) (wz 4294967295) (wz 1)
                  s7 s8 s9 s10 s11 t3 t4 t5 t6 F0 fc lo B).
    assert (XPRE : 0 < bufc /\ GzReadP.buf_pre PS AddrUS.d_fabsent GzCallConcU.gzc_sched_fpU p g bufc lenl m (Lof d LBL) tp
                   /\ errno_addr tp mod 4 = 0
                   /\ (forall a, bufc <= a < bufc + lenl -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
                   /\ NLO mod 4 = 0 /\ (exists w, rw_cells PS m NLO [C4 w])
                   /\ (forall a, NLO <= a < NLO + 4 ->
                         ~ gzfp (Lof d LBL) p g a /\ ~ GzReadP.in_buf bufc lenl a /\ ~ XSYS a
                         /\ ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40))
                   /\ (forall m1' m2' : mem, GzCallConcU.gzc_prelro0U m1' ->
                         (forall x : word, ~ (GzReadP.in_buf bufc lenl (bv_unsigned x) \/ (NLO <= bv_unsigned x < NLO + 4)) ->
                            m2' x = m1' x) -> GzCallConcU.gzc_prelro0U m2')).
    { split; [unfold bufc; clia|]. split.
      { split; [exists junk; exact JR|]. intros a Ha. unfold GzReadP.in_buf in Ha.
        assert (Hb : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf, bufc, lenl in *; clia).
        split; [exact (BA a Hb) | exact (BNX a Hb)]. }
      split; [rewrite ETP; vm_compute; reflexivity|].
      split; [intros a Ha; apply (BNT a); unfold GzReadP.in_buf, bufc, lenl in *; clia|].
      split; [clear - SP16 Espk; rewrite Espk in SP16; clia|].
      split; [exists w12; exact N12|].
      split.
      { intros a Ha. pose proof (NFA a Ha) as (NA1 & NA2). split; [intros F; pose proof (FPB a F); clia|].
        split; [intros Hb; apply (BNSTK a); unfold GzReadP.in_buf, bufc, lenl in *; [clia | clia]|].
        split; [intros Hx; pose proof (XSB a Hx); clia | clia]. }
      intros m1' m2' P1 E2.
      set (mid := cdu_mix b (b + len) m2' m1').
      assert (PM : GzCallConcU.gzc_prelro0U mid).
      { apply (H_PRL m1' mid P1). intros x Hx. apply cdu_mix_out. unfold GzReadP.in_buf in Hx. exact Hx. }
      apply (PrelroKitSU.gzc_prelro_above mid m2' PM). intros x Hx.
      destruct (Z_lt_le_dec (bv_unsigned x) b) as [L1|L1]; [|destruct (Z_lt_le_dec (bv_unsigned x) (b + len)) as [L2|L2]].
      - unfold mid. rewrite cdu_mix_out by clia. apply E2. intros [Hb|Hn]; [unfold GzReadP.in_buf, bufc in Hb; clia | clia].
      - unfold mid. rewrite cdu_mix_in by clia. reflexivity.
      - unfold mid. rewrite cdu_mix_out by clia. apply E2.
        intros [Hb|Hn]; [unfold GzReadP.in_buf, bufc, lenl in Hb; clia | clia]. }
    assert (WB : forall a, GzReadP.in_buf bufc lenl a \/ (NLO <= a < NLO + 4) ->
                   (a < bv_unsigned spk - GzRocDSU.GZLOAD_DEPTH_U \/ bv_unsigned spk <= a) /\ a < B).
    { intros a [Hb|Hn].
      - assert (Hb' : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf, bufc, lenl in *; clia).
        pose proof (BNSTK a Hb') as NS. pose proof (BLTB a Hb') as BL. split; [clia | exact BL].
      - split; [right; clia | clia]. }
    assert (WC : forall a, GzReadP.in_buf bufc lenl a \/ (NLO <= a < NLO + 4) ->
                   GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) a).
    { intros a [Hb|Hn].
      - apply (H_BUFCL m st d LBL fc g IK a). unfold GzReadP.in_buf, bufc, lenl in *; clia.
      - apply GzCallConcU.gzc_rclient_aboveU. clia. }
    pose proof (HLK (conj (unsigned_lit p ltac:(clia)) (conj eq_refl (conj eq_refl eq_refl))) CPRE REP HEAP
                  (conj (conj P0 PM8) RHI) I XPRE WB WC) as H1.
     
    assert (PRH : forall gh r gh', LOADM H0G g lenl gh = Prog.MRet (r, gh') -> GzReadM.gz_rhinv (snd r)).
    { intros gh [[rc0 bytes0] g10] gh' E.
      destruct (GzReadFacts.gz_load_m_keeps strerr _ _ _ lenl gh rc0 bytes0 g10 gh' E) as (_ & _ & _ & _ & _ & _ & K7).
      exact (K7 RHI). }
    pose proof (cdu_runL_add 1 1 ZHooksD.G0 (fun hk => LOADM hk g lenl) (gz_blks g) (GzReadRunPf.rload2 g lenl)
                  (fun r => GzReadM.gz_rhinv (snd r))
                  (GzReadRunPf.gz_load_runL2 ZHooksD.G0 g lenl (gz_blks g) ltac:(clia) MOK
                     (GzReadM.gz_rhinv_path g RHI) (Permutation_refl _)) PRH) as RL1.
    destruct (RL1 (ZHooksS.gs0 d) SW) as ([[rc1 bytes] g1] & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & RQ1 & P1 & SW1
                                          & ((PM1 & MOK1 & CORE1 & LENB) & RHI1)).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg snd fst] in L1, S1, C1, EV1, T1,
      PM1, MOK1, CORE1, LENB, RHI1.
    rewrite app_nil_r in L1.
    assert (HT : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es1) < 2^31)
      by (unfold GzReadP.GZAVAIL_TICKS_S in HT1; clia).
    assert (ET : ZHooksS.gs_tick gh1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es1)).
    { rewrite T1. unfold GzRunFacts.gz_tick_end.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; clia. }
    assert (EL : rev (ZHooksS.gs_log gh1) = es1) by (rewrite L1; apply rev_involutive).
    assert (EVr : GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh1)))
      by (rewrite EL; exact EV1).
    assert (HNr : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh1))) < 2^31)
      by (rewrite EL; exact HT).
    pose proof (GzLiftSeqP.gzl_implM_leaves PS _ _ d st _ _ _ H1
                  (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 (fun hk => LOADM hk g lenl) d
                     (rc1, bytes, g1) gh1 E1)) as H1a.
    pose proof (GzLiftSeqP.gzl_implM_leaves PS _ _ d st _ _ _ H1a
                  (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 (fun hk => LOADM hk g lenl) d (rc1, bytes, g1)
                     gh1 (gz_blks g) E1 EVr AL0 HNr NDB IDS')) as H1b.
    pose proof (GzLiftSeqP.gzl_implM_leaves PS _ _ d st _ _ _ H1b
                  (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 (fun hk => LOADM hk g lenl) d (rc1, bytes, g1)
                     gh1 (gz_blks g) E1 EVr AL0 HNr NDB)) as H1c.
    apply (cdu_seq (Z * list Z * gzst) Bt (fun hk => LOADM hk g lenl) (fun a hk => K a hk) d 1 1 n2 (gz_blks g)
             (fun r kept => GzReadRunPf.rload2 g lenl r kept /\ GzReadM.gz_rhinv (snd r)) st _ Q _ SW RL1
             (fun a kept HR => cdu_krun_of_runL n2 j2 (K a) (own2 a) (R2 a)
                (HKrun a (conj (conj (proj2 HR) (proj1 (proj2 (proj1 HR))))
                               (cdu_rdw_core _ _ (proj1 (proj2 (proj2 (proj1 HR)))) RW))))
             HKlfr H1c).
    intros [[rc1' bytes'] g1'] d1 st1 ms1 (((POST & LV) & DROP) & FRESH).
    cbn [fst snd] in LV, DROP, FRESH.
    destruct LV as (EQ & LS & LC & LA & LY & LE2). injection EQ as -> -> ->.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F1 & fc1 &
                      m' & LBL1 & EMS & CPOST & LKEEP & HEAP1 & _ & QP).
    cbn [snd fst] in HEAP1, QP.
    destruct QP as (REP1 & RHI1b & BYB & HVC & MK1 & (junk' & TAILC)).
    subst ms1.
    pose proof CPOST as ((MI' & _ & _ & _ & LR1 & RPP & _) & _).
     
    pose proof CORE1 as (SELF1 & _ & _ & SZ1 & _ & IN1 & _ & STRM1 & AV1 & _ & HV1 & _ & HOW1 & _).
    assert (POS1 : gz_pos g1 = gz_pos g) by exact (cdu_load_pos ZHooksD.G0 g lenl _ _ _ E1).
    assert (SKP1 : gz_skip g1 = gz_skip g) by exact (GzReadFuelSPf.gz_load_skip ZHooksD.G0 g lenl _ _ _ E1).
     
    set (mm := cdu_mix NLO NHI m' m).
    assert (NCm : forall a, NLO <= a < NLO + 4 -> mm (wa a) = m' (wa a))
      by (intros a Ha; unfold mm; apply cdu_mix_in; rewrite wa_unsigned by clia; clia).
    assert (INVm : INVR mm st d LBL fc g acc).
    { apply (GzReadLen0U.rtu_nstore_invr Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f
               H_ENTRY H_NSTORE m mm st d LBL fc g acc (wz (Z.of_nat (length bytes))) INV).
      - intros x Hx. unfold mm. rewrite cdu_mix_wview.
        destruct ((NLO <=? bv_unsigned x) && (bv_unsigned x <? NHI)) eqn:Ex; [|exact Hx].
        apply andb_true_iff in Ex as [Ex1 Ex2]. apply Z.leb_le in Ex1. apply Z.ltb_lt in Ex2.
        rewrite <- (cdu_wa_bv x). apply (cdu_cells_wview PS m' NLO _ HVC). cbn [cells_size csize]. clia.
      - exact (cdu_mix_mem_inv PS NLO NHI m' m MI' MI).
      - intros x Hx. unfold mm. apply cdu_mix_out. exact Hx.
      - apply (cdu_cells_local PS m' mm NLO _ HVC). intros a Ha. cbn [cells_size csize] in Ha. apply NCm. clia. }
    pose proof INVm as (IKm & RHm & _ & _ & BAm).
     
    assert (HBN : forall k, In k LBL -> forall a, blk_addr k <= a < blk_addr k + blk_size k -> ~ (NLO <= a < NHI)).
    { intros k Hk a Ha Hn. pose proof (HBLW k (in_or_app _ _ _ (or_intror Hk))). clia. }
    pose proof (cdu_post_split LBL (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.in_buf bufc lenl a)
                  (fun a => gzfp (Lof d LBL) p g a \/ (GzReadP.in_buf bufc lenl a \/ (NLO <= a < NLO + 4)))
                  m m' st1 d1 LBL1 fc1
                  HBN ltac:(intros a [Hf|[Hb|Hn]]; [left; left; exact Hf| left; right; exact Hb| right; clia]) CPOST)
      as CPm.
    assert (BK : GzCallP.gz_bkeep d d1 LBL (gzfp (Lof d LBL) p g)).
    { apply (GzReadLoopInv1bU.rl1_bkeep_of_dropped d d1 LBL p g LR).
      - pose proof (GzBmapLawsInstP.rheap_nodup_U st (LB ++ LBL) m RHP) as NDA.
        rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA).
      - intros x e Lx. destruct (DROP x e Lx) as [K1|IX]; [left; exact K1|].
        destruct (N.eq_dec x (gz_self g)) as [EX|NX]; [left|right; exact (conj IX NX)].
        pose proof REP1 as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 &
                            zr2 & (k & Ek & _) & _).
        exact (cdu_self_kept d d1 LBL1 g g1 k x e LR1 Ek SELF1 FRESH IDS' EX Lx). }
    destruct TB as (rF & ghF & EF & TF).
    assert (MONO : forall r2 gh2, K (rc1, bytes, g1) H0G gh1 = Prog.MRet (r2, gh2) ->
                     ZHooksS.gs_tick gh1 <= ZHooksS.gs_tick gh2).
    { intros r2 gh2 E2.
      destruct (HKrun (rc1, bytes, g1) (conj (conj RHI1 MOK1) (cdu_rdw_core _ _ CORE1 RW)) gh1 SW1)
        as (r3 & gh3 & es3 & E3 & _ & _ & _ & _ & T3 & N3 & _).
      rewrite E3 in E2. injection E2 as _ <-. rewrite T3.
      assert (E5 : GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh1) es3
                   = ZHooksS.gs_tick gh1 + Z.of_nat (GzRunS.gz_ntick es3)).
      { unfold GzRunFacts.gz_tick_end.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq;
          clear - ET AL0 N1 N3 HN2 TK1 HTW; unfold GzReadP.GZREAD_TICKS_S, GzReadPW2.GZREAD_TICKS_W in *; clia. }
      rewrite E5. pose proof (Nat2Z.is_nonneg (GzRunS.gz_ntick es3)) as NN. clear - NN. clia. }
    assert (SWd1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite LY; exact SW1).
    assert (EX2 : exists r' gh', K (rc1, bytes, g1) H0G (ZHooksS.gs0 d1) = Prog.MRet (r', gh')).
    { destruct (HKrun (rc1, bytes, g1) (conj (conj RHI1 MOK1) (cdu_rdw_core _ _ CORE1 RW)) (ZHooksS.gs0 d1) SWd1)
        as (r4 & gh4 & es4 & E4 & _). exists r4, gh4. exact E4. }
    destruct (GzReadLoopInv1bU.rl1_tickb_step (fun hk => LOADM hk g lenl) (fun a hk => K a hk) (ZHooksS.gs0 d)
                (rc1, bytes, g1) gh1 rF ghF d1 (DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S) EF TF E1 LA
                ltac:(rewrite LS, S1; reflexivity) ltac:(rewrite LC, C1; reflexivity) LY LE2 (HKlfr (rc1, bytes, g1)) EX2 MONO)
      as (TKP & TB1).
     
    assert (RH1 : RHND m' d1 LBL1 g1).
    { refine (conj REP1 (conj HEAP1 (conj (conj RHI1b MOK1) (conj (cdu_rdw_core _ _ CORE1 RW)
                (conj _ (conj _ (conj _ _))))))).
      - intros _. rewrite AV1. apply CPY. exact HCOPY.
      - assert (F2g : GzReadF2Keep.rd_f2 g (ZHooksS.gs0 d)) by exact F2a.
        pose proof (GzReadF2Keep.rd_f2_rr g (ZHooksS.gs0 d) g1 gh1 F2g (GzReadF2Keep.load_rr ZHooksD.G0 g lenl _ _ _ E1)
                      (GzReadF2Keep.load_fd ZHooksD.G0 g lenl _ _ _ E1)) as F2g1.
        split; [| split; [exact SWd1|]].
        + unfold GzReadPW2.rd_f2. rewrite LY. exact F2g1.
        + rewrite LE2. exact (GzRdErrno.gz_load_errno ZHooksD.G0 g lenl (ZHooksS.gs0 d) _ gh1 ER E1).
      - intros Hn. exfalso. apply Hn. rewrite HOW1. exact HCOPY.
      - intros Hz. exfalso. rewrite SZ1 in Hz. destruct (HSZ Hz) as (HLk & _). rewrite HCOPY in HLk. discriminate. }
     
    unfold GzReadP.buf_bytes in BYB.
    assert (IK1 : INVK m' st1 d1 LBL1 fc1 g1).
    { apply (H_CALLEE mm st d LBL fc g m' st1 d1 LBL1 fc1 g1
               (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.in_buf bufc lenl a) IKm RHm BAm).
      - intros a [Ha|Ha]; [left; exact Ha| right; unfold GzReadP.in_buf in *; clia].
      - intros a Hb [Hf|Hw]; [exfalso; exact (BA a Hb Hf)|].
        unfold GzReadP.in_buf in Hw.
        destruct (Z_lt_le_dec a (bufc + Z.of_nat (length bytes))) as [La|La].
        + apply (cdu_cells_wview PS m' bufc _ BYB). cbn [cells_size csize]. clia.
        + apply (cdu_cells_wview PS m' (bufc + Z.of_nat (length bytes)) _ TAILC). cbn [cells_size csize].
          rewrite Nat.add_0_r, Z2Nat.id by clia. clia.
      - exact CPm.
      - exact BK.
      - exact LKEEP.
      - intros x e Hx Lx1. destruct (FRESH x e Lx1) as [L0|HB']; [exact L0| clia].
      - exact RH1.
      - exact SELF1.
      - intros b0 Hb0. pose proof (Permutation_in _ PM1 Hb0) as Hk.
        destruct (GzRunFacts.gz_kept_incl es1 (gz_blks g) b0 Hk) as [Ho|Hg]; [left; exact Ho| right].
        exact (GzLiftSeqP.gzl_granted_ge es1 (DState.d_alloc_n d) (gz_blks g) [] EV1 AL0 HT b0 Hg).
      - exact LS.
      - exact LC.
      - rewrite LA, ET. clia.
      - exact TKP.
      - exact MK1. }
     
    assert (MGB : DrvAgree.magree PS (fun a => b <= a < bufc) m m').
    { intros a Ha Hp.
      assert (Hb : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clia).
      apply (RPP a Ha (H_BUFCL m st d LBL fc g IK a Hb)).
      intros [[Hf|[Hw|Hn]]|Hx].
      - exact (BA a Hb Hf).
      - unfold GzReadP.in_buf in Hw. clia.
      - apply (BNSTK a Hb). clia.
      - exact (BNX a Hb Hx). }
    assert (BB1 : rw_cells PS m' b [CB (length acc) (map (Z_to_bv 8) acc)]).
    { unfold GzReadP.buf_bytes in BB. apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MGB BB).
      intros a Ha. cbn [cells_size csize] in Ha. clia. }
    assert (BU1 : GzReadLoopInvU.BUFR b len m' (acc ++ bytes)).
    { split; [| split].
      - unfold GzReadP.buf_bytes. rewrite length_app, map_app.
        apply cdu_cb_merge2. change [CB (length acc) (map (Z_to_bv 8) acc); CB (length bytes) (map (Z_to_bv 8) bytes)]
          with ([CB (length acc) (map (Z_to_bv 8) acc)] ++ [CB (length bytes) (map (Z_to_bv 8) bytes)]).
        apply (GzReadBridgeU.rw_cells_join2 m' b _ _ BB1). cbn [cells_size csize]. rewrite Nat.add_0_r.
        replace (b + Z.of_nat (length acc)) with bufc by (rewrite Ebufc; reflexivity). exact BYB.
      - exists junk'. rewrite length_app, Nat2Z.inj_add.
        replace (b + (Z.of_nat (length acc) + Z.of_nat (length bytes))) with (bufc + Z.of_nat (length bytes)) by clia.
        replace (len - (Z.of_nat (length acc) + Z.of_nat (length bytes))) with (lenl - Z.of_nat (length bytes)) by clia.
        exact TAILC.
      - rewrite length_app, Nat2Z.inj_add. clia. }
    assert (PO1 : GzReadLoopInvU.POSR g1 acc).
    { unfold GzReadLoopInvU.POSR, GzBoundS.gz_lowU in *. rewrite POS1, SKP1, HV1. exact PO. }
    rewrite cdu_ret_17c.
    exact (HCONT rc1 bytes g1 gh1 d1 st1 LBL1 fc1 m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 E1 LA
             ltac:(rewrite LS, S1; reflexivity) ltac:(rewrite LC, C1; reflexivity) LY LE2
             (conj IK1 (conj RH1 (conj BU1 (conj PO1 (H_BAPART m' st1 d1 LBL1 fc1 g1 IK1 RH1))))) HVC TB1).
  Qed.

  

  Theorem copyd_load_okU :
    @GzReadLoopInvU.COPYD_LOAD_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using H_ENTRY H_SPB H_PRL H_BUFCL H_LOADK H_CALLEE H_BAPART H_NSTORE.
    unfold GzReadLoopInvU.COPYD_LOAD_stmt.
    intros Bt K Q n2 j2 own2 R2 HKrun HKlfr HN2 acc g d st LBL fc m ms HK HI Hlen HC HMS HT.
    pose proof H_ENTRY as (P0 & PM8 & P248 & IMG & LOSP & SP63 & (LEN0 & LENM) & B0 & B64 & BNS & BNX & BNT & BCL & BNF
                           & HFU & HD1 & HD2 & HD3 & HD4 & HD5 & BNSTK & HTW & BLTB).
    pose proof HI as (IK & HR & (_ & _ & HBl) & _).
    destruct HR as (_ & _ & (RH & _) & _ & CPY & _).
    pose proof HC as (HV0 & NE & HNL & HSZ2 & HCOPY).
    unfold GzReadM.GZ_RD_LEN_MAX in LENM.
    assert (LL : 0 < len - Z.of_nat (length acc) < 2^31) by clia.
    assert (EMIN : Z.min (len - Z.of_nat (length acc)) 4294967295 = len - Z.of_nat (length acc))
      by (apply Z.min_l; clia).
    rewrite EMIN in HK, HT, HSZ2 |- *.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof RH as (_ & Hhow & _ & _ & _ & Hav & _ & _ & _ & Hef & _).
    pose proof (GzReadFuelSPf.size_bound g RH) as Hsz. unfold GzReadM.GZ_RD_BUF_MAX in Hsz.
    unfold LOOK, COPY, GZIP in Hhow, HNL, HCOPY.
    assert (EF0 : gz_eof g = 0).
    { destruct (Z.eq_dec (gz_eof g) 0) as [E|E]; [exact E|]. exfalso. apply NE. split; [exact E| apply CPY].
      unfold COPY. exact HCOPY. }
     
    destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g IK) as (MI & _ & _ & _).
    destruct (GzReadLen0U.rtu_ncell_inv Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g IK) as (w12 & N12).
    destruct (cdu_head m st d LBL fc g acc HI) as (pa & ma & ia & oa & nxw & rs & fn & pad1 & pad2 & ni & no & ao & zr1
                                                    & zr2 & Hhead0 & _).
    rewrite HV0 in Hhead0.
    pose proof Hhead0 as HHV0. apply GzReadBridgeHeadU.gzh_have in HHV0. rewrite Z.add_0_r in HHV0.
    destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & Ems).
    subst ms.
    eapply implM_evt; [| intros ms1 H1; exact H1].
    apply (GzReadWalkU.gr_64a _ (len - Z.of_nat (length acc))); [clia|].
    apply (GzReadWalkU.gr_70z _ p (bv_unsigned sp + -80) (len - Z.of_nat (length acc)) w12);
      [clia | clia | clia | clia | clia | clia | exact MI | exact HHV0 | exact N12 |].
    intros m' MU WM MI' NC'.
     
    pose proof (GzReadLen0U.rtu_nstore_invr Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f
                  H_ENTRY H_NSTORE m m' st d LBL fc g acc (wz (len - Z.of_nat (length acc))) HI WM MI'
                  ltac:(intros x Hx; apply (GzReadLen0U.rl0_munch1_word m m' _ _ x MU); clia)
                  ltac:(replace (bv_unsigned sp - 68) with (bv_unsigned sp + -80 + 12) by clia; exact NC')) as HI'.
     
    destruct (cdu_head m' st d LBL fc g acc HI') as (pa' & ma' & ia' & oa' & nxw' & rs' & fn' & pad1' & pad2' & ni' & no'
                                                      & ao' & zr1' & zr2' & Hhead & _).
    pose proof Hhead as HEOF. apply GzReadBridgeHeadU.gzh_eof in HEOF.
    pose proof Hhead as HHOW. apply GzReadBridgeHeadU.gzh_how in HHOW.
    pose proof Hhead as HSIZE. apply GzReadBridgeHeadU.gzh_size in HSIZE.
    apply (GzReadWalkU.gr_12c0 _ p); [clia | clia | rewrite <- EF0; exact HEOF |].
    apply (GzReadWalkU.gr_13cd _ p (gz_how g) (gz_size g) (len - Z.of_nat (length acc)));
      [clia | clia | clia | rewrite HCOPY; discriminate | clia | clia | clia | exact HHOW | exact HSIZE |].
    rewrite HCOPY.
    apply (GzReadWalkU.gr_168c _ p (bv_unsigned sp + -80) (b + Z.of_nat (length acc))); [clia | clia |].
    apply Exec.evt_done.
     
    refine (cdu_load_step Bt K Q n2 j2 own2 R2 HKrun HKlfr HN2 acc g d st LBL fc m' t0 t1 t2
              (wz (Z.of_nat (length acc))) a4 a5 a6 a7 t3 t4 t5 t6 F' HI' Hlen HC HT _).
    intros rc1 bytes g1 gh1 d1 st1 LBL1 fc1 m'' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1
      E1 LA LS LC LY LE PG NCELL TB1.
    pose proof PG as (_ & _ & (_ & _ & HBl1) & _).
    rewrite length_app, Nat2Z.inj_add in HBl1.
    eapply implM_evt; [| intros ms1 H1; exact H1].
    apply (GzReadWalkU.gr_17c _ (bv_unsigned sp + -80) (Z.of_nat (length bytes)));
      [clia | clia | clia | replace (bv_unsigned sp + -80 + 12) with (bv_unsigned sp - 68) by clia; exact NCELL |].
    apply Exec.evt_done.
    apply (HK rc1 bytes g1 d1 st1 LBL1 fc1 m'' _ gh1 E1 LA LS LC LY LE PG); [| exact TB1].
    unfold GzReadLoopInvU.PGRPMS. do 15 eexists. reflexivity.
  Qed.
End ReadCopyD.
