(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzBoundS GzRunFacts GzRunS GzReadFuelSPf LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzRocDSU AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeU GzReadLoopInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadCurViewU GzReadLoopInv1bU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadCallKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadCP0 GzReadTurnPf GzReadRunPf GzReadUiPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftDropP.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadSUW RMallocTree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeHeadU GzReadLen0U GzReadWalkU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).

Lemma gzd_run_eq : forall {A} (m m' : GH -> ZIface.SM ZHooksS.zgS A) (d : DS) (st : PState) Q ms,
  m HK0 (ZHooksS.gs0 d) = m' HK0 (ZHooksS.gs0 d) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
Proof.
  intros A m m' d st Q ms E H. unfold ZHooksS.zliftS in *.
  apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
Qed.

Lemma gzd_model : forall (f fuel : nat) (lenl : Z) (acc : list Z) (g : gzst) (hk : GH) gh,
  gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) -> gz_how g <> LOOK ->
  2 * gz_size g <= Z.min lenl 4294967295 -> gz_how g <> COPY ->
  GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk (S fuel) f lenl acc g gh
  = ZIface.sbind (GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser (Z.min lenl 4294967295))
      (fun r => let '(rc, bytes, g1) := r in
                GzReadLoopInvU.PROG f fuel lenl acc (gz_have g1) bytes (rc =? -1) (gz_set_have 0 g1) hk) gh.
Proof.
  intros f fuel lenl acc g hk gh H0 HE HL HS HC.
  assert (B1 : (gz_have g =? 0) = true) by (apply Z.eqb_eq; exact H0).
  assert (B2 : (negb (gz_eof g =? 0) && (gz_avail_in g =? 0)) = false).
  { destruct (Z.eqb_spec (gz_eof g) 0) as [E1|E1]; [reflexivity|].
    destruct (Z.eqb_spec (gz_avail_in g) 0) as [E2|E2]; [exfalso; exact (HE (conj E1 E2))| reflexivity]. }
  assert (B3 : ((gz_how g =? LOOK) || (Z.min lenl 4294967295 <? 2 * gz_size g)) = false).
  { apply orb_false_iff. split; [apply Z.eqb_neq; exact HL | apply Z.ltb_ge; exact HS]. }
  assert (B4 : (gz_how g =? COPY) = false) by (apply Z.eqb_neq; exact HC).
  cbn [GzReadM.gz_read_loop]. rewrite B1, B2, B3, B4. cbn [negb]. reflexivity.
Qed.

Lemma gzd_error_m_pos : forall g e m a, gz_pos (GzStateS.gz_error_m g e m a) = gz_pos g.
Proof.
  intros g e m a. unfold GzStateS.gz_error_m. destruct m; [destruct (e =? GzStateS.Z_MEM_ERROR); [|destruct a]|];
    reflexivity.
Qed.

Section DecompPos.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gzd_error_h_pos : forall g e m gh g' gh', GzErrorS.gz_error_h hk g e m gh = Prog.MRet (g', gh') ->
    gz_pos g' = gz_pos g.
  Proof using Type.
    intros g e m gh g' gh' H. destruct (GzReadFacts.gz_error_h_shape _ hk g e m gh g' gh' H) as (a & ->).
    apply gzd_error_m_pos.
  Qed.

  Lemma gzd_load_pos : forall g len gh r gh', GzReadM.gz_load_m StrError.strerror_m err hk g len gh = Prog.MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof using Type.
    intros g len gh r gh' H. unfold GzReadM.gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H). destruct (e =? _).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
        * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn. rewrite (gzd_error_h_pos _ _ _ _ _ _ E4). reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        cbn. rewrite (gzd_error_h_pos _ _ _ _ _ _ E4). reflexivity.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
  Qed.

  Lemma gzd_avail_pos : forall g gh r gh', GzReadM.gz_avail_m StrError.strerror_m err hk g gh = Prog.MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof using Type.
    intros g gh r gh' H. unfold GzReadM.gz_avail_m in H.
    destruct (negb ((gz_err g =? _) || (gz_err g =? _))); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    pose proof (gzd_load_pos _ _ _ _ _ E1) as K. cbn in K.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
  Qed.

  Lemma gzd_decomp_loop_pos : forall fuel had ret acc g gh r gh',
    GzReadM.gz_decomp_loop StrError.strerror_m err hk fuel had ret acc g gh = Prog.MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof using Type.
    induction fuel as [|f IH]; intros had ret acc g gh r gh' H; cbn [GzReadM.gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H).
    assert (K1 : gz_pos g1 = gz_pos g).
    { destruct (gz_avail_in g =? 0).
      - exact (gzd_avail_pos _ _ _ _ E1).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity. }
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
      destruct (gz_again g1 =? 0); [rewrite (gzd_error_h_pos _ _ _ _ _ _ E2); exact K1|].
      apply GzReadCP0.sret_mret in E2 as (-> & _). exact K1. }
    destruct (gz_strm g1) as [| |z st];
      [apply GzReadCP0.sret_mret in H as (-> & _); exact K1 | apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    apply GzReadCP0.sbind_mret in H as ([[st' zr] hd'] & gh2 & _ & H). cbv zeta in H.
    repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    try (apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & _);
         cbn; rewrite (gzd_error_h_pos _ _ _ _ _ _ E3); cbn; exact K1);
    try (apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K1);
    try (rewrite (IH _ _ _ _ _ _ _ H); cbn; exact K1).
  Qed.

  Lemma gzd_decomp_pos : forall fuel g tgt n gh r gh',
    GzReadM.gz_decomp_m StrError.strerror_m err hk fuel g tgt n gh = Prog.MRet (r, gh') -> gz_pos (snd r) = gz_pos g.
  Proof using Type.
    intros fuel g tgt n gh r gh' H. unfold GzReadM.gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    pose proof (gzd_decomp_loop_pos _ _ _ _ _ _ _ _ E1) as K. cbn in K.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _); cbn;
      destruct tgt; [destruct (gz_out g1) as [[bo oo]|]| |destruct (gz_out g1) as [[bo oo]|]|]; cbn; exact K.
  Qed.

  Lemma gzd_error_h_size : forall g e m gh g' gh', GzErrorS.gz_error_h hk g e m gh = Prog.MRet (g', gh') ->
    gz_size g' = gz_size g.
  Proof using Type.
    intros g e m gh g' gh' H. destruct (GzReadFacts.gz_error_h_shape _ hk g e m gh g' gh' H) as (a & ->).
    unfold GzStateS.gz_error_m. destruct m; [destruct (e =? GzStateS.Z_MEM_ERROR); [|destruct a]|]; reflexivity.
  Qed.

  Lemma gzd_load_size : forall g len gh r gh', GzReadM.gz_load_m StrError.strerror_m err hk g len gh = Prog.MRet (r, gh') ->
    gz_size (snd r) = gz_size g.
  Proof using Type.
    intros g len gh r gh' H. unfold GzReadM.gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H). destruct (e =? _).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
        * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn. rewrite (gzd_error_h_size _ _ _ _ _ _ E4). reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        cbn. rewrite (gzd_error_h_size _ _ _ _ _ _ E4). reflexivity.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
  Qed.

  Lemma gzd_avail_size : forall g gh r gh', GzReadM.gz_avail_m StrError.strerror_m err hk g gh = Prog.MRet (r, gh') ->
    gz_size (snd r) = gz_size g.
  Proof using Type.
    intros g gh r gh' H. unfold GzReadM.gz_avail_m in H.
    destruct (negb ((gz_err g =? _) || (gz_err g =? _))); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    pose proof (gzd_load_size _ _ _ _ _ E1) as K. cbn in K.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
  Qed.

  Lemma gzd_decomp_loop_size : forall fuel had ret acc g gh r gh',
    GzReadM.gz_decomp_loop StrError.strerror_m err hk fuel had ret acc g gh = Prog.MRet (r, gh') ->
    gz_size (snd r) = gz_size g.
  Proof using Type.
    induction fuel as [|f IH]; intros had ret acc g gh r gh' H; cbn [GzReadM.gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H).
    assert (K1 : gz_size g1 = gz_size g).
    { destruct (gz_avail_in g =? 0).
      - exact (gzd_avail_size _ _ _ _ E1).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity. }
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
      destruct (gz_again g1 =? 0); [rewrite (gzd_error_h_size _ _ _ _ _ _ E2); exact K1|].
      apply GzReadCP0.sret_mret in E2 as (-> & _). exact K1. }
    destruct (gz_strm g1) as [| |z st];
      [apply GzReadCP0.sret_mret in H as (-> & _); exact K1 | apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    apply GzReadCP0.sbind_mret in H as ([[st' zr] hd'] & gh2 & _ & H). cbv zeta in H.
    repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    try (apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & _);
         cbn; rewrite (gzd_error_h_size _ _ _ _ _ _ E3); cbn; exact K1);
    try (apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K1);
    try (rewrite (IH _ _ _ _ _ _ _ H); cbn; exact K1).
  Qed.

  Lemma gzd_decomp_size : forall fuel g tgt n gh r gh',
    GzReadM.gz_decomp_m StrError.strerror_m err hk fuel g tgt n gh = Prog.MRet (r, gh') -> gz_size (snd r) = gz_size g.
  Proof using Type.
    intros fuel g tgt n gh r gh' H. unfold GzReadM.gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    pose proof (gzd_decomp_loop_size _ _ _ _ _ _ _ _ E1) as K. cbn in K.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _); cbn;
      destruct tgt; [destruct (gz_out g1) as [[bo oo]|]| |destruct (gz_out g1) as [[bo oo]|]|]; cbn; exact K.
  Qed.

  Lemma gzd_decomp_rc : forall fuel g tgt n gh r gh',
    GzReadM.gz_decomp_m StrError.strerror_m err hk fuel g tgt n gh = Prog.MRet (r, gh') ->
    fst (fst r) = 0 \/ fst (fst r) = -1.
  Proof using Type.
    intros fuel g tgt n gh r gh' H. unfold GzReadM.gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & _ & H).
    destruct (ret =? ZIface.Z_STREAM_END); [apply GzReadCP0.sret_mret in H as (-> & _); left; reflexivity|].
    destruct (ret =? _); apply GzReadCP0.sret_mret in H as (-> & _); [left | right]; reflexivity.
  Qed.
End DecompPos.

Lemma gzd_decomp_user_have : forall (f : nat) g n gh r gh',
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> gz_how g = GZIP -> 0 <= n < 2^32 ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzReadFuel.rd_decomp strerr f HK0 g GzReadM.GzToUser n gh = Prog.MRet (r, gh') ->
  0 <= gz_have (snd r) <= n.
Proof.
  intros f g n gh r gh' RHE RW HG Hn W E.
  assert (D : GzReadRunPf.dinv g).
  { split; [exact RHE|]. split; [exact (GzReadRunPf.size_pos_gzip g (proj1 RHE) HG) | exact RW]. }
  unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m in E.
  apply GzReadCP0.sbind_mret in E as ([[ret bytes] g1] & gh1 & E1 & E).
  destruct (GzReadRunPf.decomp_loop_runL GzReadUiPf.gz_inflate_hm_ui ZHooksD.G0 f n g D ltac:(lia) ltac:(lia) gh W)
    as (a & gh2 & es & EL & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & LB & _)).
  cbv beta in EL. rewrite E1 in EL. injection EL as <- _. cbn [snd fst] in LB.
  destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in E as (-> & _); cbn; lia.
Qed.

Lemma gzd_rep_have0 : forall (m0 m2 m3 : mem) (L : N -> option block) p g nx,
  GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m0 L p (gz_set_have 0 g) ->
  rw_cells PS m2 (p + 8) [C8 (wz nx)] ->
  (forall x : word, ~ (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16) -> m2 x = m0 x) ->
  rw_cells PS m3 p [C4 (Z_to_bv 64 0)] -> Frame.munch [(p, p + 4)] m2 m3 -> Frame.wmono PS m2 m3 ->
  GzStateP.gz_rd g = true ->
  (forall a, GzStateP.gz_blks_fp L (GzStateP.gz_owned g) a -> 0 <= a < 2^64) ->
  GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 L p (gz_set_have 0 g).
Proof.
  intros m0 m2 m3 L p g nx HR HNX HAG HC3 MU WM HRD HOW.
  unfold GzReadP.rep, GzStateP.gzrep in *.
  destruct HR as (pa & ma & ia & oa & nx0 & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                  & HS & HC & L1 & L2 & L3 & L4 & HRG & HGR & HBF & HMD & HAP).
  pose proof (Step.rw_cells_bound _ _ _ _ HC) as (B0 & B1).
  assert (B248 : p + 248 <= 2^64).
  { clear - B1. unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in B1. cbn in B1. lia. }
  assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p <= a < p + 4 \/ p + 8 <= a < p + 16) -> m3 (wa a) = m0 (wa a)).
  { intros a Ha Hn. rewrite <- (HAG (wa a) ltac:(rewrite wa_unsigned by exact Ha; exact Hn)).
    apply MU. rewrite wa_unsigned by exact Ha. cbn [Frame.outside].
    split; [clear - Hn; lia | exact I]. }
  assert (WM0 : Frame.wmono PS m0 m3).
  { intros x Hx. pose proof (bv_unsigned_in_range _ x) as XR. unfold bv_modulus in XR. cbn [Z.of_N] in XR.
    rewrite <- (GzReadFrameHU.grfh_wa_bv x) in Hx |- *.
    destruct (Z_lt_le_dec (bv_unsigned x) p) as [X1|X1].
    { unfold RiscvSemantics.wview in *. rewrite (AG3 _ XR ltac:(clear - X1; lia)). exact Hx. }
    destruct (Z_lt_le_dec (bv_unsigned x) (p + 4)) as [X2|X2].
    { destruct HC3 as (_ & (_ & _ & W)). cbn [cells_size csize Nat.add Z.of_nat] in W.
      specialize (W (bv_unsigned x - p) ltac:(clear - X1 X2; lia)).
      replace (p + (bv_unsigned x - p)) with (bv_unsigned x) in W by ring. exact W. }
    destruct (Z_lt_le_dec (bv_unsigned x) (p + 8)) as [X3|X3].
    { unfold RiscvSemantics.wview in *. rewrite (AG3 _ XR ltac:(clear - X2 X3; lia)). exact Hx. }
    destruct (Z_lt_le_dec (bv_unsigned x) (p + 16)) as [X4|X4].
    { apply WM. destruct HNX as (_ & (_ & _ & W)). cbn [cells_size csize Nat.add Z.of_nat] in W.
      specialize (W (bv_unsigned x - (p + 8)) ltac:(clear - X3 X4; lia)).
      replace (p + 8 + (bv_unsigned x - (p + 8))) with (bv_unsigned x) in W by ring. exact W. }
    unfold RiscvSemantics.wview in *. rewrite (AG3 _ XR ltac:(clear - X4; lia)). exact Hx. }
  exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split; [exact HS|]. split.
  - assert (NL : GzStateP.gz_next_live (gz_set_have 0 g) = false).
    { unfold GzStateP.gz_next_live, GzStateP.gz_rd in *. cbn. rewrite HRD. reflexivity. }
    unfold GzStateP.gz_cells in HC |- *. rewrite NL.
    destruct (GzReadBridgeU.rw_cells_split2 m0 p [_] _ HC) as (_ & HC1).
    destruct (GzReadBridgeU.rw_cells_split2 m0 _ [_] _ HC1) as (C2 & HC2).
    destruct (GzReadBridgeU.rw_cells_split2 m0 _ [_] _ HC2) as (_ & HC4).
    apply (GzReadBridgeU.rw_cells_join2 m3 p [_] _); [exact HC3|].
    apply (GzReadBridgeU.rw_cells_join2 m3 _ [_] _).
    { apply (GzReadFrameHU.grfh_rw_cells_agree PS m0 m3 _ _ C2). intros x Hx.
      cbn [cells_size csize Nat.add GzStateP.c4 GzStateP.c8] in Hx.
      apply AG3; clear - Hx B0 B248; lia. }
    apply (GzReadBridgeU.rw_cells_join2 m3 _ [_] _).
    { match goal with |- rw_cells _ _ ?A _ => replace A with (p + 8) by (cbn; ring) end.
      apply (GzReadFrameHU.grfh_rw_cells_agree PS m2 m3 _ _ HNX). intros x Hx.
      cbn [cells_size csize Nat.add GzStateP.c4 GzStateP.c8] in Hx.
      apply MU. rewrite wa_unsigned by (clear - Hx B0 B248; lia). cbn [Frame.outside].
      split; [clear - Hx; lia | exact I]. }
    match goal with |- rw_cells _ _ ?A _ => replace A with (p + 16) by (cbn; ring) end.
    match type of HC4 with rw_cells _ _ ?A _ => replace A with (p + 16) in HC4 by (cbn; ring) end.
    apply (GzReadFrameHU.grfh_rw_cells_agree PS m0 m3 _ _ HC4). intros x Hx.
    unfold GzStateP.c4, GzStateP.c8 in Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AG3; clear - Hx B0 B248; lia.
  - do 5 (split; [assumption|]). split; [|exact (conj HBF (conj HMD HAP))].
    apply (GzStateP.gzrest_munch PS _ _ m0 m3 L p _ pa ma ia oa GzReadFrameHU.gz_defrepC_heap_frame
             GzReadFrameHU.gz_infrepC_heap_frame HGR HAP WM0).
    intros a Ha Hw. unfold GzStateP.gz_state_w in Hw. apply AG3; [|clear - Hw; lia].
    destruct Ha as [Ha|Ha]; [clear - Ha B0 B248; lia | exact (HOW a Ha)].
Qed.


Lemma rtg_ret_1a4 : ret_pc (wz GzReadWalkU.GR_1a4) = wz GzReadWalkU.GR_1a4.
Proof.
  apply ret_pc_even; [unfold GzReadWalkU.GR_1a4; cbv; split; [discriminate | reflexivity] | reflexivity].
Qed.

 
Lemma rtg_12c : forall (Q : machine_state -> Prop) (p eof ain : Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  0 < p -> p + 248 <= 2^64 -> -2^31 <= eof < 2^31 -> -2^31 <= ain < 2^31 -> ~ (eof <> 0 /\ ain = 0) ->
  rw_cells PS m (p + 88) [C4 (wz eof)] -> rw_cells PS m (p + 144) [C4 (wz ain)] ->
  (forall y11 : word,
     evt PS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                       x25 x26 x27 x28 x29 x30 x31)
                  F (wz GzReadWalkU.GR_13c) fc None m (seg_rom PS))) ->
  evt PS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                    x26 x27 x28 x29 x30 x31)
               F (wz GzReadWalkU.GR_12c) fc None m (seg_rom PS)).
Proof.
  intros Q p eof ain m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
    x26 x27 x28 x29 x30 x31 P0 PB ER AR EA CE CA K.
  destruct (Z.eq_dec eof 0) as [E0|E0].
  - subst eof.
    exact (GzReadWalkU.gr_12c0 Q p m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
             x23 x24 x25 x26 x27 x28 x29 x30 x31 P0 PB CE (K (wz 0))).
  - assert (AN : ain <> 0) by (intros A0; exact (EA (conj E0 A0))).
    exact (GzReadWalkU.gr_12ca Q p eof ain m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 P0 PB ER E0 AR AN CE CA (K (wz ain))).
Qed.

 
Lemma rtg_cur_store : forall (m m' : mem) (p ni ai ti no ao to no' ao' : Z) (pd1 pd2 : list byte),
  rw_cells PS m (p + 136) (RehostTac.zs_head ni ai ti no ao to pd1 pd2) ->
  Frame.munch [(p + 160, p + 168); (p + 168, p + 172)] m m' -> Frame.wmono PS m m' ->
  rw_cells PS m' (p + 160) [C8 (wz no')] -> rw_cells PS m' (p + 168) [C4 (wz ao')] ->
  rw_cells PS m' (p + 136) (RehostTac.zs_head ni ai ti no' ao' to pd1 pd2).
Proof.
  intros m m' p ni ai ti no ao to no' ao' pd1 pd2 H MU WM H1 H2.
  unfold RehostTac.zs_head in *.
  destruct (GzReadBridgeU.rw_cells_split2 m (p + 136) [_; _; _; _] [_; _; _; _] H) as (HA & HB).
  destruct (GzReadBridgeU.rw_cells_split2 m _ [_; _] [_; _] HB) as (_ & HD).
  apply (GzReadBridgeU.rw_cells_join2 m' (p + 136) [_; _; _; _] [_; _; _; _]).
  - apply (Frame.rw_cells_transport _ _ m m' _ _ HA MU WM).
    cbn [Frame.disjoint_from cells_size csize Nat.add Z.of_nat].
    split; [lia | split; [lia | exact I]].
  - apply (GzReadBridgeU.rw_cells_join2 m' _ [_; _] [_; _]).
    + match goal with |- rw_cells _ _ ?A _ => replace A with (p + 160) by (cbn; ring) end.
      apply (GzReadBridgeU.rw_cells_join2 m' (p + 160) [_] [_]); [exact H1|].
      match goal with |- rw_cells _ _ ?A _ => replace A with (p + 168) by (cbn; ring) end. exact H2.
    + match goal with |- rw_cells _ _ ?A _ => replace A with (p + 172) by (cbn; ring) end.
      match type of HD with rw_cells _ _ ?A _ => replace A with (p + 172) in HD by (cbn; ring) end.
      apply (Frame.rw_cells_transport _ _ m m' _ _ HD MU WM).
      cbn [Frame.disjoint_from cells_size csize Nat.add Z.of_nat].
      split; [lia | split; [lia | exact I]].
Qed.

 
Definition rtg_mix (q : Z) (ma mb : mem) : mem :=
  fun x => if ((q <=? bv_unsigned x) && (bv_unsigned x <? q + 4))%bool then ma x else mb x.
Lemma rtg_mix_cases : forall q ma mb (x : word),
  (q <= bv_unsigned x < q + 4 /\ rtg_mix q ma mb x = ma x)
  \/ (~ (q <= bv_unsigned x < q + 4) /\ rtg_mix q ma mb x = mb x).
Proof.
  intros q ma mb x. unfold rtg_mix.
  destruct (Z.leb_spec q (bv_unsigned x)) as [H1|H1]; destruct (Z.ltb_spec (bv_unsigned x) (q + 4)) as [H2|H2];
    cbn [andb]; [left; split; [lia | reflexivity] | right; split; [lia | reflexivity] ..].
Qed.
Lemma rtg_wview_eq : forall (m m' : mem) (x : word), m' x = m x -> wview PS m' x = wview PS m x.
Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Section NCell.
  Context {rc : runConstT}.
   
  Lemma rtg_ncell_kept : forall (LBx : list block) (X : Z -> Prop) (m m' : mem) (spv q lo : Z) (tp : word)
      (cs : list cell),
    USpPres.rpres LBx spv
      (fun a => X a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) m m' ->
    (forall a, X a -> ~ (q <= a < q + Z.of_nat (cells_size cs))) ->
    tp = Z_to_bv 64 GzCallConcU.gzc_RATPU -> ATOP <= lo -> lo <= spv -> spv <= q ->
    rw_cells PS m q cs -> rw_cells PS m' q cs.
  Proof.
    intros LBx X m m' spv q lo tp cs RP HX Etp HAT HLO HSQ FR.
    refine (RMallocTree.rpres_except_rw_cells (fun a => a < q \/ q + Z.of_nat (cells_size cs) <= a) m m' q cs _ FR _).
    - intros a Ha Hn. apply (RP a Ha); [left; clear - Hn HSQ; lia|].
      intros [Hx|Hx]; [exact (HX a Hx ltac:(clear - Hn; lia))|].
      assert (AT : a < ATOP).
      { destruct Hx as [Hx|[Hx|Hx]].
        - apply (GzCallConcU.gzc_tsys_belowU a). left. exact Hx.
        - apply (GzCallConcU.gzc_tsys_belowU a). right. rewrite <- Etp. exact Hx.
        - exact (proj2 (GzCallConcU.gzc_sched_belowU a Hx)). }
      clear - AT Hn HAT HLO HSQ. lia.
    - intros a Ha Hc. clear - Ha Hc. lia.
  Qed.
End NCell.

Section ReadTurnGzip.
  Context {rc : runConstT}.
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation INVK :=
    (@GzReadLoopInvU.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation spk := (wz (bv_unsigned sp + -80)).

  Hypothesis HPRL : forall (ma mb : mem), GzCallConcU.gzc_prelro0U ma ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcU.gzc_prelro0U mb.
  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_DECU : @GzReadLoopInvU.DECU_HYP_U rc.
  Hypothesis H_CALLEE : @GzReadLoopInvU.INV_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_STORE : @GzReadLoopInvU.INV_STORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                         s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_NSTORE : @GzReadLoopInvU.INV_NSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_BAPART : @GzReadLoopInvU.BAPART_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_PGRP : @GzReadLoopInvU.PGRP_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
  Hypothesis H_PROG_LFR : forall fuel lenl acc n bytes er g1,
    GzRunFacts.gz_lfr ZHooksD.G0 (GzReadLoopInvU.PROG f fuel lenl acc n bytes er g1).
  Hypothesis H_PROG_RUN : forall fuel lenl acc n bytes er g1, 0 <= n <= lenl ->
    GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (GzReadLoopInvU.PROG f fuel lenl acc n bytes er g1) (gz_blks g1)
      (fun r kept => GzReadRun.rrelW g1 r kept).
   
  Hypothesis H_BUFCL : forall (m : mem) st d LBL fc g, INVK m st d LBL fc g ->
    forall a, GzReadP.in_buf b len a -> GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) a.
  Hypothesis H_EA1 : forall (strerror_m : Z -> list Z) (f : nat) (G : Type) (hk : ZHooksS.gzhooks G) g tgt n s r s',
    gz_how g <> COPY -> (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0) ->
    @GzReadFuel.rd_decomp strerror_m f G hk g tgt n s = Prog.MRet (r, s') ->
    gz_how (snd r) <> COPY -> gz_eof (snd r) <> 0 -> gz_again (snd r) = 0 \/ gz_avail_in (snd r) = 0.

  

  Lemma gz_read_turn_gzipU :
    @GzReadLoopInvU.TURN_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
      GzReadLoopInvU.C_GZIPD.
  Proof using HPRL H_ENTRY H_DECU H_CALLEE H_STORE H_NSTORE H_BAPART H_PGRP H_PROG_LFR H_PROG_RUN H_BUFCL H_EA1.
    unfold GzReadLoopInvU.TURN_stmt.
    intros fuel HLOOP acc g d st LBL fc m ms HINV HLEN HFUEL HTB HC HMS.
    destruct HC as (HV0 & HEOF & HNL & HSZ & HNC).
    pose proof H_ENTRY as (P0 & PM8 & P248 & IMG & LOSP & SP63 & (LEN0 & LENM) & B0 & B64 & BNS & BNX & BNT & BCL & BNF
                           & HFU & HD1 & HD2 & HD3 & HD4 & HD5 & BNSTK & HTW & BLTB).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof HINV as (HK & HR & HBU & HPO & HBA).
    pose proof HR as (HREP & HHEAP & HRHE & HRDW & HCOPY & HF2S & HEA & HSZL).
    pose proof HRHE as (HRH & HMSG).
    pose proof HBU as (_ & _ & HACC).
    set (lenl := len - Z.of_nat (length acc)) in *.
    assert (Hn0 : Z.min lenl 4294967295 = lenl) by (unfold GzReadM.GZ_RD_LEN_MAX in LENM; lia).
    assert (HLL : 0 < lenl <= GzReadM.GZ_RD_LEN_MAX) by (clear - HLEN LENM HACC; subst lenl; lia).
    assert (HSZ' : 2 * gz_size g <= lenl) by (clear - HSZ Hn0; rewrite Hn0 in HSZ; exact HSZ).
    assert (HG : gz_how g = GZIP).
    { pose proof HRH as (_ & HW & _). destruct HW as [W|[W|W]]; [contradiction | contradiction | exact W]. }
    pose proof HRH as (HMODE & _).
    assert (Hrd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HMODE; apply Z.eqb_refl).
    pose proof HRH as (_ & _ & HSZR & _ & _ & HAV & _ & _ & _ & HEOFR & _ & _ & _ & _ & _ & HSZ2 & _).
    assert (HSZ0 : 0 <= gz_size g).
    { destruct HSZR as [(Z0 & _) | (Z0 & _)]; [rewrite Z0; apply Z.le_refl | apply Z.lt_le_incl; exact Z0]. }
    assert (Hhd : GzStateP.gz_has_def g = false).
    { pose proof HRH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HGS & _).
      destruct (HGS HG) as (z & stz & ES). unfold GzStateP.gz_has_def. rewrite ES. reflexivity. }
    assert (Hnl : GzStateP.gz_next_live g = false) by (unfold GzStateP.gz_next_live; rewrite Hrd, HV0; reflexivity).
    assert (HINB : forall a, GzReadP.in_buf (b + Z.of_nat (length acc)) lenl a -> GzReadP.in_buf b len a).
    { unfold GzReadP.in_buf. intros a Ha. clear - Ha HACC. subst lenl. lia. }

    destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->).
    destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g HK) as (MI0 & _ & _ & _).
    destruct (GzReadLen0U.rtu_ncell_inv Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g HK) as (w12 & N12).
    assert (HHV0 : rw_cells PS m p [C4 (wz 0)]).
    { pose proof HREP as HREPm. unfold GzReadP.rep, GzStateP.gzrep in HREPm.
      destruct HREPm as (pa & ma & ia & oa & nx & sta & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & Hc & L1 & L2 & _).
      destruct (GzReadBridgeU.gz_cells_view m p g pa ma ia oa nx sta jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
        as (HHD & _).
      unfold GzReadBridgeU.rd_head in HHD. rewrite HV0 in HHD.
      apply GzReadBridgeHeadU.gzh_have in HHD. rewrite Z.add_0_r in HHD. exact HHD. }

     
    eapply implM_evt; [| intros ms1 H1; exact H1].
    apply (GzReadWalkU.gr_64a _ lenl); [clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia|].
    apply (GzReadWalkU.gr_70z _ p (bv_unsigned sp + -80) lenl w12);
      [clear - P0; lia | clear - P248 LOSP SPR; lia | clear - P0 P248 LOSP; lia | clear - SPR; lia
      | clear - P248 LOSP; lia | clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia | exact MI0 | exact HHV0
      | exact N12 |].
    intros mn MUn WMn MIn NCn.
    replace (bv_unsigned sp + -80 + 12) with (bv_unsigned sp - 68) in NCn by ring.
    pose proof (GzReadLen0U.rtu_nstore_invr Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f
                  H_ENTRY H_NSTORE m mn st d LBL fc g acc _ HINV WMn MIn
                  ltac:(intros x Hx; apply (GzReadLen0U.rl0_munch1_word m mn _ _ x MUn); clear - Hx; lia) NCn) as HIn.
    clear MI0 N12.
    pose proof HIn as (HKn & HRn & HBUn & _ & HBAn).
    destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                mn st d LBL fc g HKn) as (MIn' & HRHPn & HLRn & HSTKn).
    pose proof HRn as (HREPn & _).
    pose proof HREPn as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HSELF & HCELLS & LP1 & LP2 & LZ1 & LZ2 & HREST).
    destruct (GzReadBridgeU.gz_cells_view mn p g pa ma ia oa nx stx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 LP1 LP2
                HCELLS) as (HHD & HCUR).
    destruct (GzReadCurViewU.zs_cur_to_head mn (p + 136) _ _ _ _ zr1 zr2 LZ1 LZ2 HCUR) as (HZS & HRST).
    set (ti := GzReadCurViewU.w8at zr1 4) in HZS. set (to := GzReadCurViewU.w8at zr2 4) in HZS.
    rewrite Hnl, Hrd in HHD. rewrite Hhd in HZS. cbn [GzStateP.pick negb] in HHD, HZS.
    unfold GzReadBridgeU.rd_head in HHD. rewrite HV0 in HHD.
    pose proof HHD as HEOFC. apply GzReadBridgeHeadU.gzh_eof in HEOFC.
    pose proof HHD as HHOWC. apply GzReadBridgeHeadU.gzh_how in HHOWC.
    pose proof HHD as HSIZC. apply GzReadBridgeHeadU.gzh_size in HSIZC.
    assert (HAIC : rw_cells PS mn (p + 144) [C4 (wz (gz_avail_in g))]).
    { pose proof (GzReadBridgeHeadU.rw_cells_nth _ _ _ 1 _ HZS eq_refl) as R.
      match type of R with rw_cells _ _ ?A _ => replace A with (p + 144) in R by (cbn; clear; lia) end. exact R. }
    assert (HC160 : rw_cells PS mn (p + 160) [C8 (wz no)]).
    { pose proof (GzReadBridgeHeadU.rw_cells_nth _ _ _ 4 _ HZS eq_refl) as R.
      match type of R with rw_cells _ _ ?A _ => replace A with (p + 160) in R by (cbn; clear; lia) end. exact R. }
    assert (HC168 : rw_cells PS mn (p + 168) [C4 (wz ao)]).
    { pose proof (GzReadBridgeHeadU.rw_cells_nth _ _ _ 5 _ HZS eq_refl) as R.
      match type of R with rw_cells _ _ ?A _ => replace A with (p + 168) in R by (cbn; clear; lia) end. exact R. }
    apply (rtg_12c _ p (gz_eof g) (gz_avail_in g));
      [clear - P0; lia | clear - P248 LOSP SPR; lia | clear - HEOFR; destruct HEOFR as [Q|Q]; rewrite Q; lia
      | clear - HAV HSZ LENM HACC Hn0; rewrite Hn0 in HSZ; unfold GzReadM.GZ_RD_LEN_MAX in LENM; subst lenl; lia
      | exact HEOF | exact HEOFC | exact HAIC |].
    intros y11.
    apply (GzReadWalkU.gr_13cd _ p (gz_how g) (gz_size g) lenl);
      [clear - P0; lia | clear - P248 LOSP SPR; lia | rewrite HG; unfold GZIP; lia | rewrite HG; unfold GZIP; lia
      | clear - HSZ0 HSZ' LENM HACC; unfold GzReadM.GZ_RD_LEN_MAX in LENM; subst lenl; lia
      | clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia | exact HSZ' | exact HHOWC | exact HSIZC |].
    apply (GzReadWalkU.gr_168d _ (gz_how g)); [rewrite HG; unfold GZIP; lia | rewrite HG; unfold GZIP; lia |].
    apply (GzReadWalkU.gr_194 _ p (b + Z.of_nat (length acc)) lenl (wz no) (wz ao));
      [clear - P0; lia | clear - P248 LOSP SPR; lia | clear - B0 B64 HACC; lia
      | clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia | exact MIn' | exact HC160 | exact HC168 |].
    intros mc MUc WMc MIc HC160c HC168c.
    apply Exec.evt_done.

     
    assert (HMU : forall a, 0 <= a < 2^64 -> (a < p + 160 \/ p + 172 <= a) -> mc (wa a) = mn (wa a)).
    { intros a Ha Hn. apply MUc. rewrite wa_unsigned by exact Ha. cbn [Frame.outside].
      split; [clear - Hn; lia | split; [clear - Hn; lia | exact I]]. }
    assert (KeepC : forall A cs, rw_cells PS mn A cs -> A + Z.of_nat (cells_size cs) <= p + 160 -> rw_cells PS mc A cs).
    { intros A cs Hc Hd. apply (Frame.rw_cells_transport _ _ mn mc A cs Hc MUc WMc). cbn [Frame.disjoint_from].
      split; [clear - Hd; lia | split; [clear - Hd; lia | exact I]]. }
    assert (HTK : DState.d_alloc_n d + GzReadSUW.GZDECOMP_TICKS_WU < 2^31).
    { apply (GzReadLoopInv1bU.rl1_inv_tick Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
               mn st d LBL fc g _ HKn HTW).
      unfold GzReadSUW.GZDECOMP_TICKS_WU, GzReadPW2.GZFETCH_TICKS_W. lia. }
    assert (HDE : 0 <= GzRocDSU.GZDECOMP_DEPTH_U) by (vm_compute; discriminate).
    assert (HRA : bv_unsigned (wz GzReadWalkU.GR_1a4) mod 2 = 0) by (vm_compute; reflexivity).
    pose proof (GzReadLoopInv1bU.rl1_inv_pre Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                  mn st d LBL fc g GzRocDSU.GZDECOMP_DEPTH_U GzReadSUW.GZDECOMP_TICKS_WU (wz GzReadWalkU.GR_1a4)
                  HKn HDE HD2 ltac:(vm_compute; discriminate) HTK HRA) as HCPn.
    assert (HAT : ATOP <= lo).
    { pose proof HCPn as [DP _]. destruct DP as (_ & _ & _ & _ & _ & _ & _ & _ & HAT & _). exact HAT. }
    destruct HREST as (HRG & HGR & HBF & HMD & HAP).
    assert (HAG : forall a, (p <= a < p + 248) \/
                    GzStateP.gz_blks_fp (Lof d LBL) (GzStateP.gz_owned g) a ->
                    ~ GzStateP.gz_state_w p a -> mc (wa a) = mn (wa a)).
    { intros a Ha Hw. unfold GzStateP.gz_state_w in Hw.
      assert (Hr : 0 <= a < 2^64).
      { destruct Ha as [Ha|Ha]; [clear - Ha P0 P248 LOSP SPR; lia|].
        destruct Ha as (bb & k & _ & Ek & Ha).
        destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) mn k HRHPn
                    ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek))) as (K0 & K1 & K2).
        clear - Ha K0 K1 K2 HAT LOSP SPR. lia. }
      apply HMU; [exact Hr | clear - Hw; lia]. }
    pose proof (KeepC p _ HHD ltac:(unfold RehostTac.gz_head; cbn [cells_size csize]; clear; lia)) as HHDc.
    pose proof (rtg_cur_store mn mc p _ _ _ _ _ _ _ _ _ _ HZS MUc WMc HC160c HC168c) as HZSc.
    assert (HRSTc : rw_cells PS mc (p + 136 + 48) [CB 64 (skipn 12 zr2)]).
    { apply (GzReadFrameHU.grfh_rw_cells_agree PS mn mc _ _ HRST). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply HMU; [clear - Hx P0 P248 LOSP SPR; lia | right; clear - Hx; lia]. }
    assert (L4a : length (firstn 4 zr1) = 4%nat) by (clear - LZ1; apply firstn_length_le; lia).
    assert (L4b : length (firstn 4 zr2) = 4%nat) by (clear - LZ2; apply firstn_length_le; lia).
    assert (L64 : length (skipn 12 zr2) = 64%nat) by (clear - LZ2; rewrite length_skipn; lia).
    pose proof (GzReadCurViewU.zs_head_to_cur mc (p + 136) _ _ ti _ _ to _ _ _ L4a L4b L64 HZSc HRSTc) as HZC'.
    assert (E1z : firstn 4 zr1 ++ le8 (Z_to_bv 64 ti) = zr1).
    { unfold ti. rewrite GzReadCurViewU.w8at_le8 by (clear - LZ1; lia). symmetry. apply GzReadCurViewU.cut_4_8e.
      exact LZ1. }
    assert (E2z : firstn 4 zr2 ++ le8 (Z_to_bv 64 to) ++ skipn 12 zr2 = zr2).
    { unfold to. rewrite GzReadCurViewU.w8at_le8 by (clear - LZ2; lia). symmetry. apply GzReadCurViewU.cut_4_8.
      clear - LZ2; lia. }
    rewrite E1z, E2z in HZC'.
    assert (HREPc : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC mc (Lof d LBL) p g).
    { unfold GzReadP.rep, GzStateP.gzrep.
      exists pa, ma, ia, oa, nx, stx, jk, hw, ef, rs, fn, ni, (b + Z.of_nat (length acc)), lenl, pad1, pad2, zr1, zr2.
      split; [exact HSELF|]. split.
      - unfold GzStateP.gz_cells. rewrite Hnl, Hrd, Hhd, HV0. cbn [GzStateP.pick negb].
        exact (GzReadBridgeU.gz_cells_unview mc p 0 nx (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa
                 (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g) (gz_strategy g) rs
                 (gz_skip g) (gz_err g) ma (gz_junk g) (gz_again g) fn pad1 pad2 _ LP1 LP2 HHDc HZC').
      - do 5 (split; [assumption|]). split; [|exact (conj HBF (conj HMD HAP))].
        exact (GzStateP.gzrest_munch PS _ _ mn mc _ p g pa ma ia oa GzReadFrameHU.gz_defrepC_heap_frame
                 GzReadFrameHU.gz_infrepC_heap_frame HGR HAP WMc HAG). }
    assert (HSPK : bv_unsigned spk = bv_unsigned sp + -80) by (apply unsigned_lit; clear - P0 P248 LOSP SPR; lia).
    assert (HSTKc : stk PS mc lo (bv_unsigned sp + -80)).
    { rewrite <- HSPK. exact (GzReadFrameHU.grfh_stk_wmono mn mc lo _ HSTKn WMc). }
    pose proof (H_STORE mn mc st d LBL fc g g HKn HRn WMc MIc HSTKc
                  ltac:(intros x Hx; apply MUc; cbn [Frame.outside];
                        split; [clear - Hx; lia | split; [clear - Hx; lia | exact I]])
                  eq_refl eq_refl) as HKc.
    pose proof (GzReadLoopInv1bU.rl1_inv_pre Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                  mc st d LBL fc g GzRocDSU.GZDECOMP_DEPTH_U GzReadSUW.GZDECOMP_TICKS_WU (wz GzReadWalkU.GR_1a4)
                  HKc HDE HD2 ltac:(vm_compute; discriminate) HTK HRA) as HCPc.

     
    assert (RUN : GzRunFacts.gz_runL 2 2 ZHooksD.G0
                    (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser lenl) (gz_blks g) (GzReadRun.rrelUW g)).
    { apply GzReadRunPd.gz_decomp_user_runW;
        [exact (proj1 HLL) | clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia
        | split; [split; [exact HRH | exact HV0] | exact HMSG] | exact HRDW | exact HG]. }
    destruct (RUN (ZHooksS.gs0 d) (proj1 (proj2 HF2S)))
      as (r0 & gh' & es & EM & ELOG & ESCH & ECFG & EOK & ETK & ENT & EREQ & EPK & EWF & ER).
    assert (AN0 : 0 <= DState.d_alloc_n d).
    { pose proof HCPc as [_ XP]. destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & _). exact AN0. }
    assert (HND : List.NoDup (map fst (DState.d_blocks d))).
    { pose proof HCPc as [DP _]. destruct DP as (_ & _ & ND & _). exact ND. }
    assert (HNT2 : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31)
      by (clear - HTK ENT; unfold GzReadSUW.GZDECOMP_TICKS_WU in HTK; lia).
    assert (HEV : GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh'))).
    { rewrite ELOG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. exact EOK. }
    assert (HNT : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31).
    { rewrite ELOG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. exact HNT2. }
    assert (HIDS : forall y, In y (DState.d_blocks d) -> Z.of_N (fst y) < DState.d_alloc_n d).
    { pose proof HCPc as [_ XP]. destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS & _)).
      intros y Hy. exact (proj1 (Forall_forall _ _) IDS y Hy). }
    set (M2 := fun (r : Z * list Z * gzst) (hk : GH) => let '(rr, bytes, g1) := r in
                 GzReadLoopInvU.PROG f fuel lenl acc (gz_have g1) bytes (rr =? -1) (gz_set_have 0 g1) hk).
    apply (gzd_run_eq _ (fun hk => ZIface.sbind (GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser lenl)
                                     (fun a => M2 a hk))).
    { rewrite (gzd_model f fuel lenl acc g HK0 (ZHooksS.gs0 d) HV0 HEOF HNL HSZ HNC), Hn0. reflexivity. }
    assert (RUN' : GzRunFacts.gz_runL 2 2 ZHooksD.G0
                     (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser lenl) (gz_blks g)
                     (fun a kept => GzReadRun.rrelUW g a kept /\ 0 <= gz_have (snd a) <= lenl)).
    { intros gh W. destruct (RUN gh W) as (a & gh2 & es2 & E & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
      exists a, gh2, es2. do 10 (split; [assumption|]). split; [exact R10|].
      exact (gzd_decomp_user_have f g lenl gh a gh2 HRHE HRDW HG
               ltac:(clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia) W E). }
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free PS _ _ ZHooksD.G0
              (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser lenl) M2 d 2 2 8 8 (gz_blks g)
              (fun a kept => GzReadRun.rrelUW g a kept /\ 0 <= gz_have (snd a) <= lenl)
              (fun a => gz_blks (gz_set_have 0 (snd a)))
              (fun a r kept => GzReadRun.rrelW (gz_set_have 0 (snd a)) r kept) st).
    - exact (proj1 (proj2 HF2S)).
    - exact RUN'.
    - intros [[rr bytes] g1] kept ((HI & HW1) & HB1). cbn [snd] in HW1, HB1 |- *. unfold M2. cbv beta iota.
      apply H_PROG_RUN; [exact HB1 | exact (proj1 HI) | exact HW1].
    - intros [[rr bytes] g1]. unfold M2. cbv beta iota. apply H_PROG_LFR.
    -  
      pose proof (H_DECU p g (wz (gz_how g)) (wz lenl) (b + Z.of_nat (length acc)) lenl (proj1 HLL)
                    ltac:(clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia)
                    ltac:(clear - HLL; lia) f HFU) as HD.
      unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HD.
      eapply GzLiftSeqP.gzl_implM_leaves.
      2: exact (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 _ d r0 gh' (gz_blks g) EM HEV AN0 HNT HND
                  HIDS).
      eapply GzLiftSeqP.gzl_implM_leaves.
      2: exact (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 _ d r0 gh' (gz_blks g) EM HEV AN0 HNT HND).
      eapply GzLiftSeqP.gzl_implM_leaves.
      2: exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d r0 gh' EM).
      eapply (HD d st LB LBL mc (wz GzReadWalkU.GR_1a4) spk gp tp t0 t1 t2
                (wz p) (wz (Z.of_nat (length acc))) (wz p) (wz (gz_how g)) (wz lenl) (wz (2 * gz_size g)) a4 a5 a6 a7
                (wz lenl) (wz (b + Z.of_nat (length acc))) (wz (-1)) (wz 4294967295) (wz 1) s7 s8 s9 s10 s11
                t3 t4 t5 t6 F' fc lo B); clear HD.
      + split; [apply unsigned_lit; clear - P0 P248 LOSP SPR; lia | split; reflexivity].
      + exact HCPc.
      + exact HREPc.
      + exact HHEAP.
      + pose proof HRDW as (W1 & W2 & W3).
        exact (conj (conj P0 PM8) (conj (conj HRH HV0) (conj HG (conj W2 (conj W3 (conj HMSG W1)))))).
      + exact HF2S.
      + split; [clear - B0 HACC; lia|].
        split; [destruct HCPc as [_ (Etp & _)]; rewrite Etp; vm_compute; reflexivity|].
        split; [exact HC160c|]. split; [exact HC168c|]. split; [split|].
        * destruct HBUn as (_ & (junk & HJ) & _). exists junk.
          apply (GzReadFrameHU.grfh_rw_cells_agree PS mn mc _ _ HJ). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
          assert (Hb : GzReadP.in_buf b len x) by (apply HINB; unfold GzReadP.in_buf; clear - Hx HLL; lia).
          pose proof (BNS x Hb) as Hp. unfold GzReadP.in_buf in Hb.
          apply HMU; [clear - Hb B0 B64; lia | clear - Hp; lia].
        * intros a Ha. split; [exact (HBAn a (HINB a Ha)) | exact (BNX a (HINB a Ha))].
        * split.
          -- intros a Ha. exact (BNT a (HINB a Ha)).
          -- intros mx my P1 Hag. apply (HPRL mx my P1). intros x Hx. apply Hag. intros Hx'. exact (Hx (HINB _ Hx')).
      + intros a Ha. pose proof (HINB a Ha) as Hb. pose proof (BNSTK a Hb) as Hs.
        destruct (GzReadCallKitU.zcpre_memU _ _ _ _ _ _ _ _ _ _ _ _ _ HCPc) as (_ & _ & Hlo).
        rewrite HSPK in Hlo |- *. split.
        * unfold GzReadP.in_buf in Hb. clear - Hs Hlo Hb. lia.
        * exact (BLTB a Hb).
      + intros a Ha. exact (H_BUFCL mc st d LBL fc g HKc a (HINB a Ha)).
    -  
      intros [[rr bytes] g1] d1 st1 ms2 (((Hpost & Ea0 & ESCH1 & ECFG1 & ETK1 & ESYS1 & EERR1) & HFR) & HDROP).
      cbn [fst snd] in Ea0, ESCH1, ECFG1, ETK1, ESYS1, EERR1, HFR, HDROP. cbv beta iota in Hpost.
      destruct Hpost as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F2 & fc1 & m2
                         & LBL1 & -> & HCPOST & HLK & HIH & HF2S1 & HRHN & HRHI & HWQ & HUI & HHV & HBB & HCPY & HMK
                         & HMSG1 & HRDWB & HDUW).
      subst r0. cbn [fst snd] in HIH, HF2S1 |- *.

      destruct HFUEL as (HFJ & HRP).
      pose proof HFJ as (_ & _ & _ & HCP0 & QB).
      assert (DI : GzReadTurnPf.RP.dinv g) by exact (GzReadTurnPf.dinv_entry g HRH HMSG HRDW HG).
      assert (W0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact (proj1 (proj2 HF2S)).
      pose proof (GzReadFuelSPf.qm_nonneg g (ZHooksS.gs0 d) HRH) as Q0.
      set (N1 := S (Z.to_nat (GzReadFuelSPf.dm g (ZHooksS.gs0 d) lenl []))).
      assert (DM0 : GzReadFuelSPf.dm g (ZHooksS.gs0 d) lenl [] < Z.of_nat N1).
      { unfold N1, GzReadFuelSPf.dm. cbn [length Z.of_nat]. clear - Q0 HLL. lia. }
      assert (N1F : (N1 <= GzReadM.GZ_RD_FUEL)%nat).
      { apply (proj2 (Nat2Z.inj_le N1 GzReadM.GZ_RD_FUEL)). pose proof GzReadFuelSPf.GZ_RD_FUEL_Z as G1.
        clear - G1 QB Q0 HLL. unfold N1, GzReadFuelSPf.dm in *. cbn [length Z.of_nat] in *.
        unfold GzReadFuelSPf.QMAX, GzReadM.GZ_RD_FILE_MAX, GzReadM.GZ_RD_BUF_MAX, GzReadM.GZ_RD_LEN_MAX in *. lia. }
      assert (HN32 : 0 < lenl < 2^32) by (clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia).
      pose proof EM as EM0.
      unfold GzReadFuel.rd_decomp in EM. cbv beta in EM.
      rewrite (GzReadFuelSPf.dm_stable ZHooksD.G0 N1 f g (ZHooksS.gs0 d) GzReadM.GzToUser lenl DI W0
                 ltac:(clear - HN32; lia) DM0 (Nat.le_trans _ _ _ N1F HFU)) in EM.
      destruct (GzReadFuelSPf.duser_exit ZHooksD.G0 N1 g (ZHooksS.gs0 d) lenl ((rr, bytes), g1) gh' DI W0 HN32 DM0 EM)
        as (DQ & DF & DL & DH & DX).
      cbn [fst snd] in DQ, DF, DL, DH, DX.

      destruct HRHN as (m0 & HR0 & HHC & HNX & HAG0).
      pose proof HCPOST as ((MI2 & _ & _ & RH2 & LR1 & RP & _) & _).
       
      assert (N2 : exists w, rw_cells PS m2 (bv_unsigned sp - 68) [C4 w]).
      { destruct (GzReadLen0U.rtu_ncell_inv Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                    mc st d LBL fc g HKc) as (wc & Nc).
        replace (bv_unsigned sp + -80 + 12) with (bv_unsigned sp - 68) in Nc by ring.
        exists wc. pose proof HCPc as [_ (Etp & _)].
        apply (rtg_ncell_kept (LB ++ LBL) _ mc m2 (bv_unsigned spk) (bv_unsigned sp - 68) lo tp [C4 wc] RP);
          [| exact Etp | exact HAT | rewrite HSPK; clear - LOSP; lia | rewrite HSPK; clear; lia | exact Nc].
        intros a [Ha|Ha]; cbn [cells_size csize Nat.add Z.of_nat].
        - destruct Ha as [Ha | (b1 & k1 & _ & _ & Hk1 & Ha)]; [clear - Ha P248 LOSP; lia|].
          destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) mn k1 HRHPn
                      ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hk1))) as (K0 & K1 & K2).
          clear - Ha K0 K1 K2 HAT LOSP. lia.
        - pose proof (BNSTK a (HINB a Ha)) as Hs. clear - Hs LOSP. lia. }
      destruct N2 as (w2 & N2).
      rewrite rtg_ret_1a4.
       
      eapply implM_evt; [| intros ms1 H1; exact H1].
      apply (GzReadWalkU.gr_1a4 _ p (bv_unsigned sp + -80) (Z.of_nat (length bytes)) w2);
        [clear - P0; lia | clear - P248 LOSP SPR; lia | clear - P0 P248 LOSP; lia | clear - SPR; lia
        | clear - P248 LOSP; lia | clear - DL HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia | exact MI2 | exact HHC
        | replace (bv_unsigned sp + -80 + 12) with (bv_unsigned sp - 68) by ring; exact N2 |].
      intros m3 MU3 WM3 MI3 HHC3 HN3.
      replace (bv_unsigned sp + -80 + 12) with (bv_unsigned sp - 68) in HN3 by ring.
      apply Exec.evt_done.

      unfold M2. cbv beta iota. rewrite HHV.
      destruct ER as ((RHE1 & PERM1 & SELF1) & RW1). cbn [snd] in RHE1, PERM1, SELF1, RW1.

      destruct HTB as (rF & ghF & ELF & TBF). cbv beta in ELF.
      rewrite (gzd_model f fuel lenl acc g HK0 (ZHooksS.gs0 d) HV0 HEOF HNL HSZ HNC), Hn0 in ELF.
      assert (HTE0 : ZHooksS.gs_tick gh' = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite ETK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; [exact AN0 | clear - HNT2; lia]. }
      assert (RUN2 : GzRunFacts.gz_runL 8 8 ZHooksD.G0 (M2 (rr, bytes, g1)) (gz_blks (gz_set_have 0 g1))
                       (fun r kept => GzReadRun.rrelW (gz_set_have 0 g1) r kept)).
      { unfold M2. cbv beta iota. apply H_PROG_RUN; [rewrite HHV; split; [apply Zle_0_nat | exact DL]
                                                     | exact RHE1 | exact RW1]. }
      destruct (RUN2 (ZHooksS.gs0 d1) (proj1 (proj2 HF2S1))) as (rA & ghA & esA & EA & _).
      assert (MONO : forall r2 gh2, M2 (rr, bytes, g1) HK0 gh' = Prog.MRet (r2, gh2) ->
                       ZHooksS.gs_tick gh' <= ZHooksS.gs_tick gh2).
      { intros r2 gh2 EK2.
        destruct (RUN2 gh' EWF) as (rB & ghB & esB & EB & _ & _ & _ & _ & ETB & ENB & _).
        rewrite EK2 in EB. injection EB as _ EK4. rewrite EK4, ETB.
        replace (GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh') esB)
          with (ZHooksS.gs_tick gh' + Z.of_nat (GzRunS.gz_ntick esB)).
        - pose proof (Zle_0_nat (GzRunS.gz_ntick esB)) as Z0. clear - Z0. lia.
        - symmetry. unfold GzRunFacts.gz_tick_end.
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; rewrite HTE0; [clear - AN0; lia | clear - HNT2 ENB; lia]. }
      assert (ESCHX : DState.d_sched32 d1 = ZHooksS.gs_sched32 gh') by (rewrite ESCH1, ESCH; reflexivity).
      assert (ECFGX : DState.d_cfg d1 = ZHooksS.gs_cfg gh') by (rewrite ECFG1, ECFG; reflexivity).
      assert (LFR2 : GzRunFacts.gz_lfr ZHooksD.G0 (M2 (rr, bytes, g1))) by (unfold M2; cbv beta iota; apply H_PROG_LFR).
      destruct (GzReadLoopInv1bU.rl1_tickb_step (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser lenl) M2
                  (ZHooksS.gs0 d) (rr, bytes, g1) gh' rF ghF d1 _ ELF TBF EM0 ETK1 ESCHX ECFGX ESYS1 EERR1 LFR2
                  (ex_intro _ rA (ex_intro _ ghA EA)) MONO) as (HTICK1 & HTB1).
      apply (H_PGRP fuel HLOOP acc bytes rr (gz_set_have 0 g1) d1 st1 LBL1 fc1 m3).
      + assert (HPOS1 : gz_pos g1 = gz_pos g) by exact (gzd_decomp_pos _ _ _ _ _ _ _ _ EM).
        assert (HSKP1 : gz_skip g1 = gz_skip g) by exact (GzReadFuelSPf.gz_decomp_skip _ _ _ _ _ _ _ _ EM).
        assert (HSZ1 : gz_size g1 = gz_size g) by exact (gzd_decomp_size _ _ _ _ _ _ _ _ EM).
        assert (NC0 : gz_how g <> COPY) by (rewrite HG; clear; unfold GZIP, COPY; discriminate).
        assert (HSZG : gz_size g <> 0).
        { intros Z0. destruct (HSZL Z0) as (LK0 & _). rewrite HG in LK0. clear - LK0. unfold GZIP, LOOK in LK0.
          discriminate. }
        assert (HMD1 : gz_mode g1 = GZ_READ) by (pose proof HRHI as (MD & _); exact MD).
        assert (Hrd1 : GzStateP.gz_rd g1 = true) by (unfold GzStateP.gz_rd; rewrite HMD1; apply Z.eqb_refl).
        assert (HOWN : forall a, GzStateP.gz_blks_fp (Lof d1 LBL1) (GzStateP.gz_owned g1) a -> 0 <= a < 2^64).
        { intros a (bb & k & _ & Ek & Ha).
          destruct (GzCallConcU.gzc_rheap_belowU st1 (LB ++ LBL1) m2 k RH2
                      ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek))) as (K0 & K1 & K2).
          clear - Ha K0 K1 K2 HAT LOSP SPR. lia. }
        assert (HEA1 : gz_how (gz_set_have 0 g1) <> COPY -> gz_eof (gz_set_have 0 g1) <> 0 ->
                       gz_again (gz_set_have 0 g1) = 0 \/ gz_avail_in (gz_set_have 0 g1) = 0)
          by exact (H_EA1 strerr f _ HK0 g GzReadM.GzToUser lenl (ZHooksS.gs0 d) ((rr, bytes), g1) gh' NC0 HEA EM0).
        assert (DRAFT_DUWR : exists junk, rw_cells PS m2 (b + Z.of_nat (length acc)) [CB (Z.to_nat lenl) junk])
          by exact HDUW.

         
        assert (MU3Z : forall x : word, ~ (p <= bv_unsigned x < p + 4) ->
                         ~ (bv_unsigned sp - 68 <= bv_unsigned x < bv_unsigned sp - 68 + 4) -> m3 x = m2 x).
        { intros x H1 H2. apply MU3. cbn [Frame.outside].
          split; [clear - H1; lia | split; [clear - H2; lia | exact I]]. }
        set (mm := rtg_mix (bv_unsigned sp - 68) m2 m3).
        assert (MUmm : Frame.munch [(p, p + 4)] m2 mm).
        { intros x Hx. cbn [Frame.outside] in Hx. destruct Hx as [Hx _]. unfold mm.
          destruct (rtg_mix_cases (bv_unsigned sp - 68) m2 m3 x) as [(X & E)|(X & E)]; rewrite E;
            [reflexivity | apply MU3Z; [clear - Hx; lia | exact X]]. }
        assert (WMmm : Frame.wmono PS m2 mm).
        { intros x Hx. unfold mm.
          destruct (rtg_mix_cases (bv_unsigned sp - 68) m2 m3 x) as [(X & E)|(X & E)];
            rewrite (rtg_wview_eq _ _ x E); [exact Hx | exact (WM3 x Hx)]. }
        assert (MImm : mem_inv PS mm).
        { intros x v Hv. unfold mm in Hv.
          destruct (rtg_mix_cases (bv_unsigned sp - 68) m2 m3 x) as [(X & E)|(X & E)]; rewrite E in Hv;
            [exact (MI2 x v Hv) | exact (MI3 x v Hv)]. }
        assert (WMm3 : Frame.wmono PS mm m3).
        { intros x Hx. unfold mm in Hx.
          destruct (rtg_mix_cases (bv_unsigned sp - 68) m2 m3 x) as [(X & E)|(X & E)];
            rewrite (rtg_wview_eq _ _ x E) in Hx; [exact (WM3 x Hx) | exact Hx]. }
        assert (AGm3 : forall x : word, ~ (bv_unsigned sp - 68 <= bv_unsigned x < bv_unsigned sp - 64) -> m3 x = mm x).
        { intros x Hx. unfold mm.
          destruct (rtg_mix_cases (bv_unsigned sp - 68) m2 m3 x) as [(X & E)|(X & E)];
            [exfalso; clear - Hx X; lia | rewrite E; reflexivity]. }
        assert (HHCmm : rw_cells PS mm p [C4 (Z_to_bv 64 0)]).
        { apply (GzReadFrameHU.grfh_rw_cells_agree PS m3 mm _ _ HHC3). intros x Hx.
          cbn [cells_size csize Nat.add Z.of_nat] in Hx. unfold mm.
          destruct (rtg_mix_cases (bv_unsigned sp - 68) m2 m3 (wa x)) as [(X & E)|(X & E)]; [exfalso | exact E].
          rewrite wa_unsigned in X by (clear - Hx P0 P248 LOSP SPR; lia). clear - Hx X P248 LOSP. lia. }
        assert (HREPmm : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC mm (Lof d1 LBL1) p (gz_set_have 0 g1))
          by exact (gzd_rep_have0 m0 m2 mm _ p g1 (b + Z.of_nat (length acc)) HR0 HNX HAG0 HHCmm MUmm WMmm Hrd1 HOWN).
        assert (HRNDmm : GzReadLoopInvU.RHND LB p mm d1 LBL1 (gz_set_have 0 g1)).
        { split; [exact HREPmm|]. split; [exact HIH|]. split; [exact RHE1|]. split; [exact RW1|].
          split; [exact HCPY|]. split; [exact HF2S1|]. split; [exact HEA1|].
          intros Z1. exfalso. apply HSZG. rewrite <- HSZ1. exact Z1. }
        assert (HWIN : forall a, GzReadP.in_buf b len a ->
                         (gzfp (Lof d LBL) p g a \/ GzReadP.in_buf (b + Z.of_nat (length acc)) lenl a) ->
                         RiscvSemantics.wview PS mm (wa a) <> None).
        { intros a Hb [Hx|Hx]; [exfalso; exact (HBA a Hb Hx)|].
          destruct DRAFT_DUWR as (junk & (_ & (_ & _ & W))). apply WMmm.
          unfold GzReadP.in_buf in Hx. cbn [cells_size csize Nat.add] in W.
          specialize (W (a - (b + Z.of_nat (length acc))) ltac:(clear - Hx HLL; lia)).
          replace (b + Z.of_nat (length acc) + (a - (b + Z.of_nat (length acc)))) with a in W by ring. exact W. }
        assert (HKmm : INVK mm st1 d1 LBL1 fc1 (gz_set_have 0 g1)).
        { apply (H_CALLEE mc st d LBL fc g mm st1 d1 LBL1 fc1 (gz_set_have 0 g1)
                   (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.in_buf (b + Z.of_nat (length acc)) lenl a)).
          - exact HKc.
          - exact (conj HREPc (conj HHEAP (conj HRHE (conj HRDW (conj HCOPY (conj HF2S (conj HEA HSZL))))))).
          - exact HBA.
          - intros a [Ha|Ha]; [left; exact Ha | right; exact (HINB a Ha)].
          - exact HWIN.
          - eapply GzReadCallKitU.cpost_storesU; [exact HCPc | exact HDE | exact HCPOST | | exact WMmm | exact MImm].
            intros x Hx. destruct (Z_lt_le_dec (bv_unsigned x) p) as [X1|X1];
              [apply MUmm; cbn [Frame.outside]; split; [clear - X1; lia | exact I]|].
            destruct (Z_lt_le_dec (bv_unsigned x) (p + 4)) as [X2|X2];
              [|apply MUmm; cbn [Frame.outside]; split; [clear - X2; lia | exact I]].
            exfalso. apply Hx. split; [left; left; clear - X1 X2; lia|].
            pose proof HR0 as (pa0 & ma0 & ia0 & oa0 & nx0 & st0' & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & pd10
                               & pd20 & zr10 & zr20 & HS0 & _).
            destruct HS0 as (k & Ek & Eka & Hks). exists k.
            split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek) | clear - X1 X2 Eka Hks; lia].
          - assert (HNDID : List.NoDup (map blk_id LBL)).
            { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HRHPn) as ND. rewrite map_app in ND.
              exact (NoDup_app_remove_l _ _ ND). }
            apply (GzReadLoopInv1bU.rl1_bkeep_of_dropped d d1 LBL p g HLRn HNDID).
            intros x e Hl. destruct (HDROP x e Hl) as [Hk|Hin]; [left; exact Hk|].
            destruct (N.eq_dec x (gz_self g)) as [Ex|Nx]; [|right; split; [exact Hin | exact Nx]].
            left. subst x.
            assert (HS1 : In (gz_self g1) (gz_blks g1)) by (cbn [gz_blks app]; left; reflexivity).
            pose proof HIH as (_ & HIH2 & _). destruct (HIH2 _ HS1) as (k & Ek & _).
            destruct (GzReadLoopInv1bU.rl1_bmap_lookup _ _ _ _ LR1 Ek) as (e1 & El1 & _).
            rewrite SELF1 in El1.
            destruct (HFR _ _ El1) as [El0|Ege].
            + rewrite Hl in El0. injection El0 as <-. exact El1.
            + exfalso. pose proof (HIDS _ (GzLiftSeqP.gzl_lookup_in _ _ _ Hl)) as Hlt. cbn [fst] in Hlt.
              clear - Hlt Ege. lia.
          - exact HLK.
          - intros x e Hx Hl. destruct (HFR x e Hl) as [Hk|Hk]; [exact Hk | clear - Hx Hk; lia].
          - exact HRNDmm.
          - exact SELF1.
          - intros b0 Hb0. pose proof (Permutation_in _ PERM1 Hb0) as Hk.
            destruct (GzRunFacts.gz_kept_incl _ _ _ Hk) as [Ho|Hg]; [left; exact Ho | right].
            exact (GzLiftSeqP.gzl_granted_ge es _ _ _ EOK AN0 HNT2 b0 Hg).
          - exact ESCH1.
          - exact ECFG1.
          - assert (HTE : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
            { rewrite ETK1, ETK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
              apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; [exact AN0 | clear - HNT2; lia]. }
            rewrite HTE. clear. lia.
          - exact HTICK1.
          - exact HMK. }
         
        assert (HK3 : INVK m3 st1 d1 LBL1 fc1 (gz_set_have 0 g1))
          by exact (H_NSTORE mm m3 st1 d1 LBL1 fc1 (gz_set_have 0 g1) _ HKmm WMm3 MI3 AGm3 HN3).
        assert (UFP3 : forall a, gzfp (Lof d1 LBL1) p (gz_set_have 0 g1) a -> m3 (wa a) = mm (wa a)).
        { intros a Ha.
          assert (Hr : 0 <= a < lo).
          { destruct Ha as [Ha | (b1 & k1 & _ & _ & Hk1 & Ha)]; [clear - Ha P0 P248; lia|].
            destruct (GzCallConcU.gzc_rheap_belowU st1 (LB ++ LBL1) m2 k1 RH2
                        ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hk1))) as (K0 & K1 & K2).
            clear - Ha K0 K1 K2 HAT. lia. }
          apply AGm3. rewrite wa_unsigned by (clear - Hr LOSP SPR; lia). clear - Hr LOSP; lia. }
        assert (HRND3 : GzReadLoopInvU.RHND LB p m3 d1 LBL1 (gz_set_have 0 g1)).
        { destruct HRNDmm as (_ & HRest). split; [|exact HRest].
          exact (GzStateP.gzrep_agree PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC mm m3 (Lof d1 LBL1) (Lof d1 LBL1) p
                   (gz_set_have 0 g1) GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame HREPmm
                   WMm3 (fun _ _ => eq_refl) UFP3). }
        split; [exact HK3|]. split; [exact HRND3|]. split.
        { pose proof HBUn as (HBA0 & _ & _).
          assert (AGA : forall a, b <= a < b + Z.of_nat (length acc) -> m3 (wa a) = mn (wa a)).
          { intros a Ha.
            assert (Hb : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha HACC; lia).
            pose proof (BNS a Hb) as Hp. pose proof (BNSTK a Hb) as Hs.
            assert (Hr : 0 <= a < 2^64) by (unfold GzReadP.in_buf in Hb; clear - Hb B0 B64; lia).
            transitivity (m2 (wa a)).
            { apply MU3Z; rewrite wa_unsigned by exact Hr; clear - Hp Hs LOSP; lia. }
            transitivity (mc (wa a)).
            { refine (proj1 (RP a Hr (H_BUFCL mc st d LBL fc g HKc a Hb) _)).
              intros [[Hx|Hx]|Hx].
              - exact (HBA a Hb Hx).
              - unfold GzReadP.in_buf in Hx. clear - Hx Ha. lia.
              - exact (BNX a Hb Hx). }
            apply HMU; [exact Hr | clear - Hp; lia]. }
          assert (HACC3 : GzReadP.buf_bytes PS b acc m3).
          { unfold GzReadP.buf_bytes in *. apply (GzReadFrameHU.grfh_rw_cells_agree PS mn m3 _ _ HBA0).
            intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply AGA. clear - Hx; lia. }
          assert (HBB3 : GzReadP.buf_bytes PS (b + Z.of_nat (length acc)) bytes m3).
          { unfold GzReadP.buf_bytes in *. apply (GzReadFrameHU.grfh_rw_cells_agree PS m2 m3 _ _ HBB).
            intros x Hx. cbn [cells_size csize Nat.add] in Hx.
            assert (Hb : GzReadP.in_buf b len x) by (unfold GzReadP.in_buf; clear - Hx HACC DL; subst lenl; lia).
            pose proof (BNS x Hb) as Hp. pose proof (BNSTK x Hb) as Hs. unfold GzReadP.in_buf in Hb.
            apply MU3Z; rewrite wa_unsigned by (clear - Hb B0 B64; lia); clear - Hp Hs LOSP; lia. }
          split; [|split].
          - unfold GzReadP.buf_bytes in *.
            pose proof (GzReadBridgeU.rw_cells_join2 m3 b _ [CB (length bytes) (map (Z_to_bv 8) bytes)] HACC3) as J.
            match type of J with rw_cells _ _ ?A _ -> _ =>
              replace A with (b + Z.of_nat (length acc)) in J by (cbn; clear; lia) end.
            specialize (J HBB3).
            apply (GzReadBridgeU.rw_cells_rebytes m3 b _ _ J).
            + cbn [cells_wf cell_wf]. rewrite length_map. split; [reflexivity | exact I].
            + cbn [cells_bytes cbytes app]. rewrite !app_nil_r, map_app. reflexivity.
          - destruct DRAFT_DUWR as (junk & HJ).
            pose proof HJ as ((WJ & _) & _). cbn [cells_wf cell_wf] in WJ. destruct WJ as (WJ & _).
            exists (skipn (length bytes) junk).
            assert (HJ2 : rw_cells PS m2 (b + Z.of_nat (length acc))
                            ([CB (length bytes) (firstn (length bytes) junk)]
                             ++ [CB (Z.to_nat (lenl - Z.of_nat (length bytes))) (skipn (length bytes) junk)])).
            { apply (GzReadBridgeU.rw_cells_rebytes m2 _ _ _ HJ).
              - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn.
                split; [clear - WJ DL HLL; lia | split; [clear - WJ DL HLL; lia | exact I]].
              - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
            destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ HJ2) as (_ & HJ3).
            match type of HJ3 with rw_cells _ _ ?A _ =>
              replace A with (b + Z.of_nat (length (acc ++ bytes))) in HJ3 by (cbn; rewrite length_app; clear; lia) end.
            replace (Z.to_nat (len - Z.of_nat (length (acc ++ bytes)))) with (Z.to_nat (lenl - Z.of_nat (length bytes)))
              by (rewrite length_app; unfold lenl; f_equal; clear; lia).
            apply (GzReadFrameHU.grfh_rw_cells_agree PS m2 m3 _ _ HJ3). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
            rewrite length_app in Hx.
            assert (Hb : GzReadP.in_buf b len x).
            { unfold GzReadP.in_buf. clear - Hx HACC DL HLL. subst lenl. lia. }
            pose proof (BNS x Hb) as Hp. pose proof (BNSTK x Hb) as Hs. unfold GzReadP.in_buf in Hb.
            apply MU3Z; rewrite wa_unsigned by (clear - Hb B0 B64; lia); clear - Hp Hs LOSP; lia.
          - rewrite length_app. clear - DL HACC. subst lenl. lia. }
        split; [|exact (H_BAPART m3 st1 d1 LBL1 fc1 (gz_set_have 0 g1) HK3 HRND3)].
        destruct HPO as ((PL1 & PL2) & PB). unfold GzReadLoopInvU.POSR, GzBoundS.gz_lowU. cbn.
        rewrite HPOS1, HSKP1. rewrite HV0 in PL2. clear - PL1 PL2 PB. lia.
      + exact HLEN.
      + pose proof (gzd_decomp_rc _ _ _ _ _ _ _ _ EM) as RC. cbn [fst] in RC. exact RC.
      + unfold GzReadLoopInvU.PGRPMS. do 15 eexists. reflexivity.
      + intros HLT HRR0.
        assert (NC : gz_how g <> COPY) by (rewrite HG; exact (fun Y => GzReadCP0.copy_not_gzip (eq_sym Y))).
        pose proof (GzReadCP0.gz_decomp_cp0 strerr HK0 N1 g GzReadM.GzToUser lenl (ZHooksS.gs0 d) ((rr, bytes), g1) gh'
                      NC EM) as NC1.
        cbn [snd] in NC1.
        assert (J1 : GzReadFuelSPf.fj (gz_set_have 0 g1) gh').
        { split; [exact RHE1|]. split; [exact RW1|]. split; [exact EWF|].
          split; [exact (GzReadCP0.not_copy_cp0 _ NC1) | clear - DQ QB; unfold GzReadFuelSPf.qm in *; cbn; lia]. }
        assert (GS : ZHooksS.gs_sys (ZHooksS.gs0 d1) = ZHooksS.gs_sys gh') by exact ESYS1.
        set (gx := GzReadM.gz_set_xfer (gz_have (gz_set_have 0 g1)) (gz_next (gz_set_have 0 g1))
                     (gz_pos (gz_set_have 0 g1) + Z.of_nat (length bytes)) (gz_skip (gz_set_have 0 g1))
                     (gz_set_have 0 g1)).
        assert (JX : GzReadFuelSPf.fj gx gh') by exact (GzReadFuelSPf.xfer_pos_fj _ gh' _ J1).
        split.
        * destruct JX as (X1 & X2 & X3 & X4 & X5). split; [exact X1|]. split; [exact X2|].
          split; [rewrite GS; exact X3|]. split; [exact X4|]. unfold GzReadFuelSPf.qm in *. rewrite GS. exact X5.
        * assert (RE : GzReadFuelSPf.rphi (len - Z.of_nat (length acc) - Z.of_nat (length bytes)) gx (ZHooksS.gs0 d1)
                       = 4 * (lenl - Z.of_nat (length bytes)) + GzReadFuelSPf.fm g1 gh' + 3 * 1
                         + 3 * GzReadFuelSPf.ez g1).
          { unfold GzReadFuelSPf.rphi, GzReadFuelSPf.fm, GzReadFuelSPf.qm. rewrite GS. reflexivity. }
          rewrite RE.
          assert (HZ : GzReadFuelSPf.hz g = 1) by (unfold GzReadFuelSPf.hz; rewrite HV0; reflexivity).
          assert (EZ : GzReadFuelSPf.ez g = 1).
          { unfold GzReadFuelSPf.ez. destruct (gz_avail_in g =? 0) eqn:A0; [|reflexivity].
            destruct (gz_eof g =? 0) eqn:E0; [reflexivity|]. exfalso. apply HEOF.
            split; [apply Z.eqb_neq; exact E0 | apply Z.eqb_eq; exact A0]. }
          assert (FWg : GzReadFuelSPf.fw g = if GzReadFuelSPf.fresh g then 0 else 2)
            by (unfold GzReadFuelSPf.fw; rewrite HG; reflexivity).
          assert (EZ1 : 0 <= GzReadFuelSPf.ez g1 <= 1)
            by (unfold GzReadFuelSPf.ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
          pose proof HRP as MR. unfold GzReadFuelSPf.rphi in MR. rewrite HZ, EZ in MR.
          pose proof (GzReadFuelSPf.fw_range g1) as FR1.
          destruct bytes as [|bb bs].
          2:{ cbn [length] in DH |- *. unfold GzReadFuelSPf.fm in *. rewrite FWg in MR.
              clear - MR DQ DH EZ1 FR1. destruct (GzReadFuelSPf.fresh g); lia. }
          cbn [length Z.of_nat] in DH |- *.
          destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)) eqn:EG1.
          { assert (EZ0 : GzReadFuelSPf.ez g1 = 0) by (unfold GzReadFuelSPf.ez; rewrite EG1; reflexivity).
            rewrite EZ0. unfold GzReadFuelSPf.fm in *. rewrite FWg in MR.
            clear - MR DQ FR1. destruct (GzReadFuelSPf.fresh g); lia. }
          assert (EV : gz_eof g1 = 0 \/ 0 < gz_avail_in g1).
          { pose proof RHE1 as ((_ & _ & _ & _ & _ & AV & _) & _). cbn in AV.
            apply andb_false_iff in EG1 as [Y|Y]; [right; apply Z.eqb_neq in Y; clear - Y AV; lia | left].
            apply negb_false_iff, Z.eqb_eq in Y. exact Y. }
          destruct (DX ltac:(rewrite HRR0; discriminate) eq_refl EV) as (LK & FQ).
          assert (FW1 : GzReadFuelSPf.fw g1 = 1) by (unfold GzReadFuelSPf.fw; rewrite LK; reflexivity).
          assert (EZ1' : GzReadFuelSPf.ez g1 = 1) by (unfold GzReadFuelSPf.ez; rewrite EG1; reflexivity).
          rewrite EZ1'. unfold GzReadFuelSPf.fm in *. rewrite FW1. rewrite FWg in MR.
          destruct (GzReadFuelSPf.fresh g) eqn:FR; [specialize (FQ eq_refl)|]; clear - MR DQ FQ; lia.
      + unfold GzReadLoopInvU.TICKB. rewrite <- HHV. exact HTB1.
  Qed.
End ReadTurnGzip.
