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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 GzRocDS AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadSegGP GzReadBridgeP GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzReadCurViewP GzReadLoopInv1bP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC0 GzZrC1b GzReadFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadCP0 GzReadTurnPf GzReadRunPf GzReadUiPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftDropP.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).

 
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
                GzReadLoopInvP.PROG f fuel lenl acc (gz_have g1) bytes (rc =? -1) (gz_set_have 0 g1) hk) gh.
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
  rw_cells PS m2 (p + 8) [C8 (GzReadP.wz nx)] ->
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
    rewrite <- (GzReadFrameP.grf_wa_bv x) in Hx |- *.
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
    destruct (GzReadBridgeP.rw_cells_split2 m0 p [_] _ HC) as (_ & HC1).
    destruct (GzReadBridgeP.rw_cells_split2 m0 _ [_] _ HC1) as (C2 & HC2).
    destruct (GzReadBridgeP.rw_cells_split2 m0 _ [_] _ HC2) as (_ & HC4).
    apply (GzReadBridgeP.rw_cells_join2 m3 p [_] _); [exact HC3|].
    apply (GzReadBridgeP.rw_cells_join2 m3 _ [_] _).
    { apply (GzReadFrameP.grf_rw_cells_agree PS m0 m3 _ _ C2). intros x Hx.
      cbn [cells_size csize Nat.add GzStateP.c4 GzStateP.c8] in Hx.
      apply AG3; clear - Hx B0 B248; lia. }
    apply (GzReadBridgeP.rw_cells_join2 m3 _ [_] _).
    { match goal with |- rw_cells _ _ ?A _ => replace A with (p + 8) by (cbn; ring) end.
      apply (GzReadFrameP.grf_rw_cells_agree PS m2 m3 _ _ HNX). intros x Hx.
      cbn [cells_size csize Nat.add GzStateP.c4 GzStateP.c8] in Hx.
      apply MU. rewrite wa_unsigned by (clear - Hx B0 B248; lia). cbn [Frame.outside].
      split; [clear - Hx; lia | exact I]. }
    match goal with |- rw_cells _ _ ?A _ => replace A with (p + 16) by (cbn; ring) end.
    match type of HC4 with rw_cells _ _ ?A _ => replace A with (p + 16) in HC4 by (cbn; ring) end.
    apply (GzReadFrameP.grf_rw_cells_agree PS m0 m3 _ _ HC4). intros x Hx.
    unfold GzStateP.c4, GzStateP.c8 in Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AG3; clear - Hx B0 B248; lia.
  - do 5 (split; [assumption|]). split; [|exact (conj HBF (conj HMD HAP))].
    apply (GzStateP.gzrest_munch PS _ _ m0 m3 L p _ pa ma ia oa GzReadFrameP.gz_defrepC_heap_frame
             GzReadFrameP.gz_infrepC_heap_frame HGR HAP WM0).
    intros a Ha Hw. unfold GzStateP.gz_state_w in Hw. apply AG3; [|clear - Hw; lia].
    destruct Ha as [Ha|Ha]; [clear - Ha B0 B248; lia | exact (HOW a Ha)].
Qed.

Section ReadTurnGzip.
  Context {rc : runConstT}.
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  Hypothesis HPRL : forall (ma mb : mem), GzCallConcP.gzc_prelro0 ma ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcP.gzc_prelro0 mb.
  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_DECU : @GzReadLoopInvP.DECU_HYP rc.
  Hypothesis H_CALLEE : @GzReadLoopInvP.INV_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_STORE : @GzReadLoopInvP.INV_STORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_PGRP : @GzReadLoopInvP.PGRP_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f.
   
  Hypothesis H_PROG_LFR : forall fuel lenl acc n bytes er g1,
    GzRunFacts.gz_lfr ZHooksD.G0 (GzReadLoopInvP.PROG f fuel lenl acc n bytes er g1).
  Hypothesis H_PROG_RUN : forall fuel lenl acc n bytes er g1, 0 <= n <= lenl ->
    GzReadRun.gz_rhinvE g1 -> GzReadRun.gz_rdW g1 ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (GzReadLoopInvP.PROG f fuel lenl acc n bytes er g1) (gz_blks g1)
      (fun r kept => GzReadRun.rrelW g1 r kept).
  Hypothesis H_BAPART : @GzReadLoopInvP.BAPART_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
   
  Hypothesis H_BUFCL : forall (m : mem) st d LBL fc g,
    @GzReadLoopInvP.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m st d LBL fc g ->
    forall a, GzReadP.in_buf b len a ->
      GzCallConcP.gzc_rclient (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -112))) a.
   
  Hypothesis H_EA1 : forall (strerror_m : Z -> list Z) (f : nat) (G : Type) (hk : ZHooksS.gzhooks G) g tgt n s r s',
    gz_how g <> COPY -> (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0) ->
    @GzReadFuel.rd_decomp strerror_m f G hk g tgt n s = Prog.MRet (r, s') ->
    gz_how (snd r) <> COPY -> gz_eof (snd r) <> 0 -> gz_again (snd r) = 0 \/ gz_avail_in (snd r) = 0.

  Lemma gz_read_turn_gzipP :
    @GzReadLoopInvP.TURN_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
      GzReadLoopInvP.C_GZIPD.
  Proof using HPRL H_ENTRY H_DECU H_CALLEE H_STORE H_PGRP H_PROG_LFR H_PROG_RUN H_BAPART H_BUFCL H_EA1.
    intros fuel HLOOP acc g d st LBL fc m ms HINV HLEN HFUEL HTB HC HMS.
    destruct HINV as (HK & HR & HBU & HPO & HBA).
    destruct HC as (HV0 & HEOF & HNL & HSZ & HNC).
    pose proof H_ENTRY as HENT. unfold GzReadLoopInvP.ENTRYF in HENT.
    pose proof HR as (HREP & HHEAP & HRHE & HRDW & HCOPY & HF2S & HEA & HSZL).
    pose proof HRHE as (HRH & HMSG).
    assert (HLMAX : len <= GzReadM.GZ_RD_LEN_MAX) by (destruct HENT as (_ & _ & _ & _ & _ & L & _); lia).
    pose proof HBU as (_ & _ & HACC).
    set (lenl := len - Z.of_nat (length acc)) in *.
    assert (Hn0 : Z.min lenl 4294967295 = lenl) by (unfold GzReadM.GZ_RD_LEN_MAX in HLMAX; lia).
    assert (HLL : 0 < lenl <= GzReadM.GZ_RD_LEN_MAX) by (clear - HLEN HLMAX HACC; subst lenl; lia).
    assert (HG : gz_how g = GZIP).
    { pose proof HRH as (_ & HW & _). destruct HW as [W|[W|W]]; [contradiction | contradiction | exact W]. }
     
      destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x25 & x26 & x27
                       & t3 & t4 & t5 & t6 & ->).
      pose proof HREP as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
      destruct HREP0 as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & HSELF & HCELLS & LP1 & LP2 & LZ1 & LZ2 & HREST).
      destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx stx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 LP1 LP2
                  HCELLS) as (HHD & HCUR).
      destruct (GzReadCurViewP.zs_cur_to_head m (p + 136) _ _ _ _ zr1 zr2 LZ1 LZ2 HCUR) as (HZS & HRST).
      set (ti := GzReadCurViewP.w8at zr1 4) in HZS. set (to := GzReadCurViewP.w8at zr2 4) in HZS.
       
      pose proof HRH as (HMODE & _).
      assert (Hrd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HMODE; apply Z.eqb_refl).
      assert (Hhd : GzStateP.gz_has_def g = false).
      { pose proof HRH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HGS & _).
        destruct (HGS HG) as (z & stz & ES). unfold GzStateP.gz_has_def. rewrite ES. reflexivity. }
      assert (Hnl : GzStateP.gz_next_live g = false) by (unfold GzStateP.gz_next_live; rewrite Hrd, HV0; reflexivity).
      rewrite Hnl, Hrd in HHD. rewrite Hhd in HZS. cbn [GzStateP.pick negb] in HHD, HZS.
      unfold GzReadBridgeP.rd_head in HHD. rewrite HV0 in HHD.
       
      destruct HENT as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18
                        & E19 & E20 & E21).
      pose proof (@GzReadLoopInv1bP.rl1_inv_tick rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m st d LBL fc g GzReadPW2.GZDECOMP_TICKS_W HK E20) as HTK.
      specialize (HTK ltac:(unfold GzReadPW2.GZDECOMP_TICKS_W, GzReadPW2.GZFETCH_TICKS_W; lia)).
      assert (HDE : 0 <= GzRocDS.GZDECOMP_DEPTH_P) by (vm_compute; discriminate).
      assert (HRA : bv_unsigned (Z_to_bv 64 GzReadSegP.PC_GRD_MDEC) mod 2 = 0) by (vm_compute; reflexivity).
      pose proof (@GzReadLoopInv1bP.rl1_inv_pre rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m st d LBL fc g GzRocDS.GZDECOMP_DEPTH_P
                    GzReadPW2.GZDECOMP_TICKS_W (Z_to_bv 64 GzReadSegP.PC_GRD_MDEC) HK HDE E16
                    ltac:(vm_compute; discriminate) HTK HRA) as HCP.
      destruct (@GzReadLoopInv1bP.rl1_inv_mem rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                  s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m st d LBL fc g HK) as (HMI & HRHP & HLR & HSTK).
      pose proof HRH as (_ & _ & HSZR & _ & _ & HAV & _ & _ & _ & HEOFR & _ & _ & _ & _ & _ & HSZ2 & _).
      assert (HSZ0 : 0 <= gz_size g).
      { destruct HSZR as [(Z0 & _) | (Z0 & _)]; [rewrite Z0; apply Z.le_refl | apply Z.lt_le_incl; exact Z0]. }
      eapply implM_evt.
      { eapply (GzReadSegGP.grmg_to_gzip_ok p lo (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa (gz_direct g)
                  (gz_how g) (gz_start g) (gz_level g) (gz_strategy g) rs 0 ma (le4 (Z_to_bv 64 fn)) _ ti to
                  (firstn 4 zr1) (firstn 4 zr2)); [exact E1 | unfold GzReadSegP.GZ_STATE_SIZE; exact E2 | exact E3
                                                    | exact HHD | exact HZS | .. ].
        - destruct (Z.eq_dec (gz_eof g) 0) as [Z0|Z0]; [left; exact Z0 | right; intro A0; exact (HEOF (conj Z0 A0))].
        - exact HNL.
        - exact HNC.
        - destruct HEOFR as [Q|Q]; rewrite Q; clear - Q; lia.
        - clear - HAV HSZ HLMAX HACC Hn0. rewrite Hn0 in HSZ. unfold GzReadM.GZ_RD_LEN_MAX in HLMAX. subst lenl. lia.
        - rewrite HG. unfold GZIP. clear - HG; lia.
        - clear - HSZ0 HSZ HLMAX HACC Hn0. rewrite Hn0 in HSZ. unfold GzReadM.GZ_RD_LEN_MAX in HLMAX. subst lenl. lia.
        - clear - HSZ HLMAX HACC Hn0. rewrite Hn0 in HSZ. unfold GzReadM.GZ_RD_LEN_MAX in HLMAX. subst lenl. lia.
        - clear - E7 E8 HACC. lia.
        - exact HMI. }
      intros ms1 (a1x & m' & -> & HHD' & HZS' & MU & WM & MI').
    

    assert (HMU : forall a, 0 <= a < 2^64 -> (a < p + 160 \/ p + 176 <= a) -> m' (wa a) = m (wa a)).
    { intros a Ha Hn. apply MU. rewrite wa_unsigned by exact Ha. cbn [Frame.outside].
      split; [clear - Hn; lia | exact I]. }
    assert (HAT : ATOP <= lo).
    { pose proof HCP as [DP _]. destruct DP as (_ & _ & _ & _ & _ & _ & _ & _ & HAT & _). exact HAT. }
    destruct HREST as (HRG & HGR & HBF & HMD & HAP).
    assert (HAG : forall a, (p <= a < p + 248) \/
                    GzStateP.gz_blks_fp (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL) (GzStateP.gz_owned g) a ->
                    ~ GzStateP.gz_state_w p a -> m' (wa a) = m (wa a)).
    { intros a Ha Hw. unfold GzStateP.gz_state_w in Hw.
      assert (Hr : 0 <= a < 2^64).
      { destruct Ha as [Ha|Ha]; [clear - Ha E1 E2 E4 E5; lia|].
        destruct Ha as (bb & k & _ & Ek & Ha).
        destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k HRHP
                    ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek))) as (K0 & K1 & K2).
        clear - Ha K0 K1 K2 HAT E4 E5. lia. }
      apply HMU; [exact Hr | clear - Hw; lia]. }
    assert (HRST' : rw_cells PS m' (p + 136 + 48) [CB 64 (skipn 12 zr2)]).
    { apply (GzReadFrameP.grf_rw_cells_agree PS m m' _ _ HRST). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply HMU; [clear - Hx E1 E2 E4 E5; lia | right; clear - Hx; lia]. }
    assert (L4a : length (firstn 4 zr1) = 4%nat) by (clear - LZ1; apply firstn_length_le; lia).
    assert (L4b : length (firstn 4 zr2) = 4%nat) by (clear - LZ2; apply firstn_length_le; lia).
    assert (L64 : length (skipn 12 zr2) = 64%nat)
      by (clear - LZ2; rewrite length_skipn; lia).
    pose proof (GzReadCurViewP.zs_head_to_cur m' (p + 136) _ _ ti _ _ to _ _ _ L4a L4b L64 HZS' HRST') as HZC'.
    assert (E1z : firstn 4 zr1 ++ le8 (Z_to_bv 64 ti) = zr1).
    { unfold ti. rewrite GzReadCurViewP.w8at_le8 by (clear - LZ1; lia). symmetry. apply GzReadCurViewP.cut_4_8e.
      exact LZ1. }
    assert (E2z : firstn 4 zr2 ++ le8 (Z_to_bv 64 to) ++ skipn 12 zr2 = zr2).
    { unfold to. rewrite GzReadCurViewP.w8at_le8 by (clear - LZ2; lia). symmetry. apply GzReadCurViewP.cut_4_8.
      clear - LZ2; lia. }
    rewrite E1z, E2z in HZC'.
    assert (HREP' : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m'
                      (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL) p g).
    { unfold GzReadP.rep, GzStateP.gzrep.
      exists pa, ma, ia, oa, nx, stx, jk, hw, ef, rs, fn, ni, (b + Z.of_nat (length acc)), lenl, pad1, pad2, zr1, zr2.
      split; [exact HSELF|]. split.
      - unfold GzStateP.gz_cells. rewrite Hnl, Hrd, Hhd, HV0. cbn [GzStateP.pick negb].
        exact (GzReadBridgeP.gz_cells_unview m' p 0 nx (gz_pos g) (gz_mode g) (gz_fd g) pa (gz_size g) (gz_want g) ia oa
                 (gz_direct g) (gz_how g) (gz_start g) (gz_eof g) (gz_past g) (gz_level g) (gz_strategy g) rs
                 (gz_skip g) (gz_err g) ma (gz_junk g) (gz_again g) fn pad1 pad2 _ LP1 LP2 HHD' HZC').
      - do 5 (split; [assumption|]). split; [|exact (conj HBF (conj HMD HAP))].
        exact (GzStateP.gzrest_munch PS _ _ m m' _ p g pa ma ia oa GzReadFrameP.gz_defrepC_heap_frame
                 GzReadFrameP.gz_infrepC_heap_frame HGR HAP WM HAG). }
    assert (HSPK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -112)) = bv_unsigned sp + -112)
      by (apply unsigned_lit; clear - E1 E2 E4 E5; lia).
    assert (HSTK' : stk PS m' lo (bv_unsigned sp + -112)).
    { rewrite <- HSPK. exact (GzReadFrameP.grf_stk_wmono m m' lo _ HSTK WM). }
    pose proof (H_STORE m m' st d LBL fc g g HK HR WM MI' HSTK'
                  ltac:(intros x Hx; apply MU; cbn [Frame.outside]; split; [lia | exact I]) eq_refl eq_refl) as HK'.
    pose proof (@GzReadLoopInv1bP.rl1_inv_pre rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                  s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 m' st d LBL fc g GzRocDS.GZDECOMP_DEPTH_P
                  GzReadPW2.GZDECOMP_TICKS_W (Z_to_bv 64 GzReadSegP.PC_GRD_MDEC) HK' HDE E16
                  ltac:(vm_compute; discriminate) HTK HRA) as HCP'.
    assert (HINB : forall a, GzReadP.in_buf (b + Z.of_nat (length acc)) lenl a -> GzReadP.in_buf b len a).
    { unfold GzReadP.in_buf. intros a Ha. clear - Ha HACC. subst lenl. lia. }
    

    assert (RUN : GzRunFacts.gz_runL 2 2 ZHooksD.G0
                    (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser lenl) (gz_blks g) (GzReadRun.rrelUW g)).
    { apply GzReadRunPd.gz_decomp_user_runW;
        [exact (proj1 HLL) | clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia
        | split; [split; [exact HRH | exact HV0] | exact HMSG] | exact HRDW | exact HG]. }
    destruct (RUN (ZHooksS.gs0 d) (proj1 (proj2 HF2S)))
      as (r0 & gh' & es & EM & ELOG & ESCH & ECFG & EOK & ETK & ENT & EREQ & EPK & EWF & ER).
    assert (AN0 : 0 <= DState.d_alloc_n d).
    { pose proof HCP' as [_ XP]. destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & AN0 & _). exact AN0. }
    assert (HND : List.NoDup (map fst (DState.d_blocks d))).
    { pose proof HCP' as [DP _]. destruct DP as (_ & _ & ND & _). exact ND. }
    assert (HNT2 : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31)
      by (clear - HTK ENT; unfold GzReadPW2.GZDECOMP_TICKS_W in HTK; lia).
    assert (HEV : GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh'))).
    { rewrite ELOG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. exact EOK. }
    assert (HNT : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31).
    { rewrite ELOG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. exact HNT2. }
    assert (HIDS : forall y, In y (DState.d_blocks d) -> Z.of_N (fst y) < DState.d_alloc_n d).
    { pose proof HCP' as [_ XP]. destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS & _)).
      intros y Hy. exact (proj1 (Forall_forall _ _) IDS y Hy). }
    set (M2 := fun (r : Z * list Z * gzst) (hk : GH) => let '(rr, bytes, g1) := r in
                 GzReadLoopInvP.PROG f fuel lenl acc (gz_have g1) bytes (rr =? -1) (gz_set_have 0 g1) hk).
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
      pose proof (H_DECU p g a1x a2 (b + Z.of_nat (length acc)) lenl (proj1 HLL)
                    ltac:(clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia)
                    ltac:(clear - HLL; lia) f E14) as HD.
      unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HD.
      eapply GzLiftSeqP.gzl_implM_leaves.
      2: exact (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 _ d r0 gh' (gz_blks g) EM HEV AN0 HNT HND
                  HIDS).
      eapply GzLiftSeqP.gzl_implM_leaves.
      2: exact (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 _ d r0 gh' (gz_blks g) EM HEV AN0 HNT HND).
      eapply GzLiftSeqP.gzl_implM_leaves.
      2: exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d r0 gh' EM).
      eapply (HD d st LB LBL m' (Z_to_bv 64 GzReadSegP.PC_GRD_MDEC) (Z_to_bv 64 (bv_unsigned sp + -112)) gp tp t0 t1 t2
                (Z_to_bv 64 p) (Z_to_bv 64 lenl) (Z_to_bv 64 p) a1x a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 (b + Z.of_nat (length acc))) (Z_to_bv 64 (Z.of_nat (length acc))) x20 (Z_to_bv 64 (-1))
                (Z_to_bv 64 1) (Z_to_bv 64 4294967295) (Z_to_bv 64 11) (Z_to_bv 64 0) (Z_to_bv 64 lenl)
                (Z_to_bv 64 lenl) t3 t4 t5 t6 F' fc lo B); clear HD.
      + split; [apply unsigned_lit; clear - E1 E2 E4 E5; lia | split; reflexivity].
      + exact HCP'.
      + exact HREP'.
      + exact HHEAP.
      + pose proof HRDW as (W1 & W2 & W3).
        exact (conj (conj HRH HV0) (conj HG (conj W2 (conj W3 (conj HMSG W1))))).
      + exact HF2S.
      +  
        unfold GzReadSegP.zs_head in HZS'.
        destruct (GzReadBridgeP.rw_cells_split2 m' (p + 136) [_; _; _; _] [_; _; _; _] HZS') as (_ & HX1).
        destruct (GzReadBridgeP.rw_cells_split2 _ _ [_] [_; _; _] HX1) as (HX2 & HX3).
        destruct (GzReadBridgeP.rw_cells_split2 _ _ [_] [_; _] HX3) as (HX4 & _).
        match type of HX2 with rw_cells _ _ ?A _ => replace A with (p + 160) in HX2 by (cbn; ring) end.
        match type of HX4 with rw_cells _ _ ?A _ => replace A with (p + 168) in HX4 by (cbn; ring) end.
        split; [exact HX2|]. split; [exact HX4|]. split; [split|].
        * destruct HBU as (_ & (junk & HJ) & _). exists junk.
          apply (GzReadFrameP.grf_rw_cells_agree PS m m' _ _ HJ). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
          assert (Hb : GzReadP.in_buf b len x) by (apply HINB; unfold GzReadP.in_buf; clear - Hx HLL; lia).
          pose proof (E9 x Hb) as Hp. unfold GzReadP.in_buf in Hb.
          apply HMU; [clear - Hb E7 E8; lia | clear - Hp; lia].
        * intros a Ha. split; [exact (HBA a (HINB a Ha)) | exact (E10 a (HINB a Ha))].
        * split.
          -- intros a Ha. exact (E11 a (HINB a Ha)).
          -- intros mx my P1 Hag. apply (HPRL mx my P1). intros x Hx. apply Hag. intros Hx'. exact (Hx (HINB _ Hx')).
      +  
        intros a Ha. pose proof (HINB a Ha) as Hb. pose proof (E19 a Hb) as Hs.
        destruct (GzZrC1b.zcpre_mem _ _ _ _ _ _ _ _ _ _ _ _ _ HCP') as (_ & _ & Hlo).
        rewrite HSPK in Hlo |- *. split.
        * unfold GzReadP.in_buf in Hb. clear - Hs Hlo Hb. lia.
        * exact (E21 a Hb).
      +  
        intros a Ha. exact (H_BUFCL m' st d LBL fc g HK' a (HINB a Ha)).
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
                 ltac:(clear - HN32; lia) DM0 (Nat.le_trans _ _ _ N1F E14)) in EM.
      destruct (GzReadFuelSPf.duser_exit ZHooksD.G0 N1 g (ZHooksS.gs0 d) lenl ((rr, bytes), g1) gh' DI W0 HN32 DM0 EM)
        as (DQ & DF & DL & DH & DX).
      cbn [fst snd] in DQ, DF, DL, DH, DX.
       
      destruct HRHN as (m0 & HR0 & HHC & HNX & HAG0).
      replace (ret_pc (Z_to_bv 64 GzReadSegP.PC_GRD_MDEC)) with (Z_to_bv 64 GzReadSegP.PC_GRD_MDEC)
        by (apply bv_eq; vm_compute; reflexivity).
      eapply implM_evt.
      { eapply (GzReadSegGP.grz_haveW_ok p lo);
          [exact E1 | unfold GzReadSegP.GZ_STATE_SIZE; exact E2 | exact E3 | exact HHC | | exact (proj1 (proj1 HCPOST))].
        clear - DL HLL. unfold GzReadM.GZ_RD_LEN_MAX in HLL. lia. }
      intros ms3 (m3 & -> & HHC3 & MU3 & WM3 & MI3).
       
      unfold M2. cbv beta iota. rewrite HHV.
      destruct ER as ((RHE1 & PERM1 & SELF1) & RW1). cbn [snd] in RHE1, PERM1, SELF1, RW1.
       
      destruct HTB as (rF & ghF & ELF & TBF). cbv beta in ELF.
      rewrite (gzd_model f fuel lenl acc g HK0 (ZHooksS.gs0 d) HV0 HEOF HNL HSZ HNC), Hn0 in ELF.
      assert (HTE0 : ZHooksS.gs_tick gh' = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite ETK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        apply ZLiftFacts.ticks_eq; [exact AN0 | clear - HNT2; lia]. }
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
          apply ZLiftFacts.ticks_eq; rewrite HTE0; [clear - AN0; lia | clear - HNT2 ENB; lia]. }
      assert (ESCHX : DState.d_sched32 d1 = ZHooksS.gs_sched32 gh') by (rewrite ESCH1, ESCH; reflexivity).
      assert (ECFGX : DState.d_cfg d1 = ZHooksS.gs_cfg gh') by (rewrite ECFG1, ECFG; reflexivity).
      assert (LFR2 : GzRunFacts.gz_lfr ZHooksD.G0 (M2 (rr, bytes, g1))) by (unfold M2; cbv beta iota; apply H_PROG_LFR).
      destruct (GzReadLoopInv1bP.rl1_tickb_step (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser lenl) M2
                  (ZHooksS.gs0 d) (rr, bytes, g1) gh' rF ghF d1 _ ELF TBF EM0 ETK1 ESCHX ECFGX ESYS1 EERR1 LFR2
                  (ex_intro _ rA (ex_intro _ ghA EA)) MONO) as (HTICK1 & HTB1).
      apply (H_PGRP fuel HLOOP acc bytes rr (gz_set_have 0 g1) d1 st1 LBL1 fc1 m3).
      +  
        assert (HPOS1 : gz_pos g1 = gz_pos g) by exact (gzd_decomp_pos _ _ _ _ _ _ _ _ EM).
        assert (HSKP1 : gz_skip g1 = gz_skip g) by exact (GzReadFuelSPf.gz_decomp_skip _ _ _ _ _ _ _ _ EM).
        assert (HSZ1 : gz_size g1 = gz_size g) by exact (gzd_decomp_size _ _ _ _ _ _ _ _ EM).
        assert (NC0 : gz_how g <> COPY) by (rewrite HG; clear; unfold GZIP, COPY; discriminate).
        assert (HSZG : gz_size g <> 0).
        { intros Z0. destruct (HSZL Z0) as (LK0 & _). rewrite HG in LK0. clear - LK0. unfold GZIP, LOOK in LK0.
          discriminate. }
         
        assert (HMD1 : gz_mode g1 = GZ_READ) by (pose proof HRHI as (MD & _); exact MD).
        assert (Hrd1 : GzStateP.gz_rd g1 = true) by (unfold GzStateP.gz_rd; rewrite HMD1; apply Z.eqb_refl).
        assert (HOWN : forall a, GzStateP.gz_blks_fp (GzCallConcP.gzc_bmap (DState.d_blocks d1) LBL1)
                                   (GzStateP.gz_owned g1) a -> 0 <= a < 2^64).
        { intros a (bb & k & _ & Ek & Ha). pose proof HCPOST as ((_ & _ & _ & RH2 & _) & _).
          destruct (GzCallConcP.gzc_rheap_below st1 (LB ++ LBL1) m2 k RH2
                      ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek))) as (K0 & K1 & K2).
          clear - Ha K0 K1 K2 HAT E4 E5. lia. }
        assert (HREP3 : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3
                          (GzCallConcP.gzc_bmap (DState.d_blocks d1) LBL1) p (gz_set_have 0 g1))
          by exact (gzd_rep_have0 m0 m2 m3 _ p g1 (b + Z.of_nat (length acc)) HR0 HNX HAG0 HHC3 MU3 WM3 Hrd1 HOWN).
        assert (HEA1 : gz_how (gz_set_have 0 g1) <> COPY -> gz_eof (gz_set_have 0 g1) <> 0 ->
                       gz_again (gz_set_have 0 g1) = 0 \/ gz_avail_in (gz_set_have 0 g1) = 0)
          by exact (H_EA1 strerr f _ HK0 g GzReadM.GzToUser lenl (ZHooksS.gs0 d) ((rr, bytes), g1) gh' NC0 HEA EM0).
        assert (HRND3 : GzReadLoopInvP.RHND LB p m3 d1 LBL1 (gz_set_have 0 g1)).
        { split; [exact HREP3|]. split; [exact HIH|]. split; [exact RHE1|]. split; [exact RW1|].
          split; [exact HCPY|]. split; [exact HF2S1|]. split; [exact HEA1|].
          intros Z1. exfalso. apply HSZG. rewrite <- HSZ1. exact Z1. }
         
        assert (DRAFT_DUWR : exists junk, rw_cells PS m2 (b + Z.of_nat (length acc)) [CB (Z.to_nat lenl) junk])
          by exact HDUW.
        assert (HWIN : forall a, GzReadP.in_buf b len a ->
                         (gzfp (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL) p g a
                          \/ GzReadP.in_buf (b + Z.of_nat (length acc)) lenl a) ->
                         RiscvSemantics.wview PS m3 (wa a) <> None).
        { intros a Hb [Hx|Hx]; [exfalso; exact (HBA a Hb Hx)|].
          destruct DRAFT_DUWR as (junk & (_ & (_ & _ & W))). apply WM3.
          unfold GzReadP.in_buf in Hx. cbn [cells_size csize Nat.add] in W.
          specialize (W (a - (b + Z.of_nat (length acc))) ltac:(clear - Hx HLL; lia)).
          replace (b + Z.of_nat (length acc) + (a - (b + Z.of_nat (length acc)))) with a in W by ring. exact W. }
         
        assert (HK3 : @GzReadLoopInvP.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        m1 m3 st1 d1 LBL1 fc1 (gz_set_have 0 g1)).
        { apply (H_CALLEE m' st d LBL fc g m3 st1 d1 LBL1 fc1 (gz_set_have 0 g1)
                   (fun a => gzfp (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL) p g a
                             \/ GzReadP.in_buf (b + Z.of_nat (length acc)) lenl a)).
          - exact HK'.
          - exact (conj HREP' (conj HHEAP (conj HRHE (conj HRDW (conj HCOPY (conj HF2S (conj HEA HSZL))))))).
          - exact HBA.
          - intros a [Ha|Ha]; [left; exact Ha | right; exact (HINB a Ha)].
          - exact HWIN.
          - eapply GzZrC1b.cpost_stores; [exact HCP' | exact HDE | exact HCPOST | | exact WM3 | exact MI3].
            intros x Hx. destruct (Z_lt_le_dec (bv_unsigned x) p) as [X1|X1];
              [apply MU3; cbn [Frame.outside]; split; [clear - X1; lia | exact I]|].
            destruct (Z_lt_le_dec (bv_unsigned x) (p + 4)) as [X2|X2];
              [|apply MU3; cbn [Frame.outside]; split; [clear - X2; lia | exact I]].
            exfalso. apply Hx. split; [left; left; clear - X1 X2; lia|].
            pose proof HREP3 as (pa3 & ma3 & ia3 & oa3 & nx3 & st3 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & pd13
                                 & pd23 & zr13 & zr23 & HS3 & _).
            destruct HS3 as (k & Ek & Eka & Hks). exists k.
            split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Ek) | clear - X1 X2 Eka Hks; lia].
          -  
            assert (HNDID : List.NoDup (map blk_id LBL)).
            { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HRHP) as ND. rewrite map_app in ND.
              exact (NoDup_app_remove_l _ _ ND). }
            apply (GzReadLoopInv1bP.rl1_bkeep_of_dropped d d1 LBL p g HLR HNDID).
            intros x e Hl. destruct (HDROP x e Hl) as [Hk|Hin]; [left; exact Hk|].
            destruct (N.eq_dec x (gz_self g)) as [Ex|Nx]; [|right; split; [exact Hin | exact Nx]].
            left. subst x.
            assert (HS1 : In (gz_self g1) (gz_blks g1)) by (cbn [gz_blks app]; left; reflexivity).
            pose proof HIH as (_ & HIH2 & _). destruct (HIH2 _ HS1) as (k & Ek & _).
            pose proof HCPOST as ((_ & _ & _ & _ & LR1 & _) & _).
            destruct (GzReadLoopInv1bP.rl1_bmap_lookup _ _ _ _ LR1 Ek) as (e1 & El1 & _).
            rewrite SELF1 in El1.
            destruct (HFR _ _ El1) as [El0|Ege].
            + rewrite Hl in El0. injection El0 as <-. exact El1.
            + exfalso. pose proof (HIDS _ (GzLiftSeqP.gzl_lookup_in _ _ _ Hl)) as Hlt. cbn [fst] in Hlt.
              clear - Hlt Ege. lia.
          - exact HLK.
          - intros x e Hx Hl. destruct (HFR x e Hl) as [Hk|Hk]; [exact Hk | clear - Hx Hk; lia].
          - exact HRND3.
          - exact SELF1.
          - intros b0 Hb0. pose proof (Permutation_in _ PERM1 Hb0) as Hk.
            destruct (GzRunFacts.gz_kept_incl _ _ _ Hk) as [Ho|Hg]; [left; exact Ho | right].
            exact (GzLiftSeqP.gzl_granted_ge es _ _ _ EOK AN0 HNT2 b0 Hg).
          - exact ESCH1.
          - exact ECFG1.
          - assert (HTE : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
            { rewrite ETK1, ETK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
              apply ZLiftFacts.ticks_eq; [exact AN0 | clear - HNT2; lia]. }
            rewrite HTE. clear. lia.
          - exact HTICK1.
          - exact HMK. }
        split; [exact HK3|]. split; [exact HRND3|]. split.
        {  
          pose proof HBU as (HBA0 & _ & _).
          assert (AGA : forall a, b <= a < b + Z.of_nat (length acc) -> m3 (wa a) = m (wa a)).
          { intros a Ha.
            assert (Hb : GzReadP.in_buf b len a) by (unfold GzReadP.in_buf; clear - Ha HACC; lia).
            pose proof (E9 a Hb) as Hp. assert (Hr : 0 <= a < 2^64) by (unfold GzReadP.in_buf in Hb; clear - Hb E7 E8; lia).
            transitivity (m2 (wa a)).
            { apply MU3. rewrite wa_unsigned by exact Hr. cbn [Frame.outside]. split; [clear - Hp; lia | exact I]. }
            transitivity (m' (wa a)).
            { pose proof HCPOST as ((_ & _ & _ & _ & _ & RP & _) & _).
              refine (proj1 (RP a Hr (H_BUFCL m' st d LBL fc g HK' a Hb) _)).
              intros [[Hx|Hx]|Hx].
              - exact (HBA a Hb Hx).
              - unfold GzReadP.in_buf in Hx. clear - Hx Ha. lia.
              - exact (E10 a Hb Hx). }
            apply HMU; [exact Hr | clear - Hp; lia]. }
          assert (HACC3 : GzReadP.buf_bytes PS b acc m3).
          { unfold GzReadP.buf_bytes in *. apply (GzReadFrameP.grf_rw_cells_agree PS m m3 _ _ HBA0).
            intros x Hx. cbn [cells_size csize Nat.add] in Hx. apply AGA. clear - Hx; lia. }
          assert (HBB3 : GzReadP.buf_bytes PS (b + Z.of_nat (length acc)) bytes m3).
          { unfold GzReadP.buf_bytes in *. apply (GzReadFrameP.grf_rw_cells_agree PS m2 m3 _ _ HBB).
            intros x Hx. cbn [cells_size csize Nat.add] in Hx.
            assert (Hb : GzReadP.in_buf b len x) by (unfold GzReadP.in_buf; clear - Hx HACC DL; subst lenl; lia).
            pose proof (E9 x Hb) as Hp. unfold GzReadP.in_buf in Hb.
            apply MU3. rewrite wa_unsigned by (clear - Hb E7 E8; lia). cbn [Frame.outside].
            split; [clear - Hp; lia | exact I]. }
          split; [|split].
          - unfold GzReadP.buf_bytes in *.
            pose proof (GzReadBridgeP.rw_cells_join2 m3 b _ [CB (length bytes) (map (Z_to_bv 8) bytes)] HACC3) as J.
            match type of J with rw_cells _ _ ?A _ -> _ =>
              replace A with (b + Z.of_nat (length acc)) in J by (cbn; clear; lia) end.
            specialize (J HBB3).
            apply (GzReadBridgeP.rw_cells_rebytes m3 b _ _ J).
            + cbn [cells_wf cell_wf]. rewrite length_map. split; [reflexivity | exact I].
            + cbn [cells_bytes cbytes app]. rewrite !app_nil_r, map_app. reflexivity.
          - destruct DRAFT_DUWR as (junk & HJ).
            pose proof HJ as ((WJ & _) & _). cbn [cells_wf cell_wf] in WJ. destruct WJ as (WJ & _).
            exists (skipn (length bytes) junk).
            assert (HJ2 : rw_cells PS m2 (b + Z.of_nat (length acc))
                            ([CB (length bytes) (firstn (length bytes) junk)]
                             ++ [CB (Z.to_nat (lenl - Z.of_nat (length bytes))) (skipn (length bytes) junk)])).
            { apply (GzReadBridgeP.rw_cells_rebytes m2 _ _ _ HJ).
              - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn.
                split; [clear - WJ DL HLL; lia | split; [clear - WJ DL HLL; lia | exact I]].
              - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn. }
            destruct (GzReadBridgeP.rw_cells_split2 _ _ _ _ HJ2) as (_ & HJ3).
            match type of HJ3 with rw_cells _ _ ?A _ =>
              replace A with (b + Z.of_nat (length (acc ++ bytes))) in HJ3 by (cbn; rewrite length_app; clear; lia) end.
            replace (Z.to_nat (len - Z.of_nat (length (acc ++ bytes)))) with (Z.to_nat (lenl - Z.of_nat (length bytes)))
              by (rewrite length_app; unfold lenl; f_equal; clear; lia).
            apply (GzReadFrameP.grf_rw_cells_agree PS m2 m3 _ _ HJ3). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
            rewrite length_app in Hx.
            assert (Hb : GzReadP.in_buf b len x).
            { unfold GzReadP.in_buf. clear - Hx HACC DL HLL. subst lenl. lia. }
            pose proof (E9 x Hb) as Hp. unfold GzReadP.in_buf in Hb.
            apply MU3. rewrite wa_unsigned by (clear - Hb E7 E8; lia). cbn [Frame.outside].
            split; [clear - Hp; lia | exact I].
          - rewrite length_app. clear - DL HACC. subst lenl. lia. }
        split; [|exact (H_BAPART m3 st1 d1 LBL1 fc1 (gz_set_have 0 g1) HK3 HRND3)].
         
        destruct HPO as ((PL1 & PL2) & PB). unfold GzReadLoopInvP.POSR, GzBoundS.gz_lowU. cbn.
        rewrite HPOS1, HSKP1. rewrite HV0 in PL2. clear - PL1 PL2 PB. lia.
      + exact HLEN.
      + pose proof (gzd_decomp_rc _ _ _ _ _ _ _ _ EM) as RC. cbn [fst] in RC. exact RC.
      + unfold GzReadLoopInvP.PGRPMS. do 19 eexists. reflexivity.
      +  
        intros HLT HRR0.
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
      +  
        unfold GzReadLoopInvP.TICKB. rewrite <- HHV. exact HTB1.
  Qed.
End ReadTurnGzip.
