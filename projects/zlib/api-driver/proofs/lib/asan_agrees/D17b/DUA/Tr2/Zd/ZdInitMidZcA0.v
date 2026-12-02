(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdInitMidZcA0.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* reloc14 d0859de1434a73744b4c704a1068d2d5 *)
(*              (zc item 3, deflateInit2_ at zlib's own hooks): the zc twin of my ZdInitMidA0 (                  and
            , then by hand). The invariant core [midA] between deflateInit2_'s hook calls: the heap with the grants so
   far in front of the caller's blocks, the stack and its shadow, the shadow of the two image tables read late
   (configuration_table, z_errmsg[6]) and of the z_stream, the caller's client addresses off ZcHkStmtA.d2zX (the
   z_stream,          's tick, errno) kept. It survives a zcalloc call ([inv_hookA]) and the machine's stores between
   calls ([inv_munchA]). The z_stream's block [bz] is any block of the caller's list or its fake frames (compress2's
   z_stream is in a fake frame); its zero shadow crosses a call by ZdInitHookZcA1.hk_shz0Z. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHookA ZcHkStmtIA ZcStmtA ZcHkStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA GlobRelroA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_u32 A_sitesA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt ZdInitOkA2 ZdInitLibZcA ZdInitHookZcA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.

(** the z_stream's block stays listed as grants join in front of the caller's blocks *)
Lemma in_bzA : forall (NL LB LBL : list ablk3) (FK : list ablock) (bz : ablock),
  In bz (map to_ablock LB ++ FK) -> In bz (map to_ablock (NL ++ LB ++ LBL) ++ FK).
Proof.
  intros NL LB LBL FK bz IZ. rewrite !map_app.
  apply in_app_or in IZ as [IZ|IZ].
  - apply in_or_app; left. apply in_or_app; right. apply in_or_app; left. exact IZ.
  - apply in_or_app; right. exact IZ.
Qed.

Section Mid.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  Definition midA (L : alayout) (RNG0 RNG : footprint) (ps0 ps : PStateA) (LB LBL : list ablk3) (FK : list ablock)
      (NL : list ablk3) (m mk : mem) (sp lo pv : Z) : Prop :=
    AHEAPa L RNG (psa_m ps) (map to_ablock (NL ++ LB ++ LBL) ++ FK) mk /\ psa_so ps = psa_so ps0
    /\ ITreeAU2.fp_le RNG0 RNG /\ mem_inv psegs mk /\ RtCellsA.rt_cellsA mk /\ stk psegs mk lo (sp - 176)
    /\ stk_shz0 psegs mk sp 8192 /\ shz0 psegs mk AddrA.d_configuration_table 160
    /\ shz0 psegs mk (AddrA.d_z_errmsg + 48) 8 /\ shz0 psegs mk pv 112
    /\ (forall a, 0 <= a < 2^64 -> aclient (map to_ablock (LB ++ LBL) ++ FK) sp a -> ~ ZcHkStmtA.d2zX pv a ->
          mk (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs mk (wa a) <> None)).

  Lemma aclient_superA : forall (NL OB : list ablk3) (FK : list ablock) SP SP' a, SP' <= SP ->
    aclient (map to_ablock OB ++ FK) SP a -> aclient (map to_ablock (NL ++ OB) ++ FK) SP' a.
  Proof.
    intros NL OB FK SP SP' a LE [X|[X|[X|X]]].
    - left. lia.
    - right; left. exact X.
    - right; right; left. destruct X as (b & Hb & R). exists b. split; [exact (ZdInitOkA2.in_oldA NL OB FK b Hb)| exact R].
    - right; right; right. destruct X as (a' & Ha' & E). exists a'. split; [| exact E].
      destruct Ha' as [Y|[Y|(cls & A & n & Hin & R)]]; [left; exact Y| right; left; exact Y|].
      right; right. exists cls, A, n. split; [exact (ZdInitOkA2.in_oldA NL OB FK _ Hin)| exact R].
  Qed.

  (** a shadow-zero range whose shadow bytes are client addresses, across a store keeping them off ZcHkStmtIA.zcXA *)
  Lemma hk_shz_clientA : forall LH SP (m m' : mem) P len,
    A_hookStmt.hpresA CI LH SP ZcHkStmtIA.zcXA m m' -> shz0 psegs m P len ->
    0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2^47 ->
    (forall a, P <= a < P + len -> aclient LH SP (shadow_of a)) -> shz0 psegs m' P len.
  Proof.
    intros LH SP m m' P len HPR SZ P0 P8 L0 PH CL.
    eapply ZiRepLawsA.shz0_keepK; [exact P0| exact P8| exact L0| exact SZ|]. intros a Ha.
    assert (SR : SHB <= shadow_of a < SHB + 2^44)
      by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    refine (proj1 (HPR (shadow_of a) ltac:(unfold SHB in SR; lia) (CL a Ha) _)).
    unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A, SHB in *. lia.
  Qed.

  (** configuration_table's and z_errmsg[6]'s zero shadow, from AHEAP alone *)
  Lemma relro_shzA : forall L RNG st LH (m : mem), AHEAPa L RNG st LH m ->
    shz0 psegs m AddrA.d_configuration_table 160 /\ shz0 psegs m (AddrA.d_z_errmsg + 48) 8.
  Proof.
    intros L RNG st LH m HA.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI L RNG st LH m HA) as AC.
    split; [exact (GlobRelroA.cfg_shz_artA m AC)|].
    apply (ShadowKitA.shz0_sub psegs m AddrA.d_z_errmsg 80); [lia| lia| lia| lia| lia|].
    exact (GlobRelroA.zerrmsg_shz_artA m AC).
  Qed.

  Lemma inv_hookA : forall L RNG0 RNG RNG' ps0 ps ps' LB LBL FK (NL NLg : list ablk3) (m mk mk' : mem) sp lo pv
      (bz : ablock),
    midA L RNG0 RNG ps0 ps LB LBL FK NL m mk sp lo pv ->
    AHEAPa L RNG' (psa_m ps') (map to_ablock NLg ++ map to_ablock (NL ++ LB ++ LBL) ++ FK) mk' ->
    psa_so ps' = psa_so ps -> ITreeAU2.fp_le RNG RNG' ->
    mem_inv psegs mk' -> RtCellsA.rt_cellsA mk' -> stk psegs mk' lo (sp - 176) ->
    A_hookStmt.hpresA CI (map to_ablock (NL ++ LB ++ LBL) ++ FK) (sp - 176) ZcHkStmtIA.zcXA mk mk' ->
    In bz (map to_ablock LB ++ FK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bz -> pv mod 8 = 0 ->
    0 <= pv -> ATOP + 4096 <= lo -> lo + 8192 <= sp -> sp <= 2^47 -> sp mod 16 = 0 ->
    midA L RNG0 RNG' ps0 ps' LB LBL FK (NLg ++ NL) m mk' sp lo pv.
  Proof.
    intros L RNG0 RNG RNG' ps0 ps ps' LB LBL FK NL NLg m mk mk' sp lo pv bz
      (HA & SO & LE & MI & RT & ST & SZ & _ & _ & SHZ & KEEP) HA' SO' LE' MI' RT' ST' HPR IZ Z1 Z2 PV8
      PV0 LOA LOS SP47 SP16.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (relro_shzA _ _ _ _ _ HA') as [CFG' SHE'].
    unfold midA.
    split.
    { replace (map to_ablock ((NLg ++ NL) ++ LB ++ LBL) ++ FK)
        with (map to_ablock NLg ++ map to_ablock (NL ++ LB ++ LBL) ++ FK)
        by (rewrite !map_app, <- !app_assoc; reflexivity).
      exact HA'. }
    split; [rewrite SO'; exact SO|].
    split; [exact (ITreeAU2.fp_le_trans _ _ _ LE LE')|].
    split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
    split.
    { unfold stk_shz0 in *.
      apply (hk_shz_clientA _ _ mk mk' (sp - 8192) 8192 HPR SZ); [lia| clear - SP16; Z.div_mod_to_equations; lia| lia
                                                                | lia|].
      intros a Ha. apply (ZdInitOkA2.shadow_client2A AI). lia. }
    split; [exact CFG'|]. split; [exact SHE'|].
    split.
    { pose proof (in_bzA NL LB LBL FK bz IZ) as IN.
      apply (ZdInitHookZcA1.hk_shz0Z AI L RNG (psa_m ps) L RNG' (psa_m ps') _ (map to_ablock NLg) (sp - 176)
               ZcHkStmtIA.zcXA mk mk' bz pv 112 HA HA' IN HPR); [| exact Z1| exact Z2| exact PV0| lia| exact SHZ].
      intros a XA. unfold ZcHkStmtIA.zcXA, PAEF_BLOCK, RERRNO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *.
      lia. }
    intros a Ha HC NX. destruct (KEEP a Ha HC NX) as [E W].
    destruct (HPR a Ha (aclient_superA NL (LB ++ LBL) FK sp (sp - 176) a ltac:(lia) HC)
                (fun X => NX (or_intror X))) as [E' W'].
    split; [rewrite E', E; reflexivity| intros X; apply W', W, X].
  Qed.

  Lemma inv_munchA : forall L RNG0 RNG ps0 ps LB LBL FK (NL : list ablk3) (m mk mk' : mem) sp lo pv (bz : ablock) W,
    midA L RNG0 RNG ps0 ps LB LBL FK NL m mk sp lo pv ->
    munch W mk mk' -> wmono psegs mk mk' -> mem_inv psegs mk' -> RtCellsA.rt_cellsA mk' -> stk psegs mk' lo (sp - 176) ->
    Forall (fun iv => (exists p A k, In (p, A, k) NL /\ A <= fst iv /\ snd iv <= A + k)
                      \/ (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= sp)) W ->
    In bz (map to_ablock LB ++ FK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bz -> amem_rng pv 112 -> 0 <= pv ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 8192 <= sp -> sp <= 2^47 ->
    midA L RNG0 RNG ps0 ps LB LBL FK NL m mk' sp lo pv.
  Proof.
    intros L RNG0 RNG ps0 ps LB LBL FK NL m mk mk' sp lo pv bz W
      (HA & SO & LE & MI & RT & ST & SZ & CFG & SHE & SHZ & KEEP) MU WM MI' RT' ST' FW IZ Z1 Z2 PVR PV0 LOA LOH LOS SP47.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (INB : forall b, In b (NL ++ LB ++ LBL) -> In (to_ablock b) (map to_ablock (NL ++ LB ++ LBL) ++ FK))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    (* the band: no store reaches a shadow byte *)
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside W x).
    { intros x Hx. clear - FW HA INB PVR LOH Hx. induction FW as [|[l h] W' Hiv FW' IH]; cbn [outside]; [exact I|].
      split; [| exact IH]. cbn [fst snd] in Hiv. intros R.
      destruct Hiv as [(p & A & k & IN & B1 & B2)|[(B1 & B2)|(B1 & B2)]].
      - apply (ZdInitOkA2.blk_bandA AI _ _ _ _ _ (p, A, k) x HA (INB _ (in_or_app _ _ _ (or_introl IN))) Hx).
        unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in PVR, Hx. lia.
      - lia. }
    unfold midA.
    split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ mk mk' _ HA MU WM _).
      eapply Forall_impl; [| exact FW]. intros [l h] Hiv. cbn [fst snd] in Hiv |- *.
      destruct Hiv as [(p & A & k & IN & B1 & B2)|[(B1 & B2)|(B1 & B2)]].
      - right; left. exists (to_ablock (p, A, k)). split; [exact (INB _ (in_or_app _ _ _ (or_introl IN)))| cbn; lia].
      - right; left. exists bz. split; [exact (in_bzA NL LB LBL FK bz IZ)| lia].
      - left; left. lia. }
    split; [exact SO|]. split; [exact LE|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
    split; [unfold stk_shz0 in *;
            exact (A_u32.shz0_munch psegs _ mk mk' (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZ MU)|].
    split; [exact (A_u32.shz0_munch psegs _ mk mk' AddrA.d_configuration_table 160 ltac:(lia) ltac:(lia)
                     ltac:(lia) BAND CFG MU)|].
    split; [exact (A_u32.shz0_munch psegs _ mk mk' (AddrA.d_z_errmsg + 48) 8 ltac:(lia) ltac:(lia)
                     ltac:(lia) BAND SHE MU)|].
    split; [exact (A_u32.shz0_munch psegs _ mk mk' pv 112 ltac:(lia) ltac:(unfold amem_rng, SHB in PVR; lia)
                     ltac:(lia) BAND SHZ MU)|].
    intros a Ha HC NX. destruct (KEEP a Ha HC NX) as [E Wv].
    assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
    split; [| intros X; apply WM, Wv, X].
    rewrite (ZdInitOkA2.munch_keep_newA AI L RNG (psa_m ps) NL (LB ++ LBL) FK mk mk mk' W sp pv a HA ltac:(lia) MU
               ltac:(eapply Forall_impl; [| exact FW]; intros [l h] Hiv; unfold ZdInitOkA2.kiv; cbn [fst snd] in *;
                     destruct Hiv as [Y|[Y|(B1 & B2)]]; [left; exact Y| right; left; exact Y| right; right; lia])
               Ha HC NP).
    exact E.
  Qed.

  (** the invariant at the first stores of the call (no grant yet: the frame and the z_stream) *)
  Lemma inv_startA : forall L RNG ps LB LBL FK (m m1 : mem) sp lo pv (bz : ablock) W,
    AHEAPa L RNG (psa_m ps) (map to_ablock (LB ++ LBL) ++ FK) m ->
    mem_inv psegs m1 -> RtCellsA.rt_cellsA m1 -> stk psegs m1 lo (sp - 176) ->
    stk_shz0 psegs m sp 8192 -> shz0 psegs m1 pv 112 ->
    munch W m m1 -> wmono psegs m m1 ->
    Forall (fun iv => (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= sp)) W ->
    In bz (map to_ablock LB ++ FK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size bz -> amem_rng pv 112 -> 0 <= pv ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + 8192 <= sp -> sp <= 2^47 ->
    midA L RNG RNG ps ps LB LBL FK [] m m1 sp lo pv.
  Proof.
    intros L RNG ps LB LBL FK m m1 sp lo pv bz W HA MI1 RT1 ST1 SZ SHZ1 MU WM FW IZ Z1 Z2 PVR PV0 LOA LOH LOS SP47.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside W x).
    { intros x Hx. clear - FW PVR LOH Hx. induction FW as [|[l h] W' Hiv FW' IH]; cbn [outside]; [exact I|].
      split; [| exact IH]. cbn [fst snd] in Hiv. intros R.
      destruct Hiv as [(B1 & B2)|(B1 & B2)]; [unfold amem_rng, SHB, HIGHMEM_LO in PVR, Hx; lia| lia]. }
    assert (HA1 : AHEAPa L RNG (psa_m ps) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HA MU WM _).
      eapply Forall_impl; [| exact FW]. intros [l h] Hiv. cbn [fst snd] in Hiv |- *.
      destruct Hiv as [(B1 & B2)|(B1 & B2)].
      - right; left. exists bz. split; [exact (in_bzA [] LB LBL FK bz IZ)| lia].
      - left; left. lia. }
    destruct (relro_shzA _ _ _ _ _ HA1) as [CFG1 SHE1].
    unfold midA. cbn [app].
    split; [exact HA1|].
    split; [reflexivity|]. split; [exact (ITreeAU2.fp_le_refl RNG)|]. split; [exact MI1|]. split; [exact RT1|].
    split; [exact ST1|].
    split; [unfold stk_shz0 in *;
            exact (A_u32.shz0_munch psegs _ m m1 (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZ MU)|].
    split; [exact CFG1|]. split; [exact SHE1|].
    split; [exact SHZ1|].
    intros a Ha HC NX.
    assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
    split; [| intros X; apply WM, X].
    exact (ZdInitOkA2.munch_keep_newA AI L RNG (psa_m ps) [] (LB ++ LBL) FK m m m1 W sp pv a HA ltac:(lia) MU
             ltac:(eapply Forall_impl; [| exact FW]; intros [l h] Hiv; unfold ZdInitOkA2.kiv; cbn [fst snd] in *;
                   destruct Hiv as [Y|(B1 & B2)]; [right; left; exact Y| right; right; lia])
             Ha HC NP).
  Qed.

  (** a grant's body across stores into other heap blocks or at or above ATOP *)
  Lemma obody_munchA : forall L RNG st (l : list ablk3) (FK : list ablock) (m0 m m' : mem)
      (o : option (aptrA * Z * list byte)) sz n W,
    AHEAPa L RNG st (map to_ablock l ++ FK) m0 ->
    (exists pre post, l = pre ++ ZdInitLibZcA.onlA o sz ++ post
       /\ Forall (fun iv => (exists blk, In blk (pre ++ post) /\ ab3_addr blk <= fst iv
                                         /\ snd iv <= ab3_addr blk + ab3_size blk)
                            \/ ATOP <= fst iv) W) ->
    ZdInitLibZcA.obodyA m o n -> Z.of_nat n <= sz ->
    munch W m m' -> wmono psegs m m' -> ZdInitLibZcA.obodyA m' o n.
  Proof.
    intros L RNG st l FK m0 m m' [[[p A] b]|] sz n W HA (pre & post & El & FW) OB SZ MU WM; [| exact I].
    destruct OB as [RW LN]. split; [| exact LN].
    subst l. cbn [ZdInitLibZcA.onlA] in HA.
    assert (INX : In (to_ablock (p, A, sz)) (map to_ablock (pre ++ [(p, A, sz)] ++ post) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; left; reflexivity).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    apply NoDup_app_remove_r in ND. rewrite map_app in ND. cbn [map app] in ND.
    apply NoDup_remove_2 in ND.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INX)
      as (XB0 & _ & XBT).
    cbn in XB0, XBT.
    eapply rw_cells_transport; [exact RW| exact MU| exact WM|].
    clear MU WM RW. induction FW as [|[l h] W' Hiv FW' IH]; cbn [disjoint_from]; [exact I|]. split; [| exact IH].
    cbn [fst snd] in Hiv. cbn [cells_size csize]. rewrite Nat.add_0_r.
    destruct Hiv as [(blk & INB & B1 & B2)|B1]; [| lia].
    assert (INB' : In (to_ablock blk) (map to_ablock (pre ++ [(p, A, sz)] ++ post) ++ FK)).
    { apply in_or_app; left. apply in_map. apply in_app_or in INB as [INB|INB];
        [apply in_or_app; left; exact INB| apply in_or_app; right; right; exact INB]. }
    assert (NE : to_ablock (p, A, sz) <> to_ablock blk).
    { intros E. apply ND. rewrite E, <- map_app. apply in_map. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA INX INB' NE)
      as DJ.
    destruct blk as [[pk Ak] nk]. unfold ab3_addr, ab3_size in B1, B2. cbn in DJ, B1, B2. lia.
  Qed.
End Mid.
