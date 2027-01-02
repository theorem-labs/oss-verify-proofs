(*                      (                            , DCOPY;                          ; not on         's D2W lists, its
   word       ): D17b/DUAU/Tr2/Zd/ZdHeapKitA.v, the AU edition. ROUTE: the 11-15 Both route (port_r4 +             +
   retarget_r5; 0 REVIEW) builds but one sentence is 3.67 s (    gate 2.0 s). The ASan r2 text (placed: the Both text +     
   speed edits: sizes by conversion, not by cbn) was relabelled by               r14 (path rewrites 52; REVIEW-VOCAB 1 on the
   ArmStmtA import: the names used resolve on AU, as the Both-route port's rc 0 shows); its diff against the Both-route port
   is ONLY those speed hunks + qualifier spelling + Require layout (same modules). Walk-free (heap / keep lemmas).
   LITERALS (                   relabel rule;                 ): NONE comes from image data (no string length, table entry or
   .rodata constant). They are: layout bounds 2^44 / 2^47 / 2^64; alignment / arithmetic 2 / 4 / 8; zlib struct sizes 112
   (z_stream) and 5968 (deflate_state = AU D6A/DS6a.ds6a_SIZE); the     statics' extents PAEF_BLOCK + 24 and PAEF_EXT + 4096,
   checked against AU AddrAU: the block is d_tramp_armed (1) / bits32 (+4, 4) / n (+8, 4) / ext_len (+16, 8), ending at +24,
   and dz_tramp_ext = 4096 (AU DAUImg PAEF_EXT_MAX).
   Below, the ASan text's header, unchanged:        (zlib 1.4,           ; NEW): the general heap and keep lemmas of deflateInit2_'s ASan lift, copied word for
   word into a walk-free text, so deflateCopy's layer C (A_dcMidC .. A_dcTopC) no longer loads the lift itself
   (ZdInitOkA2 / ZdInitOkA1 / ZdInitMidA0 / ZdInitTopA1 / ZdInitTopA2 wait on DU/Zd/ZdInitRepU and on the reset walk).
   Nothing here names a walk, a deflate state or a z_stream:
   - from ZdInitOkA2: [                ], [nodup_app_notinA], Section NewBlk ([in_oldA], [blk_bandA],
     [aclient_split2A], [newblk_not_clientA], [kiv], [munch_keep_newA], [shadow_client2A], [aclient_lower2A],
     [               ]);
   - from ZdInitMidA0: [aclient_superA], [hk_shz_clientA];
   - from ZdInitOkA1: [bmap5A], [apart_oneA], [all_apart_blocksA];
   - from ZdInitTopA1 / ZdInitTopA2: [di_restA], [di_log_consA], [sd_alloc_n_self0A]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitHookU ZdInitModelU ZdEndWalkU.   (* model only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).

(**          's cells across a store that misses them (                       , restated: that file's cone is large) *)
Lemma aef_cells_munchI : forall W (m m' : word -> option byte) (d : DS),
  aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' ->
  (forall X n, (PAEF_BLOCK <= X /\ X + n <= PAEF_BLOCK + 24) \/ (PAEF_EXT <= X /\ X + n <= PAEF_EXT + 4096) -> disjoint_from W X n) ->
  aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (A1 & A2 & A3 & (rest & RL & A4)) MU WM DJ.
  split; [eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  (* speed (    ): the extent cell's size by conversion, not by cbn (cbn unfolds the schedule inside it; 3.8 s) *)
  exists rest. split; [exact RL|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM| apply DJ; right;
    match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end; lia].
Qed.

Lemma nodup_app_notinA {X : Type} : forall (l1 l2 : list X) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct H1 as [<-|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND H1 H2)].
Qed.

(** the grants and the caller's client addresses: the new blocks [NL] sit in front of the caller's [OB] *)
Section NewBlk.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  Lemma in_oldA : forall (NL OB : list ablk3) (FK : list ablock) b,
    In b (map to_ablock OB ++ FK) -> In b (map to_ablock (NL ++ OB) ++ FK).
  Proof. intros NL OB FK b Hb. rewrite map_app, <- app_assoc. apply in_or_app. right. exact Hb. Qed.

  (** a heap block lies off the shadow band *)
  Lemma blk_bandA : forall L RNG st LB (m : mem) (blk : ablk3) x, AHEAPa L RNG st LB m -> In (to_ablock blk) LB ->
    SHB <= x < HIGHMEM_LO -> ~ (ab3_addr blk <= x < ab3_addr blk + ab3_size blk).
  Proof.
    intros L RNG st LB m [[p A] k] x HP IN X R. unfold to_ablock, ab3_addr, ab3_size in IN, R. cbn [fst snd] in IN, R.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP IN)
      as (_ & (ABK & _) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold SHB, HIGHMEM_LO in X. lia.
  Qed.

  (** a client address of the caller's heap at SP is at or above SP, or below ATOP *)
  Lemma aclient_split2A : forall L RNG st (NL OB : list ablk3) (FK : list ablock) (m : mem) SP a,
    AHEAPa L RNG st (map to_ablock (NL ++ OB) ++ FK) m -> aclient (map to_ablock OB ++ FK) SP a -> SP <= a \/ a < ATOP.
  Proof.
    intros L RNG st NL OB FK m SP a HP X. pose proof (@ATOP_lo rc) as AL.
    destruct X as [X|[X|[X|X]]]; [left; lia| right| right| right].
    - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
    - destruct X as (b & Hb & R).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (in_oldA NL OB FK b Hb))
        as (_ & _ & B). lia.
    - destruct X as (a' & Ha' & ->).
      assert (A47 : a' < 2^47).
      { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A & n & Hin & R)]]; [lia| |].
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_oldA NL OB FK _ Hin)) as (_ & _ & B).
          cbn in B. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  Qed.

  (** a new block's bytes are no client address of the caller's heap *)
  Lemma newblk_not_clientA : forall L RNG st (NL OB : list ablk3) (FK : list ablock) (m : mem) p A k SP a,
    AHEAPa L RNG st (map to_ablock (NL ++ OB) ++ FK) m -> In (p, A, k) NL -> ATOP <= SP -> A <= a < A + k ->
    ~ aclient (map to_ablock OB ++ FK) SP a.
  Proof.
    intros L RNG st NL OB FK m p A k SP a HP IN SPT R HC.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (INB : In (to_ablock (p, A, k)) (map to_ablock (NL ++ OB) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact IN).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP INB)
      as (_ & (ABK & _) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INB) as (_ & _ & BT).
    unfold to_ablock in BT. cbn in BT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    destruct HC as [X|[X|[X|X]]].
    - lia.
    - destruct X as (iv & Hiv & R'). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
    - destruct X as (bb & Hbb & R').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (NE : to_ablock (p, A, k) <> bb).
      { intros <-. rewrite map_app, <- app_assoc in ND.
        apply (nodup_app_notinA (map to_ablock NL) (map to_ablock OB ++ FK) (to_ablock (p, A, k)) ND); [| exact Hbb].
        apply in_map. exact IN. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INB
                    (in_oldA NL OB FK bb Hbb) NE) as DJ.
      unfold to_ablock in DJ. cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      lia.
    - destruct X as (a' & Ha' & ->).
      assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [Ha'|[(iv & Hiv & R')|(cls & A1 & n1 & Hin & R')]]; [lia| |].
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_oldA NL OB FK _ Hin)) as (B0 & _ & B).
          cbn in B0, B. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in R.
      rewrite Z.shiftr_div_pow2 in R by lia. Z.div_mod_to_equations. lia.
  Qed.

  (** an interval of a store that keeps the caller's client addresses: inside a new block, inside the z_stream, or
      on the free stack *)
  Definition kiv (NL : list ablk3) (pv SP : Z) (iv : Z * Z) : Prop :=
    (exists p A k, In (p, A, k) NL /\ A <= fst iv /\ snd iv <= A + k)
    \/ (pv <= fst iv /\ snd iv <= pv + 112) \/ (ATOP <= fst iv /\ snd iv <= SP).

  (** a store into new blocks, the z_stream and the free stack keeps the caller's client addresses off the z_stream *)
  Lemma munch_keep_newA : forall L RNG st (NL OB : list ablk3) (FK : list ablock) (mh m m' : mem) W SP pv a,
    AHEAPa L RNG st (map to_ablock (NL ++ OB) ++ FK) mh -> ATOP <= SP -> munch W m m' -> Forall (kiv NL pv SP) W ->
    0 <= a < 2^64 -> aclient (map to_ablock OB ++ FK) SP a -> ~ (pv <= a < pv + 112) ->
    m' (wa a) = m (wa a).
  Proof.
    intros L RNG st NL OB FK mh m m' W SP pv a HP SPT MU FW Ha HC NP.
    apply MU. rewrite Mem.wa_unsigned by lia. clear MU.
    pose proof (aclient_split2A L RNG st NL OB FK mh SP a HP HC) as SPL.
    induction FW as [|[l h] W' Hiv FW' IH]; cbn [outside]; [exact I|]. split; [|exact IH].
    unfold kiv in Hiv. cbn [fst snd] in Hiv. intros R.
    destruct Hiv as [(p & A & k & IN & B1 & B2)|[(B1 & B2)|(B1 & B2)]].
    - exact (newblk_not_clientA L RNG st NL OB FK mh p A k SP a HP IN SPT ltac:(lia) HC).
    - apply NP. lia.
    - lia.
  Qed.

  (** the shadow of a stack address is a client address *)
  Lemma shadow_client2A : forall LB SP a, ATOP <= a < 2^47 -> aclient LB SP (shadow_of a).
  Proof.
    intros LB SP a Ha. right; right; right. exists a. split; [left; exact Ha|].
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
    lia.
  Qed.

  Lemma aclient_lower2A : forall LB SP SP' a, SP' <= SP -> aclient LB SP a -> aclient LB SP' a.
  Proof. intros LB SP SP' a H [X|X]; [left; lia| right; exact X]. Qed.

  (**          's cells lie in the image's client ranges (hook_ciA): a store that keeps the client addresses keeps
      them (                      , restated) *)
  Lemma aef_cells_presO : forall LB SP (m m' : mem) (d : DS),
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    intros LB SP m m' d (A1 & A2 & A3 & (rest & RL & A4)) (_ & (iv1 & Hiv1 & I1 & I2) & (iv2 & Hiv2 & J1 & J2)) PR.
    assert (K : forall X cs, rw_cells psegs m X cs ->
              (forall x, X <= x < X + Z.of_nat (cells_size cs) ->
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI x) ->
              rw_cells psegs m' X cs).
    { intros X cs H HX. pose proof H as [_ (W0 & W1 & _)].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.rw_cells_keepK; [exact H|].
      intros x R. exact (proj1 (PR x ltac:(lia) (or_intror (or_introl (HX x R))))). }
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in *.
    split; [apply K; [exact A1|]; intros x Hx; exists iv1; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat] in Hx;
            split; [exact Hiv1| lia]|].
    split; [apply K; [exact A2|]; intros x Hx; exists iv1;
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; split; [exact Hiv1| lia]|].
    split; [apply K; [exact A3|]; intros x Hx; exists iv1;
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; split; [exact Hiv1| lia]|].
    exists rest. split; [exact RL|]. apply K; [exact A4|]. intros x Hx. exists iv2.
    match type of Hx with context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 in Hx end.
    split; [exact Hiv2| lia].   (* speed (    ): the size by conversion, not by cbn (2.2 s) *)
  Qed.

  Lemma aclient_superA : forall (NL OB : list ablk3) (FK : list ablock) SP SP' a, SP' <= SP ->
    aclient (map to_ablock OB ++ FK) SP a -> aclient (map to_ablock (NL ++ OB) ++ FK) SP' a.
  Proof.
    intros NL OB FK SP SP' a LE [X|[X|[X|X]]].
    - left. lia.
    - right; left. exact X.
    - right; right; left. destruct X as (b & Hb & R). exists b. split; [exact (in_oldA NL OB FK b Hb)| exact R].
    - right; right; right. destruct X as (a' & Ha' & E). exists a'. split; [| exact E].
      destruct Ha' as [Y|[Y|(cls & A & n & Hin & R)]]; [left; exact Y| right; left; exact Y|].
      right; right. exists cls, A, n. split; [exact (in_oldA NL OB FK _ Hin)| exact R].
  Qed.

  (** a shadow-zero range whose shadow bytes are client addresses, across a store keeping them off hook_XA *)
  Lemma hk_shz_clientA : forall LH SP (m m' : mem) P len,
    A_hookStmt.hpresA CI LH SP A_hookStmt.hook_XA m m' -> shz0 psegs m P len ->
    0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2^47 ->
    (forall a, P <= a < P + len -> aclient LH SP (shadow_of a)) -> shz0 psegs m' P len.
  Proof.
    intros LH SP m m' P len HPR SZ P0 P8 L0 PH CL.
    eapply ZiRepLawsA.shz0_keepK; [exact P0| exact P8| exact L0| exact SZ|]. intros a Ha.
    assert (SR : SHB <= shadow_of a < SHB + 2^44)
      by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    refine (proj1 (HPR (shadow_of a) ltac:(unfold SHB in SR; lia) (CL a Ha) _)).
    unfold A_hookStmt.hook_XA, PAEF_BLOCK, SHB in *. lia.
  Qed.

End NewBlk.

(** the table with five entries in front names them *)
Lemma bmap5A : forall (b4 b3 b2 b1 b0 : N) (q4 q3 q2 q1 q0 : aptrA * Z) (k4 k3 k2 k1 k0 : ablk3) bl LBL,
  List.NoDup [b4; b3; b2; b1; b0] ->
  let BL := (b4, q4) :: (b3, q3) :: (b2, q2) :: (b1, q1) :: (b0, q0) :: bl in
  let LL := k4 :: k3 :: k2 :: k1 :: k0 :: LBL in
  bmapA BL LL b4 = Some k4 /\ bmapA BL LL b3 = Some k3 /\ bmapA BL LL b2 = Some k2 /\ bmapA BL LL b1 = Some k1
  /\ bmapA BL LL b0 = Some k0.
Proof.
  intros b4 b3 b2 b1 b0 q4 q3 q2 q1 q0 k4 k3 k2 k1 k0 bl LBL ND BL LL.
  apply NoDup_cons_iff in ND as [N4 ND]. apply NoDup_cons_iff in ND as [N3 ND].
  apply NoDup_cons_iff in ND as [N2 ND]. apply NoDup_cons_iff in ND as [N1 _].
  cbn [In] in N4, N3, N2, N1.
  subst BL LL. destruct q4, q3, q2, q1, q0. cbn [bmapA].
  rewrite !N.eqb_refl.
  repeat match goal with |- context [N.eqb ?x ?y] =>
    let E := fresh in destruct (N.eqb_spec x y) as [E|E]; [subst; tauto|] end.
  repeat split.
Qed.

Section Kit.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** one range against the later ones *)
  Lemma apart_oneA : forall L RNG st LB (m : mem) (b : ablk3) (ra rn : Z) (bs : list ablk3) (rs : list (Z * Z)),
    AHEAPa L RNG st LB m -> In (to_ablock b) LB -> (forall b', In b' bs -> In (to_ablock b') LB) ->
    ~ In (to_ablock b) (map to_ablock bs) ->
    ab3_addr b <= ra -> ra + rn <= ab3_addr b + ab3_size b -> 0 <= rn ->
    Forall2 (fun b r => ab3_addr b <= fst r /\ fst r + snd r <= ab3_addr b + ab3_size b /\ 0 <= snd r) bs rs ->
    Forall (fun bk => ra + rn <= fst bk \/ fst bk + snd bk <= ra) rs.
  Proof.
    intros L RNG st LB m b ra rn bs rs HA IB IN NI R1 R2 R3 F2.
    induction F2 as [|b' r' bs' rs' Hbr' F2' IH']; [constructor|].
    constructor.
    - assert (NE : to_ablock b <> to_ablock b') by (intros E; apply NI; left; rewrite E; reflexivity).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA
                    IB (IN b' (or_introl eq_refl)) NE) as DJ.
      destruct b as [[p A] n], b' as [[p' A'] n']. unfold ab3_addr, ab3_size in *. cbn in DJ, Hbr', R1, R2 |- *. lia.
    - apply IH'; [intros x Hx; apply IN; right; exact Hx| intros X; apply NI; right; exact X].
  Qed.

  (** ranges inside distinct listed heap blocks are pairwise apart *)
  Lemma all_apart_blocksA : forall L RNG st LB (m : mem) (bs : list ablk3) (rs : list (Z * Z)),
    AHEAPa L RNG st LB m -> (forall b, In b bs -> In (to_ablock b) LB) -> List.NoDup (map to_ablock bs) ->
    Forall2 (fun b r => ab3_addr b <= fst r /\ fst r + snd r <= ab3_addr b + ab3_size b /\ 0 <= snd r) bs rs ->
    ZdRepA.all_apartA rs.
  Proof.
    intros L RNG st LB m bs rs HA IN ND F2. induction F2 as [|b r bs rs Hbr F2 IH]; [exact I|].
    destruct r as [ra rn]. cbn [ZdRepA.all_apartA map fst snd] in *. apply NoDup_cons_iff in ND as [NI ND].
    destruct Hbr as (R1 & R2 & R3).
    split; [| apply IH; [intros b' Hb'; apply IN; right; exact Hb'| exact ND]].
    exact (apart_oneA L RNG st LB m b ra rn bs rs HA (IN b (or_introl eq_refl)) (fun b' H => IN b' (or_intror H)) NI
             R1 R2 R3 F2).
  Qed.

End Kit.

(** the model's log after the state's event (U's ZdInitLibU.di_rest) *)
Definition di_restA (bit : Z -> bool) (n ws hs lbs : Z) : list zev :=
  [ZdInitHookU.zev_of (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n) ws 2;
   ZdInitHookU.zev_of (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n) ws 2;
   ZdInitHookU.zev_of (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n) hs 2;
   ZdInitHookU.zev_of (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n) lbs 4]
  ++ (if ZdInitModelU.anyd bit n
      then ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n)) ++ [ZF (Z.to_N n)]
      else []).

Lemma di_log_consA : forall bit n ws hs lbs,
  ZdInitModelU.di_log bit n ws hs lbs
  = ZdInitHookU.zev_of (bit n) n 1 5968 :: (if bit n then [] else di_restA bit n ws hs lbs).
Proof. intros bit n ws hs lbs. unfold ZdInitModelU.di_log, di_restA. destruct (bit n); reflexivity. Qed.


Lemma sd_alloc_n_self0A : forall (d : DS), sd_alloc_n d (d_alloc_n d) = d.
Proof. intros []; reflexivity. Qed.

