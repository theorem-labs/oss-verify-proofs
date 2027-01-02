(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan arm 12's DCOPY, layer C, r0           ;        's        split): the invariant core [midC] between
   deflateCopy's hook calls, the copy's twin of             's ZdInitMidA0.midA: the heap with the grants so far in
   front of the caller's blocks, the stack below deflateCopy's 192-byte frame (the both image, l.106942; ASan zlib 1.4: 208; 160 at 1.3.1) and the call's stack window's zero shadow,
   dest's zero shadow, and the caller's client addresses off A_copyCS.copyX pd (dest's 112 bytes, the hook's counters)
   kept. It survives a zalloc hook ([inv_hookC]) and the machine's stores between hooks ([inv_munchC]: into the grants,
   dest's z_stream or the free stack); [inv_startC] sets it up after the entry piece. The proofs are midA's. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdHeapKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA2.   (*         the lift's general lemmas, walk-free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.

(** the stack deflateCopy's whole call uses below the caller's sp, and the window of it whose shadow stays zero: its
    192-byte frame (the both image; ASan 208), then __asan_memcpy's window, the zalloc hook's stack, or free's stack under the zfree
    hook (192 + AFREE_STACK = 192 + 8192 = 8384; ASan 208 + 8192 = 8400), rounded up *)
Definition DC_STACK_C : Z := 16384.

Lemma outside_appC : forall W W' x, outside (W ++ W') x <-> outside W x /\ outside W' x.
Proof.
  induction W as [|[l h] W IH]; intros W' x; cbn [app outside]; [tauto|].
  rewrite IH. tauto.
Qed.

(** a shadow run that is zero before and after the stores (__asan_memcpy's stack window, poisoned and unpoisoned
    inside the call) can be dropped from the stores' list *)
Lemma munch_drop_shzC : forall W1 W2 (m m' : mem) P len,
  munch (W1 ++ (shadow_of P, shadow_of P + Z.of_nat (nshz P len)) :: W2) m m' ->
  shz0 psegs m P len -> shz0 psegs m' P len -> 0 <= P -> 0 < len -> P + len <= 2^47 ->
  munch (W1 ++ W2) m m'.
Proof.
  intros W1 W2 m m' P len MU SZ SZ' P0 L0 PH x OUT.
  apply outside_appC in OUT. destruct OUT as [OUT1 OUT2].
  pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR.
  destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of P)) as [LT|GE].
  { apply MU. apply outside_appC. split; [exact OUT1|]. cbn [outside]. split; [lia| exact OUT2]. }
  destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of P + Z.of_nat (nshz P len))) as [LT2|GE2].
  2: { apply MU. apply outside_appC. split; [exact OUT1|]. cbn [outside]. split; [lia| exact OUT2]. }
  (* inside the run: both memories hold a zero byte there *)
  assert (SB : SHB <= shadow_of P /\ shadow_of P + Z.of_nat (nshz P len) <= SHB + 2^44).
  { unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  set (i := Z.to_nat (bv_unsigned x - shadow_of P)).
  assert (EI : wa (shadow_of P + Z.of_nat i) = x)
    by (subst i; rewrite Z2Nat.id by lia; replace (shadow_of P + (bv_unsigned x - shadow_of P)) with (bv_unsigned x) by lia;
        unfold wa; apply Z_to_bv_bv_unsigned).
  assert (IL : (i < length (repeat (Z_to_bv 8 0) (nshz P len)))%nat) by (rewrite repeat_length; subst i; lia).
  destruct SZ as (_ & _ & R). destruct SZ' as (_ & _ & R').
  specialize (R i IL). specialize (R' i IL). rewrite EI in R, R'.
  rewrite nth_error_repeat in R, R' by (rewrite repeat_length in IL; exact IL).
  rewrite ref_mrd_overlay in R, R' by (unfold SHB in SB; lia).
  rewrite R, R'. reflexivity.
Qed.

Section Mid.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  (** a range inside a heap block of the list: its footprint, __asan_memcpy's window facts, its zero shadow, where it lies *)
  Lemma blk_rangeC : forall L RNG st LH (m : mem) (blk : ablk3) P n,
    AHEAPa L RNG st LH m -> In (to_ablock blk) LH ->
    ab3_addr blk <= P -> P + n <= ab3_addr blk + ab3_size blk -> 0 < n -> P mod 8 = 0 -> n mod 8 = 0 ->
    rng RNG P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n /\ shz0 psegs m P n
    /\ AddrAU.img_hi <= P /\ P + n <= ATOP /\ amem_rng P n /\ rng RNG (shadow_of P) (n / 8).
  Proof.
    intros L RNG st LH m [[p A] k] P n HA IN B1 B2 N0 P8 N8.
    unfold ab3_addr, ab3_size in B1, B2. cbn [fst snd] in B1, B2.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p, A, k) HA IN) as (BK & K1 & KT & A16 & R1 & R2 & SB).
    unfold ab3_addr, ab3_size in BK, K1, KT, A16, R1, R2, SB. cbn [fst snd] in BK, K1, KT, A16, R1, R2, SB.
    unfold to_ablock in IN. cbn [fst snd] in IN.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as ((N1 & N2) & _ & _ & _ & _ & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX in *.
    unfold ATOP_MAX, ATOP_MIN in *.
    assert (AMR : amem_rng P n) by (unfold amem_rng, SHB, HIGHMEM_LO; lia).
    destruct (A_icwKitA.blk_asanA RNG m RLO RHI P n RL0 RH0 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold amem_rng, SHB, HIGHMEM_LO; lia) RRW WRW) as [AW WS].
    split; [eapply rng_sub; [exact R1| lia| lia]|].
    split; [exact WS|]. split; [exact AW|].
    split; [apply (ZdEndA2.shz0_of_ablockA m A k P n SB); try lia; clear - A16; Z.div_mod_to_equations; lia|].
    split; [lia|]. split; [lia|]. split; [exact AMR|].
    eapply rng_sub; [exact R2| |];
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB;
      rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia.
  Qed.

  (** a block's shadow, the same at two memories the heap describes *)
  Lemma blk_shadow_eqC : forall L RNG RNG' st st' LH LH' (m m' : mem) (blk : ablk3) a,
    AHEAPa L RNG st LH m -> In (to_ablock blk) LH -> AHEAPa L RNG' st' LH' m' -> In (to_ablock blk) LH' ->
    ab3_addr blk <= a < ab3_addr blk + ab3_size blk ->
    m' (wa (shadow_of a)) = m (wa (shadow_of a)).
  Proof.
    intros L RNG RNG' st st' LH LH' m m' [[p A] k] a HA IN HA' IN' R.
    unfold ab3_addr, ab3_size in R. cbn [fst snd] in R.
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p, A, k) HA IN) as (BK & _ & _ & A16 & _ & _ & SB).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p, A, k) HA' IN') as (_ & _ & _ & _ & _ & _ & SB').
    unfold ab3_addr, ab3_size in BK, A16, SB, SB'. cbn [fst snd] in BK, A16, SB, SB'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    pose proof (@ATOP_hi rc) as AH. unfold ATOP_MAX in AH.
    set (g := a / 8 - A / 8).
    assert (G0 : 0 <= g) by (subst g; Z.div_mod_to_equations; lia).
    assert (G8 : 8 * g < k) by (subst g; Z.div_mod_to_equations; lia).
    assert (E : shadow_of a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + g).
    { subst g. unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. lia. }
    rewrite E, (SB g G0 G8), (SB' g G0 G8). reflexivity.
  Qed.

  (** cells of the caller's client addresses off copyX pd, read at a memory that keeps them *)
  Lemma keep_rwC : forall LBF SPk pd (m mk : mem) A cs,
    (forall a, 0 <= a < 2^64 -> aclient LBF SPk a -> ~ A_copyCS.copyX pd a ->
       mk (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs mk (wa a) <> None)) ->
    rw_cells psegs m A cs ->
    (forall x, A <= x < A + Z.of_nat (cells_size cs) -> aclient LBF SPk x /\ ~ A_copyCS.copyX pd x) ->
    rw_cells psegs mk A cs.
  Proof.
    intros LBF SPk pd m mk A cs KEEP RW K. pose proof RW as [_ (W0 & W1 & _)].
    eapply ZiRepLawsA.rw_cells_keepK; [exact RW|].
    intros x R. destruct (K x R) as [C NX]. exact (proj1 (KEEP x ltac:(lia) C NX)).
  Qed.

  (** the source's six runs at a memory that keeps the caller's client addresses off dest: each run lies in a block
      of the caller's list, apart from dest's 112 bytes and from the hook's counters (in the image) *)
  Lemma srcC_keep : forall LH0 (LBi : list ablk3) SPk pd (m mk : mem) pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
    (forall a, 0 <= a < 2^64 -> aclient LH0 SPk a -> ~ A_copyCS.copyX pd a ->
       mk (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs mk (wa a) <> None)) ->
    (forall k, In k LBi -> In (to_ablock k) LH0) ->
    srcC m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc -> 0 <= ws -> 0 <= hs -> 0 <= lb ->
    Forall (fun iv => (exists k, In k LBi /\ ab3_addr k <= fst iv /\ fst iv + snd iv <= ab3_addr k + ab3_size k)
                      /\ (pd + 112 <= fst iv \/ fst iv + snd iv <= pd) /\ AddrAU.img_hi <= fst iv)
           (srcC_ivls pv S cs ws hs lb) ->
    srcC mk pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc.
  Proof.
    intros LH0 LBi SPk pd m mk pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc KEEP INL SR W0 H0 L0 FA.
    rewrite <- (srcC_sizes pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc W0 H0 L0) in FA.
    unfold srcC in *. induction SR as [|[A cs'] l RW SR IH]; [constructor|].
    cbn [map] in FA. apply Forall_cons_iff in FA as [D FA]. cbn [fst snd] in RW, D.
    constructor; [| exact (IH FA)]. cbn [fst snd].
    destruct D as ((k & IK & K1 & K2) & AP & IH0).
    eapply keep_rwC; [exact KEEP| exact RW|]. intros x Hx.
    split.
    - right; right; left. exists (to_ablock k). split; [exact (INL k IK)|].
      destruct k as [[pk Ak] nk]. unfold ab3_addr, ab3_size in K1, K2. cbn in K1, K2 |- *. lia.
    - unfold A_copyCS.copyX, LibRepA.fp_strmA, A_hookStmt.hook_XA. unfold PAEF_BLOCK. lia.
  Qed.

  Definition midC (L : alayout) (RNG0 RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ps0 ps : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock)
      (NL : list ablk3) (m mk : mem) (sp lo pd : Z) : Prop :=
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m ps) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ LB ++ LBL) ++ FK) mk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG0 RNG /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk lo (sp - 192)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk sp DC_STACK_C /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk pd 112
    /\ (forall a, 0 <= a < 2^64 -> aclient (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) sp a -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copyX pd a ->
          mk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).

  Lemma inv_hookC : forall L RNG0 RNG RNG' ps0 ps ps' LB LBL FK (NL NLg : list ablk3) (m mk mk' : mem) sp lo pd
      (bz : ablk3),
    midC L RNG0 RNG ps0 ps LB LBL FK NL m mk sp lo pd ->
    AHEAPa L RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m ps') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock NLg ++ map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ LB ++ LBL) ++ FK) mk' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG RNG' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mk' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk' lo (sp - 192) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hpresA CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ LB ++ LBL) ++ FK) (sp - 192) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA mk mk' ->
    In bz LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz -> pd mod 8 = 0 ->
    0 <= pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + DC_STACK_C <= sp -> sp <= 2^47 -> sp mod 16 = 0 ->
    midC L RNG0 RNG' ps0 ps' LB LBL FK (NLg ++ NL) m mk' sp lo pd.
  Proof.
    intros L RNG0 RNG RNG' ps0 ps ps' LB LBL FK NL NLg m mk mk' sp lo pd bz
      (HA & SO & LE & MI & RT & ST & SZ & SHZ & KEEP) HA' SO' LE' MI' RT' ST' HPR IZ Z1 Z2 PD8
      PD0 LOA LOS SP47 SP16.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold DC_STACK_C in *.
    unfold midC.
    split.
    { replace (map to_ablock ((NLg ++ NL) ++ LB ++ LBL) ++ FK)
        with (map to_ablock NLg ++ map to_ablock (NL ++ LB ++ LBL) ++ FK)
        by (rewrite !map_app, <- !app_assoc; reflexivity).
      exact HA'. }
    split; [rewrite SO'; exact SO|].
    split; [exact (ITreeAU2.fp_le_trans _ _ _ LE LE')|].
    split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
    split.
    { (* the stack window's shadow: client addresses, off the hook's counters *)
      unfold stk_shz0 in *.
      apply (ZdHeapKitA.hk_shz_clientA AI _ _ mk mk' (sp - 16384) 16384 HPR SZ);
        [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| lia|].
      intros a Ha. apply (ZdHeapKitA.shadow_client2A AI). lia. }
    split.
    { (* dest's shadow: pinned by its heap block *)
      destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2.
      assert (IN : In (to_ablock (pz, Az, nz)) (map to_ablock (NL ++ LB ++ LBL) ++ FK)).
      { apply in_or_app; left. apply in_map. apply in_or_app; right. apply in_or_app; left. exact IZ. }
      eapply ZiRepLawsA.shz0_keepK; [lia| exact PD8| lia| exact SHZ|]. intros a Ha.
      exact (proj1 (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pz Az nz a HA IN HA'
                      (in_or_app _ _ _ (or_intror IN)) ltac:(lia))). }
    intros a Ha HC NX. destruct (KEEP a Ha HC NX) as [E W].
    destruct (HPR a Ha (ZdHeapKitA.aclient_superA AI NL (LB ++ LBL) FK sp (sp - 192) a ltac:(lia) HC)
                (fun X => NX (or_intror X))) as [E' W'].
    split; [rewrite E', E; reflexivity| intros X; apply W', W, X].
  Qed.

  Lemma inv_munchC : forall L RNG0 RNG ps0 ps LB LBL FK (NL : list ablk3) (m mk mk' : mem) sp lo pd (bz : ablk3) W,
    midC L RNG0 RNG ps0 ps LB LBL FK NL m mk sp lo pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W mk mk' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk mk' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mk' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mk' lo (sp - 192) ->
    Forall (fun iv => (exists p A k, In (p, A, k) NL /\ A <= fst iv /\ snd iv <= A + k)
                      \/ (pd <= fst iv /\ snd iv <= pd + 112) \/ (lo <= fst iv /\ snd iv <= sp)) W ->
    In bz LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pd 112 -> 0 <= pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + DC_STACK_C <= sp -> sp <= 2^47 ->
    midC L RNG0 RNG ps0 ps LB LBL FK NL m mk' sp lo pd.
  Proof.
    intros L RNG0 RNG ps0 ps LB LBL FK NL m mk mk' sp lo pd bz W
      (HA & SO & LE & MI & RT & ST & SZ & SHZ & KEEP) MU WM MI' RT' ST' FW IZ Z1 Z2 PDR PD0 LOA LOH LOS SP47.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold DC_STACK_C in *.
    assert (INB : forall b, In b (NL ++ LB ++ LBL) -> In (to_ablock b) (map to_ablock (NL ++ LB ++ LBL) ++ FK))
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    (* the band: no store reaches a shadow byte *)
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside W x).
    { intros x Hx. clear - FW HA INB PDR LOH Hx. induction FW as [|[l h] W' Hiv FW' IH]; cbn [outside]; [exact I|].
      split; [| exact IH]. cbn [fst snd] in Hiv. intros R.
      destruct Hiv as [(p & A & k & IN & B1 & B2)|[(B1 & B2)|(B1 & B2)]].
      - apply (ZdHeapKitA.blk_bandA AI _ _ _ _ _ (p, A, k) x HA (INB _ (in_or_app _ _ _ (or_introl IN))) Hx).
        unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - unfold amem_rng, SHB, HIGHMEM_LO in PDR, Hx. lia.
      - lia. }
    unfold midC.
    split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ mk mk' _ HA MU WM _).
      eapply Forall_impl; [| exact FW]. intros [l h] Hiv. cbn [fst snd] in Hiv |- *.
      destruct Hiv as [(p & A & k & IN & B1 & B2)|[(B1 & B2)|(B1 & B2)]].
      - right; left. exists (to_ablock (p, A, k)). split; [exact (INB _ (in_or_app _ _ _ (or_introl IN)))| cbn; lia].
      - right; left. exists (to_ablock bz).
        split; [apply INB; apply in_or_app; right; apply in_or_app; left; exact IZ|].
        destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2. cbn. lia.
      - left; left. lia. }
    split; [exact SO|]. split; [exact LE|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
    split; [unfold stk_shz0 in *;
            exact (A_u32.shz0_munch psegs _ mk mk' (sp - 16384) 16384 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZ MU)|].
    split; [exact (A_u32.shz0_munch psegs _ mk mk' pd 112 ltac:(lia) ltac:(unfold amem_rng, SHB in PDR; lia)
                     ltac:(lia) BAND SHZ MU)|].
    intros a Ha HC NX. destruct (KEEP a Ha HC NX) as [E Wv].
    assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
    split; [| intros X; apply WM, Wv, X].
    rewrite (ZdHeapKitA.munch_keep_newA AI L RNG (psa_m ps) NL (LB ++ LBL) FK mk mk mk' W sp pd a HA ltac:(lia) MU
               ltac:(eapply Forall_impl; [| exact FW]; intros [l h] Hiv; unfold ZdHeapKitA.kiv; cbn [fst snd] in *;
                     destruct Hiv as [Y|[Y|(B1 & B2)]]; [left; exact Y| right; left; exact Y| right; right; lia])
               Ha HC NP).
    exact E.
  Qed.

  (** the invariant after the entry piece (no grant yet: the frame and dest's z_stream written) *)
  Lemma inv_startC : forall L RNG ps LB LBL FK (m m1 : mem) sp lo pd (bz : ablk3) W,
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m ps) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 lo (sp - 192) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp DC_STACK_C -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 pd 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m1 ->
    Forall (fun iv => (pd <= fst iv /\ snd iv <= pd + 112) \/ (lo <= fst iv /\ snd iv <= sp)) W ->
    In bz LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pd 112 -> 0 <= pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + DC_STACK_C <= sp -> sp <= 2^47 ->
    midC L RNG RNG ps ps LB LBL FK [] m m1 sp lo pd.
  Proof.
    intros L RNG ps LB LBL FK m m1 sp lo pd bz W HA MI1 RT1 ST1 SZ SHZ1 MU WM FW IZ Z1 Z2 PDR PD0 LOA LOH LOS SP47.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    unfold DC_STACK_C in *.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside W x).
    { intros x Hx. clear - FW PDR LOH Hx. induction FW as [|[l h] W' Hiv FW' IH]; cbn [outside]; [exact I|].
      split; [| exact IH]. cbn [fst snd] in Hiv. intros R.
      destruct Hiv as [(B1 & B2)|(B1 & B2)]; [unfold amem_rng, SHB, HIGHMEM_LO in PDR, Hx; lia| lia]. }
    assert (HA1 : AHEAPa L RNG (psa_m ps) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HA MU WM _).
      eapply Forall_impl; [| exact FW]. intros [l h] Hiv. cbn [fst snd] in Hiv |- *.
      destruct Hiv as [(B1 & B2)|(B1 & B2)].
      - right; left. exists (to_ablock bz).
        split; [apply in_or_app; left; apply in_map; apply in_or_app; left; exact IZ|].
        destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2. cbn. lia.
      - left; left. lia. }
    unfold midC. cbn [app].
    split; [exact HA1|].
    split; [reflexivity|]. split; [exact (ITreeAU2.fp_le_refl RNG)|]. split; [exact MI1|]. split; [exact RT1|].
    split; [exact ST1|].
    split; [unfold stk_shz0 in *;
            exact (A_u32.shz0_munch psegs _ m m1 (sp - 16384) 16384 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZ MU)|].
    split; [exact SHZ1|].
    intros a Ha HC NX.
    assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
    split; [| intros X; apply WM, X].
    exact (ZdHeapKitA.munch_keep_newA AI L RNG (psa_m ps) [] (LB ++ LBL) FK m m m1 W sp pd a HA ltac:(lia) MU
             ltac:(eapply Forall_impl; [| exact FW]; intros [l h] Hiv; unfold ZdHeapKitA.kiv; cbn [fst snd] in *;
                   destruct Hiv as [Y|(B1 & B2)]; [right; left; exact Y| right; right; lia])
             Ha HC NP).
  Qed.
End Mid.
