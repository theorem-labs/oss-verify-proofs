(*                        (the RTlsA ed.2 round,            ): DUAU edition for D17b/DUAU/Tr2/RTlsA ed.2          (rauxv_okA keeps its name and arity; its body is the 7706-true form). PROOF-ONLY: the rauxv_okA binders are auvs / aur and LN comes from Lib.Arr.u64s_length (as in the DUA editions); no statement changed. SUPERSEDES                                   *)
(*                      (                     ;            's              , statements APPROVED       ; api r2         
   ASAN+UBSAN, pin             82286177, lps         ): D17b/DUAU/Tr2/Sp/ArmBandA.v, the AU kit for the arms that unpoison
   their locals (AU arms 1, 2, 4, 7, 9, 11, 17, 24): target_run's fake-frame locals band [ac_fr F + 32, ac_fr F + 480) and its
   shadow band [shadow_of (ac_fr F) + 4, + 60) (pscratchA's fkband_cells, the shadow of exactly that locals band) are the
   ARMS' (ArmStmtA), so the opened invariant MemInvAo rides through a write confined to them:
     bandA F W (the windows' shape), minvo_bandA / minvc_bandA (the invariant kept),
     winArmShA F (= winArmA F plus the shadow band), presFA_bandA (a band write is a presFA over winArmShA),
     presFA_band_closeA (presFA over winArmShA is presFA over winArmA: arm_postA's form).
   PREMISE CHANGES against the        text (sent to             before publishing):
     presFA_bandA takes the heap's block facts, AHEAP at SOME memory m0 (a heap block of the caller is apart from
       target_run's fake frame only by AI_blocks_disjoint) and actx_siteA F (the memory map of the frame);
     presFA_band_closeA takes actx_siteA F and NOT the two fkband_cells facts: no byte of the shadow band is a client
       address under either window (the band lies in the shadow region, above every client app byte below it and below
       the stack; the shadow of a client byte outside the locals band is outside the shadow band), so the two presFA
       forms are the same.
     Both changes APPROVED by                     NOTE FOR USERS: presFA over winArmA therefore never protects the shadow
     band; re-establishing pscratchA's fkband_cells at the join stays the arm's own job (its re-poison; AU arm 24's at
     target_run+0x3590).
   SOUNDNESS (                  ): AHEAP is abstract; AI_frame allows munch windows over aclient_range, whose third disjunct is
   the shadow of a fake block's interior: no second owner pins the band.
   Route: the transports of A_minvA (         ; its Section Transports over warmA windows), restated over bandA windows;
   the separations by LayoutA's memory map (the shadow band lies in (KLS, HIGHMEM_LO), every client app byte outside it),
   AI_blocks_disjoint (target_run's fake block apart from every heap block) and the granule alignment of the frame
   (shadow_of x is in the shadow band exactly when x is in the locals band). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module MA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.

(** the windows: inside target_run's locals band [ac_fr F + 32, + 480) or its shadow band [shadow_of (ac_fr F) + 4, + 60) *)
Definition bandA (F : actxA) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (ac_fr F + 32 <= fst iv /\ snd iv <= ac_fr F + 480)
                            \/ (shadow_of (ac_fr F) + 4 <= fst iv /\ snd iv <= shadow_of (ac_fr F) + 60)) W.

(** winArmA plus the shadow band *)
Definition winArmShA (F : actxA) (a : Z) : Prop :=
  winArmA F a \/ (shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60).

(** the master separation: a range apart from both bands is apart from every bandA window *)
Lemma band_disjoint : forall F W A n, bandA F W ->
  (A + n <= ac_fr F + 32 \/ ac_fr F + 480 <= A) ->
  (A + n <= shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= A) ->
  disjoint_from W A n.
Proof.
  intros F W A n BW H1 H2. induction W as [|[l h] W IH]; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in BW. destruct BW as [B BW]. cbn [fst snd] in B.
  split; [| exact (IH BW)]. lia.
Qed.

(** a byte outside both bands is outside every bandA window *)
Lemma band_outside : forall F W x, bandA F W ->
  (x < ac_fr F + 32 \/ ac_fr F + 480 <= x) -> (x < shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= x) ->
  outside W x.
Proof.
  intros F W x BW H1 H2. induction W as [|[l h] W IH]; cbn [outside]; [exact I|].
  apply Forall_cons_iff in BW. destruct BW as [B BW]. cbn [fst snd] in B.
  split; [lia| exact (IH BW)].
Qed.

(** the memory map's constants, for lia *)
#[local] Ltac mmap :=
  unfold LayoutA.amem_rng, AB.ablk, ShadowA.SHB, LayoutA.HIGHMEM_LO, AB.KLS, AB.AIMG_HI in *.

(** the granules: the shadow of x is in the shadow band exactly when x is in the locals band (fr 8-aligned) *)
Lemma shband_of : forall fr x, fr = 8 * (fr / 8) ->
  shadow_of fr + 4 <= shadow_of x < shadow_of fr + 60 -> fr + 32 <= x < fr + 480.
Proof.
  intros fr x F8 H. rewrite !MA.shadow_of_div in H. pose proof (MA.div8_bounds x). lia.
Qed.

Section Frame.
  Context {rc : runConstT}.

  (** target_run's fake frame, from actx_siteA *)
  Lemma frA_facts : forall F, actx_siteA F ->
    exists cf, In (AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf)) (ac_fk F) /\ 1128 <= AF.fk_fsize cf
               /\ AB.ablk (ac_fr F) (ac_fr F + AF.fk_fsize cf) /\ ac_fr F = 8 * (ac_fr F / 8).
  Proof.
    intros F AOK. pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & _).
    destruct VLOC0 as (cf & INF & VSZ). exists cf. split; [exact INF|].
    split; [unfold A_V_OFF, A_V_SIZE in VSZ; lia|].
    pose proof (FKA _ INF) as FK. cbn [AB.ab_addr AB.ab_size] in FK. split; [exact FK|].
    clear - FR32. Z.div_mod_to_equations. lia.
  Qed.

  (** the shadow band in the shadow region (KLS, HIGHMEM_LO), the frame above the image and below ATOP, the stack above ATOP *)
  Lemma shbA_bounds : forall F, actx_siteA F ->
    AB.KLS < shadow_of (ac_fr F) + 4 /\ shadow_of (ac_fr F) + 60 <= HIGHMEM_LO /\ AddrAU.img_hi <= ac_fr F
    /\ ac_fr F + 1128 <= ATOP /\ ATOP + 4096 <= ac_lo F /\ ac_lo F + 131072 <= ac_sp F /\ ac_sp F + 536 <= ac_ab F
    /\ ac_ab F <= 2^47.
  Proof.
    intros F AOK. destruct (frA_facts F AOK) as (cf & INF & FS & FB & F8).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _). unfold ARM_STACK_A in ALS.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    rewrite MA.shadow_of_div. mmap. lia.
  Qed.

  (** no shadow-band byte is a client byte: not at/above sp, not in an ablk block *)
  Lemma shband_not_client : forall F a, actx_siteA F ->
    (ac_sp F <= a \/ (exists lo hi, AB.ablk lo hi /\ lo <= a < hi)) ->
    ~ (shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60).
  Proof.
    intros F a AOK CA [H1 H2]. pose proof (shbA_bounds F AOK) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8).
    pose proof (@ATOP_lo rc) as AL. destruct CA as [CA|(lo & hi & AK & R)]; mmap; lia.
  Qed.

  (** presFA over winArmA is presFA over winArmShA: the extra window holds no client address *)
  Lemma aclient_winArmShA : forall AI F a, actx_siteA F -> aclientA AI F (winArmA F) a -> aclientA AI F (winArmShA F) a.
  Proof.
    intros AI F a AOK HC. pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    unfold aclientA, winArmShA in *.
    destruct HC as [[H1 H2]|[HB|[(b & Hb & Hr & NW)|[HI|(a' & Ha' & NW & ->)]]]].
    - left. split; [exact H1|]. intros [X|X]; [exact (H2 X)|].
      exact (shband_not_client F a AOK (or_introl (proj1 H1)) X).
    - right; left; exact HB.
    - right; right; left. exists b. split; [exact Hb|]. split; [exact Hr|]. intros [X|X]; [exact (NW X)|].
      exact (shband_not_client F a AOK (or_intror (ex_intro _ _ (ex_intro _ _ (conj (FKA _ Hb) Hr)))) X).
    - right; right; right; left; exact HI.
    - right; right; right; right. exists a'. split; [exact Ha'|]. split; [| reflexivity]. intros [X|X]; [exact (NW X)|].
      destruct Ha' as [H1|(b & Hb & Hr)].
      + exact (shband_not_client F a' AOK (or_introl (proj1 H1)) X).
      + exact (shband_not_client F a' AOK (or_intror (ex_intro _ _ (ex_intro _ _ (conj (FKA _ Hb) Hr)))) X).
  Qed.

  (** 5. presFA over winArmShA gives arm_postA's presFA over winArmA *)
  Lemma presFA_band_closeA : forall AI F m m', actx_siteA F ->
    presFA AI F (winArmShA F) m m' -> presFA AI F (winArmA F) m m'.
  Proof. intros AI F m m' AOK PF a Ha HC. apply PF; [exact Ha|]. exact (aclient_winArmShA AI F a AOK HC). Qed.
End Frame.

Section ArmBandA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : AM.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (AM.AHEAP AI).

  (** A_minvA's frame hypotheses on the library representation and the globals' shadow, verbatim *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (MA.lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (MA.lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    MA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, AB.in_ranges (AM.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  Section BandT.
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (W : list (Z * Z)) (s : PStateA)
      (LA LBL : list ablk3) (m0 m m' : mem).
    Hypothesis AOK : actx_siteA F.
    Hypothesis BW : bandA F W.
    (** the heap's block facts, at some memory m0 *)
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (MA.LBa F LA LBL) m0.
    Hypothesis MU : munch W m m'.
    Hypothesis WM : wmono psegs m m'.

    #[local] Ltac bfacts :=
      pose proof (shbA_bounds F AOK) as (SB1 & SB2 & SB3 & SB4 & SB5 & SB6 & SB7 & SB8);
      pose proof (@ATOP_lo rc) as AL; pose proof (@ATOP_hi rc) as AH.

    (** an app range (below KLS or above HIGHMEM_LO) apart from the locals band *)
    Lemma band_disjoint_app : forall A n, (A + n <= AB.KLS \/ HIGHMEM_LO <= A) ->
      (A + n <= ac_fr F + 32 \/ ac_fr F + 480 <= A) -> disjoint_from W A n.
    Proof. intros A n H1 H2. bfacts. apply (band_disjoint F W A n BW H2). lia. Qed.

    (** a range in the shadow region [SHB, HIGHMEM_LO] apart from the shadow band *)
    Lemma band_disjoint_shr : forall A n, SHB <= A -> A + n <= HIGHMEM_LO ->
      (A + n <= shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= A) -> disjoint_from W A n.
    Proof.
      intros A n H1 H2 H3. destruct (frA_facts F AOK) as (cf & INF & FS & FB & F8). bfacts.
      apply (band_disjoint F W A n BW); [| exact H3]. mmap. lia.
    Qed.

    Lemma band_disjoint_img : forall A n, A + n <= AddrAU.img_hi -> disjoint_from W A n.
    Proof. intros A n H. bfacts. apply band_disjoint_app; mmap; lia. Qed.

    Lemma band_disjoint_above : forall A n, ac_ab F <= A -> disjoint_from W A n.
    Proof. intros A n H. bfacts. apply band_disjoint_app; mmap; lia. Qed.

    (** the shadow of an app range apart from the locals band *)
    Lemma band_disjoint_shadow : forall P len, 0 <= P -> 0 < len -> P + len <= 2^47 ->
      (P + len <= ac_fr F + 32 \/ ac_fr F + 480 <= P) ->
      disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)).
    Proof.
      intros P len H1 H2 H3 H4. destruct (frA_facts F AOK) as (cf & INF & FS & FB & F8).
      rewrite MA.nshz_val by lia. pose proof (MA.div8_bounds P). pose proof (MA.div8_bounds (P + len - 1)).
      apply band_disjoint_shr; rewrite ?MA.shadow_of_div; unfold SHB, HIGHMEM_LO; lia.
    Qed.

    Lemma band_outside_shadow : forall a, 0 <= a < 2^47 -> (a < ac_fr F + 32 \/ ac_fr F + 480 <= a) ->
      outside W (shadow_of a).
    Proof.
      intros a H1 H2. eapply disjoint_outside; [apply (band_disjoint_shadow a 1); lia|].
      rewrite MA.nshz_val by lia. replace (a + 1 - 1) with a by lia. lia.
    Qed.

    (** a range in the image's shadow *)
    Lemma band_disjoint_lowsh : forall A n, SHB <= A -> 8 * (A + n - SHB) <= AddrAU.img_hi + 32 -> disjoint_from W A n.
    Proof.
      intros A n H1 H2. destruct (frA_facts F AOK) as (cf & INF & FS & FB & F8). bfacts.
      apply band_disjoint_shr; [exact H1| unfold SHB, HIGHMEM_LO in *; lia|]. left.
      rewrite MA.shadow_of_div. lia.
    Qed.

    (** a heap block of the list: in the app region, apart from target_run's fake frame *)
    Lemma blk_apartA : forall b, In b (ac_lb F ++ LA ++ LBL) ->
      AB.ablk (ab3_addr b) (ab3_addr b + ab3_size b) /\ 1 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP
      /\ (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 1128 <= ab3_addr b).
    Proof.
      intros b Hb. destruct (frA_facts F AOK) as (cf & INF & FS & FB & F8).
      pose proof (MA.blkA_range AI _ _ _ F LA LBL m0 b HP Hb) as (R1 & R2 & R3).
      assert (NE : to_ablock b <> AB.mkABlock (AB.ABFake cf) (ac_fr F) (AF.fk_fsize cf))
        by (destruct b as [[p A] n]; discriminate).
      pose proof (MA.blkA_disjoint AI _ _ _ F LA LBL m0 _ _ HP (MA.In_LBa_l F LA LBL b Hb) (MA.In_LBa_fk F LA LBL _ INF) NE) as D.
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size, to_ablock in *.
      cbn [fst snd AB.ab_addr AB.ab_size] in D, R1, R2, R3 |- *.
      split; [exact R1|]. split; [lia|]. split; [lia|]. lia.
    Qed.

    Lemma band_disjoint_blk : forall b A n, In b (ac_lb F ++ LA ++ LBL) ->
      ab3_addr b <= A -> A + n <= ab3_addr b + ab3_size b -> 0 <= n -> disjoint_from W A n.
    Proof.
      intros b A n Hb H1 H2 H3. pose proof (blk_apartA b Hb) as (R1 & R2 & R3 & R4).
      apply band_disjoint_app; mmap; lia.
    Qed.

    (* ---------------------------------------------------------------- *)
    (** the conjuncts of the invariant                                  *)
    (* ---------------------------------------------------------------- *)
    Lemma VAT_bandA : forall c, VAT psegs m (V_A F) c -> VAT psegs m' (V_A F) c.
    Proof.
      intros c H. unfold VAT in *. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite vcells_size.
      destruct (frA_facts F AOK) as (cf & INF & FS & FB & F8).
      apply band_disjoint_app; unfold V_A, A_V_OFF, VSIZE; mmap; lia.
    Qed.

    Lemma arena_chain_bandA : forall head ar LA',
      (forall b, In b LA' -> In b LA) -> arena_chain psegs m head ar LA' -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar LA'. revert head LA'.
      induction ar as [|[b t] ar IH]; intros head LA' SUB CH; destruct LA' as [|[[b' A] sz] LA']; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. cbn.
        assert (HbL : In (b', A, sz) (ac_lb F ++ LA ++ LBL))
          by (apply in_or_app; right; apply in_or_app; left; apply SUB; left; reflexivity).
        apply (band_disjoint_blk _ _ _ HbL); unfold ab3_addr, ab3_size; cbn; lia.
      - apply IH; [| exact CH']. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma cb8192A : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8192 l]) = 8192.
    Proof. intros l. reflexivity. Qed.
    Lemma cb16384A : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 16384 l]) = 16384.
    Proof. intros l. reflexivity. Qed.
    Lemma cb32768A : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32768 l]) = 32768.
    Proof. intros l. reflexivity. Qed.
    Lemma cb1024A : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 1024 l]) = 1024.
    Proof. intros l. reflexivity. Qed.

    Lemma scratch_ok_bandA : forall d, scratch_okA m d LA -> scratch_okA m' d LA.
    Proof.
      intros d (I1 & I2 & I3 & I4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4 & B1 & B2 & B3).
      split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (INL : forall b, In b [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b (ac_lb F ++ LA ++ LBL)).
      { intros b Hb. apply in_or_app. right. apply in_or_app. left. rewrite ELA. apply in_or_app. right. exact Hb. }
      #[local] Ltac rwi H := eapply rw_cells_transport; [exact H| exact MU| exact WM| apply band_disjoint_img; cbn; lia].
      split; [rwi C1|]. split; [rwi C2|]. split; [rwi C3|]. split; [rwi C4|].
      split; [| split].
      - eapply rw_cells_transport; [exact B1| exact MU| exact WM|]. rewrite cb8192A.
        apply (band_disjoint_blk (p1, A1, 8208));
          [apply INL; right; right; right; left; reflexivity| unfold ab3_addr, ab3_size; cbn [fst snd]; lia ..].
      - eapply rw_cells_transport; [exact B2| exact MU| exact WM|]. rewrite cb16384A.
        apply (band_disjoint_blk (p2, A2, 16400));
          [apply INL; right; right; left; reflexivity| unfold ab3_addr, ab3_size; cbn [fst snd]; lia ..].
      - eapply rw_cells_transport; [exact B3| exact MU| exact WM|]. rewrite cb32768A.
        apply (band_disjoint_blk (p3, A3, 32784));
          [apply INL; right; left; reflexivity| unfold ab3_addr, ab3_size; cbn [fst snd]; lia ..].
    Qed.

    Lemma AHEAP_bandA : AHEAPa (ac_L F) RNG (psa_m s) (MA.LBa F LA LBL) m -> AHEAPa (ac_L F) RNG (psa_m s) (MA.LBa F LA LBL) m'.
    Proof.
      intros HPm. destruct (frA_facts F AOK) as (cf & INF & FS & FB & F8).
      eapply AM.AI_frame; [exact HPm| exact MU| exact WM|].
      eapply Forall_impl; [| exact BW]. intros [l h] X. cbn [fst snd] in X |- *.
      unfold AM.aclient_range, AM.aclient_app_range.
      destruct X as [X|X].
      - left. right. right. exists cf, (ac_fr F), (AF.fk_fsize cf).
        split; [exact (MA.In_LBa_fk F LA LBL _ INF)|]. lia.
      - right. right. right. right. exists cf, (ac_fr F), (AF.fk_fsize cf).
        split; [exact (MA.In_LBa_fk F LA LBL _ INF)|].
        rewrite !MA.shadow_of_div in X. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in X. lia.
    Qed.

    Lemma librep_bandA : forall d ps, librep m d ps LA LBL -> MA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
    Proof.
      intros d ps LR ABO. apply (LR_FRAME m m' d ps LA LBL LR); [| exact ABO]. intros a Ha HA.
      split; [| intros X; apply WM; exact X]. apply MU.
      rewrite Mem.wa_unsigned by lia.
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
      - eapply disjoint_outside; [eapply (band_disjoint_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. right. exact Hb.
      - eapply disjoint_outside; [eapply (band_disjoint_blk b a 1)| ]; try lia.
        apply in_or_app. right. apply in_or_app. left. apply MA.In_lib_arenaA. exact Hb.
      - unfold A_DSLC_LO, A_DSLC_HI in Hd. eapply disjoint_outside; [eapply (band_disjoint_img a 1)| ]; lia.
      - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply in_or_app; right; apply in_or_app;
            [right; exact Hb| left; apply MA.In_lib_arenaA; exact Hb]. }
        destruct HB as (b & Hb & Hr). pose proof (blk_apartA b Hb) as (R1 & R2 & R3 & R4).
        pose proof (@ATOP_hi rc) as AH.
        apply band_outside_shadow; mmap; lia.
    Qed.

    Lemma glob_shz_bandA : glob_shzA m -> glob_shzA m'.
    Proof.
      intros G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
      pose proof (AM.AI_aci_img AI iv Hiv) as HI. pose proof (AM.AI_aci_lo AI iv Hiv) as HL.
      unfold AB.AIMG_HI in HI.
      assert (Ha : 0 <= a < AddrAU.img_hi) by lia.
      split; [| intros X; apply WM; exact X]. apply MU. bfacts.
      rewrite Mem.wa_unsigned by (rewrite MA.shadow_of_div; pose proof (MA.div8_bounds a); unfold SHB; lia).
      apply band_outside_shadow; lia.
    Qed.

    Lemma rt_cells_bandA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT,
        shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
      intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
      #[local] Ltac rwt H := eapply rw_cells_transport; [exact H| exact MU| exact WM| apply band_disjoint_img; cbn; lia].
      #[local] Ltac clt H := eapply MA.cell_munchA; [exact MU| apply band_disjoint_img; cbn; lia| lia| cbn; lia| exact H].
      split; [split; [rwt S1| rwt S2]|]. split; [rwt U1|]. split; [rwt U2|].
      split; [split; [clt M1| split; [clt M2| split; [clt M3| clt M4]]]|]. split; [rwt L1| rwt L2].
    Qed.

    Lemma aef_cells_bandA : forall (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      intros d (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply band_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply band_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply band_disjoint_img; cbn; lia].
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        rewrite MA.cb4096_sizeA. apply band_disjoint_img; lia.
    Qed.

    Lemma stdout_file_bandA : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      intros so (flags & mode & tail & bb & C1 & FL & C2 & R). exists flags, mode, tail, bb.
      split; [eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply band_disjoint_img; cbn; lia]|].
      split; [exact FL|]. split; [| exact R].
      eapply rw_cells_transport; [exact C2| exact MU| exact WM|]. rewrite cb1024A. apply band_disjoint_img; lia.
    Qed.

    Lemma astdout_ptr_cells_bandA : astdout_ptr_cells m -> astdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM| apply band_disjoint_img; cbn; lia].
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM| apply band_disjoint_img; cbn; lia].
    Qed.

    Lemma errno_bandA : forall errv, rw_cells psegs m RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv] ->
      rw_cells psegs m' RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv].
    Proof. intros errv ERR. unfold RERRNO_A in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply band_disjoint_img; cbn; lia]. Qed.

    Lemma rauxv_ok_bandA : rauxv_okA m (ac_ab F) -> rauxv_okA m' (ac_ab F).
    Proof.
      intros (av & auvs & aur & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auvs, aur, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM| apply band_disjoint_img; cbn; lia].
      - eapply bytes_at_transport; [exact B1| exact MU| apply band_disjoint_above; lia].
      - eapply bytes_at_transport; [exact B2| exact MU| apply band_disjoint_above; lia].
      - repeat (split; [assumption|]). exact XS.
    Qed.

    Lemma bytes_at_blk_bandA : forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
      A + zlength bs <= ab3_addr b + ab3_size b -> Mem.bytes_at psegs m A bs -> Mem.bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb H1 H2 BA. eapply bytes_at_transport; [exact BA| exact MU|].
      eapply band_disjoint_blk; [exact Hb| exact H1| unfold zlength in H2; lia| lia].
    Qed.

    Lemma stk_bandA : stk psegs m (ac_lo F) (ac_sp F) -> stk psegs m' (ac_lo F) (ac_sp F).
    Proof.
      intros ST. eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. bfacts.
      apply band_disjoint_app; mmap; lia.
    Qed.

    Lemma stk_shz0_bandA : stk_shz0 psegs m (ac_sp F) ARM_STACK_A -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A.
    Proof.
      intros H. unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact H| exact MU|]. rewrite repeat_length.
      bfacts. unfold ARM_STACK_A. apply band_disjoint_shadow; lia.
    Qed.

    Lemma shz0_V_bandA : shz0 psegs m (V_A F) A_V_SIZE -> shz0 psegs m' (V_A F) A_V_SIZE.
    Proof.
      intros H. unfold shz0 in *. eapply u8ro_transport; [exact H| exact MU|]. rewrite repeat_length.
      bfacts. unfold V_A, A_V_OFF, A_V_SIZE. apply band_disjoint_shadow; lia.
    Qed.

    Lemma penvA_m_bandA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe.
        repeat split; apply band_disjoint_img; lia.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard];
          apply band_disjoint_img; lia.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) in exact v).
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout)) in exact v).
        apply band_disjoint_lowsh; unfold SHB; lia.
      - eapply Forall_impl; [| exact STRS]. intros [a str] (B & FB & A1 & A2 & U & AW). cbn [fst snd] in *.
        split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
        + eapply bytes_at_transport; [exact B| exact MU|].
          rewrite length_app. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_map.
          cbn [length]. unfold zlength in *. apply band_disjoint_img; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          apply band_disjoint_lowsh; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
        + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
          exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
    Qed.

    (** the action boundary's preservation, the shadow band among the windows *)
    Lemma presFA_band_core : presFA AI F (winArmShA F) m m'.
    Proof.
      intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
      destruct (frA_facts F AOK) as (cf & INF & FS & FB & F8). bfacts.
      assert (NLOC : forall x, ~ winArmShA F x -> (x < ac_fr F + 32 \/ ac_fr F + 480 <= x)
                                                /\ (x < shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= x)).
      { intros x NW. split.
        - destruct (Z_lt_le_dec x (ac_fr F + 32)) as [X|X]; [left; exact X|].
          destruct (Z_lt_le_dec x (ac_fr F + 480)) as [Y|Y]; [| right; exact Y].
          exfalso. apply NW. left. unfold winArmA. right; right; right; right; right.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS. lia.
        - destruct (Z_lt_le_dec x (shadow_of (ac_fr F) + 4)) as [X|X]; [left; exact X|].
          destruct (Z_lt_le_dec x (shadow_of (ac_fr F) + 60)) as [Y|Y]; [| right; exact Y].
          exfalso. apply NW. right. lia. }
      unfold aclientA in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - destruct (NLOC a H2) as [N1 N2]. exact (band_outside F W a BW N1 N2).
      - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
        eapply disjoint_outside; [eapply (band_disjoint_blk b a 1)| ]; try lia. exact HbL.
      - destruct (NLOC a NW) as [N1 N2]. exact (band_outside F W a BW N1 N2).
      - destruct Hi as (iv & Hiv & Hr).
        pose proof (AM.AI_aci_img AI iv Hiv) as HI1. pose proof (AM.AI_aci_lo AI iv Hiv) as HI0.
        unfold AB.AIMG_HI in HI1.
        eapply disjoint_outside; [apply (band_disjoint_img a 1); lia| lia].
      - destruct (NLOC a' NW) as [N1 _]. apply band_outside_shadow; [| exact N1].
        destruct Ha' as [X|(b & Hb & Hr)]; [lia|].
        pose proof (FKA _ Hb) as FK. mmap. lia.
    Qed.
  End BandT.

  (* ------------------------------------------------------------------ *)
  (** ** the statements                                                  *)
  (* ------------------------------------------------------------------ *)
  (** 2. the opened invariant rides through a band write *)
  Lemma minvo_bandA : forall F RNG d s m m' c LA LBL errv W,
    MA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> bandA F W -> Mem.mem_inv psegs m' ->
    MA.MemInvAo librep hp AI glob_shzA F RNG d s m' c LA LBL errv.
  Proof.
    intros F RNG d s m m' c LA LBL errv W MO AOK MU WM BW MI'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (MA.LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & _).
    assert (INBr : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split; [exact (VAT_bandA F W m m' AOK BW MU WM c V)|]. split; [exact REL|]. split; [exact WF|].
    split; [eapply (arena_chain_bandA F RNG W s LA LBL m m m'); try eassumption; intros b Hb; exact Hb|].
    split; [eapply (scratch_ok_bandA F RNG W s LA LBL m m m'); eassumption|].
    split; [fold (MA.LBa F LA LBL); eapply (AHEAP_bandA F RNG W s LA LBL m m'); eassumption|].
    split; [eapply (librep_bandA F RNG W s LA LBL m m m'); try eassumption; eapply MA.arena_chain_blocks_ofA; exact CH|].
    split; [eapply (aef_cells_bandA F W m m'); eassumption|].
    split; [eapply (stdout_file_bandA F W m m'); eassumption|].
    split. { eapply (bytes_at_blk_bandA F RNG W s LA LBL m m m'); try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { eapply (bytes_at_blk_bandA F RNG W s LA LBL m m m'); try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply (errno_bandA F W m m'); eassumption|].
    split; [eapply (astdout_ptr_cells_bandA F W m m'); eassumption|].
    split; [exact MI'|]. split; [eapply (stk_bandA F W m m'); eassumption|].
    split; [eapply (rauxv_ok_bandA F W m m'); eassumption|].
    split; [eapply (rt_cells_bandA F W m m'); eassumption|].
    split; [eapply (stk_shz0_bandA F W m m'); eassumption|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply (shz0_V_bandA F W m m'); eassumption|].
    split; [eapply (glob_shz_bandA F W m m'); eassumption|].
    split; [eapply MA.vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]|].
    split; [eapply (penvA_m_bandA F W m m'); eassumption| exact PENr].
  Qed.

  (** 3. the same over MemInvAc *)
  Lemma minvc_bandA : forall F RNG d s m m' c W,
    MemInvAc librep hp AI glob_shzA F RNG d s m c -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> bandA F W -> Mem.mem_inv psegs m' ->
    MemInvAc librep hp AI glob_shzA F RNG d s m' c.
  Proof.
    intros F RNG d s m m' c W MC AOK MU WM BW MI'. apply MA.MemInvAc_iff in MC. apply MA.MemInvAc_iff.
    destruct MC as (LA & LBL & errv & MO). exists LA, LBL, errv. eapply minvo_bandA; eassumption.
  Qed.

  (** 4. a band write is a presFA over winArmShA (the heap's block facts at any memory m0) *)
  Lemma presFA_bandA : forall F RNG s LA LBL m0 m m' W,
    AHEAPa (ac_L F) RNG (psa_m s) (MA.LBa F LA LBL) m0 -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> bandA F W -> presFA AI F (winArmShA F) m m'.
  Proof. intros F RNG s LA LBL m0 m m' W HP AOK MU WM BW. eapply presFA_band_core; eassumption. Qed.
End ArmBandA.
