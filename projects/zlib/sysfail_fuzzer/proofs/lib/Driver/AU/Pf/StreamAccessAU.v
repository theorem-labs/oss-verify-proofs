(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpInv SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA A_zallocA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a Callee6a Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamViewAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

Lemma bmap_in : forall bl (LBL : list ablk3) b blk, LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
Proof.
  induction bl as [|[b' x] bl IH]; intros LBL b blk E; [discriminate E|].
  destruct LBL as [|blk0 LBL]; [discriminate E|]. cbn [LibRepA.bmapA] in E.
  destruct (N.eqb b' b); [injection E as <-; left; reflexivity| right; exact (IH _ _ _ E)].
Qed.

Lemma block_ranges : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

Section Access.
Context {rc:runConstT}.
Variable AI:AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (AMalloc_iface.AHEAP AI).
  Lemma slice : forall L RNG st LB m p A k P n,
    AHEAPa L RNG st LB m -> In (ABase.mkABlock (ABase.ABHeap p) A k) LB ->
    A <= P -> P + n <= A + k -> 0 < n ->
    shz psegsAUS m P n /\ Callee6a.asan_win m P n
    /\ ExecF.rng RNG P n
    /\ CalleeF6a.win_shad_rng RNG P n.
  Proof.
    intros L RNG st LB m p A k P n HA IN H1 H2 H3.
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (KQ & (BK & B0 & BT & BM) & BRNG & _ & ABS & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BK. unfold ABase.AREQMAX in KQ.
    split; [| split; [| split]].
    - eapply ShzHeapA.shz_of_ablock_any;
        [exact ABS| lia| lia| Z.div_mod_to_equations; lia| lia| lia| lia].
    - unfold Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
      split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|]. unfold shw. change Segs6a.s6a_segs with psegsAUS.
      replace (shadow_of RLO) with (AsanEmbed.shad RLO)
        by (unfold shadow_of, AsanEmbed.shad,
              AsanEmbed.ASHOFF, SHB; lia).
      replace (Z.of_nat (nshz RLO (RHI - RLO))) with (AsanEmbed.shlen (RHI - RLO));
        [exact WRW|].
      unfold nshz, AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
    - eapply ExecF.rng_sub; [exact BRNG| lia| lia].
    - eapply A_zallocA.win_shad_rng_blk; [exact HA| exact IN| lia| lia| lia].
  Qed.

Variables (F:actxA) (R:footprint) (st:AsanCtrl.astate) (m:mem) (f pv floor:Z)
  (LA LBL:list (AsanCtrl.aptr * Z * Z)) (blocks:list (N*(AsanCtrl.aptr*Z))%type).
Let LB:=A_minvA.LBa F LA LBL. Let BL:=fb f::LB. Let Lm:=LibRepA.bmapA blocks LBL.
Hypothesis H: AHEAPa (ac_L F) R st BL m.
Hypothesis OBJ:StreamViewAU.obj_block LB pv.
Hypothesis BELOW:ATOP<=floor.
Lemma list_in b : In b (ac_lb F++LA++LBL) -> In (to_ablock b) BL.
Proof. intros B;right;exact (A_minvA.In_LBa_l _ _ _ _ B). Qed.
Lemma callbacks b blk : Lm b=Some blk -> In (to_ablock blk) BL.
Proof. intro B. apply list_in,in_or_app;right;apply in_or_app;right;apply (bmap_in _ _ _ _ B). Qed.
Lemma below b : In (to_ablock b) BL -> ab3_addr b+ab3_size b<=floor.
Proof.
 intros IN. destruct b as [[id a] n]. destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ H IN) as (_ & _ & T).
 change (a+n<=ATOP) in T. change (a+n<=floor);lia.
Qed.
Lemma slicing b : In (to_ablock b) BL -> A_irwStmt.slice_okIA R m (ab3_addr b) (ab3_size b).
Proof. destruct b as [[id a] k]; intros IN p n P N POS. exact (slice _ _ _ _ _ id a k p n H IN P N POS). Qed.
Lemma stream_below : pv+112<=floor.
Proof.
 destruct OBJ as (id & a & n & HB & _ & E). pose proof (below (id,a,n) (or_intror HB)) as T. change (a+n<=floor) in T;lia.
Qed.
Lemma stream_slice : A_irwStmt.slice_okIA R m pv 112.
Proof. intros p n P N POS. destruct OBJ as (id & a & k & HB & B & E). eapply (slice _ _ _ _ _ id a k p n);[exact H|right;exact HB|lia|lia|exact POS]. Qed.
Lemma stream_ranges ids (sp:word) : Forall (fun ab:Z*Z=>fst ab>=bv_unsigned sp \/ snd ab<=floor)
 ((pv,pv+112)::A_irwStmt.blk_ivlsIA Lm ids).
Proof.
 constructor;[right;exact stream_below|]. apply block_ranges.
 intros b blk _ C;right;exact (below _ (callbacks _ _ C)).
Qed.
Lemma deflate ds sp N : rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
 rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) -> rng R (bv_unsigned sp-N) N ->
 ZdStmtA.stk_apartA Lm pv ds floor sp /\ ZdStmtA.zd_fpA R m Lm pv ds sp N.
Proof.
 intros RI RS RT. split;[apply stream_ranges|].
 split;[exact RI|]. split;[exact RS|]. split;[exact RT|]. split;[exact stream_slice|].
 intros b blk _ B. exact (slicing _ (callbacks _ _ B)).
Qed.
Lemma inflate ist sp N : rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
 rng R (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi-shadow_of AddrAUS.img_lo) -> rng R (bv_unsigned sp-N) N ->
 A_irwStmt.zi_apartA Lm pv ist floor sp /\ A_irwStmt.zi_fpA R m Lm pv ist sp N.
Proof.
 intros RI RS RT. split;[apply stream_ranges|].
 split;[exact RI|]. split;[exact RS|]. split;[exact RT|]. split;[exact stream_slice|].
 intros b blk _ B. exact (slicing _ (callbacks _ _ B)).
Qed.
End Access.
