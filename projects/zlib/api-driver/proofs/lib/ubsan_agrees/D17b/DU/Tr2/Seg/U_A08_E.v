(*                      (                  ;                     , for                   ): STAGE E of r2 UBSan arm 8
   [def_header] (         UBSAN, pin                     , lps         ), target_run+0x1720 .. target_run+0x177c.
     u8_extra_of_name : a8_name_stmt librep hp -> a8_extra_stmt librep hp
   (statements:          's SegUA08.U_A08_stages, read only).                                              dhdr_extra (      ;
   plain-tactic source w2, read through the replay filter): the extra's flag; no extra -> the name stage at once; an extra ->
   dsl_take(V, 256, &n) with n at SPF+1152, the inlined dsl_dup (n > 65536 -> no extra; dsl_zalloc(V, n); NULL -> no extra;
   memcpy when n <> 0), the two stores [sd s3,24(s0) ; sw a0,32(s0)], the name stage.
   r2 UBSan differences: the flag, the take, the grant and the copy are CALLS: du/dsl_flag_spec_r2 (PROVED,
   dsl_flag_spec_r2_proof; model PA_model.flag_sim), du/dsl_take_spec_r2 (PROVED, dsl_take_spec_r2_proof; model
   A26_sim.take_sim), du/zalloc_siteA_r2 (PROVED, zalloc_siteA_r2_proof, run at the PINNED relation du/LibRepPin_r2.librepPin
   with its laws pin_frame / pin_vm / pin_arena: the grant joins [pre], as SegUS05J.U_A08_NC.cstr_a8K), the built
   D17b/DU/F_memcpy.memcpy_spec. Machine segments:          's us11 .. us14 (SegUA08.U_A08_seg). a8K across the flag by
   SegUA08.U_A08_stages.a8K_callV; across the zero store and the take by a8K_callL (below: a8K_callV with the out word n at
   SPF+1152 in the footprint, the 56 local bytes re-formed); across the copy by a8K_storeB (below: a8K_storeH for a store into
   another block of [pre]); across the two stores by a8K_storeH.
   Small lemmas restated under their source names (RULING    ): rw_catO, rw_bandO (11-15 P_dhdrO_e.v:72-82); munch_catO,
   zgrant_mfO, zgrant_dinvO (            SegUS05J.U_A08_cstr f40eb529; 11-15 A_cstrGO.v l.63-112); a8_struct_keepO,
   hbufO_keepO, flag_okO, in_pre_heapO, pre_rangeO, heap_apartO, hbufO_storeO, a8_bands_siteO (SegUS05J.U_A08_NC af6c0ca9;
   11-15 P_dhdrO_site.v:83-403, P_dhdrO_n.v:61).
   SECTION HYPOTHESES: LR_FRAME (arm_machP lr_frame shape), MALLOC : rmalloc_stmt, TW : towrite_stmt (as SegUS05J.U_A08_N). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm USpPres U_u8 H_u16 H_take H_stage A26_sim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2 dsl_take_spec_r2 dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zalloc_siteA_r2_proof u8_pre_ofA_r2_proof dsl_flag_spec_r2_proof dsl_take_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_seg U_A08_model U_A08_head U_A08_core U_A08_stages.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** both zlength's and the byte alias, unfolded (for lia; 11-15 P_dhdrO_c.v:73) *)
Local Ltac zl8g := cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte].
Local Ltac zl8h H := cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte] in H.

(* ===================================================================== *)
(** ** small facts (memory and model only; RULING    )                    *)
(* ===================================================================== *)
(** 11-15 P_dhdrO_e.v:72: two adjacent cell runs are one *)
Lemma rw_catO : forall m A A2 cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (rw_cells_app psegs m A cs1 cs2)). split; assumption. Qed.

(** 11-15 P_dhdrO_e.v:77: a run is one byte cell of its size *)
Lemma rw_bandO : forall m A cs k, rw_cells psegs m A cs -> cells_size cs = k -> exists bs, rw_cells psegs m A [CB k bs].
Proof.
  intros m A cs k R E.
  assert (R' : rw_cells psegs m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegs m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

(** SegUS05J.U_A08_cstr munch_catO (11-15 A_cstrGO.v l.76) *)
Lemma munch_catO : forall (W1 W2 : list (Z * Z)) (m1 m2 m3 : mem), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof.
  intros W1 W2 m1 m2 m3 H1 H2 x O.
  assert (OO : outside W1 (bv_unsigned x) /\ outside W2 (bv_unsigned x)).
  { clear H1 H2. induction W1 as [|[l h] W1 IH]; cbn [app outside] in O |- *; [split; [exact I| exact O]|].
    destruct O as [Oa Ob]. destruct (IH Ob) as [X Y]. split; [split; [exact Oa| exact X]| exact Y]. }
  destruct OO as [O1 O2]. rewrite (H2 x O2). exact (H1 x O1).
Qed.

(** SegUS05J.U_A08_cstr zgrant_mfO / zgrant_dinvO (11-15 PA_zsite zgrant_mf / zgrant_dinv) *)
Lemma zgrant_mfO : forall (d : DS) p t, d_pc d <= d_fe d -> ArmKitP.mf 0 d (zgrant d p t).
Proof.
  intros d p t PCF. unfold zgrant. constructor; cbn; try reflexivity; try lia.
  - exists []. reflexivity.
  - exists [(p, t)]. reflexivity.
Qed.

Lemma zgrant_dinvO : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> vm_wf (zgrant d p t) -> dinv (zgrant d p t).
Proof.
  intros d p t [WF LV AR H0 BY IDS] TR WF'. unfold zgrant in *.
  constructor; cbn; try assumption.
  - unfold arena_total in *. cbn [fold_right fst snd] in *. lia.
  - constructor; [cbn; lia| exact AR].
Qed.

(** SegUS05J.U_A08_NC a8_struct_keepO (11-15 P_dhdrO_site.v:83) *)
Lemma a8_struct_keepO : forall (m m' : mem) (hb : block) tx tm xfl osv xl hc pe pn pc, blk_size hb = 96 ->
  a8_struct m (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
  (forall A0 cs, rw_cells psegs m A0 cs -> blk_addr hb <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr hb + blk_size hb ->
     rw_cells psegs m' A0 cs) ->
  a8_struct m' (blk_addr hb) tx tm xfl osv xl hc pe pn pc.
Proof.
  intros m m' hb tx tm xfl osv xl hc pe pn pc HBS (S1 & S2 & S3 & S4) K. rewrite HBS in K.
  split; [apply (K _ _ S1); [lia| cbn [cells_size csize Nat.add]; lia]|].
  split; [apply (K _ _ S2); [lia| unfold midT; cbn [cells_size csize Nat.add]; lia]|].
  split; [apply (K _ _ S3); [lia| cbn [cells_size csize Nat.add]; lia]|].
  apply (K _ _ S4); [lia| cbn [cells_size csize Nat.add]; lia].
Qed.

(** SegUS05J.U_A08_NC flag_okO (11-15 P_dhdrO_n.v:61): V's reservoir is in range (from the relation) *)
Lemma flag_okO : forall hp (PAY CFG : Z) (dC : DS) (cC : vmc), vm_rel hp PAY CFG dC cC -> vm_wf dC -> flag_ok cC.
Proof.
  intros hp PAY CFG dC cC REL WF.
  assert (EBN : mv_bits cC = d_bits dC /\ mv_nbits cC = d_nbits dC).
  { pose proof REL as RR. unfold vm_rel in RR. repeat match type of RR with _ /\ _ /\ _ => destruct RR as [_ RR] end. exact RR. }
  destruct EBN as [EBT ENB]. unfold flag_ok. rewrite EBT, ENB. split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)].
Qed.

(** the struct's first 12 middle bytes (the extra pointer at h + 24, extra_len at h + 32), read and re-filed *)
Lemma midT_split_x : forall pe xl pn pc,
  midT pe xl pn pc = [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 xl)]
                     ++ [C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 0)].
Proof. reflexivity. Qed.

Lemma midT_ext_cells : forall (m : mem) A pe xl pn pc, rw_cells psegs m A (midT pe xl pn pc) ->
  rw_cells psegs m A [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 xl)].
Proof.
  intros m A pe xl pn pc H. rewrite midT_split_x in H. apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [H _]. exact H.
Qed.

Lemma midT_set_ext : forall (m m' : mem) A pe xl pn pc q k, rw_cells psegs m A (midT pe xl pn pc) ->
  munch [(A, A + 12)] m m' -> wmono psegs m m' -> rw_cells psegs m' A [C8 (Z_to_bv 64 q); C4 (Z_to_bv 64 k)] ->
  rw_cells psegs m' A (midT q k pn pc).
Proof.
  intros m m' A pe xl pn pc q k H MU WM C. rewrite midT_split_x in H |- *.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [_ H2].
  cbn [cells_size csize Nat.add] in H2 |- *.
  apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact C|].
  eapply rw_cells_transport; [exact H2| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
Qed.

Section U8E.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.

  (* ------------------------------------------------------------------- *)
  (** *** blocks of [pre] (SegUS05J.U_A08_NC; 11-15 P_dhdrO_site.v:159-235) *)
  (* ------------------------------------------------------------------- *)
  Lemma in_pre_heapO : forall (LB pre LA0 LBL : list block) b, In b pre -> In b (LB ++ (pre ++ LA0) ++ LBL).
  Proof using Type. intros LB pre LA0 LBL b Hb. apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb. Qed.

  Lemma pre_rangeO : forall st (LB pre LA0 LBL : list block) m b, RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> In b pre ->
    0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= ATOP
    /\ (blk_addr b + blk_size b <= AddrU.img_lo \/ AddrU.img_hi <= blk_addr b).
  Proof using Type.
    intros st LB pre LA0 LBL m b HP Hb.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_pre_heapO LB pre LA0 LBL b Hb)) as (R1 & R2 & R3 & R4 & R5).
    split; [exact R1|]. split; [exact R3|]. split; [exact R4| exact R5].
  Qed.

  Lemma heap_apartO : forall st (L : list block) m b b', RHEAP st L m -> In b L -> In b' L -> b <> b' ->
    blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
  Proof using Type.
    intros st L m b b' HP Hb Hb' NE. apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st L m b b' HP Hb Hb').
    intros E. apply NE. eapply nodup_map_inj; [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact Hb| exact Hb'| exact E].
  Qed.

  (** a filed buffer rides a store into another block of [pre] (11-15 P_dhdrO_site.v:222) *)
  Lemma hbufO_storeO : forall st (LB pre LA0 LBL : list block) (m m' : mem) o b p (hb : block) l h,
    RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> In hb pre -> (o <> None -> b <> hb) ->
    blk_addr hb <= l -> h <= blk_addr hb + blk_size hb ->
    munch [(l, h)] m m' -> wmono psegs m m' -> hbufO m pre o b p -> hbufO m' pre o b p.
  Proof using Type.
    intros st LB pre LA0 LBL m m' o b p hb l h HP Hhb NE L1 L2 MU WM HB.
    unfold hbufO in *. destruct o as [bs|]; [| exact HB].
    destruct HB as (Hb & Ep & Sz & RC & FB & LN).
    split; [exact Hb|]. split; [exact Ep|]. split; [exact Sz|]. split; [| split; [exact FB| exact LN]].
    eapply rw_cells_transport; [exact RC| exact MU| exact WM|].
    assert (NEB : b <> hb) by (apply NE; discriminate).
    pose proof (heap_apartO st _ m b hb HP (in_pre_heapO LB pre LA0 LBL b Hb) (in_pre_heapO LB pre LA0 LBL hb Hhb) NEB) as D.
    cbn [disjoint_from cells_size csize fst snd]. split; [| exact I]. lia.
  Qed.

  (** the bands across a site: [SPF, V) by the site's transport clause, the locals by its window (11-15 P_dhdrO_site.v:403) *)
  Lemma a8_bands_siteO : forall F (m m' : mem) hnv, pactx_ok F -> a8_bands F m hnv ->
    (forall A0 cs, rw_cells psegs m A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs) ->
    presP F (winVP F) m m' -> a8_bands F m' hnv.
  Proof using Type.
    intros F m m' hnv AOK ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & (loc & SLc)) TRC PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    split; [exists scr; apply (TRC _ _ S0); [lia| cbn [cells_size csize Nat.add]; lia]|].
    split; [exists sc2; apply (TRC _ _ S1); [lia| cbn [cells_size csize Nat.add]; lia]|].
    split; [exists sc3; apply (TRC _ _ S2); [lia| cbn [cells_size csize Nat.add]; lia]|].
    split; [apply (TRC _ _ HNb); [lia| cbn [cells_size csize Nat.add]; lia]|].
    split; [exists h2; apply (TRC _ _ SH); [lia| cbn [cells_size csize Nat.add]; lia]|].
    exists loc. eapply rw_cells_presP_keepO; [exact SLc| exact PR| lia| cbn [cells_size csize Nat.add]; lia|].
    intros a Ha Y. unfold winVP, P_V_OFF in Y. cbn [cells_size csize Nat.add] in Ha. lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** a8K across a call whose footprint also holds the out word n at SPF+1152 (         's a8K_callV, the locals band
          handed back by the caller) *)
  (* ------------------------------------------------------------------- *)
  Definition a8_callWL (F : actxP) (W : list (Z * Z)) : Prop :=
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F)
                              \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF + 8)) W.

  Lemma a8_callWL_disjoint : forall F W A n, a8_callWL F W -> ac_sp F <= A ->
    (A + n <= ac_sp F + P_V_OFF \/ ac_sp F + P_LOCALS_OFF + 8 <= A) -> disjoint_from W A n.
  Proof using Type.
    intros F W A n H. induction H as [|[l h] W' H1 H2 IH]; intros HA HB; cbn; [exact I|].
    split; [cbn in H1; unfold P_V_OFF, P_LOCALS_OFF in *; lia| exact (IH HA HB)].
  Qed.

  Local Ltac trWL X MU WM CW := eapply rw_cells_transport; [exact X| exact MU| exact WM| eapply a8_callWL_disjoint; [exact CW| lia| unfold P_V_OFF, P_LOCALS_OFF; cbn; lia]].

  Lemma a8K_callL : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC dC' : DS) st (mC mC' : mem) (cC cC' : vmc) W,
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    munch W mC mC' -> wmono psegs mC mC' -> a8_callWL F W -> mem_inv psegs mC' -> stk psegs mC' (ac_lo F) (ac_sp F) ->
    VAT psegs mC' (ac_sp F + P_V_OFF) cC' -> vm_rel hp (ac_pay F) (ac_cfg F) dC' cC' -> vm_wf dC' ->
    mv_arena cC' = mv_arena cC -> pws cC' = pws cC ->
    d_arena dC' = d_arena dC -> d_h dC' = d_h dC -> d_t dC' = d_t dC -> d_blocks dC' = d_blocks dC ->
    d_prog dC' = d_prog dC -> d_cfg dC' = d_cfg dC -> d_sched32 dC' = d_sched32 dC -> d_alloc_n dC' = d_alloc_n dC ->
    dinv dC' -> ArmKitP.mf 0 dC dC' ->
    (exists loc : list byte, rw_cells psegs mC' (ac_sp F + 1152) [CB 56 loc]) ->
    a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC' st mC' cC'.
  Proof using LR_FRAME.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dC' st mC mC' cC cC' W AOK K MU WM CW MI' ST' V' REL' WF'
           EAR EPW EA EH ET EB EP EC ES EN DI' MF0 LOC'.
    destruct K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                    & ERR & UP & UR & MEMI & ST & AUX) & DI & MF & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + P_LOCALS_OFF + 8)).
    { unfold wbelow. eapply Forall_impl; [| exact CW]. intros [l h] H. cbn in *. lia. }
    assert (ABO : arena_blocks_of b LA0).
    { pose proof (arena_chain_blocks_of _ _ _ _ CH) as X. unfold arena_blocks_of in *. rewrite PA in X.
      rewrite !map_app in X. unfold pin_names in X. rewrite map_map in X. cbn in X. eapply app_inv_head. exact X. }
    split.
    { exists LBL, errv.
      split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
      split. { destruct BAND as (af & rp & B1 & B2 & B3). exists af, rp.
               split; [eapply rw_cells_transport; [exact B1| exact MU| exact WM| eapply a8_callWL_disjoint; [exact CW| unfold P_BANDC_OFF; lia| left; unfold P_BANDC_OFF; cbn; lia]]|].
               split; [eapply rw_cells_transport; [exact B2| exact MU| exact WM| eapply a8_callWL_disjoint; [exact CW| unfold P_BAND_OFF; lia| left; unfold P_BAND_OFF; cbn; lia]]|].
               eapply rw_cells_transport; [exact B3| exact MU| exact WM| eapply a8_callWL_disjoint; [exact CW| unfold P_BANDB_OFF; lia| left; unfold P_BANDB_OFF; cbn; lia]]. }
      split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
               intros b0 Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply (scratch_ok_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
               intros b0 Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
               eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
      split; [rewrite EA, PA; reflexivity|]. split; [rewrite EH, PH; reflexivity|]. split; [rewrite ET, PT; reflexivity|].
      split; [rewrite EB, PB; reflexivity|].
      split. { rewrite EPW. apply (LR_FRAME mC mC' b (pws cC) LA0 LBL LR); [| exact ABO].
               intros a Ha. apply MU.
               assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
               { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
                 - destruct Ha as (b0 & Hb & Hr).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
                 - destruct Ha as (b0 & Hb & Hr). apply In_lib_arena in Hb.
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
               unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
      split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
      split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
      split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ (pre ++ LA0) ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
               unfold zlength in *. rewrite to_bytes_length. lia. }
      rewrite EP, EC.
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
      split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
      split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
      split; [exact MI'|]. split; [exact ST'|].
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
    split; [exact DI'|].
    split; [eapply ArmKitP.mf_mono; [eapply (ArmKitP.mf_trans 6 0); [exact MF| exact MF0| lia| lia]| lia]|].
    split; [exact SLT|]. split; [rewrite EH; exact NTH|]. split; [rewrite EPW; exact PWSL|]. split; [exact USED|]. split; [exact RWR|].
    split; [exact INhb|]. split; [exact HBS|].
    split.
    { destruct BD as ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & _).
      split; [exists scr; trWL S0 MU WM CW|]. split; [exists sc2; trWL S1 MU WM CW|]. split; [exists sc3; trWL S2 MU WM CW|].
      split; [trWL HNb MU WM CW|]. split; [exists h2; trWL SH MU WM CW|]. exact LOC'. }
    eapply presP_trans; [exact PRA|].
    eapply (presP_armA F st (pre ++ LA0) LBL mC mC' W []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
    eapply Forall_impl; [| exact CW]. intros [l h] H. cbn in *. unfold P_V_OFF, P_LOCALS_OFF in H. lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** a8K across a store into the payload of a block [nb] of [pre] (         's a8K_storeH, any small block of [pre]) *)
  (* ------------------------------------------------------------------- *)
  Local Ltac keepA H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; split; [| exact I]].
  Local Ltac img_unf := unfold PGOT_STDOUT, PSTDOUT_CONST, PAEF_BLOCK, PAEF_EXT, RERRNO, PDSL_STATICS,
                          PRELRO_LO, PRELRO_HI, RAUXV_CELL, PLIB_W_LO, PLIB_W_HI in *.
  Local Ltac stk_disj := cbn; split; [| exact I]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_V_OFF, VSIZE in *; lia.

  Lemma a8K_storeB : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC mC' : mem) (cC : vmc) (nb : block) lo hi,
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    munch [(lo, hi)] mC mC' -> wmono psegs mC mC' -> mem_inv psegs mC' ->
    In nb pre -> blk_size nb <= 4096 ->
    blk_addr nb + 16 <= lo -> lo <= hi -> hi <= blk_addr nb + blk_size nb ->
    a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC' cC.
  Proof using LR_FRAME.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC mC' cC nb lo hi AOK K MU WM MI' INnb NBS LO LH HI.
    destruct K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                    & ERR & UP & UR & MEMI & ST & AUX) & DI & MF & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *. pose proof P_V_OFF_val as EVO.
    set (L := ac_lb F ++ (pre ++ LA0) ++ LBL) in HP.
    assert (NbL : In nb L) by (unfold L; apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INnb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP NbL) as (R1 & R2 & R3 & R4 & R5).
    assert (IMG : hi <= AddrU.img_lo \/ AddrU.img_hi <= lo) by lia.
    (* a block of L other than nb is apart from [lo, hi) *)
    assert (APART : forall b0, In b0 L -> b0 <> nb -> forall a, blk_addr b0 <= a < blk_addr b0 + blk_size b0 -> a < lo \/ hi <= a).
    { intros b0 Hb0 NE a Ha. destruct (heap_apartO st L mC b0 nb HP Hb0 NbL NE); lia. }
    assert (NOTNB : forall b0, In b0 (LA0 ++ LBL) -> b0 <> nb).
    { intros b0 Hb0 E. subst b0. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. unfold L in ND.
      replace (ac_lb F ++ (pre ++ LA0) ++ LBL) with ((ac_lb F ++ pre) ++ (LA0 ++ LBL)) in ND by (rewrite <- !app_assoc; reflexivity).
      exact (nodup_map_split _ _ _ nb nb ND ltac:(apply in_or_app; right; exact INnb) Hb0 eq_refl). }
    assert (BUFNB : ac_buf F <> nb).
    { intros E. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. unfold L in ND.
      rewrite <- E in INnb.
      exact (nodup_map_split _ _ _ (ac_buf F) (ac_buf F) ND INB ltac:(apply in_or_app; left; apply in_or_app; left; exact INnb) eq_refl). }
    assert (ABO : arena_blocks_of b LA0).
    { pose proof (arena_chain_blocks_of _ _ _ _ CH) as X. unfold arena_blocks_of in *. rewrite PA in X.
      rewrite !map_app in X. unfold pin_names in X. rewrite map_map in X. cbn in X. eapply app_inv_head. exact X. }
    split.
    { exists LBL, errv.
      split; [eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite VmCells.vcells_size; stk_disj]|].
      split; [exact REL|]. split; [exact WF|].
      split. { destruct BAND as (af & rp & B1 & B2 & B3). exists af, rp.
               split; [eapply rw_cells_transport; [exact B1| exact MU| exact WM| stk_disj]|].
               split; [eapply rw_cells_transport; [exact B2| exact MU| exact WM| stk_disj]|].
               eapply rw_cells_transport; [exact B3| exact MU| exact WM| stk_disj]. }
      split. { eapply arena_chain_store8; [exact CH| exact MU| exact WM|]. intros b0 Hb0.
               assert (Hb0L : In b0 L) by (unfold L; apply in_or_app; right; apply in_or_app; left; exact Hb0).
               destruct (bptr_eq_dec (blk_id b0) (blk_id nb)) as [EI|NI].
               - assert (E : b0 = nb) by (eapply nodup_map_inj; [exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP)| exact Hb0L| exact NbL| exact EI]).
                 subst b0. right. lia.
               - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb0L) as (Q1 & _ & Q3 & _ & _).
                 destruct (heap_apartO st L mC b0 nb HP Hb0L NbL ltac:(intros E; apply NI; rewrite E; reflexivity)) as [X|X];
                   [right; lia| left; lia]. }
      split. { destruct SCR as (F1 & F2 & F3 & F4 & LA0' & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & EQ & S8 & J1 & J2 & J3).
               split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|].
               exists LA0', p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact EQ|].
               assert (INs : forall bs, In bs [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In bs L).
               { intros bs Hbs. unfold L. apply in_or_app. right. apply in_or_app. left. rewrite EQ. apply in_or_app. right. exact Hbs. }
               split. { keepA S8 MU WM. img_unf. lia. }
               split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|].
                        assert (SZ : Z.of_nat (cells_size [CB 8192 j1]) = 8192) by reflexivity.
                        cbn [disjoint_from]. rewrite SZ. split; [| exact I].
                        assert (D1 : (p1, A1, 8208) <> nb) by (intros E; rewrite <- E in NBS; cbn in NBS; lia).
                        pose proof (heap_apartO st L mC (p1, A1, 8208) nb HP (INs (p1, A1, 8208) ltac:(cbn; tauto)) NbL D1) as X1.
                        cbn in X1. clear - X1 LO LH HI. lia. }
               split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|].
                        assert (SZ : Z.of_nat (cells_size [CB 16384 j2]) = 16384) by reflexivity.
                        cbn [disjoint_from]. rewrite SZ. split; [| exact I].
                        assert (D2 : (p2, A2, 16400) <> nb) by (intros E; rewrite <- E in NBS; cbn in NBS; lia).
                        pose proof (heap_apartO st L mC (p2, A2, 16400) nb HP (INs (p2, A2, 16400) ltac:(cbn; tauto)) NbL D2) as X2.
                        cbn in X2. clear - X2 LO LH HI. lia. }
               eapply rw_cells_transport; [exact J3| exact MU| exact WM|].
               assert (SZ : Z.of_nat (cells_size [CB 32768 j3]) = 32768) by reflexivity.
               cbn [disjoint_from]. rewrite SZ. split; [| exact I].
               assert (D3 : (p3, A3, 32784) <> nb) by (intros E; rewrite <- E in NBS; cbn in NBS; lia).
               pose proof (heap_apartO st L mC (p3, A3, 32784) nb HP (INs (p3, A3, 32784) ltac:(cbn; tauto)) NbL D3) as X3.
               cbn in X3. clear - X3 LO LH HI. lia. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
               constructor; [| constructor]. right. right. exists nb. split; [exact NbL| cbn; lia]. }
      split; [exact PA|]. split; [exact PH|]. split; [exact PT|]. split; [exact PB|].
      split. { apply (LR_FRAME mC mC' b (pws cC) LA0 LBL LR); [| exact ABO].
               intros a Ha. apply MU. rewrite wa_unsigned by (destruct Ha as [Ha|[Ha|Ha]];
                 [ destruct Ha as (b0 & Hb & Hr); pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _); lia
                 | destruct Ha as (b0 & Hb & Hr); apply In_lib_arena in Hb;
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(unfold L; apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _); lia
                 | img_unf; lia ]).
               cbn. split; [| exact I].
               destruct Ha as [Ha|[Ha|Ha]].
               - destruct Ha as (b0 & Hb & Hr).
                 pose proof (APART b0 ltac:(unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb)
                                 (NOTNB b0 ltac:(apply in_or_app; right; exact Hb)) a Hr) as X. lia.
               - destruct Ha as (b0 & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (APART b0 ltac:(unfold L; apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hb)
                                 (NOTNB b0 ltac:(apply in_or_app; left; exact Hb)) a Hr) as X. lia.
               - img_unf. lia. }
      split. { destruct ALLOCINJ as (A1 & A2 & A3 & rest & LRs & A4). split; [keepA A1 MU WM; img_unf; lia|].
               split; [keepA A2 MU WM; img_unf; lia|]. split; [keepA A3 MU WM; img_unf; lia|].
               exists rest. split; [exact LRs|].
               match type of A4 with rw_cells _ _ _ ?cs => assert (SZ4 : Z.of_nat (cells_size cs) = 4096) by reflexivity end.
               eapply rw_cells_transport; [exact A4| exact MU| exact WM|]. cbn [disjoint_from]. rewrite SZ4. split; [| exact I]. img_unf. lia. }
      split. { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
               exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
               - keepA F1 MU WM. img_unf. lia.
               - keepA F3 MU WM. img_unf. lia. }
      split. { eapply bytes_at_transport; [exact PAY| exact MU|]. cbn. split; [| exact I].
               destruct (heap_apartO st L mC (ac_buf F) nb HP ltac:(unfold L; apply in_or_app; left; exact INB) NbL BUFNB);
                 unfold zlength in *; rewrite to_bytes_length; lia. }
      split. { eapply bytes_at_transport; [exact CFG| exact MU|]. cbn. split; [| exact I].
               destruct (heap_apartO st L mC (ac_buf F) nb HP ltac:(unfold L; apply in_or_app; left; exact INB) NbL BUFNB);
                 unfold zlength in *; rewrite to_bytes_length; lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [keepA ERR MU WM; img_unf; lia|].
      split. { unfold stdout_ptr_cells in *. destruct UP as [U1 U2]. split; [keepA U1 MU WM; img_unf; lia| keepA U2 MU WM; img_unf; lia]. }
      split. { intros a Ha. rewrite <- (UR a Ha). apply MU. unfold wz. rewrite unsigned_lit by (img_unf; lia). cbn. split; [| exact I]. img_unf. lia. }
      split; [exact MI'|].
      split. { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; split; [| exact I]; lia]. }
      eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor; [| constructor]. cbn. img_unf. lia. }
    split; [exact DI|]. split; [exact MF|].
    split; [exact SLT|]. split; [exact NTH|]. split; [exact PWSL|]. split; [exact USED|]. split; [exact RWR|].
    split; [exact INhb|]. split; [exact HBS|].
    split.
    { destruct BD as ((scr & S0) & (sc2 & S1) & (sc3 & S2) & HNb & (h2 & SH) & (loc & SL)).
      split; [exists scr; eapply rw_cells_transport; [exact S0| exact MU| exact WM| stk_disj]|].
      split; [exists sc2; eapply rw_cells_transport; [exact S1| exact MU| exact WM| stk_disj]|].
      split; [exists sc3; eapply rw_cells_transport; [exact S2| exact MU| exact WM| stk_disj]|].
      split; [eapply rw_cells_transport; [exact HNb| exact MU| exact WM| stk_disj]|].
      split; [exists h2; eapply rw_cells_transport; [exact SH| exact MU| exact WM| stk_disj]|].
      exists loc. eapply rw_cells_transport; [exact SL| exact MU| exact WM| stk_disj]. }
    eapply presP_trans; [exact PRA|]. intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    unfold pclient in HC. destruct HC as [[H1 _]|[HC|[HC _]]].
    - lia.
    - destruct HC as (b0 & Hb & Hr).
      pose proof (APART b0 ltac:(unfold L; apply in_or_app; left; exact Hb)
                      ltac:(intros E; subst b0; pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND; unfold L in ND;
                            exact (nodup_map_split _ _ _ nb nb ND Hb
                                     ltac:(apply in_or_app; left; apply in_or_app; left; exact INnb) eq_refl)) a Hr) as X. lia.
    - unfold GLOBALS_TOP, PRELRO_LO in HC. lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** STAGE E                                                         *)
  (* ------------------------------------------------------------------- *)
  Theorem u8_extra_of_name : a8_name_stmt librep hp -> a8_extra_stmt librep hp.
  Proof using LR_FRAME MALLOC TW.
    intros NAME. unfold a8_extra_stmt.
    intros F d dC m mC st cC LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc hb FR fc
           x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K STR TR OSR XFR FRM.
    pose proof K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX) & DI & MF & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F dC st mC cC (pre ++ LA0) LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof PRE as (_ & _ & _ & _ & PL & PCFEc & FEPL & _ & _).
    assert (ZPL : zlength (d_prog dC) = mv_prog_len cC) by (rewrite <- PL, to_bytes_length; reflexivity).
    assert (PCFE : d_pc dC <= d_fe dC) by (pose proof (vw_cur _ WF) as X; lia).
    destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC hb HP INhb) as (RH1 & RH3 & RH4 & RH5).
    set (P := to_bytes (d_prog dC)) in *.
    (* ==== the model's flag ==== *)
    unfold a8_eMO.
    eapply (implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & FREL & FWF & FKEEP). fold P in FV, FREL.
    pose proof FKEEP as (F_pg & F_cf & F_fe & F_h & F_t & F_ar & F_bl & F_sc & F_an & _).
    assert (FVR : 0 <= flag_val cC P <= 1) by (rewrite <- FV; destruct (fst (PA_model.flagD dC)); cbn; lia).
    (* ==== the machine: the extra's flag, a call (the stage's entry; ra = target_run+0x1720) ==== *)
    apply implM_prefix'. unfold a8_ms.
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2_proof.dsl_flag_spec_r2 (ac_sp F) (ac_sp F + 504) cC P (ac_lo F) mC FR fc);
        [ exact V | unfold u8ro; rewrite E1; exact PAY | exact MEMI | exact PRE | exact (flag_okO hp _ _ dC cC REL WF) | exact ST
        | lia | lia | rewrite E1, <- ZPL; lia ]. }
    cbv beta. intros ms' PO. unfold dsl_flag_post in PO.
    destruct PO as (x1' & x11' & x12' & x13' & m1 & -> & MU1 & WM1 & MI1 & V1 & U1 & ST1).
    rewrite (ret_pc_even U8_RET_F3) by (unfold U8_RET_F3; cbn; lia).
    set (dF := snd (PA_model.flagD dC)) in *. set (c1 := flag_vmc cC P) in *.
    (* a8K across the call (         's a8K_callV): V's reservoir words and the 16 bytes below SPF *)
    assert (CW1 : a8_callW F [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)]).
    { unfold a8_callW, P_V_OFF. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia|]. constructor; [left; cbn; lia| constructor]. }
    assert (K1 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1 c1).
    { eapply (a8K_callV librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dF st mC m1 cC c1 _ AOK K MU1 WM1 CW1 MI1 ST1 V1 FREL FWF);
        [ reflexivity | reflexivity | exact F_ar | exact F_h | exact F_t | exact F_bl | exact F_pg | exact F_cf | exact F_sc | exact F_an
        | exact (PA_model.flagD_dinv dC DI) | exact (PA_model.flagD_mf dC PCFE) ]. }
    assert (KH1 : forall A0 cs, rw_cells psegs mC A0 cs -> 0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegs m1 A0 cs).
    { intros A0 cs RC H1 H2. eapply rw_cells_transport; [exact RC| exact MU1| exact WM1|]. cbn [disjoint_from].
      split; [left; lia|]. split; [left; lia|]. split; [left; lia| exact I]. }
    assert (STR1 : a8_struct m1 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
    { eapply a8_struct_keepO; [exact HBS| exact STR|]. intros A0 cs RC H1 H2. apply KH1; [exact RC| lia| lia]. }
    (* the out word n: the first 8 of the 56 local bytes at SPF + 1152 *)
    pose proof K1 as ((LBL1 & errv1 & V1k & REL1 & WF1 & BAND1 & CH1 & SCR1 & HP1 & PA1 & PH1 & PT1 & PB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1
                       & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1k & AUX1) & DI1 & MF1 & _ & _ & _ & _ & _ & _ & _ & BD1 & PRA1).
    destruct BD1 as (_ & _ & _ & _ & _ & (loc1 & BLOC1)).
    pose proof (rw_cells_split_CB psegs m1 (ac_sp F + 1152) [] 56 loc1 [] [8; 48]%nat BLOC1 ltac:(reflexivity)) as SS. cbn [mk_CB_cells app] in SS.
    lazymatch type of SS with rw_cells _ _ _ (CB 8 ?a :: CB 48 ?b :: _) => set (lc0 := a) in SS; set (lc1 := b) in SS end.
    pose proof (rw_cells_cb_words m1 (ac_sp F + 1152) [] 1 lc0 [CB 48 lc1] SS) as SS1. cbn [zcells zjunks app map firstn skipn] in SS1. clear SS.
    pose proof (proj1 (rw_cells_app psegs m1 (ac_sp F + 1152) [_] [CB 48 lc1]) SS1) as [LC0 LC1].
    cbn [cells_size csize Nat.add] in LC1. change (Z.of_nat 8) with 8 in LC1. clear SS1.
    (* ==== us11: the flag's branch ==== *)
    eapply (us11 _ (ac_sp F) (flag_val cC P) _ m1 FR fc); [lia| lia| lia| exact MI1| exact LC0| |].
    - (* ===== no extra: the name stage at once ===== *)
      intros FZ. rewrite FZ in FV. revert FV. destruct (fst (PA_model.flagD dC)); intros FV; [cbn in FV; lia|].
      apply evt_done. cbv beta iota.
      eapply (implMD_run_bind _ (fun d0 : DS => (@None (list Z), d0))); [intros st0; reflexivity|]. cbv beta. cbn [fst snd].
      eapply (NAME F d dF m m1 st c1 LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K1 | exact STR1 | exact TR | exact OSR | exact XFR
        | reflexivity | intros X; exfalso; apply X; reflexivity | exact FRM ].
    - (* ===== an extra: n := 0 ; dsl_take(V, 256, &n) ===== *)
      intros m1s FNZ C0 MU1s WM1s MI1s.
      assert (FT : fst (PA_model.flagD dC) = true) by (revert FV; destruct (fst (PA_model.flagD dC)); intros FV; [reflexivity| cbn in FV; lia]).
      rewrite FT. cbv beta iota.
      (* a8K across the zero store (the locals band re-formed) *)
      assert (LC1s : rw_cells psegs m1s (ac_sp F + 1152 + 8) [CB 48 lc1]).
      { eapply rw_cells_transport; [exact LC1| exact MU1s| exact WM1s|]. cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I]. }
      assert (LOC1s : exists loc, rw_cells psegs m1s (ac_sp F + 1152) [CB 56 loc]).
      { eapply rw_bandO; [eapply rw_catO; [exact C0| exact LC1s| cbn [cells_size csize Nat.add]; lia]| reflexivity]. }
      assert (V1s : VAT psegs m1s (ac_sp F + P_V_OFF) c1).
      { unfold VAT in *. eapply rw_cells_transport; [exact V1k| exact MU1s| exact WM1s|].
        rewrite VmCells.vcells_size. unfold VSIZE, P_V_OFF. cbn [disjoint_from]. split; [lia| exact I]. }
      assert (ST1s : stk psegs m1s (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact ST1k| exact MU1s| exact WM1s| cbn; split; [lia| exact I]]. }
      assert (CWL1 : a8_callWL F [(ac_sp F + 1152, ac_sp F + 1160)]).
      { unfold a8_callWL, P_V_OFF, P_LOCALS_OFF. constructor; [right; cbn; lia| constructor]. }
      assert (PCF1 : d_pc dF <= d_fe dF) by (pose proof (vw_cur _ WF1) as X; lia).
      assert (K1s : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1s c1).
      { eapply (a8K_callL F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF dF st m1 m1s c1 c1 _ AOK K1 MU1s WM1s CWL1 MI1s ST1s V1s REL1 WF1);
          first [ reflexivity | exact DI1 | exact (ArmKitP.mf_refl 0 dF ltac:(lia) PCF1) | exact LOC1s ]. }
      pose proof K1s as ((LBLs & errvs & Vs & RELs & WFs & BANDs & CHs & SCRs & HPs & PAs & PHs & PTs & PBs & LRs & AEFs & SOs & PAYs & CFGs
                          & IB1s & IB2s & IB3s & ERRs & UPs & URs & MEMIs & STs & AUXs) & DIs & MFs & _ & _ & _ & _ & _ & _ & _ & _ & _).
      pose proof (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F dF st m1s c1 (pre ++ LA0) LBLs AOK Vs RELs WFs CHs HPs IB1s IB2s IB3s) as (WFC1 & PRE1 & PPOS1 & PTOP1).
      pose proof RELs as (E1s & _).
      pose proof PRE1 as (_ & _ & _ & _ & PL1 & PCFEc1 & FEPL1 & _ & _).
      pose proof (wf_pc c1 WFC1) as Rpc. unfold zu64 in Rpc.
      assert (ZPL1 : zlength (d_prog dF) = mv_prog_len c1) by (rewrite <- PL1, to_bytes_length; reflexivity).
      assert (PLEN1 : mv_prog c1 + mv_prog_len c1 <= ATOP) by (rewrite E1s, <- ZPL1; exact PTOP1).
      set (P1 := to_bytes (d_prog dF)) in *.
      set (capz := Z.of_N 256%N) in *.
      assert (CAP0 : 0 <= capz) by (unfold capz; lia).
      assert (CAPV : capz = 256) by reflexivity.
      assert (CAPR : Z.of_N 256%N <= 65535) by (cbn; lia).
      (* ---- the model: the take as one state function, then dsl_dup ---- *)
      apply evt_done.
      apply implMD_bind_cps.
      eapply (implMD_run_bind (DslPrimD.dsl_take DslZlib.Lz 256%N) (takeD 256%N)); [intros st0; apply dsl_take_run|].
      pose proof (take_sim hp (ac_pay F) (ac_cfg F) 256%N dF c1 RELs WFs CAPR) as (SB & SR & SW & SK).
      fold capz in SB, SR. fold P1 in SB, SR. unfold take_src in SB, SR. cbn [fst snd] in SB, SR.
      change (H_take.take_vmc c1 P1 capz) with (take_vmc c1 P1 capz) in SR.
      change (H_take.take_w c1 P1 capz) with (take_w c1 P1 capz) in SB.
      pose proof (PA_a26.takeD_prstep 256%N dF) as PS.
      pose proof (PA_a26.takeD_bytes 256%N dF (vw_prog _ WFs)) as FBI.
      set (lt := fst (takeD 256%N dF)) in *. set (dT := snd (takeD 256%N dF)) in *.
      assert (MFT : ArmKitP.mf 0 dF dT) by (apply PA_model.prstep_mf; [exact PS| exact PCF1]).
      assert (DIT : dinv dT) by (eapply PA_model.prstep_dinv; [exact PS| exact PCF1| exact DIs]).
      pose proof (dsl_take_spec_r2_proof.take_w_range c1 P1 capz CAP0 PCFEc1) as (TW0 & TW1 & TW2).
      pose proof (u16_bounds (mv_frame_end c1) P1 (mv_pc c1) PCFEc1) as [U16R PC1R].
      change (snd (u16_fun (mv_frame_end c1) P1 (mv_pc c1))) with (u16_pc c1 P1) in PC1R.
      assert (LENn : zlength lt = take_w c1 P1 capz).
      { pose proof (f_equal (@length _) SB) as SL. rewrite to_bytes_length, length_firstn, length_skipn in SL.
        unfold zlength. cbv delta [DslBytes.byte] in SL |- *. clear - SL TW0 TW1 FEPL1 PL1 PC1R Rpc. lia. }
      pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & _).
      cbv beta.
      (* ---- the machine: dsl_take(V, 256, SPF + 1152), the proved DU site ---- *)
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (dsl_take_spec_r2_proof.dsl_take_spec_r2 (ac_sp F) (ac_sp F + 504) (ac_sp F + 1152) c1 P1 capz (ac_lo F) (Z_to_bv 64 0) m1s FR fc);
          [ exact Vs | unfold u8ro; rewrite E1s; exact PAYs | exact MEMIs | exact PRE1 | clear - CAPV; lia
          | exact C0 | clear - A16; Z.div_mod_to_equations; lia | right; unfold VSIZE; lia | right; lia
          | right; clear - PLEN1 CE ALO; lia
          | exact STs | lia | lia | clear - PLEN1 CE ALO; lia ]. }
      cbv beta. intros ms' PO. unfold dsl_take_post in PO.
      destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PBt & ST2 & OC2).
      rewrite (ret_pc_even U8_RET_TK) by (unfold U8_RET_TK; cbn; lia).
      (* a non-empty slice: inside the payload, the model's bytes *)
      assert (SLICE2 : 0 < take_w c1 P1 capz ->
                ac_pay F <= take_ptr c1 P1 /\ take_ptr c1 P1 + take_w c1 P1 capz <= ac_pay F + zlength (d_prog dF)
                /\ bytes_at psegs m2 (take_ptr c1 P1) (to_bytes lt)).
      { intros POS.
        assert (TWE0 : mv_frame_end c1 <= u16_pc c1 P1 -> take_w c1 P1 capz = 0)
          by (intros GE; unfold take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
        destruct (Z_lt_ge_dec (u16_pc c1 P1) (mv_frame_end c1)) as [LT|GE];
          [| rewrite (TWE0 ltac:(clear - GE; lia)) in POS; clear - POS; lia].
        assert (TPE : take_ptr c1 P1 = mv_prog c1 + u16_pc c1 P1)
          by (unfold take_ptr; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
        rewrite TPE, E1s.
        split; [clear - PC1R Rpc; lia|]. split; [rewrite ZPL1; clear - TW1 FEPL1; lia|].
        rewrite SB.
        unfold u8ro in PBt.
        pose proof (bytes_at_skipn m2 (mv_prog c1) P1 (Z.to_nat (u16_pc c1 P1)) PBt) as SK1.
        replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc c1 P1)) (length P1))) with (u16_pc c1 P1) in SK1
          by (clear - PC1R Rpc FEPL1 PL1; lia).
        rewrite E1s in SK1. apply bytes_at_firstn. exact SK1. }
      set (n := take_w c1 P1 capz) in *.
      set (cT := take_vmc c1 P1 capz) in *.
      (* a8K across the take (the out word holds n; the locals band re-formed) *)
      assert (LC12 : rw_cells psegs m2 (ac_sp F + 1152 + 8) [CB 48 lc1]).
      { eapply rw_cells_transport; [exact LC1s| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
        split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      assert (LOC2 : exists loc, rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]).
      { eapply rw_bandO; [eapply rw_catO; [exact OC2| exact LC12| cbn [cells_size csize Nat.add]; lia]| reflexivity]. }
      assert (CWL2 : a8_callWL F [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 1152, ac_sp F + 1152 + 8); (ac_sp F - 48, ac_sp F)]).
      { unfold a8_callWL, P_V_OFF, P_LOCALS_OFF. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia|]. constructor; [left; cbn; lia| constructor]. }
      assert (K2 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st m2 cT).
      { eapply (a8K_callL F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF dT st m1s m2 c1 cT _ AOK K1s MU2 WM2 CWL2 MI2 ST2 V2 SR SW);
          first [ exact KA | exact KH | exact KT | exact KB | exact KP | exact KC | exact KS | exact KN | exact DIT | exact MFT | exact LOC2 | reflexivity ]. }
      pose proof K2 as ((LBL2 & errv2 & V2k & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & PA2 & PH2 & PT2 & PB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2
                         & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2k & AUX2) & DI2 & MF2 & SLT2 & NTH2 & PWSL2 & USED2 & RWR2 & _ & _ & BD2 & PRA2).
      assert (STR2 : a8_struct m2 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
      { eapply a8_struct_keepO; [exact HBS| exact STR1|]. intros A0 cs RC H1 H2.
        assert (RC1 : rw_cells psegs m1s A0 cs).
        { eapply rw_cells_transport; [exact RC| exact MU1s| exact WM1s|]. cbn [disjoint_from]. split; [clear - H2 RH4 CE ALO; lia| exact I]. }
        eapply rw_cells_transport; [exact RC1| exact MU2| exact WM2|]. cbn [disjoint_from].
        split; [clear - H2 RH4 CE ALO; lia|]. split; [clear - H2 RH4 CE ALO; lia|]. split; [clear - H2 RH4 CE ALO; lia| exact I]. }
      (* ---- us12: n <= 65536 (n <= 256) ; dsl_zalloc(V, n) ---- *)
      eapply (us12 _ (ac_sp F) n _ m2 FR fc); [clear - AL CE ALO; lia| clear - AAB AB47; lia| clear - TW0 TW2 CAPV; lia| exact MI2| exact OC2| |].
      { intros z11 BIG. exfalso. clear - BIG TW2 CAPV. lia. }
      intros SM. apply evt_done.
      (* the model: dsl_dup's guards are false (n <= 256), then dsl_zalloc n *)
      assert (LR0 : 0 <= Z.of_nat (length lt) <= 256) by (zl8h LENn; clear - LENn TW0 TW2 CAPV; lia).
      unfold DslPrimD.dsl_dup. cbv beta zeta.
      lazymatch goal with |- implM _ ((if ?g then _ else _) _) _ _ _ => replace g with false end.
      2:{ symmetry. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite lengthN_length.
          apply orb_false_iff; split; [apply orb_false_iff; split|]; apply N.ltb_ge; clear - LR0; lia. }
      cbv iota.
      replace (lengthN lt + 0)%N with (Z.to_N n).
      2:{ rewrite lengthN_length. zl8h LENn. clear - LENn TW0. lia. }
      assert (EL : map byte_of lt ++ repeatN 0 0 = lt) by (rewrite (DslPrimD.map_byte_of_id lt FBI); apply app_nil_r).
      rewrite EL.
      assert (LRP2 : librepPin librep LA0 b m2 dT (pws cT) (pre ++ LA0) LBL2).
      { exists pre. split; [reflexivity|]. split; [exact PA2|]. split; [exact PH2|]. split; [exact PT2|]. split; [exact PB2| exact LR2]. }
      eapply implMD_bind.
      { pose proof (zalloc_siteA_r2_proof.zalloc_siteA_r2_proof (librepPin librep LA0 b) hp (pin_frame librep LA0 b LR_FRAME)
                      (pin_vm librep LA0 b) (pin_arena librep LA0 b) MALLOC TW) as ZS.
        unfold zalloc_siteA_r2_body in ZS.
        eapply (ZS F dT st m2 cT (pre ++ LA0) LBL2 errv2 (ac_sp F) n FR fc);
          [ exact AOK | exact V2k | exact REL2 | exact WF2 | exact CH2 | exact SCR2 | exact HP2 | exact LRP2 | exact AEF2 | exact SO2
          | exact PAY2 | exact CFG2 | exact IB12 | exact IB22 | exact IB32 | exact ERR2 | exact UP2 | exact UR2 | exact MEMI2 | exact AUX2
          | exact ST2k | unfold ZALLOC_STACK, RMALLOC_STACK; lia | lia | exact A16 | clear - TW0 TW2 CAPV; lia | exact FRM ]. }
      intros ok d9 st9 ms9 PO. cbv beta. apply implMD_ret. cbv beta. cbn [fst snd].
      unfold zallocA_post in PO.
      destruct PO as (u0 & u1 & u2 & w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & m3 & errv3 & -> & ZC & CASE).
      unfold wz in *.
      rewrite (ret_pc_even U8_RET_Z2) by (unfold U8_RET_Z2; cbn; lia).
      pose proof ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & TRC & PR3 & RP3).
      (* what the grant keeps: the out word (above V, a client cell), the cells of the blocks of [pre] *)
      assert (OC3 : rw_cells psegs m3 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
      { eapply rw_cells_presP_keepO; [exact OC2| exact PR3| clear; lia| clear - AAB AB47; cbn [cells_size csize Nat.add]; lia|].
        intros a Ha Y. unfold winVP, P_V_OFF in Y. cbn [cells_size csize Nat.add] in Ha. clear - Ha Y. lia. }
      assert (KEEPB3 : forall b0 A0 cs, In b0 pre -> rw_cells psegs m2 A0 cs -> blk_addr b0 <= A0 ->
                         A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 -> rw_cells psegs m3 A0 cs).
      { intros b0 A0 cs Hb RC H1 H2.
        pose proof (pre_rangeO st (ac_lb F) pre LA0 LBL2 m2 b0 HP2 Hb) as (Q1 & Q3 & Q4 & Q5).
        eapply rpres_rw_cells; [exact RP3| exact RC| |].
        - right. right. exists b0. split; [apply in_pre_heapO; exact Hb| split; [exact H1| exact H2]].
        - intros a Ha Xa. unfold vwin_al, P_V_OFF in Xa. clear - Ha Xa H1 H2 Q4 CE ALO. lia. }
      assert (STR3 : a8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
      { eapply a8_struct_keepO; [exact HBS| exact STR2|]. intros A0 cs RC H1 H2. exact (KEEPB3 hb A0 cs INhb RC H1 H2). }
      assert (BAND3 : PCONSTS_any F m3).
      { destruct BAND2 as (af & rp & B1 & B2 & B3). exists af, rp. unfold PCONSTS in *. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_V_OFF in *.
        split; [apply (TRC _ _ B1); [lia| unfold const_cellsC; cbn [cells_size csize Nat.add]; lia]|].
        split; [apply (TRC _ _ B2); [lia| unfold const_cells; cbn [cells_size csize Nat.add]; lia]|].
        apply (TRC _ _ B3); [lia| rewrite const_cellsB_size; lia]. }
      assert (BD3 : a8_bands F m3 hnv) by exact (a8_bands_siteO F m2 m3 hnv AOK BD2 TRC PR3).
      assert (PRA3 : presP F (winArmP F) m m3).
      { eapply presP_trans; [exact PRA2| eapply presP_weakenO; [| exact PR3]]. intros a Ha. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
      destruct ok; cbv iota.
      + (* ======== granted: the extra's block in front of [pre] ======== *)
        destruct CASE as (p & A & Ed9 & Ea0 & RBR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BP3). subst d9 w0.
        pose proof RBR as (RA1 & RA2 & RA3 & RA4 & RA5).
        destruct (zalloc_siteA_r2_proof.zgrant_fields dT p (16 + n)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & _).
        destruct LR3 as (pre3 & _ & _ & _ & _ & _ & LRb3).
        assert (PCT : d_pc dT <= d_fe dT) by (pose proof (vw_cur _ SW) as X; lia).
        assert (NIN : ~ In (p, A, 16 + n) pre).
        { intros Hin. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
          rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
          apply NI. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hin. }
        assert (NHB : (p, A, 16 + n) <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        assert (BS : blk_size (p, A, 16 + n) = 16 + n) by reflexivity.
        assert (BA : blk_addr (p, A, 16 + n) = A) by reflexivity.
        (* every block of the entry lists lies apart from the fresh block *)
        assert (APB : forall b0, In b0 (ac_lb F ++ (pre ++ LA0) ++ LBL2) -> blk_addr b0 + blk_size b0 <= A \/ A + (16 + n) <= blk_addr b0).
        { intros b0 Hb.
          assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: pre ++ LA0) ++ LBL2)).
          { apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|]. apply in_or_app; right.
            apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
          assert (NE : blk_id (p, A, 16 + n) <> blk_id b0).
          { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND. intros E.
            apply in_app_or in Hb. destruct Hb as [Hb|Hb].
            - symmetry in E.
              exact (nodup_map_split blk_id (ac_lb F) (((p, A, 16 + n) :: pre ++ LA0) ++ LBL2) b0 (p, A, 16 + n) ND Hb
                       ltac:(apply in_or_app; left; left; reflexivity) E).
            - rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND.
              apply NoDup_cons_iff in ND. destruct ND as [NI _].
              apply NI. rewrite E. apply in_map. exact Hb. }
          pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3
                        ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
          cbn in DJ. clear - DJ. lia. }
        assert (K3 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (zgrant dT p (16 + n)) st9 m3
                       (zgrow_c cT A (16 + n))).
        { split.
          { exists LBL2, errv3.
            split; [exact V3|]. split; [exact REL3|]. split; [exact WF3|]. split; [exact BAND3|].
            split; [exact CH3|]. split; [exact SCR3|]. split; [exact HP3|].
            split; [rewrite G_ar, PA2; reflexivity|].
            split; [rewrite G_h; exact PH2|]. split; [rewrite G_t; exact PT2|]. split; [rewrite G_bl; exact PB2|].
            split; [exact LRb3|].
            split; [unfold allocinj_cells in AEF3 |- *; rewrite ?G_cf, ?G_sc, ?G_an; exact AEF3|].
            split; [exact SO3|].
            split; [rewrite G_pg; exact PAY3|]. split; [rewrite G_cf; exact CFG3|].
            split; [exact IB12|]. split; [rewrite G_cf; exact IB22|]. split; [rewrite G_pg; exact IB32|].
            split; [exact ERR3|]. split; [exact UP3|]. split; [exact UR3|]. split; [exact MI3|]. split; [exact ST3| exact AUX3]. }
          split; [apply zgrant_dinvO; [exact DI2| lia| exact WF3]|].
          split; [eapply ArmKitP.mf_mono; [eapply (ArmKitP.mf_trans 6 0); [exact MF2| exact (zgrant_mfO dT p _ PCT)| lia| lia]| lia]|].
          split; [exact SLT2|]. split; [rewrite G_h; exact NTH2|]. split; [exact PWSL2|].
          split; [exact USED2|]. split; [exact RWR2|]. split; [right; exact INhb|]. split; [exact HBS|].
          split; [exact BD3| exact PRA3]. }
        (* the common end: the two stores (us14) and the name stage *)
        assert (CONT : forall (m4 : mem) (v1 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v28 v29 v30 v31 : word),
                  a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (zgrant dT p (16 + n)) st9 m4 (zgrow_c cT A (16 + n)) ->
                  a8_struct m4 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
                  rw_cells psegs m4 (A + 16) [CB (length lt) (map (fun v => Z_to_bv 8 v) lt)] ->
                  rw_cells psegs m4 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)] -> mem_inv psegs m4 ->
                  evt psegs (fun ms' => implM psegs (a8_nMO slot hnv ds1 z1 hn1 rw text time os xf hcrc (Some lt) (zgrant dT p (16 + n))) st9
                                          (a8_qacc librep hp F d m) ms')
                    (MS (mkR v1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) v5 v6 v7 (Z_to_bv 64 (blk_addr hb + 16)) v9
                             v10 v11 v12 v13 v14 v15 v16 v17 v18 (Z_to_bv 64 (A + 16))
                             (Z_to_bv 64 rw) (Z_to_bv 64 8) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 pv) (Z_to_bv 64 PDSL_STATICS)
                             (Z_to_bv 64 (ac_sp F + P_VH_END)) x26 (Z_to_bv 64 1) v28 v29 v30 v31)
                         FR (Z_to_bv 64 U8_RET_MC) fc None m4 (seg_rom psegs))).
        { intros m4 v1 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v28 v29 v30 v31 K4 STR4 BUF4 OC4 MI4.
          pose proof K4 as ((LBL4 & _ & _ & _ & _ & _ & _ & _ & HP4 & _) & _).
          eapply (us14 _ (ac_sp F) (blk_addr hb + 16) n (Z_to_bv 64 (A + 16)) (Z_to_bv 64 0) (Z_to_bv 64 0) m4 FR fc);
            [ clear - AL CE ALO; lia | clear - AAB AB47; lia | clear - RH1; lia | clear - RH4 HBS CE ALO AAB AB47; lia
            | clear - TW0 TW2 CAPV; lia | exact MI4 | exact OC4 | | ].
          { pose proof (midT_ext_cells _ _ _ _ _ _ (proj1 (proj2 STR4))) as X.
            replace (blk_addr hb + 16 + 24) with (blk_addr hb + 40) by (clear; lia). exact X. }
          intros m5 C5 MU5 WM5 MI5. apply evt_done.
          assert (K5 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (zgrant dT p (16 + n)) st9 m5 (zgrow_c cT A (16 + n))).
          { eapply (a8K_storeH librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) _ st9 m4 m5 _
                      (blk_addr hb + 16 + 24) (blk_addr hb + 16 + 36));
              [exact AOK| exact K4| exact MU5| exact WM5| exact MI5| clear; lia| clear; lia| clear - HBS; lia]. }
          assert (STR5 : a8_struct m5 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO (Some lt)) (if hcrc then 1 else 0)
                           (A + 16) 0 0).
          { destruct STR4 as (S1 & S2 & S3 & S4).
            replace (xlenO (Some lt)) with n by (cbn [xlenO]; rewrite LENn; reflexivity).
            split; [eapply rw_cells_transport; [exact S1| exact MU5| exact WM5| cbn; lia]|].
            split.
            { eapply midT_set_ext; [exact S2| | exact WM5|].
              - replace (blk_addr hb + 40 + 12) with (blk_addr hb + 16 + 36) by (clear; lia).
                replace (blk_addr hb + 40) with (blk_addr hb + 16 + 24) by (clear; lia). exact MU5.
              - replace (blk_addr hb + 40) with (blk_addr hb + 16 + 24) by (clear; lia). exact C5. }
            split; [eapply rw_cells_transport; [exact S3| exact MU5| exact WM5| cbn; lia]|].
            eapply rw_cells_transport; [exact S4| exact MU5| exact WM5| cbn; lia]. }
          assert (HBN5 : hbufO m5 ((p, A, 16 + n) :: pre) (Some lt) (p, A, 16 + n) (A + 16)).
          { eapply (hbufO_storeO st9 (ac_lb F) ((p, A, 16 + n) :: pre) LA0 LBL4 m4 m5 (Some lt) (p, A, 16 + n) (A + 16) hb
                      (blk_addr hb + 16 + 24) (blk_addr hb + 16 + 36));
              [exact HP4| right; exact INhb| intros _; exact NHB| clear; lia| clear - HBS; lia| exact MU5| exact WM5|].
            unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
            split; [rewrite BS; zl8h LENn; clear - LENn; lia|]. split; [exact BUF4|].
            split; [exact FBI| zl8h LENn; clear - LENn TW2 CAPV; lia]. }
          eapply (NAME F d (zgrant dT p (16 + n)) m m5 st9 (zgrow_c cT A (16 + n)) LA0 ((p, A, 16 + n) :: pre) b slot hnv ds1 z1 hn1 rw pv
                    text time os xf hcrc (Some lt) hb (p, A, 16 + n) (A + 16) FR fc);
            [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K5 | exact STR5 | exact TR | exact OSR | exact XFR
            | exact HBN5 | intros _; exact NHB | exact FRM ]. }
        (* ---- us13: q <> 0 ; n = 0 -> the stores at once ; else memcpy(q, lit, n) ---- *)
        assert (QR : 0 <= A + 16 < 2^64) by (clear - RA1 RA3 RA4 TW0 CE ALO AAB AB47; lia).
        assert (NR : 0 <= n < 2^64) by (clear - TW0 TW2 CAPV; lia).
        eapply (us13 _ (ac_sp F) (A + 16) n _ m3 FR fc); [exact QR| exact NR| | |].
        * intros Q0. exfalso. clear - Q0 RA1. lia.
        * intros _ N0.
          apply CONT; [exact K3| exact STR3| | exact OC3| exact MI3].
          assert (LT0 : length lt = 0%nat) by (zl8h LENn; clear - LENn N0; lia).
          apply length_zero_iff_nil in LT0. rewrite LT0. cbn [length map].
          replace (Z.to_nat n) with 0%nat in BP3 by (clear - N0; lia). cbn [repeat] in BP3. exact BP3.
        * intros _ NN0.
          assert (NPOS : 0 < n) by (clear - NN0 TW0; lia).
          destruct (SLICE2 NPOS) as (SP1 & SP2 & SP3).
          (* the source at m3: the take's bytes inside the payload, kept by the grant *)
          zl8h IB2s.
          assert (SRC3 : bytes_at psegs m3 (take_ptr c1 P1) (to_bytes lt)).
          { eapply rpres_bytes_at; [exact RP3| exact SP3| |].
            - right; right. exists (ac_buf F). split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length.
              zl8h LENn. clear - SP1 SP2 IB1s IB2s IB3s LENn. lia.
            - intros a Ha. unfold vwin_al, P_V_OFF. rewrite to_bytes_length in Ha. zl8h LENn. clear - Ha SP2 PTOP1 CE ALO LENn. lia. }
          pose proof (APB (ac_buf F) ltac:(apply in_or_app; left; exact INB)) as DJB.
          assert (TPR : 0 <= take_ptr c1 P1 < 2^64) by (clear - SP1 SP2 PTOP1 PPOS1 CE ALO AAB AB47 TW0; lia).
          eapply evt_cut.
          { eapply memcpy_spec with (src := to_bytes lt) (junk := repeat (Z_to_bv 8 0) (Z.to_nat n));
              rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR), ?(unsigned_lit _ TPR);
              [ exact SRC3 | rewrite to_bytes_length; zl8h LENn; clear - LENn TW0; lia | exact BP3 | | exact MI3 ].
            zl8h LENn. clear - DJB SP1 SP2 IB1s IB2s IB3s LENn. lia. }
          cbv beta. intros ms' PO. unfold memcpy_post in PO.
          destruct PO as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m4 & -> & MU4 & WM4 & MI4 & DST4 & SRC4).
          rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR) in MU4. rewrite ?(unsigned_lit _ QR), ?(unsigned_lit _ NR) in DST4.
          rewrite (ret_pc_even U8_RET_MC) by (unfold U8_RET_MC; cbn; lia).
          assert (K4 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) (zgrant dT p (16 + n)) st9 m4 (zgrow_c cT A (16 + n))).
          { eapply (a8K_storeB F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb ((p, A, 16 + n) :: pre) _ st9 m3 m4 _ (p, A, 16 + n) (A + 16) (A + 16 + n));
              [exact AOK| exact K3| exact MU4| exact WM4| exact MI4| left; reflexivity| rewrite BS; clear - TW2 CAPV; lia
              | rewrite BA; clear; lia| clear - TW0; lia| rewrite BA, BS; clear; lia]. }
          assert (APhb : blk_addr hb + blk_size hb <= A \/ A + (16 + n) <= blk_addr hb) by (apply APB; apply in_pre_heapO; exact INhb).
          assert (STR4 : a8_struct m4 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
          { eapply a8_struct_keepO; [exact HBS| exact STR3|]. intros A0 cs RC H1 H2.
            eapply rw_cells_transport; [exact RC| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [clear - APhb H1 H2; lia| exact I]. }
          assert (OC4 : rw_cells psegs m4 (ac_sp F + 1152) [C8 (Z_to_bv 64 n)]).
          { eapply rw_cells_transport; [exact OC3| exact MU4| exact WM4|]. cbn [disjoint_from cells_size csize]. split; [clear - RA4 CE ALO; lia| exact I]. }
          assert (BUF4 : rw_cells psegs m4 (A + 16) [CB (length lt) (map (fun v => Z_to_bv 8 v) lt)]).
          { replace (length lt) with (Z.to_nat n) by (zl8h LENn; clear - LENn TW0; lia). exact DST4. }
          eapply CONT; [exact K4| exact STR4| exact BUF4| exact OC4| exact MI4].
      + (* ======== refused: no extra ======== *)
        destruct CASE as (Ed9 & Ea0 & V3 & CH3 & SCR3 & HP3 & LR3). subst d9 w0.
        destruct LR3 as (pre3 & _ & _ & _ & _ & _ & LRb3).
        assert (K3 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st9 m3 cT).
        { split.
          { exists LBL2, errv3.
            split; [exact V3|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND3|]. split; [exact CH3|]. split; [exact SCR3|].
            split; [exact HP3|]. split; [exact PA2|]. split; [exact PH2|]. split; [exact PT2|]. split; [exact PB2|].
            split; [exact LRb3|]. split; [exact AEF3|]. split; [exact SO3|]. split; [exact PAY3|]. split; [exact CFG3|].
            split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
            split; [exact ERR3|]. split; [exact UP3|]. split; [exact UR3|]. split; [exact MI3|]. split; [exact ST3| exact AUX3]. }
          split; [exact DI2|]. split; [exact MF2|].
          split; [exact SLT2|]. split; [exact NTH2|]. split; [exact PWSL2|].
          split; [exact USED2|]. split; [exact RWR2|]. split; [exact INhb|]. split; [exact HBS|].
          split; [exact BD3| exact PRA3]. }
        eapply (us13 _ (ac_sp F) 0 n _ m3 FR fc);
          [lia| clear - TW0 TW2 CAPV; lia| | intros X; exfalso; apply X; reflexivity| intros X; exfalso; apply X; reflexivity].
        intros _. apply evt_done.
        eapply (NAME F d dT m m3 st9 cT LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
          [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K3 | exact STR3 | exact TR | exact OSR | exact XFR
          | reflexivity | intros X; exfalso; apply X; reflexivity | exact FRM ].
  Qed.
End U8E.
