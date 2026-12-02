(*                       STAGE R of r2 UBSan arm 8, the chain: u8_fields_of_extra : a8_extra_stmt -> a8_fields_stmt
   (11-15 P_dhdrO_f.v:216 dhdr_fields): text flag, us6 (store at h), time u32, us7 (h+8), os u8, us8 (h+20), xflags u8, us9 (h+16),
   hcrc flag, us10 (h+68), then the extra's flag call = stage E's entry. Steps: SegUA08.U_A08_R (a8K_flag_step, a8K_u32_step,
   a8K_u8_step), stores: U_A08_stages.a8K_storeH, the struct's cells: the lemmas below. SECTION HYPOTHESES: LR_FRAME. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 H_u16 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep VmCells DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_model P_fr_mut4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_mut_model P_vop_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_seg U_A08_model U_A08_head U_A08_stages U_A08_R.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ------------------------------------------------------------------- *)
(** single cells of a cell list                                         *)
(* ------------------------------------------------------------------- *)
Lemma rw_cells_pick8 : forall (m : mem) A a pre c post,
  rw_cells psegs m A (pre ++ c :: post) -> A + Z.of_nat (cells_size pre) = a -> rw_cells psegs m a [c].
Proof.
  intros m A a pre c post H E. subst a.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [_ H].
  apply (proj1 (rw_cells_app psegs _ _ [c] post)) in H as [H _]. exact H.
Qed.

(** one cell of a cell list replaced by a store of its size *)
Lemma rw_cells_mid8 : forall (m m' : mem) A a e pre c c' post,
  rw_cells psegs m A (pre ++ c :: post) -> A + Z.of_nat (cells_size pre) = a -> a + Z.of_nat (csize c) = e -> csize c' = csize c ->
  rw_cells psegs m' a [c'] -> munch [(a, e)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' A (pre ++ c' :: post).
Proof.
  intros m m' A a e pre c c' post H EA EE SZ H' MU WM. subst a e.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [Hp Hr].
  apply (proj1 (rw_cells_app psegs _ _ [c] post)) in Hr as [Hc Hq].
  apply (proj2 (rw_cells_app psegs _ _ _ _)). split.
  - eapply rw_cells_transport; [exact Hp| exact MU| exact WM| cbn; split; [lia| exact I]].
  - apply (proj2 (rw_cells_app psegs _ _ [c'] post)). split; [exact H'|].
    cbn [cells_size] in *. rewrite SZ. eapply rw_cells_transport; [exact Hq| exact MU| exact WM| cbn; split; [lia| exact I]].
Qed.

(** a cell list apart from a one-interval store survives it *)
Lemma rw_cells_keepN8 : forall (m m' : mem) lo hi A0 cs n,
  rw_cells psegs m A0 cs -> Z.of_nat (cells_size cs) = n -> munch [(lo, hi)] m m' -> wmono psegs m m' ->
  (A0 + n <= lo \/ hi <= A0) -> rw_cells psegs m' A0 cs.
Proof.
  intros m m' lo hi A0 cs n H E MU WM D.
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [disjoint_from]. rewrite E. split; [exact D| exact I].
Qed.

(* ------------------------------------------------------------------- *)
(** the struct (U_A08_stages.a8_struct) across the stage's stores       *)
(* ------------------------------------------------------------------- *)
(** the struct survives anything that keeps every cell list below [lo] *)
Lemma a8_struct_low8 : forall (m m' : mem) A lo tx tm xfl osv xl hc pe pn pc,
  a8_struct m A tx tm xfl osv xl hc pe pn pc -> A + 96 <= lo ->
  (forall A0 cs, rw_cells psegs m A0 cs -> A0 + Z.of_nat (cells_size cs) <= lo -> rw_cells psegs m' A0 cs) ->
  a8_struct m' A tx tm xfl osv xl hc pe pn pc.
Proof.
  intros m m' A lo tx tm xfl osv xl hc pe pn pc (S1 & S2 & S3 & S4) HL K.
  split; [apply K; [exact S1| cbn; lia]|]. split; [apply K; [exact S2| unfold midT; cbn; lia]|].
  split; [apply K; [exact S3| cbn; lia]|]. apply K; [exact S4| cbn; lia].
Qed.

(** the five field cells, at the addresses of the arm's stores (s0 = A + 16) *)
Lemma a8_struct_cells8 : forall (m : mem) A tx tm xfl osv xl hc pe pn pc,
  a8_struct m A tx tm xfl osv xl hc pe pn pc ->
  rw_cells psegs m (A + 16) [C4 (Z_to_bv 64 tx)] /\ rw_cells psegs m (A + 16 + 8) [C8 (Z_to_bv 64 tm)]
  /\ rw_cells psegs m (A + 16 + 16) [C4 (Z_to_bv 64 xfl)] /\ rw_cells psegs m (A + 16 + 20) [C4 (Z_to_bv 64 osv)]
  /\ rw_cells psegs m (A + 16 + 68) [C4 (Z_to_bv 64 hc)].
Proof.
  intros m A tx tm xfl osv xl hc pe pn pc (S1 & _ & S3 & _).
  split; [eapply (rw_cells_pick8 m (A + 16) (A + 16) []); [exact S1| cbn; lia]|].
  split; [eapply (rw_cells_pick8 m (A + 16) (A + 16 + 8) [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4)]); [exact S1| cbn; lia]|].
  split; [eapply (rw_cells_pick8 m (A + 16) (A + 16 + 16) [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm)]);
          [exact S1| cbn; lia]|].
  split; [eapply (rw_cells_pick8 m (A + 16) (A + 16 + 20)
                    [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm); C4 (Z_to_bv 64 xfl)]); [exact S1| cbn; lia]|].
  replace (A + 16 + 68) with (A + 84) by lia. exact S3.
Qed.

(** a store inside the first cell list, the rest kept *)
Lemma a8_struct_l1_8 : forall (m m' : mem) A lo hi tx tm xfl osv xl hc pe pn pc tx' tm' xfl' osv',
  a8_struct m A tx tm xfl osv xl hc pe pn pc ->
  rw_cells psegs m' (A + 16) [C4 (Z_to_bv 64 tx'); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm'); C4 (Z_to_bv 64 xfl'); C4 (Z_to_bv 64 osv')] ->
  munch [(lo, hi)] m m' -> wmono psegs m m' -> A + 16 <= lo -> hi <= A + 40 ->
  a8_struct m' A tx' tm' xfl' osv' xl hc pe pn pc.
Proof.
  intros m m' A lo hi tx tm xfl osv xl hc pe pn pc tx' tm' xfl' osv' (S1 & S2 & S3 & S4) W MU WM L H.
  split; [exact W|].
  split; [eapply (rw_cells_keepN8 m m' lo hi _ _ 44); [exact S2| reflexivity| exact MU| exact WM| lia]|].
  split; [eapply (rw_cells_keepN8 m m' lo hi _ _ 4); [exact S3| reflexivity| exact MU| exact WM| lia]|].
  eapply (rw_cells_keepN8 m m' lo hi _ _ 8); [exact S4| reflexivity| exact MU| exact WM| lia].
Qed.

Lemma a8_struct_tx8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc tx',
  a8_struct m A tx tm xfl osv xl hc pe pn pc -> rw_cells psegs m' (A + 16) [C4 (Z_to_bv 64 tx')] ->
  munch [(A + 16, A + 16 + 4)] m m' -> wmono psegs m m' -> a8_struct m' A tx' tm xfl osv xl hc pe pn pc.
Proof.
  intros m m' A tx tm xfl osv xl hc pe pn pc tx' S W MU WM.
  eapply a8_struct_l1_8; [exact S| | exact MU| exact WM| lia| lia].
  exact (rw_cells_mid8 m m' (A + 16) (A + 16) (A + 16 + 4) [] (C4 (Z_to_bv 64 tx)) (C4 (Z_to_bv 64 tx'))
           [CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm); C4 (Z_to_bv 64 xfl); C4 (Z_to_bv 64 osv)]
           (proj1 S) ltac:(cbn; lia) ltac:(cbn; lia) eq_refl W MU WM).
Qed.

Lemma a8_struct_tm8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc tm',
  a8_struct m A tx tm xfl osv xl hc pe pn pc -> rw_cells psegs m' (A + 16 + 8) [C8 (Z_to_bv 64 tm')] ->
  munch [(A + 16 + 8, A + 16 + 16)] m m' -> wmono psegs m m' -> a8_struct m' A tx tm' xfl osv xl hc pe pn pc.
Proof.
  intros m m' A tx tm xfl osv xl hc pe pn pc tm' S W MU WM.
  eapply a8_struct_l1_8; [exact S| | exact MU| exact WM| lia| lia].
  exact (rw_cells_mid8 m m' (A + 16) (A + 16 + 8) (A + 16 + 16) [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4)]
           (C8 (Z_to_bv 64 tm)) (C8 (Z_to_bv 64 tm')) [C4 (Z_to_bv 64 xfl); C4 (Z_to_bv 64 osv)]
           (proj1 S) ltac:(cbn; lia) ltac:(cbn; lia) eq_refl W MU WM).
Qed.

Lemma a8_struct_xf8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc xfl',
  a8_struct m A tx tm xfl osv xl hc pe pn pc -> rw_cells psegs m' (A + 16 + 16) [C4 (Z_to_bv 64 xfl')] ->
  munch [(A + 16 + 16, A + 16 + 20)] m m' -> wmono psegs m m' -> a8_struct m' A tx tm xfl' osv xl hc pe pn pc.
Proof.
  intros m m' A tx tm xfl osv xl hc pe pn pc xfl' S W MU WM.
  eapply a8_struct_l1_8; [exact S| | exact MU| exact WM| lia| lia].
  exact (rw_cells_mid8 m m' (A + 16) (A + 16 + 16) (A + 16 + 20)
           [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm)]
           (C4 (Z_to_bv 64 xfl)) (C4 (Z_to_bv 64 xfl')) [C4 (Z_to_bv 64 osv)]
           (proj1 S) ltac:(cbn; lia) ltac:(cbn; lia) eq_refl W MU WM).
Qed.

Lemma a8_struct_os8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc osv',
  a8_struct m A tx tm xfl osv xl hc pe pn pc -> rw_cells psegs m' (A + 16 + 20) [C4 (Z_to_bv 64 osv')] ->
  munch [(A + 16 + 20, A + 16 + 24)] m m' -> wmono psegs m m' -> a8_struct m' A tx tm xfl osv' xl hc pe pn pc.
Proof.
  intros m m' A tx tm xfl osv xl hc pe pn pc osv' S W MU WM.
  eapply a8_struct_l1_8; [exact S| | exact MU| exact WM| lia| lia].
  exact (rw_cells_mid8 m m' (A + 16) (A + 16 + 20) (A + 16 + 24)
           [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm); C4 (Z_to_bv 64 xfl)]
           (C4 (Z_to_bv 64 osv)) (C4 (Z_to_bv 64 osv')) []
           (proj1 S) ltac:(cbn; lia) ltac:(cbn; lia) eq_refl W MU WM).
Qed.

Lemma a8_struct_hc8 : forall (m m' : mem) A tx tm xfl osv xl hc pe pn pc hc',
  a8_struct m A tx tm xfl osv xl hc pe pn pc -> rw_cells psegs m' (A + 16 + 68) [C4 (Z_to_bv 64 hc')] ->
  munch [(A + 16 + 68, A + 16 + 72)] m m' -> wmono psegs m m' -> a8_struct m' A tx tm xfl osv xl hc' pe pn pc.
Proof.
  intros m m' A tx tm xfl osv xl hc pe pn pc hc' (S1 & S2 & S3 & S4) W MU WM.
  split; [eapply (rw_cells_keepN8 m m' _ _ _ _ 24); [exact S1| reflexivity| exact MU| exact WM| lia]|].
  split; [eapply (rw_cells_keepN8 m m' _ _ _ _ 44); [exact S2| reflexivity| exact MU| exact WM| lia]|].
  split; [replace (A + 84) with (A + 16 + 68) by lia; exact W|].
  eapply (rw_cells_keepN8 m m' _ _ _ _ 8); [exact S4| reflexivity| exact MU| exact WM| lia].
Qed.

Section U8R2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.

  (** the struct's block lies below the stack floor *)
  Lemma a8K_hb_low : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc),
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    0 < blk_addr hb /\ blk_addr hb + blk_size hb <= ac_lo F /\ blk_size hb = 96.
  Proof.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC AOK K.
    destruct K as ((LBL & errv & _ & _ & _ & _ & _ & _ & HP & _) & _ & _ & _ & _ & _ & _ & _ & INhb & HBS & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INhb)) as (R1 & _ & _ & R4 & _).
    split; [lia|]. split; [lia| exact HBS].
  Qed.

  (** s0 = the struct is 8-aligned (its block is 16-aligned); its own lemma, so no mod fact sits in the chain's context *)
  Lemma a8K_h_mod8 : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc),
    a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC -> (blk_addr hb + 16) mod 8 = 0.
  Proof.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC K.
    destruct K as ((LBL & errv & _ & _ & _ & _ & _ & _ & HP & _) & _ & _ & _ & _ & _ & _ & _ & INhb & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INhb)) as (_ & R2 & _).
    apply Z.mod_divide in R2; [| lia]. destruct R2 as [q Hq]. rewrite Hq.
    replace (q * 16 + 16) with ((2 * q + 2) * 8) by lia. apply Z.mod_mul. lia.
  Qed.

  Lemma a8K_minv8 : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc),
    a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC -> mem_inv psegs mC.
  Proof.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC K.
    destruct K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                    & ERR & UP & UR & MEMI & _) & _). exact MEMI.
  Qed.

  (** STAGE R: the five operands and their stores, then stage E *)
  Theorem u8_fields_of_extra : a8_extra_stmt librep hp -> a8_fields_stmt librep hp.
  Proof.
    intros ESTAGE. unfold a8_fields_stmt.
    intros F d dC m mC st cC LA0 pre b slot hnv ds1 z1 hn1 rw pv hb FR fc x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K0 STR0 FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct (a8K_hb_low F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC AOK K0) as (HB0 & HBL & HBS).
    assert (LO : blk_addr hb + 96 <= ac_lo F) by lia.
    unfold a8_fieldsMO, a8_ms.
    (* ==== text: dsl_flag, then us6 [sw a0,0(s0)] ==== *)
    change (Z_to_bv 64 AddrU.f_dsl_flag) with (Z_to_bv 64 dsl_flag_spec_r2.U_DSL_FLAG).
    eapply (a8K_flag_step librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC); [exact AOK| exact K0|].
    destruct (flagD dC) as [tx1 d1].   (* the read value and V's state: opaque from here (no reduction of the readers' models) *)
    intros m1 a1 b11 b12 b13 K1 H1. cbv beta. cbn [fst snd] in K1 |- *.
    rewrite (ret_pc_even U8_RET_F1) by (unfold U8_RET_F1; cbn; lia).
    pose proof (a8_struct_low8 _ _ _ (ac_lo F) _ _ _ _ _ _ _ _ _ STR0 LO H1) as STR1.
    pose proof (a8_struct_cells8 _ _ _ _ _ _ _ _ _ _ _ STR1) as (W1 & _).
    apply implM_prefix'.
    eapply (us6 _ (ac_sp F) (blk_addr hb + 16) _ _ m1 FR fc);
      [lia| lia| lia| lia| eapply a8K_h_mod8; exact K1| eapply a8K_minv8; exact K1| exact W1|].
    intros m1' y11 W1' MU1 WM1 MI1'. apply evt_done.
    pose proof (a8K_storeH librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st m1 m1' _
                  (blk_addr hb + 16) (blk_addr hb + 16 + 4) AOK K1 MU1 WM1 MI1' ltac:(lia) ltac:(lia) ltac:(lia)) as K1'.
    pose proof (a8_struct_tx8 _ _ _ _ _ _ _ _ _ _ _ _ _ STR1 W1' MU1 WM1) as STR1'.
    clear K1 STR1 W1 W1' H1.
    (* ==== time: dsl_u32, then us7 [sd a0,8(s0)] ==== *)
    change (Z_to_bv 64 AddrU.f_dsl_u32) with (Z_to_bv 64 U_DSL_U32).
    eapply (a8K_u32_step librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st m1' _); [exact AOK| exact K1'|].
    destruct (P_vop_lib.u32D d1) as [tm2 d2].
    intros m2 a2 c11 c12 c13 K2 H2 TR. cbv beta. cbn [fst snd] in K2, TR |- *.
    rewrite (ret_pc_even U8_RET_U32) by (unfold U8_RET_U32; cbn; lia).
    pose proof (a8_struct_low8 _ _ _ (ac_lo F) _ _ _ _ _ _ _ _ _ STR1' LO H2) as STR2.
    pose proof (a8_struct_cells8 _ _ _ _ _ _ _ _ _ _ _ STR2) as (_ & W2 & _).
    apply implM_prefix'.
    eapply (us7 _ (ac_sp F) (blk_addr hb + 16) _ _ m2 FR fc); [lia| lia| lia| lia| eapply a8K_minv8; exact K2| exact W2|].
    intros m2' W2' MU2 WM2 MI2'. apply evt_done.
    pose proof (a8K_storeH librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st m2 m2' _
                  (blk_addr hb + 16 + 8) (blk_addr hb + 16 + 16) AOK K2 MU2 WM2 MI2' ltac:(lia) ltac:(lia) ltac:(lia)) as K2'.
    pose proof (a8_struct_tm8 _ _ _ _ _ _ _ _ _ _ _ _ _ STR2 W2' MU2 WM2) as STR2'.
    clear K1' STR1' K2 STR2 W2 W2' H2.
    (* ==== os: dsl_u8, then us8 [sw a0,20(s0)] ==== *)
    change (Z_to_bv 64 AddrU.f_dsl_u8) with (Z_to_bv 64 U_DSL_U8).
    eapply (a8K_u8_step librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st m2' _); [exact AOK| exact K2'|].
    destruct (P_mut_model.choiceD 256 d2) as [os3 d3].
    intros m3 e11 e12 e13 K3 H3 OSR. cbv beta. cbn [fst snd] in K3, OSR |- *.
    rewrite (ret_pc_even U8_RET_U8A) by (unfold U8_RET_U8A; cbn; lia).
    pose proof (a8_struct_low8 _ _ _ (ac_lo F) _ _ _ _ _ _ _ _ _ STR2' LO H3) as STR3.
    pose proof (a8_struct_cells8 _ _ _ _ _ _ _ _ _ _ _ STR3) as (_ & _ & _ & W3 & _).
    apply implM_prefix'.
    eapply (us8 _ (ac_sp F) (blk_addr hb + 16) _ _ m3 FR fc); [lia| lia| lia| lia| eapply a8K_minv8; exact K3| exact W3|].
    intros m3' W3' MU3 WM3 MI3'. apply evt_done.
    pose proof (a8K_storeH librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st m3 m3' _
                  (blk_addr hb + 16 + 20) (blk_addr hb + 16 + 24) AOK K3 MU3 WM3 MI3' ltac:(lia) ltac:(lia) ltac:(lia)) as K3'.
    pose proof (a8_struct_os8 _ _ _ _ _ _ _ _ _ _ _ _ _ STR3 W3' MU3 WM3) as STR3'.
    clear K2' STR2' K3 STR3 W3 W3' H3.
    (* ==== xflags: dsl_u8, then us9 [sw a0,16(s0)] ==== *)
    change (Z_to_bv 64 AddrU.f_dsl_u8) with (Z_to_bv 64 U_DSL_U8).
    eapply (a8K_u8_step librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st m3' _); [exact AOK| exact K3'|].
    destruct (P_mut_model.choiceD 256 d3) as [xf4 d4].
    intros m4 g11 g12 g13 K4 H4 XFR. cbv beta. cbn [fst snd] in K4, XFR |- *.
    rewrite (ret_pc_even U8_RET_U8B) by (unfold U8_RET_U8B; cbn; lia).
    pose proof (a8_struct_low8 _ _ _ (ac_lo F) _ _ _ _ _ _ _ _ _ STR3' LO H4) as STR4.
    pose proof (a8_struct_cells8 _ _ _ _ _ _ _ _ _ _ _ STR4) as (_ & _ & W4 & _).
    apply implM_prefix'.
    eapply (us9 _ (ac_sp F) (blk_addr hb + 16) _ _ m4 FR fc); [lia| lia| lia| lia| eapply a8K_minv8; exact K4| exact W4|].
    intros m4' W4' MU4 WM4 MI4'. apply evt_done.
    pose proof (a8K_storeH librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st m4 m4' _
                  (blk_addr hb + 16 + 16) (blk_addr hb + 16 + 20) AOK K4 MU4 WM4 MI4' ltac:(lia) ltac:(lia) ltac:(lia)) as K4'.
    pose proof (a8_struct_xf8 _ _ _ _ _ _ _ _ _ _ _ _ _ STR4 W4' MU4 WM4) as STR4'.
    clear K3' STR3' K4 STR4 W4 W4' H4.
    (* ==== hcrc: dsl_flag, then us10 [sw a0,68(s0)] ==== *)
    change (Z_to_bv 64 AddrU.f_dsl_flag) with (Z_to_bv 64 dsl_flag_spec_r2.U_DSL_FLAG).
    eapply (a8K_flag_step librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st m4' _); [exact AOK| exact K4'|].
    destruct (flagD d4) as [hc5 d5].
    intros m5 a5 h11 h12 h13 K5 H5. cbv beta. cbn [fst snd] in K5 |- *.
    rewrite (ret_pc_even U8_RET_F2) by (unfold U8_RET_F2; cbn; lia).
    pose proof (a8_struct_low8 _ _ _ (ac_lo F) _ _ _ _ _ _ _ _ _ STR4' LO H5) as STR5.
    pose proof (a8_struct_cells8 _ _ _ _ _ _ _ _ _ _ _ STR5) as (_ & _ & _ & _ & W5).
    apply implM_prefix'.
    eapply (us10 _ (ac_sp F) (blk_addr hb + 16) _ _ m5 FR fc); [lia| lia| lia| lia| eapply a8K_minv8; exact K5| exact W5|].
    intros m5' W5' MU5 WM5 MI5'. apply evt_done.
    pose proof (a8K_storeH librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre _ st m5 m5' _
                  (blk_addr hb + 16 + 68) (blk_addr hb + 16 + 72) AOK K5 MU5 WM5 MI5' ltac:(lia) ltac:(lia) ltac:(lia)) as K5'.
    pose proof (a8_struct_hc8 _ _ _ _ _ _ _ _ _ _ _ _ _ STR5 W5' MU5 WM5) as STR5'.
    clear K4' STR4' K5 STR5 W5 W5' H5.
    (* ==== stage E: the extra's flag call ==== *)
    eapply (ESTAGE F d _ m _ st _ LA0 pre b slot hnv ds1 z1 hn1 rw pv _ _ _ _ _ hb FR fc);
      [exact AOK| exact ROOM| exact NOK| exact NLE| exact NSK| exact K5'| exact STR5'| exact TR| exact OSR| exact XFR| exact FRM].
  Qed.
End U8R2.
