(*                        (                   ,              ): STAGES N AND C of r2 UBSan arm 8 [def_header] (         UBSAN,
   pin                     , lps         ). Module SegUS05J.U_A08_NC. The statements are          's (SegUA08.U_A08_stages,
   read only): a8_name_stmt (target_run+0x177c) and a8_comm_stmt (target_run+0x1794).
     u8_name_of_comm : a8_comm_stmt -> a8_name_stmt   (11-15 D17b/DP/Sp/P_dhdrO_n.v:159 dhdr_name, carried)
     u8_comm_of_tail : a8_tail_stmt -> a8_comm_stmt   (11-15 D17b/DP/Sp/P_dhdrO_c.v:273 dhdr_comm, carried)
   The r2 UBSan dsl_flag is a CALL (du/dsl_flag_spec_r2, PROVED; model r2 D17b/DU/Tr2/Sp/PA_model.flag_sim): no reservoir premise.
   The flag call's footprint is carried by          's a8K_callV, the pointer stores [sd a0,40(s0)] / [sd a0,56(s0)] by its
   a8K_storeH (SegUA08.U_A08_stages, the only copy,     's word       ).
   dsl_cstr: SegUS05J.U_A08_cstr.cstr_siteG at the PINNED relation (du/LibRepPin_r2: librepPin librep LA0 b with its laws
   pin_frame / pin_vm / pin_arena), packaged here as [cstr_a8K] (11-15 P_dhdrO_site.v cstr_pinO + a8K_next: refused at the
   same [pre], granted with the new block in front of [pre]).
   Small lemmas under their 11-15 names (   ): a8_struct_keepO, hbufO_keepO, hbufO_storeO, pre_rangeO, flag_okO,
   a8_bands_siteO (P_dhdrO_site.v / P_dhdrO_n.v), a8_gzh_xlenO (P_dhdrO_c.v:65).
   SECTION HYPOTHESES: LR_FRAME (the free librep's frame law, arm_machP.lr_frame's shape), MALLOC : rmalloc_stmt,
   TW : towrite_stmt (du/zalloc_siteA_r2's library premises, through cstr_siteG). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm USpPres U_u8 A26_sim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2 dsl_take_spec_r2 dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zalloc_siteA_r2_proof u8_pre_ofA_r2_proof dsl_flag_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_cseg U_A08_cstr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_seg U_A08_model U_A08_head U_A08_stages.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small facts (memory and model only)                              *)
(* ===================================================================== *)
(** 11-15 P_dhdrO_site.v:83: the struct rides anything that keeps the cells inside its block *)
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

(** 11-15 P_dhdrO_site.v:128: a filed buffer rides anything that keeps the cells inside the blocks of [pre] *)
Lemma hbufO_keepO : forall (m m' : mem) (pre pre' : list block) o b p, hbufO m pre o b p ->
  (forall x, In x pre -> In x pre') ->
  (forall b0 A0 cs, In b0 pre -> rw_cells psegs m A0 cs -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
     rw_cells psegs m' A0 cs) ->
  hbufO m' pre' o b p.
Proof.
  intros m m' pre pre' o b p HB INC K. unfold hbufO in *. destruct o as [l|]; [| exact HB].
  destruct HB as (Hb & Ep & Sz & RC & FB & LN).
  split; [exact (INC b Hb)|]. split; [exact Ep|]. split; [exact Sz|]. split; [| split; [exact FB| exact LN]].
  apply (K b _ _ Hb RC); [lia| cbn [cells_size csize]; lia].
Qed.

(** the struct's 44 middle bytes: the name word at +16 and the comment word at +32, read and re-filed *)
Lemma midT_split_n : forall pe xl pn pc,
  midT pe xl pn pc = [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 xl); C4 (Z_to_bv 64 0)] ++ [C8 (Z_to_bv 64 pn)]
                     ++ [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 0)].
Proof. reflexivity. Qed.
Lemma midT_split_c : forall pe xl pn pc,
  midT pe xl pn pc = [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 xl); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)]
                     ++ [C8 (Z_to_bv 64 pc)] ++ [C4 (Z_to_bv 64 0)].
Proof. reflexivity. Qed.

Lemma midT_name_cell : forall (m : mem) A pe xl pn pc, rw_cells psegs m A (midT pe xl pn pc) -> rw_cells psegs m (A + 16) [C8 (Z_to_bv 64 pn)].
Proof.
  intros m A pe xl pn pc H. rewrite midT_split_n in H.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [_ H]. apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [H _]. exact H.
Qed.
Lemma midT_comm_cell : forall (m : mem) A pe xl pn pc, rw_cells psegs m A (midT pe xl pn pc) -> rw_cells psegs m (A + 32) [C8 (Z_to_bv 64 pc)].
Proof.
  intros m A pe xl pn pc H. rewrite midT_split_c in H.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [_ H]. apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [H _]. exact H.
Qed.

Lemma midT_set_name : forall (m m' : mem) A pe xl pn pc q, rw_cells psegs m A (midT pe xl pn pc) ->
  munch [(A + 16, A + 24)] m m' -> wmono psegs m m' -> rw_cells psegs m' (A + 16) [C8 (Z_to_bv 64 q)] ->
  rw_cells psegs m' A (midT pe xl q pc).
Proof.
  intros m m' A pe xl pn pc q H MU WM C. rewrite midT_split_n in H |- *.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [H1 H].
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [_ H3].
  cbn [cells_size csize Nat.add] in H3 |- *.
  apply (proj2 (rw_cells_app psegs _ _ _ _)). split.
  - eapply rw_cells_transport; [exact H1| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
  - apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact C|].
    eapply rw_cells_transport; [exact H3| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
Qed.

Lemma midT_set_comm : forall (m m' : mem) A pe xl pn pc q, rw_cells psegs m A (midT pe xl pn pc) ->
  munch [(A + 32, A + 40)] m m' -> wmono psegs m m' -> rw_cells psegs m' (A + 32) [C8 (Z_to_bv 64 q)] ->
  rw_cells psegs m' A (midT pe xl pn q).
Proof.
  intros m m' A pe xl pn pc q H MU WM C. rewrite midT_split_c in H |- *.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [H1 H].
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in H as [_ H3].
  cbn [cells_size csize Nat.add] in H3 |- *.
  apply (proj2 (rw_cells_app psegs _ _ _ _)). split.
  - eapply rw_cells_transport; [exact H1| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
  - apply (proj2 (rw_cells_app psegs _ _ _ _)). split; [exact C|].
    eapply rw_cells_transport; [exact H3| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
Qed.

(** the FNV basis word of the constant band B (word 9: SPF + 152 + 72), what us19 loads into s3 *)
Lemma pconsts_basis {rc : runConstT} : forall F (m : mem), PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
Proof.
  intros F m (af & rp & _ & _ & B). unfold P_BANDB_OFF, const_cellsB in B.
  lazymatch type of B with
  | rw_cells _ _ _ [?c0; ?c1; ?c2; ?c3; ?c4; ?c5; ?c6; ?c7; ?c8; ?c9; ?c10; ?c11; ?c12; ?c13] =>
      change [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13]
        with ([c0; c1; c2; c3; c4; c5; c6; c7; c8] ++ [c9] ++ [c10; c11; c12; c13]) in B
  end.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in B as [_ B]. apply (proj1 (rw_cells_app psegs _ _ _ _)) in B as [B _].
  cbn [cells_size csize Nat.add] in B. replace (ac_sp F + 224) with (ac_sp F + 152 + Z.of_nat 72) by lia. exact B.
Qed.

(** 11-15 P_dhdrO_n.v:61: V's reservoir is in range (from the relation) *)
Lemma flag_okO : forall hp (PAY CFG : Z) (dC : DS) (cC : vmc), vm_rel hp PAY CFG dC cC -> vm_wf dC -> flag_ok cC.
Proof.
  intros hp PAY CFG dC cC REL WF.
  assert (EBN : mv_bits cC = d_bits dC /\ mv_nbits cC = d_nbits dC).
  { pose proof REL as RR. unfold vm_rel in RR. repeat match type of RR with _ /\ _ /\ _ => destruct RR as [_ RR] end. exact RR. }
  destruct EBN as [EBT ENB]. unfold flag_ok. rewrite EBT, ENB. split; [exact (vw_bits _ WF)| exact (vw_nbits _ WF)].
Qed.

(** 11-15 P_dhdrO_c.v:65: the model's extra_len is its buffer's length *)
Lemma a8_gzh_xlenO : forall text time os xf hcrc ex nm cm, ZtInvU.hdr_xlen (a8_gzhO text time os xf hcrc ex nm cm).
Proof.
  intros text time os xf hcrc ex nm cm l E. unfold a8_gzhO in *. cbn [gzh_extra gzh_extra_len] in *. subst ex. cbv beta iota.
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_le (zlength l) (2^16)) as X.
  cbv beta delta [ZIface.zlength Prelim.zlength] in *. pose proof (Nat2Z.is_nonneg (length l)). apply X; lia.
Qed.

(** the struct (a8_struct's four parts at A) as deflateSetHeader's record cells (du/HdNew_r2.hdr_cellsO at A + 16) *)
Lemma a8_struct_hdrO : forall (m : mem) (A : Z) (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z)) (pe pn pc : Z),
  a8_struct m A (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn pc ->
  hdr_cellsO m (A + 16) (a8_gzhO text time os xf hcrc ex nm cm) pe pn pc.
Proof.
  intros m A text time os xf hcrc ex nm cm pe pn pc (S1 & S2 & S3 & S4).
  change [C4 (Z_to_bv 64 (if text then 1 else 0)); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 time); C4 (Z_to_bv 64 (Z.of_N xf)); C4 (Z_to_bv 64 (Z.of_N os))]
    with ([C4 (Z_to_bv 64 (if text then 1 else 0))] ++ [CB 4 (repeat (Z_to_bv 8 0) 4)] ++ [C8 (Z_to_bv 64 time)] ++ [C4 (Z_to_bv 64 (Z.of_N xf))] ++ [C4 (Z_to_bv 64 (Z.of_N os))]) in S1.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in S1 as [T0 S1]. apply (proj1 (rw_cells_app psegs _ _ _ _)) in S1 as [_ S1].
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in S1 as [T8 S1]. apply (proj1 (rw_cells_app psegs _ _ _ _)) in S1 as [T16 T20].
  unfold midT in S2.
  change [C8 (Z_to_bv 64 pe); C4 (Z_to_bv 64 (xlenO ex)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 pn); C4 (Z_to_bv 64 0);
          CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 pc); C4 (Z_to_bv 64 0)]
    with ([C8 (Z_to_bv 64 pe)] ++ [C4 (Z_to_bv 64 (xlenO ex))] ++ [C4 (Z_to_bv 64 0)] ++ [C8 (Z_to_bv 64 pn)] ++ [C4 (Z_to_bv 64 0)]
          ++ [CB 4 (repeat (Z_to_bv 8 0) 4)] ++ [C8 (Z_to_bv 64 pc)] ++ [C4 (Z_to_bv 64 0)]) in S2.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in S2 as [M0 S2]. apply (proj1 (rw_cells_app psegs _ _ _ _)) in S2 as [M8 S2].
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in S2 as [M12 S2]. apply (proj1 (rw_cells_app psegs _ _ _ _)) in S2 as [M16 S2].
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in S2 as [M24 S2]. apply (proj1 (rw_cells_app psegs _ _ _ _)) in S2 as [_ S2].
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in S2 as [M32 M40].
  change [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)] with ([C4 (Z_to_bv 64 0)] ++ [CB 4 (repeat (Z_to_bv 8 0) 4)]) in S4.
  apply (proj1 (rw_cells_app psegs _ _ _ _)) in S4 as [D0 _].
  cbn [cells_size csize Nat.add] in *.
  unfold hdr_cellsO, a8_gzhO. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra_len gzh_extra_max gzh_name_max gzh_comm_max gzh_hcrc gzh_done].
  split; [replace (A + 16 + 0x0) with (A + 16) by lia; exact T0|].
  split; [replace (A + 16 + 0x8) with (A + 16 + Z.of_nat 4 + Z.of_nat 4) by lia; exact T8|].
  split; [replace (A + 16 + 0x10) with (A + 16 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8) by lia; exact T16|].
  split; [replace (A + 16 + 0x14) with (A + 16 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8 + Z.of_nat 4) by lia; exact T20|].
  split; [replace (A + 16 + 0x18) with (A + 40) by lia; exact M0|].
  split; [replace (A + 16 + 0x20) with (A + 40 + Z.of_nat 8) by lia; exact M8|].
  split; [replace (A + 16 + 0x24) with (A + 40 + Z.of_nat 8 + Z.of_nat 4) by lia; exact M12|].
  split; [replace (A + 16 + 0x28) with (A + 40 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4) by lia; exact M16|].
  split; [replace (A + 16 + 0x30) with (A + 40 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8) by lia; exact M24|].
  split; [replace (A + 16 + 0x38) with (A + 40 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4) by lia; exact M32|].
  split; [replace (A + 16 + 0x40) with (A + 40 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8 + Z.of_nat 4 + Z.of_nat 4 + Z.of_nat 8) by lia; exact M40|].
  split; [replace (A + 16 + 0x44) with (A + 84) by lia; exact S3|].
  replace (A + 16 + 0x48) with (A + 88) by lia; exact D0.
Qed.

Section U8NC.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.

  (* ------------------------------------------------------------------- *)
  (** *** blocks of [pre] (11-15 P_dhdrO_site.v:159-235)                  *)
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

  (** the bands across a site: what lies in [SPF, V) rides by the site's transport clause, the locals by its window
      (11-15 P_dhdrO_site.v:403, at the r2 UBSan bands) *)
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
  (** *** dsl_cstr at the pinned relation (11-15 P_dhdrO_site.v:243 cstr_pin_post / cstr_pinO, with a8K_next folded in) *)
  (* ------------------------------------------------------------------- *)
  Definition cstr_a8K_post (F : actxP) (d : DS) (m : mem) (slot : N) (hnv hn1 rw pv : Z) (z1 : zstrm) (ds1 : deflate_state)
      (LA0 : list block) (b : DS) (hb : block) (pre : list block) (mC : mem)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : option (list Z) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (c' : vmc),
        ms' = MS (mkR x1 (wz (ac_sp F)) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR (ret_pc x1) fc None m' (seg_rom psegs)
        /\ (forall b0 A0 cs, In b0 pre -> rw_cells psegs mC A0 cs -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
              rw_cells psegs m' A0 cs)
        /\ match fst r with
           | None => a0 = wz 0 /\ a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd r) st' m' c'
           | Some bs => exists nbk : block,
               a0 = wz (blk_addr nbk + 16) /\ a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb (nbk :: pre) (snd r) st' m' c'
               /\ ~ In nbk pre /\ blk_size nbk = 16 + zlength bs
               /\ rw_cells psegs m' (blk_addr nbk + 16) [CB (length bs) (map (fun v => Z_to_bv 8 v) bs)]
               /\ 1 <= zlength bs <= 129 /\ Forall (fun v => 0 <= v < 256) bs /\ In 0 bs
           end.

  Lemma cstr_a8K : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC -> frm0 fc ->
    implM psegs (DslPrimD.dsl_cstr raw_malloc DslZlib.Lz CSTR_CAP dC) st
      (cstr_a8K_post F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre mC x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
      (MS (mkR x1 (wz (ac_sp F)) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz U_CSTR) fc None mC (seg_rom psegs)).
  Proof using LR_FRAME MALLOC TW.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC FR fc
           x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K FRM.
    destruct K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                    & ERR & UP & UR & MEMI & ST & AUX) & DI & MF & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LRP : librepPin librep LA0 b mC dC (pws cC) (pre ++ LA0) LBL).
    { exists pre. split; [reflexivity|]. split; [exact PA|]. split; [exact PH|]. split; [exact PT|]. split; [exact PB| exact LR]. }
    eapply implMD_mono.
    { eapply (cstr_siteG (librepPin librep LA0 b) hp (pin_frame librep LA0 b LR_FRAME) (pin_vm librep LA0 b) (pin_arena librep LA0 b) MALLOC TW
                F dC st mC cC (pre ++ LA0) LBL errv (ac_sp F) FR fc);
        [ exact AOK | exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact LRP | exact ALLOCINJ | exact SO | exact PAY | exact CFG
        | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact MEMI | exact AUX | exact ST
        | unfold U_CSTR_STACK, ZALLOC_STACK, RMALLOC_STACK, P_TR_FRAME, ARM_STACK_P in *; lia | lia | exact A16 | exact DI | exact FRM ]. }
    unfold P_TR_FRAME, ARM_STACK_P in *.
    intros [o d'] st' ms' PO. unfold cstrG_post in PO. cbv beta iota zeta in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & EMS & COM & RELt & WFt & DKt & MFt & DIt & CASE).
    destruct COM as (MI' & ST' & ERR' & AUX' & SOE & ALLOCINJ' & SO' & PAY' & CFG' & UP' & UR' & TRC & PR' & RP').
    set (dt := snd (takeD CSTR_CAP dC)) in *.
    set (ct := take_vmc cC (to_bytes (d_prog dC)) (Z.of_N CSTR_CAP)) in *.
    pose proof DKt as (K_pg & K_cf & K_fe & K_h & K_t & K_ar & K_bl & K_sc & K_an & _).
    assert (BAND' : PCONSTS_any F m').
    { destruct BAND as (af & rp & B1 & B2 & B3). exists af, rp. unfold PCONSTS in *. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_V_OFF in *.
      split; [apply (TRC _ _ B1); [lia| unfold const_cellsC; cbn [cells_size csize Nat.add]; lia]|].
      split; [apply (TRC _ _ B2); [lia| unfold const_cells; cbn [cells_size csize Nat.add]; lia]|].
      apply (TRC _ _ B3); [lia| rewrite const_cellsB_size; lia]. }
    assert (BD' : a8_bands F m' hnv) by exact (a8_bands_siteO F mC m' hnv AOK BD TRC PR').
    assert (PRA' : presP F (winArmP F) m m').
    { eapply presP_trans; [exact PRA| eapply presP_weakenO; [| exact PR']]. intros a Ha. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
    assert (KEEPB : forall b0 A0 cs, In b0 pre -> rw_cells psegs mC A0 cs -> blk_addr b0 <= A0 ->
                      A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 -> rw_cells psegs m' A0 cs).
    { intros b0 A0 cs Hb RC H1 H2.
      pose proof (pre_rangeO st (ac_lb F) pre LA0 LBL mC b0 HP Hb) as (Q1 & Q3 & Q4 & Q5).
      eapply rpres_rw_cells; [exact RP'| exact RC| |].
      - right. right. exists b0. split; [apply in_pre_heapO; exact Hb| split; [exact H1| exact H2]].
      - intros a Ha Xa. unfold winVP, P_V_OFF in Xa. lia. }
    assert (PCt : d_pc dt <= d_fe dt) by (pose proof (vw_cur _ WFt) as X; lia).
    assert (MF6 : ArmKitP.mf 6 d dt) by (eapply ArmKitP.mf_mono; [eapply (ArmKitP.mf_trans 6 0); [exact MF| exact MFt| lia| lia]| lia]).
    unfold cstr_a8K_post.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
    destruct o as [bs|]; cbv beta iota in CASE.
    - (* ===== granted: the new block in front of [pre] ===== *)
      destruct CASE as (p & A & ED & EA0 & RB & LIVE & V' & REL' & WF' & CH' & SCR' & HP' & LR' & CELLS & LEN & BYTES & NUL).
      subst d'.
      exists (zgrow_c ct A (16 + zlength bs)).
      split; [exact EMS|]. split; [exact KEEPB|]. cbn [fst snd].
      destruct (zalloc_siteA_r2_proof.zgrant_fields dt p (16 + zlength bs)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & _).
      destruct LR' as (pre2 & _ & _ & _ & _ & _ & LRb).
      exists (p, A, 16 + zlength bs).
      split; [exact EA0|].
      split.
      { split.
        { exists LBL, errv'.
          split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
          split; [exact CH'|]. split; [exact SCR'|]. split; [exact HP'|].
          split; [rewrite G_ar, K_ar, PA; reflexivity|].
          split; [rewrite G_h, K_h; exact PH|]. split; [rewrite G_t, K_t; exact PT|]. split; [rewrite G_bl, K_bl; exact PB|].
          split; [exact LRb|].
          split; [unfold allocinj_cells in ALLOCINJ' |- *; rewrite ?G_cf, ?G_sc, ?G_an; exact ALLOCINJ'|].
          split; [exact SO'|].
          split; [rewrite G_pg; exact PAY'|]. split; [rewrite G_cf; exact CFG'|].
          split; [exact IB1|]. split; [rewrite G_cf, K_cf; exact IB2|]. split; [rewrite G_pg, K_pg; exact IB3|].
          split; [exact ERR'|]. split; [exact UP'|]. split; [exact UR'|]. split; [exact MI'|]. split; [exact ST'| exact AUX']. }
        split; [apply zgrant_dinvO; [exact DIt| lia| exact WF']|].
        split; [eapply ArmKitP.mf_mono; [eapply (ArmKitP.mf_trans 6 0); [exact MF6| exact (zgrant_mfO dt p _ PCt)| lia| lia]| lia]|].
        split; [exact SLT|]. split; [rewrite G_h, K_h; exact NTH|]. split; [exact PWSL|].
        split; [exact USED|]. split; [exact RWR|]. split; [right; exact INhb|]. split; [exact HBS|].
        split; [exact BD'| exact PRA']. }
      split.
      { intros Hin. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP') as ND.
        rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
        apply NI. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hin. }
      split; [reflexivity|]. split; [exact CELLS|]. split; [exact LEN|]. split; [exact BYTES| exact NUL].
    - (* ===== refused: NULL, the same [pre] ===== *)
      destruct CASE as (ED & EA0 & V' & CH' & SCR' & HP' & LR'). subst d'.
      exists ct.
      split; [exact EMS|]. split; [exact KEEPB|]. cbn [fst snd].
      destruct LR' as (pre2 & _ & _ & _ & _ & _ & LRb).
      split; [exact EA0|].
      split.
      { exists LBL, errv'.
        split; [exact V'|]. split; [exact RELt|]. split; [exact WFt|]. split; [exact BAND'|].
        split; [exact CH'|]. split; [exact SCR'|]. split; [exact HP'|].
        split; [rewrite K_ar; exact PA|]. split; [rewrite K_h; exact PH|]. split; [rewrite K_t; exact PT|]. split; [rewrite K_bl; exact PB|].
        split; [exact LRb|]. split; [exact ALLOCINJ'|]. split; [exact SO'|]. split; [exact PAY'|]. split; [exact CFG'|].
        split; [exact IB1|]. split; [rewrite K_cf; exact IB2|]. split; [rewrite K_pg; exact IB3|].
        split; [exact ERR'|]. split; [exact UP'|]. split; [exact UR'|]. split; [exact MI'|]. split; [exact ST'| exact AUX']. }
      split; [exact DIt|]. split; [exact MF6|].
      split; [exact SLT|]. split; [rewrite K_h; exact NTH|]. split; [exact PWSL|].
      split; [exact USED|]. split; [exact RWR|]. split; [exact INhb|]. split; [exact HBS|].
      split; [exact BD'| exact PRA'].
  Qed.
End U8NC.
