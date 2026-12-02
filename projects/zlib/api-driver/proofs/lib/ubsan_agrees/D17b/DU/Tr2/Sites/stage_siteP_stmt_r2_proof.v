(*          , finished by            ,            (                                  owner2/owner3, for                ;     's word       ;            ,    ):
   the PROOF of the DU (UBSan) site                                        (         ,         ), module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.stage_siteP_stmt_r2_proof. The DU twin of            's plain proof
   (                                                                        ,         ; 11-15 route w2 D17b/DP/Sp/A_stageO.v:159),
   word for word except the image modules / DU vocabulary (AddrU, DUImg, DU RMalloc* / StdioFiles / RDriver_*, D17b/DU/Tr2/{PSpFrame,
   PSpInv, ArmStmtP}, D17b/DU/Tr2/Sp/{P_aflag, P_u16_u64, PA_fr_lib, PA_lib, PA_minv, PA_model, PA_mut (          6eb74065),
   PA_a26 (             's DU twin)},            {USpPres, H_take, H_stage}), the r2 UBSan frame constants (1312 / 504 / 264 /
   1152 / 1208), the 6-conjunct UBSan pactx_ok, and the UBSan machine contract of stage_bytes, H_stage.dsl_stage_specW (stage_bytes'
   own frame is 96 bytes on UBSan; that contract has no [D + cap < 2^64] and no [img_hi <= lo] premise). Theorem form as the plain:
   forall librep hp, LR_FRAME -> LR_VM -> LR_BYTES -> LR_KINDS -> LR_HP_NONE -> stage_siteP_stmt librep hp. *)
(*                    (G2 ORIG_S, the stage_bytes site family, INLINED-FRAME EDITION, DRAFT r0, NOT COMPILED): made from the
   lead tree's DP/Sp/A_stageP.v by                       with rules                                      (every rule's count
   checked). The site was already sp-generic (any call sp in [ac_lo F + STAGE_DEPTHP, ac_sp F]): an inlined arm calls it at
   sp = SPF. Edits: the Orig/ imports; V's offset (the literal 496 -> P_V_OFF = 536 in Orig/ PSpFrame) and V's end
   (1144 -> 1184). OPEN for the compile: the Orig/ MemInvPc carries PCONSTS_any; minvc_close_arm's Orig/ edition
   (PA_minv inlined) must take it, and this proof then passes the band's transport (the footprint is V's cursor and rng
   words, the buffer and stage's 96 bytes below sp: the band is untouched). *)
(* mmap-port             THE STAGE SITE P (SHARED-SITES row "STAGE site P", mmap-port's        claim; consumers P arms 6,
   10, 16, 20, 22, 24): dsl.c's stage_bytes(V, D, cap, kind) called from an arm on the graded {02,13,14} plain build, at the
   relation level: the P twin of        's               (md5         ), ported by                   (                    ) and
   re-pointed by                         at the plain machine contract P_stage.dsl_stage_specW (stage_bytes' own frame is
   80 bytes on plain). Same PRE / POST as the U site: the packaged relation (MemInvPc), D read from the statics' pointer cell
   of scratch buffer i (0 sc_in 8192, 1 sc_out 16384, 2 sc_dict 32768), kind K_RAW or K_ZBUF. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag P_u16_u64 PA_fr_lib PA_lib PA_minv PA_model PA_mut PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import H_take H_stage.   (*              the Tr2/Sp twins (   ); 11-15's P_vnote dropped (no name used) *)   (* Orig/ editions: PA_* inlined (        drafts r0), P_take / P_stage / P_u16_u64 / P_vnote / P_aflag by address move *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (*              the r2 arm contract (C1) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import stage_consts_r2 stage_siteP_stmt_r2.   (* LAST: the site's statement (      ),     root *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(** unit-d r3: the Orig PSpFrame frame offsets are Definitions, not literals, so lia is told their values *)
#[local] Instance Op_P_TR_FRAME_ud : ZifyClasses.CstOp P_TR_FRAME := { TCst := 1312 ; TCstInj := eq_refl }.
Add Zify CstOp Op_P_TR_FRAME_ud.
#[local] Instance Op_P_V_OFF_ud : ZifyClasses.CstOp P_V_OFF := { TCst := 504 ; TCstInj := eq_refl }.
Add Zify CstOp Op_P_V_OFF_ud.
#[local] Instance Op_P_S_OFF_ud : ZifyClasses.CstOp P_S_OFF := { TCst := 264 ; TCstInj := eq_refl }.
Add Zify CstOp Op_P_S_OFF_ud.
#[local] Instance Op_P_LOCALS_OFF_ud : ZifyClasses.CstOp P_LOCALS_OFF := { TCst := 1152 ; TCstInj := eq_refl }.
Add Zify CstOp Op_P_LOCALS_OFF_ud.
#[local] Instance Op_P_SAVES_OFF_ud : ZifyClasses.CstOp P_SAVES_OFF := { TCst := 1208 ; TCstInj := eq_refl }.
Add Zify CstOp Op_P_SAVES_OFF_ud.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).


(** a little-endian encoding read back *)
Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (z ≫ 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.

(** a word cell determines its value *)
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegs m A [C8 (Z_to_bv 64 x)] -> rw_cells psegs m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

Section StageSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the laws of the library representation the site uses (fields of arm_machP, verbatim; LibRepU.lr_*_ok for librepU) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** sc_out and sc_dict are apart (A_minv.scr_last_sep covers the pairs with sc_in) *)
  Lemma scr_sep23 : forall st (LB LA LBL LA0 : list block) m (b4 b3 b2 b1 : block),
    RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] ->
    blk_addr b3 + blk_size b3 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b3.
  Proof.
    intros st LB LA LBL LA0 m b4 b3 b2 b1 HP ELA. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (ND4 : List.NoDup (map blk_id [b4; b3; b2; b1])).
    { rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. rewrite ELA, map_app in ND.
      apply NoDup_app_remove_l in ND. exact ND. }
    cbn [map] in ND4. inversion ND4 as [|x4 l4 N4 ND3]. inversion ND3 as [|x3 l3 N3 ND2].
    assert (NE : blk_id b3 <> blk_id b2) by (intros E; apply N3; left; symmetry; exact E).
    eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof; [exact HP| | | exact NE];
      apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto.
  Qed.

  Lemma stage_siteP_stmt_r2_proof : stage_siteP_stmt librep hp.
  Proof.
    intros F d st m c sp D i kind FR fc x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK MI DI HI SCD DR HK SPLO SPHI SP8.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.   (* r2 C1: 7 conjuncts *)
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_LOCALS_OFF, STAGE_DEPTHP in *. pose proof P_V_OFF_val as EVO. pose proof P_LOCALS_OFF_val as ELO.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    unfold wz in *.
    (* ---- the scratch blocks ---- *)
    assert (TLE : scr_tail LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
    { unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by (clear - ELA; lia).
      rewrite skipn_app, skipn_all2 by (clear - ELA; lia). replace (length LA0 + 1 - length LA0)%nat with 1%nat by (clear - ELA; lia). reflexivity. }            
    assert (TL1 : In (p1, A1, 8208) (scr_tail LA)) by (rewrite TLE; cbn; tauto).
    assert (TL2 : In (p2, A2, 16400) (scr_tail LA)) by (rewrite TLE; cbn; tauto).
    assert (TL3 : In (p3, A3, 32784) (scr_tail LA)) by (rewrite TLE; cbn; tauto).
    assert (INL : forall b, In b (scr_tail LA) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. apply In_scr_tail. exact Hb. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INL _ TL1)) as (B11 & B12 & B13 & B14 & B15). cbn in B11, B12, B13, B14, B15.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INL _ TL2)) as (B21 & B22 & B23 & B24 & B25). cbn in B21, B22, B23, B24, B25.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INL _ TL3)) as (B31 & B32 & B33 & B34 & B35). cbn in B31, B32, B33, B34, B35.
    (*                  the four scratch blocks given, membership by position (11-15: evars and tauto, 2.6 s each) *)
    pose proof (scr_last_sep st (ac_lb F) LA LBL LA0 m (p4, A4, 32784) (p3, A3, 32784) (p2, A2, 16400) (p1, A1, 8208) (p2, A2, 16400) HP ELA
                  ltac:(apply in_or_app; right; right; right; left; reflexivity)) as S21. cbn in S21.
    pose proof (scr_last_sep st (ac_lb F) LA LBL LA0 m (p4, A4, 32784) (p3, A3, 32784) (p2, A2, 16400) (p1, A1, 8208) (p3, A3, 32784) HP ELA
                  ltac:(apply in_or_app; right; right; left; reflexivity)) as S31. cbn in S31.
    pose proof (scr_sep23 st (ac_lb F) LA LBL LA0 m _ _ _ _ HP ELA) as S32. cbn in S32.
    (* ---- which buffer ---- *)
    pose proof (proj1 (rw_cells_app psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] _) SCC) as [SC1 SCr1].
    cbn [cells_size csize Nat.add] in SCr1. change (Z.of_nat 8) with 8 in SCr1.
    pose proof (proj1 (rw_cells_app psegs m (PDSL_STATICS + 8 + 8) [C8 (Z_to_bv 64 (A2 + 16))] _) SCr1) as [SC2 SCr2].
    cbn [cells_size csize Nat.add] in SCr2. change (Z.of_nat 8) with 8 in SCr2.
    pose proof (proj1 (rw_cells_app psegs m (PDSL_STATICS + 8 + 8 + 8) [C8 (Z_to_bv 64 (A3 + 16))] _) SCr2) as [SC3 _].
    assert (SEL : exists (pk : bptr) (Ak capk : Z) (jk : list byte),
        capk = Z.of_N (scr_cap i) /\ D = Ak + 16 /\ In (pk, Ak, 16 + capk) (scr_tail LA) /\ rw_cells psegs m D [CB (Z.to_nat capk) jk]
        /\ ((pk, Ak, capk, jk) = (p1, A1, 8192, j1) \/ (pk, Ak, capk, jk) = (p2, A2, 16384, j2) \/ (pk, Ak, capk, jk) = (p3, A3, 32768, j3))).
    { destruct i as [|[|[|i']]]; [| | | clear - HI; lia].
      - replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) in SCD by (clear; lia).
        assert (ED : D = A1 + 16) by (eapply rw_cells_C8_lit_eq; [exact SCD| exact SC1| exact DR| clear - B11 B12 B13 B14 AL AH CE; lia]).
        exists p1, A1, 8192, j1. split; [reflexivity|]. split; [exact ED|]. split; [exact TL1|]. split; [rewrite ED; exact J1| left; reflexivity].
      - replace (PDSL_STATICS + 8 + 8 * Z.of_nat 1) with (PDSL_STATICS + 8 + 8) in SCD by (clear; lia).
        assert (ED : D = A2 + 16) by (eapply rw_cells_C8_lit_eq; [exact SCD| exact SC2| exact DR| clear - B21 B22 B23 B24 AL AH CE; lia]).
        exists p2, A2, 16384, j2. split; [reflexivity|]. split; [exact ED|]. split; [exact TL2|]. split; [rewrite ED; exact J2| right; left; reflexivity].
      - replace (PDSL_STATICS + 8 + 8 * Z.of_nat 2) with (PDSL_STATICS + 8 + 8 + 8) in SCD by (clear; lia).
        assert (ED : D = A3 + 16) by (eapply rw_cells_C8_lit_eq; [exact SCD| exact SC3| exact DR| clear - B31 B32 B33 B34 AL AH CE; lia]).
        exists p3, A3, 32768, j3. split; [reflexivity|]. split; [exact ED|]. split; [exact TL3|]. split; [rewrite ED; exact J3| right; right; reflexivity]. }
    destruct SEL as (pk & Ak & capk & jk & ECAP & ED & TLk & DCk & WHICH).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (INL _ TLk)) as (K1 & K2 & K3 & K4 & K5). cbn [blk_addr blk_size fst snd] in K1, K2, K3, K4, K5.
    assert (CAPR : 8192 <= capk <= 32768) by (destruct WHICH as [E|[E|E]]; injection E as -> -> -> ->; clear; lia).
    set (cap := Z.of_N (scr_cap i)) in *.
    (* the buffer apart from the payload *)
    pose proof (scr_facts_of st (ac_lb F) LA LBL [(D, D + cap)] m HP
                  ltac:(intros iv [<-|[]]; exists (pk, Ak, 16 + capk); split; [exact TLk| cbn; clear - ED ECAP CAPR; lia])) as SF.
    assert (PSEP : D + cap <= ac_pay F \/ ac_pay F + zlength (d_prog d) <= D).
    { destruct (sf_blk _ _ _ SF (D, D + cap) (ac_buf F) (or_introl eq_refl) ltac:(apply in_or_app; left; exact INB)
                  (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB)) as [X|X]; cbn in X; clear - X IB1 IB2 IB3; unfold zlength in *; lia. }
    set (P := to_bytes (d_prog d)) in *.
    (* the handle source of a hit *)
    assert (HS : forall k p nn, hget_res (set_pc c (u8_pc c)) P kind = Some (k, p, nn) -> p <> 0 ->
       bytes_at psegs m p (hsrc_of kind d) /\ Z.of_nat (length (hsrc_of kind d)) = nn
       /\ (p + nn <= D \/ D + cap <= p) /\ (p + nn <= ac_sp F + P_V_OFF \/ ac_sp F + P_V_OFF + VSIZE <= p) /\ (p + nn <= ac_lo F \/ sp <= p)).
    { intros k p nn HG PNZ.
      pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (_ & R1 & W1 & KK1).
      remember (snd (u8D d)) as du eqn:Edu.
      assert (EPGu : d_prog du = d_prog d) by (destruct KK1 as [X _]; exact X).
      pose proof (hget_sim hp (ac_pay F) (ac_cfg F) kind du (set_pc c (u8_pc c)) R1 W1) as HGS. rewrite EPGu in HGS. fold P in HGS.
      destruct (hgetD kind du) as [g du2] eqn:EG.
      assert (HGeq : fst (hgetD kind (snd (choiceD 3 d))) = g).
      { unfold choiceD. rewrite (surjective_pairing (u8D d)). cbn [snd]. rewrite <- Edu, EG. reflexivity. }
      destruct g as [[slot e]|].
      2:{ destruct HGS as (_ & _ & _ & HN). rewrite HN in HG. discriminate HG. }
      destruct HGS as (_ & _ & _ & Ee & SLT & HKe & pw & HRES & Hp & Pr & PW). vmcbn_in PW.
      rewrite HRES in HG. injection HG as <- <- <-.
      destruct (h_p e) as [o|] eqn:EO.
      2:{ exfalso. apply PNZ. apply (proj1 (LR_HP_NONE pw)). exact Hp. }
      destruct (stage_hit librep hp LR_BYTES LR_KINDS m d c LA LBL (ac_pay F) (ac_cfg F) kind HK LR REL WF slot e o HGeq EO)
        as (bs & pA & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HSRC).
      rewrite HSRC. rewrite PW, EA.
      assert (INAL : In (pA, A, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INA).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INAL) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G3, G4, G5.
      assert (ZL : 0 <= zlength bs) by (clear; unfold zlength; lia). unfold DslBytes.byte in SZ, ZL.
      split; [exact BA|].
      split. { rewrite to_bytes_length. rewrite EN. reflexivity. }
      rewrite EN. unfold zlength, DslBytes.byte in *.
      split. { destruct (sf_blk _ _ _ SF (D, D + cap) (pA, A, t) (or_introl eq_refl) INAL (lib_arena_not_tail st (ac_lb F) LA LBL m _ HP INA)) as [X|X];
               cbn in X; clear - X SZ ZL; lia. }
      unfold VSIZE, P_V_OFF. clear - SZ ZL G4 CE ALO. split; lia. }
    (* ---- the model: stageD as one state function ---- *)
    eapply (implMD_run (stageD (St:=PState) (ptr:=bptr) (scr_cap i) kind) (stageDf (scr_cap i) kind)); [intros st0; apply stageD_run|].
    pose proof (stage_sim hp (ac_pay F) (ac_cfg F) (scr_cap i) kind d c (hsrc_of kind d) REL WF ltac:(fold cap; clear - ECAP CAPR; lia)
                  ltac:(destruct HK as [E|E]; rewrite E; cbv; discriminate)
                  (fun pv H => proj1 (LR_HP_NONE pv) H)
                  (stage_hit_sim librep hp LR_BYTES LR_KINDS st m d c LA LBL (ac_pay F) (ac_cfg F) kind HK LR REL WF
                     (or_intror (fun p A t HIN => proj1 (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact HIN)))))) as (SB & SR & SW & SK).
    fold cap in SB, SR. fold P in SB, SR.
    pose proof (stageDf_prstep (scr_cap i) kind d) as PS.
    pose proof (stageDf_bytes (scr_cap i) kind d DI) as FBI.
    rewrite (surjective_pairing (stageDf (scr_cap i) kind d)).
    set (inb := fst (stageDf (scr_cap i) kind d)) in *. set (d' := snd (stageDf (scr_cap i) kind d)) in *.
    set (staged := fst (stage_res c P cap kind (hsrc_of kind d))) in *.
    set (vf := snd (stage_res c P cap kind (hsrc_of kind d))) in *.
    assert (PCFE : d_pc d <= d_fe d) by (pose proof PRE as (_ & _ & _ & _ & _ & X & _); rewrite E3, E5 in X; exact X).
    assert (MF : mf 0 d d') by (apply prstep_mf; [exact PS| exact PCFE]).
    assert (DI' : dinv d') by (eapply prstep_dinv; [exact PS| exact PCFE| exact DI]).
    pose proof (stage_len c P cap kind (hsrc_of kind d) ltac:(clear - ECAP CAPR; lia) ltac:(destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X)) as SL. fold staged in SL.
    assert (LENn : Z.of_nat (length staged) = zlength inb) by (rewrite <- SB; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* ---- the machine: stage_bytes ---- *)
    destruct (stk_split _ _ _ sp _ ST ltac:(clear - SPLO SPHI ALO; lia)) as [STlo SThi].
    eapply evt_cut.
    { eapply (dsl_stage_specW sp (ac_sp F + P_V_OFF) D c P cap kind (ac_lo F) jk (hsrc_of kind d) m FR fc);
        [ exact V | rewrite E1; unfold u8ro; exact PAY | exact MEMI | exact PRE | destruct HK as [E|E]; rewrite E; unfold K_RAW, K_ZBUF; clear - E; lia
        | clear - ECAP CAPR; lia | rewrite <- ECAP; exact DCk | clear - ED K1; lia
        | unfold VSIZE; clear - ED ECAP K4 CE AL ALO SPHI; lia | clear - ED ECAP K4 CE; lia | rewrite E1, E2; exact PSEP | exact HS
        | exact STlo | unfold STAGE_DEPTH; clear - SPLO; lia | exact SP8 | clear - SPHI; lia | rewrite E1, E2; clear -PTOP CE; unfold zlength in *; lia ]. }
    cbv beta. intros ms' PO. unfold stage_postW in PO.
    destruct PO as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & junk' & m' & -> & MU & WM & MI' & V' & PB' & ST' & DC').
    fold staged vf in DC', V'.
    apply evt_done.
    (* ---- re-package the relation at m' ---- *)
    assert (WA : warm [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (D, D + cap); (sp - 96, sp)]
                      (ac_lo F) (ac_sp F + P_LOCALS_OFF) [(D, D + cap)]).
    { apply warm_cons_stk; [clear - ALO; lia| clear; lia|]. apply warm_cons_stk; [clear - ALO; lia| clear; lia|]. apply warm_cons_scr; [left; reflexivity|].
      apply warm_cons_stk; [clear - SPLO; lia| clear - SPHI; lia|]. apply warm_nil. }
    assert (SI : scr_ivs LA [(D, D + cap)]) by (intros iv [<-|[]]; exists (pk, Ak, 16 + capk); split; [exact TLk| cbn; clear - ED ECAP CAPR; lia]).
    assert (STF' : stk psegs m' (ac_lo F) (ac_sp F)).
    { assert (S2 : stk psegs m' sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU| exact WM| cbn; clear - ED ECAP K4 CE ALO SPLO SPHI; lia]).
      eapply stk_merge; [exact ST'| exact S2| clear - SPLO SPHI; lia]. }
    assert (SO' : stdout_file m' (ps_so st)).
    { eapply RDriver_ctx.stdout_file_munch; [exact MU| exact WM| | exact SO]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha. cbn [outside]. clear - Ha K1 K4 K5 CE AL AH ALO SPLO SPHI ED ECAP. lia. }
    assert (DCm : rw_cells psegs m' D [CB (Z.to_nat capk) (staged ++ junk')]).
    { pose proof (rw_cells_merge psegs m' D [] [CB (length staged) staged; CB (Z.to_nat cap - length staged) junk'] [] ltac:(rewrite app_nil_r; exact DC')) as X.
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in X. rewrite app_nil_r in X.
      replace (length staged + (Z.to_nat cap - length staged + 0))%nat with (Z.to_nat capk) in X by (clear - SL ECAP CAPR; lia). exact X. }
    assert (SCR' : scratch_ok m' d' LA).
    { unfold scratch_ok. rewrite KT. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      assert (SCC' : rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
      { eapply (statics_ptrs_frame_arm _ (ac_lo F) (ac_sp F + P_LOCALS_OFF) _ st (ac_lb F) LA LBL m m' WA HP SI CE MU WM); [exact SCC| clear; cbn; lia]. }
      destruct WHICH as [E|[E|E]]; injection E as -> -> -> ->; subst D.
      - exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, (staged ++ junk'), j2, j3.
        split; [exact ELA|]. split; [exact SCC'|]. split; [exact DCm|]. split.
        + eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384. cbn [disjoint_from]. clear - S21 B11 B14 B21 B24 B31 B34 CE AL ALO SPLO SPHI ECAP; lia.
        + eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768. cbn [disjoint_from]. clear - S31 B11 B14 B21 B24 B31 B34 CE AL ALO SPLO SPHI ECAP; lia.
      - exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, (staged ++ junk'), j3.
        split; [exact ELA|]. split; [exact SCC'|]. split.
        + eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192. cbn [disjoint_from]. clear - S21 B11 B14 B21 B24 B31 B34 CE AL ALO SPLO SPHI ECAP; lia.
        + split; [exact DCm|].
          eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768. cbn [disjoint_from]. clear - S32 B11 B14 B21 B24 B31 B34 CE AL ALO SPLO SPHI ECAP; lia.
      - exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, (staged ++ junk').
        split; [exact ELA|]. split; [exact SCC'|]. split.
        + eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192. cbn [disjoint_from]. clear - S31 B11 B14 B21 B24 B31 B34 CE AL ALO SPLO SPHI ECAP; lia.
        + split; [| exact DCm].
          eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384. cbn [disjoint_from]. clear - S32 B11 B14 B21 B24 B31 B34 CE AL ALO SPLO SPHI ECAP; lia. }
    assert (EARf : mv_arena vf = mv_arena c) by (subst vf; apply stage_same_arena).
    assert (EHVf : mv_h vf = mv_h c) by (subst vf; apply (proj2 (proj2 (proj2 (stage_same_prog _ _ _ _ _))))).
    assert (BAND' : PCONSTS_any F m').   (* Orig/: the band [SPF + 96, SPF + 288) through stage's footprint: V's cells, the buffer, below sp *)
    { abstract (eapply pconsts_transport; [exact BAND| exact MU| exact WM| | |]; cbn [disjoint_from]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; repeat split; try exact I;
        clear - ED ECAP K4 CE ALO SPHI; lia). }   (* r2 (   ): band A and the prime, two facts;      lia over the six facts it needs *)
    assert (MC' : MemInvPc librep hp F d' st m' vf).
    { (*                  abstracted, so the kernel checks this block in its own sentence (the main Qed was 1.99 s) *)
      abstract (eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d d' st st m m' _ [(D, D + cap)] c vf LA LBL errv);
        first [exact V| exact REL| exact WF| exact CH| exact HP| exact LR| exact ALLOCINJ| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
              | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact WA| exact SI| exact MI'| exact STF'| exact SO'
              | exact BAND'| exact SCR'| exact V'| exact SR| exact SW| exact EARf| exact EHVf| exact KA| exact KH| exact KT| exact KB| exact KP
              | exact KC| exact KS| exact KN| reflexivity]). }
    assert (PRA : presP F (winVP F) m m').
    { eapply (presP_arm F st LA LBL m m' _ [(D, D + cap)]); [exact HP| exact AOK| exact MU| exact WM| | exact SI].
      apply wpres_cons_V; [clear; lia| clear; lia|]. apply wpres_cons_V; [clear; lia| clear; lia|]. apply wpres_cons_scr; [left; reflexivity|].
      apply wpres_cons_stk; [clear - SPLO; lia| clear - SPHI; lia|]. apply wpres_nil. }
    (* ---- the post ---- *)
    unfold stageP_post. cbv beta iota.
    rewrite LENn.
    exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m', vf.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact MC'|]. split; [exact EHVf|]. split; [exact EARf|].
    split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
    split; [rewrite <- LENn; clear - SL; lia|]. split; [exact FBI|].
    split. { rewrite SB. pose proof (proj1 (proj1 (rw_cells_app psegs m' D [_] _) DC')) as X.
             pose proof (rw_cells_bytes_at _ _ _ _ X) as Y. cbn [cells_bytes cbytes] in Y. rewrite app_nil_r in Y. exact Y. }
    split; [exact MU|]. split; [exact WM| exact PRA].
  Qed.
End StageSiteO.
