(*         (Part D, the plain twins, E8b-P,           ): _tr_align on the dsl PLAIN image (D6P) as a callee contract in
   the trees framework of TrFlushBits6p: [tr_align_run6p] (the shape of tr_flush_bits_run6p, clobbering a0 .. a6) and
   its proof [tr_align_run6p_ok]. The plain build inlines all of _tr_align: send_bits(STATIC_TREES << 1, 3),
   send_code(END_BLOCK, static_ltree) (code 0, length 7) and bi_flush, so the walk is four straight paths by bi_valid
   (b >= 14; 7 <= b <= 13; b = 6; b <= 5), each against a closed form of the model's tr_align. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ------------------------------------------------------------------ *)
(* the contract                                                        *)
(* ------------------------------------------------------------------ *)

Definition TA_CLOB : list reg := [10; 11; 12; 13; 14; 15; 16]%bv.

Definition A6P_TR_ALIGN : Z := AddrP.f__tr_align.
Definition tr_align_run6p : Prop :=
  forall (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word),
    BRH F S p PBL -> ret_ok ra -> BR6p F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_align ds) <= PBL ->
    getr regs 10 = zw S -> getr regs 1 = ra ->
    exists R m',
      msteps DPImg.psegs (mkst regs (zw A6P_TR_ALIGN) mem s6p_rom) (mkst R ra m' s6p_rom)
      /\ BR6p F mem0 S p PBL m' (tr_align ds)
      /\ (forall r : reg, reg_in r TA_CLOB = false -> getr R r = getr regs r).

(* ------------------------------------------------------------------ *)
(* the model, path by path                                             *)
(* ------------------------------------------------------------------ *)

Lemma tr_align_eq : forall s, tr_align s = bi_flush (send_bits (send_bits s 2 3) 0 7).
Proof.
  intros s. unfold tr_align, send_code.
  assert (E1 : arr_get static_ltree_fc END_BLOCK = 0) by (vm_compute; reflexivity).
  assert (E2 : arr_get static_ltree_dl END_BLOCK = 7) by (vm_compute; reflexivity).
  rewrite E1, E2. reflexivity.
Qed.

Lemma sb_nb_0 : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> sb_nb s 0 = ds_bi_buf s.
Proof.
  intros s H. unfold sb_nb. rewrite Z.shiftl_0_l, Z.lor_0_r. rewrite wrap16_mod', Z.mod_small by lia. reflexivity.
Qed.

Lemma srl2_val : forall b, 14 <= b <= 16 -> Z.shiftr (wrap16 2) (Buf_size - b) = b - 14.
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Lemma srl2_eq : forall b, 14 <= b <= 16 -> zaluw ALU_SRL 2 (szwrap 32 (0 - b + 16)) = b - 14.
Proof. intros b Hb. assert (E : b = 14 \/ b = 15 \/ b = 16) by lia. destruct E as [-> | [-> | ->]]; reflexivity. Qed.

Local Ltac u4s := rewrite ?upd4_upd4, ?upd4_pending_buf, ?upd4_pending, ?upd4_bi_buf, ?upd4_bi_valid.
Local Ltac ucomp := unfold Buf_size; first [reflexivity | lia | f_equal; lia | f_equal; f_equal; lia | repeat f_equal; lia].

Lemma ta_A : forall s, 14 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  tr_align s =
    upd4 s (arr_set (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                             (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                    (ds_pending s + 1 + 1) (wrap8 (ds_bi_valid s - 14)))
           (ds_pending s + 1 + 1 + 1) (Z.shiftr (ds_bi_valid s - 14) 8) (ds_bi_valid s - 14).
Proof.
  intros s Hb Hbb. rewrite tr_align_eq.
  rewrite (send_bits_flush_eq s 2 3) by (unfold Buf_size; lia).
  rewrite (send_bits_keep_eq _ 0 7) by (u4s; unfold Buf_size; lia).
  u4s. rewrite sb_nb_0 by (u4s; rewrite srl2_val by lia; lia). u4s. rewrite srl2_val by lia.
  rewrite bi_flush_eq8 by (u4s; unfold Buf_size; lia).
  u4s. apply upd4_congr; ucomp.
Qed.

Lemma ta_B1 : forall s, 7 <= ds_bi_valid s <= 13 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  tr_align s =
    upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                    (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
           (ds_pending s + 1 + 1) 0 (ds_bi_valid s - 6).
Proof.
  intros s Hb Hbb. rewrite tr_align_eq.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite (send_bits_flush_eq _ 0 7) by (u4s; unfold Buf_size; lia).
  u4s. rewrite sb_nb_0 by (u4s; apply sb_nb_range). u4s.
  rewrite bi_flush_eq0 by (u4s; unfold Buf_size; lia).
  u4s. change (wrap16 0) with 0. rewrite ?Z.shiftr_0_l. apply upd4_congr; ucomp.
Qed.

Lemma ta_B2a : forall s, ds_bi_valid s = 6 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  tr_align s =
    upd4 s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                    (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
           (ds_pending s + 1 + 1) 0 0.
Proof.
  intros s Hb Hbb. rewrite tr_align_eq.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite (send_bits_keep_eq _ 0 7) by (u4s; unfold Buf_size; lia).
  u4s. rewrite sb_nb_0 by (u4s; apply sb_nb_range). u4s.
  rewrite bi_flush_eq16 by (u4s; lia).
  u4s. reflexivity.
Qed.

Lemma ta_B2b : forall s, 0 <= ds_bi_valid s <= 5 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  tr_align s =
    upd4 s (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (sb_nb s 2))) (ds_pending s + 1)
           (Z.shiftr (sb_nb s 2) 8) (ds_bi_valid s + 2).
Proof.
  intros s Hb Hbb. rewrite tr_align_eq.
  rewrite (send_bits_keep_eq s 2 3) by (unfold Buf_size; lia).
  rewrite (send_bits_keep_eq _ 0 7) by (u4s; unfold Buf_size; lia).
  u4s. rewrite sb_nb_0 by (u4s; apply sb_nb_range). u4s.
  rewrite bi_flush_eq8 by (u4s; lia).
  u4s. apply upd4_congr; ucomp.
Qed.

(* the second byte of a 16-bit value, as TrStored6p.byte1_eq6p *)
Lemma div_mod_byte1' : forall e, (e / 2 ^ 8) mod 2 ^ 8 = (e mod 2 ^ 16) / 2 ^ 8.
Proof.
  intros e. rewrite <- !Z.shiftr_div_pow2, <- !Z.land_ones by lia.
  apply Z.bits_inj'; intros n Hn.
  rewrite Z.land_spec, Z.shiftr_spec, Z.shiftr_spec, Z.land_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8), (Z.ltb_spec (n + 8) 16); try lia; reflexivity.
Qed.

Lemma byte1_eq' : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof. intros e nb E. rewrite div_mod_byte1'. apply byte1_eq. exact E. Qed.

(* the high byte as the code reloads it (lbu of the stored 16-bit bi_buf) against bi_flush's shift *)
Lemma byte1_shr : forall e nb, e mod 2 ^ 16 = nb -> (e / 2 ^ 8) mod 2 ^ 8 = Z.shiftr nb 8.
Proof.
  intros e nb E. rewrite div_mod_byte1', E, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* the walk                                                            *)
(* ------------------------------------------------------------------ *)

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation pend := (ds_pending ds).
Local Abbreviation bv := (ds_bi_valid ds).
Local Abbreviation bb := (ds_bi_buf ds).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HBR0 : BR6p F mem0 S p PBL mem ds.
Hypothesis Hbinv : BINV PBL ds.
Hypothesis Hroom : ds_pending (tr_align ds) <= PBL.

Definition bC : cfg := CFG [] [] [EVar 1%nat] [] [].
Definition VB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 17)].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia
            | symex_read_auto
            | symex_store_auto ].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs bC fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac br_finish Hms P1 Hfr :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HBR0 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [rewrite <- P1; exact Hms|];
          split; [eapply BR_eqst; [exact HB|] | fr_weak Hfr]
      end
  end.

Local Ltac pv_side :=
  first [ reflexivity | lia
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | match goal with E : _ mod 2 ^ 16 = sb_nb ds 2 |- _ =>
            first [ exact (byte0_eq _ _ E) | apply byte1_eq'; exact E | exact (byte1_shr _ _ E) | exact E
                  | rewrite <- E; apply wrap8_mod' | rewrite (byte0_eq _ _ E); apply wrap8_land255 ] end
        | f_equal; lia
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite ?Z.div_small by lia; reflexivity
        | match goal with E : _ mod 2 ^ 16 = sb_nb ds 2 |- _ =>
            rewrite (byte1_shr _ _ E); apply Z.mod_small; rewrite Z.shiftr_div_pow2 by lia;
            split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia] end ].

Theorem tr_align_run : forall regs,
  getr regs 10 = zw S -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_align) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ BR6p F mem0 S p PBL m' (tr_align ds)
    /\ (forall r : reg, reg_in r TA_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P1.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (sb_nb_range ds 2) as Hnb.
  assert (E : (Z.lor (szwrap 16 bb) (zaluw ALU_SLL 2 bv)) mod 2 ^ 16 = sb_nb ds 2)
    by (unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | reflexivity]).
  Local Ltac ta_fin HRG Hms P1 Hfr :=
    first [ br_finish Hms P1 Hfr; st_eq; [ repeat (f_equal; try pv_side) | pv_side | pv_side | pv_side ]
          | match goal with |- ?g => idtac "FIN-TA" g end; fail ].
  destruct (Z_le_gt_dec 14 bv) as [CA|CA].
  - pose proof Hroom as HR'. rewrite (ta_A ds ltac:(lia) ltac:(lia)) in HR' |- *. rewrite upd4_pending in HR'.
    run 80%nat [false; false; false; false] [RVal (EVar 36); RVal (EVar 35); RVal (EVar 34); RVal (EVar 33)]
        [(10, EVar 32)] [S; PB; pend; bb; bv] NoVals.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-TA-A" g; fail end.
    rewrite !(srl2_eq bv) in Hms by lia.
    first [ br_finish Hms P1 Hfr | match goal with |- ?g => idtac "BRF-A" g end; fail ].
    first [ st_eq | match goal with |- ?g => idtac "STEQ-A" g end; fail ].
    all: first [ solve [repeat (f_equal; try solve [pv_side])] | solve [pv_side] | match goal with |- ?g => idtac "GOAL-A" g end; fail ].
  - destruct (Z_le_gt_dec 7 bv) as [CB|CB].
    + pose proof Hroom as HR'. rewrite (ta_B1 ds ltac:(lia) ltac:(lia)) in HR' |- *. rewrite upd4_pending in HR'.
      run 80%nat [true; false; true; true] [RVal (EVar 36); RVal (EVar 35); RVal (EVar 34); RVal (EVar 33)]
          [(10, EVar 32)] [S; PB; pend; bb; bv] NoVals.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-TA-B1" g; fail end.
      first [ br_finish Hms P1 Hfr | match goal with |- ?g => idtac "BRF-B1" g end; fail ].
      first [ st_eq | match goal with |- ?g => idtac "STEQ-B1" g end; fail ].
      all: first [ solve [repeat (f_equal; try solve [pv_side])] | solve [pv_side] | match goal with |- ?g => idtac "GOAL-B1" g end; fail ].
    + destruct (Z.eq_dec bv 6) as [C6|C6].
      * pose proof Hroom as HR'. rewrite (ta_B2a ds C6 ltac:(lia)) in HR' |- *. rewrite upd4_pending in HR'.
        run 80%nat [true; true; true] [RVal (EVar 36); RVal (EVar 35); RVal (EVar 33); RVal (EVar 34)]
            [(10, EVar 32)] [S; PB; pend; bb; bv] NoVals.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-TA-B2a" g; fail end.
        first [ br_finish Hms P1 Hfr | match goal with |- ?g => idtac "BRF-B2a" g end; fail ].
        first [ st_eq | match goal with |- ?g => idtac "STEQ-B2a" g end; fail ].
        all: first [ solve [repeat (f_equal; try solve [pv_side])] | solve [pv_side] | match goal with |- ?g => idtac "GOAL-B2a" g end; fail ].
      * pose proof Hroom as HR'. rewrite (ta_B2b ds ltac:(lia) ltac:(lia)) in HR' |- *. rewrite upd4_pending in HR'.
        run 80%nat [true; true; false; false] [RVal (EVar 36); RVal (EVar 35); RVal (EVar 34); RVal (EVar 33)]
            [(10, EVar 32)] [S; PB; pend; bb; bv] NoVals.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-TA-B2b" g; fail end.
        first [ br_finish Hms P1 Hfr | match goal with |- ?g => idtac "BRF-B2b" g end; fail ].
        first [ st_eq | match goal with |- ?g => idtac "STEQ-B2b" g end; fail ].
        all: first [ solve [repeat (f_equal; try solve [pv_side])] | solve [pv_side] | match goal with |- ?g => idtac "GOAL-B2b" g end; fail ].
Qed.

End Walk.

Theorem tr_align_run6p_ok : tr_align_run6p.
Proof.
  unfold tr_align_run6p, A6P_TR_ALIGN. intros F mem0 mem S p PBL ds ra regs HL Hret HB HI HR P10 P1.
  replace (zw AddrP.f__tr_align) with ((waddr! AddrP.f__tr_align) : word) by (apply bv_eq; reflexivity).
  exact (tr_align_run F mem0 mem S p PBL ds ra Hret HL HB HI HR regs P10 P1).
Qed.

End FXG.
