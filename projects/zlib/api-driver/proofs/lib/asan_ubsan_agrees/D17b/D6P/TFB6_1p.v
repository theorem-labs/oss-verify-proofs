(*                   (zlib 1.4): the P twin of flush's 1.4            (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib BuildTreeLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel TreesTab CompressModel
  BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p FillWin6Dp CompressBlk6_1p CompressBlk6_4p BuildTree6_10p TrFlushBits6p TrStored6p TrInit6p SendTree6_1p SendTree6_5p.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma BR_self : forall F Fc mem0 S p PBL m s,
  BR6p F mem0 S p PBL m s -> BR6p Fc m S p PBL m s.
Proof.
  intros F Fc mem0 S p PBL m s (A & B & C & D & E & G & H & I & J). unfold BR.
  repeat (split; [assumption|]). split; [apply agree_out_refl|]. split; [exact H|]. split; [exact I|]. intros x Hx; exact Hx.
Qed.

(* [comment removed for export] *)
Lemma BR_back : forall F Fc mem0 S p PBL m m' s0 s,
  BR6p F mem0 S p PBL m s0 -> BR6p Fc m S p PBL m' s -> (forall x, in_franges Fc x -> in_franges F x) ->
  BR6p F mem0 S p PBL m' s /\ agree_out Fc m m'.
Proof.
  intros F Fc mem0 S p PBL m m' s0 s HB HB' HFc.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  split; [| exact Hag].
  eapply BR_rebase; [exact HB|]. eapply BR_weaken; [exact HB' | exact HFc].
Qed.

(* [comment removed for export] *)
Definition Fmin (S PB PBL sp K : Z) : franges := [(S, dsl_SIZE); (PB, PBL); (sp - K, K)].

Lemma BRH_min : forall F S p PBL sp K, BRH F S p PBL -> BRH (Fmin S (p_pending_buf p) PBL sp K) S p PBL.
Proof.
  intros F S p PBL sp K (H1 & H2 & H3 & _ & _ & _ & _). unfold BRH, Fmin.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [apply sub_franges_here; unfold dsl_SIZE; lia|].
  split; [apply sub_franges_here; unfold dsl_SIZE; lia|].
  split; [apply sub_franges_here; unfold dsl_SIZE; lia|].
  apply sub_franges_later. apply sub_franges_here; lia.
Qed.

Lemma Fmin_S : forall S PB PBL sp K, sub_franges (Fmin S PB PBL sp K) S dsl_SIZE.
Proof. intros. unfold Fmin. apply sub_franges_here; lia. Qed.

(* 1.4 (unit-d, shared step 5): bi_used (S + 5944, 4) lies in the state, so Fmin covers it *)
Lemma Fmin_bu : forall S PB PBL sp K, sub_franges (Fmin S PB PBL sp K) (S + 5944) 4.
Proof. intros. unfold Fmin. apply sub_franges_here; unfold dsl_SIZE; lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record FBH (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
       (ds : deflate_state) (ra : word) (sp : Z) (buf : option Z) (bufp len last : Z) : Prop := {
  fbh_mset : memset_run6p;
  fbh_mcpy : memcpy_run6p;
  fbh_L : BRH F S p PBL;
  fbh_FS : sub_franges F S dsl_SIZE;
  fbh_ret : ret_ok ra;
  fbh_br : BR6p F mem0 S p PBL mem ds;
  fbh_binv : BINV PBL ds;
  fbh_rod : trees_rod_clear6p mem;
  fbh_last : 0 <= last <= 1;
  fbh_len : 0 <= len < 2 ^ 32;
  fbh_fr : call_frame F mem S (p_pending_buf p) PBL sp TFB_FRAME;
  fbh_src : fb_src F mem p ds buf bufp len;
  fbh_strm : fb_strm F mem S p PBL sp ds;
  fbh_pbl : 0 < PBL }.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 64).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).

Hypothesis HH : FBH F mem0 mem S p PBL ds ra sp buf bufp len last.

Let MEMSET : memset_run6p := fbh_mset _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let MEMCPY : memcpy_run6p := fbh_mcpy _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := fbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := fbh_FS _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hret : ret_ok ra := fbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := fbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := fbh_binv _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6p mem := fbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlast : 0 <= last <= 1 := fbh_last _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : 0 <= len < 2 ^ 32 := fbh_len _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME := fbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := fbh_pbl _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : TFB_FRAME <= sp <= 2 ^ 63 := proj1 Hcf.
(* [comment removed for export] *)
Definition GFB : franges := [(S, dsl_SIZE); (PB, PBL); (SP - 144, 144)].

Definition FI (m1 m : word -> option byte) (X : deflate_state) : Prop :=
  BRm m X /\ trees_rod_clear6p m /\ agree_out GFB m1 m /\ mapped m (SP - 144) 208
  /\ (forall x, mem x <> None -> m x <> None).

Lemma FI_self : forall m1 m X, FI m1 m X -> FI m m X.
Proof. intros m1 m X (A & B & C & D & E). split; [exact A|]. split; [exact B|]. split; [apply agree_out_refl|]. split; assumption. Qed.

(* [comment removed for export] *)
Lemma FI_call_frame : forall m1 m X K, FI m1 m X -> 0 <= K <= 144 ->
  call_frame (Fmin S PB PBL SP K) m S PB PBL SP K.
Proof.
  intros m1 m X K (HB & HRC & HAG & MF & HGR) HK.
  pose proof Hcf as (Hsp0 & HFf & Hmf & HfS & HfP). unfold TFB_FRAME in *.
  unfold call_frame, Fmin.
  split; [lia|]. split; [apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; lia|].
  split; [intros x Hx; apply MF; lia|]. split; lia.
Qed.

Lemma Fmin_sub : forall K x, 0 <= K <= 144 -> in_franges (Fmin S PB PBL SP K) x -> in_franges F x.
Proof.
  intros K x HK Hx. pose proof Hcf as (Hsp0 & HFf & _). pose proof HLb as (_ & _ & _ & _ & _ & _ & Hsb). unfold TFB_FRAME in *.
  unfold Fmin in Hx. destruct Hx as [Hx|[Hx|[Hx|[]]]]; cbn in Hx.
  - apply HFS. exact Hx.
  - apply Hsb. exact Hx.
  - apply HFf. lia.
Qed.

(* [comment removed for export] *)
Lemma FI_after : forall m1 m m' X X' K,
  FI m1 m X -> 0 <= K <= 144 -> BR6p (Fmin S PB PBL SP K) m S p PBL m' X' -> trees_rod_clear6p m' ->
  FI m1 m' X'
  /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v).
Proof.
  intros m1 m m' X X' K HF HK HB' HRC'. pose proof HF as (HB & HRC & HAG & MF & HGR).
  pose proof Hcf as (Hsp0 & HFf & Hmf & HfS & HfP). pose proof HLb as ((HS1 & HS2) & (HP1 & HP2) & Hapb & _ & _ & _ & Hsb).
  unfold TFB_FRAME, dsl_SIZE in *.
  destruct (BR_back F _ mem0 S p PBL m m' X _ HB HB' (fun x Hx => Fmin_sub K x HK Hx)) as [HB2 Hag].
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & MS' & MP' & HGR').
  split.
  - split; [exact HB2|]. split; [exact HRC'|]. split.
    { eapply agree_out_trans; [exact HAG|]. eapply agree_out_weaken; [exact Hag|].
      unfold Fmin, GFB. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx |- *; unfold dsl_SIZE in *; lia. }
    split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
    intros x Hx. apply HGR'. apply HGR. exact Hx.
  - intros a w v Hc Ha1 Ha2.
    apply (cell_agree_out DPImg.psegs _ m m' a w v Hag); [| lia | lia | exact Hc].
    unfold Fmin. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; unfold dsl_SIZE in Hin; lia.
Qed.

(* [comment removed for export] *)
Lemma rod_after : forall m m' K, 0 <= K <= 144 -> trees_rod_clear6p m -> mapped m S dsl_SIZE -> mapped m PB PBL ->
  mapped m (SP - 144) 208 -> agree_out (Fmin S PB PBL SP K) m m' -> trees_rod_clear6p m'.
Proof.
  intros m m' K HK HRC MS MP MF Hag. pose proof Hcf as (Hsp0 & _). unfold TFB_FRAME in *.
  apply (trees_rod_clear_agree R6p _ m m' HRC Hag).
  unfold Fmin. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition tfF (X : deflate_state) (f : nat) (x : Z) : Z :=
  match f with
  | 0%nat => pb (ds_dyn_ltree_fc X) x | 1%nat => pb (ds_dyn_ltree_dl X) x | 2%nat => pb (ds_dyn_dtree_dl X) x
  | 3%nat => pb (ds_bl_tree_fc X) x | 4%nat => pb (ds_bl_tree_dl X) x | _ => arr_get bl_order_a x
  end.

Definition FBv : list (nat * Z) := [(0%nat, 65536); (1%nat, 65536); (2%nat, 65536); (3%nat, 65536); (4%nat, 65536); (5%nat, 19)].

Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 17); (36%nat, 65536); (37%nat, 2); (38%nat, 2 ^ 32);
   (39%nat, 2 ^ 64); (40%nat, 2 ^ 63); (41%nat, 600); (42%nat, 600); (43%nat, 19); (44%nat, 2 ^ 64);
   (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64);
   (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64); (54%nat, 2 ^ 64); (55%nat, 2 ^ 64);
   (56%nat, 2 ^ 64); (57%nat, 2 ^ 64)].

(* [comment removed for export] *)
Definition KR (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 9 = zw last /\ getr R 21 = zw (S + 5912) /\ getr R 22 = zw (S + 2506) /\ getr R 2 = zw SP.
Definition KPN : list (Z * expr) :=
  [(8, EVar 32); (9, EVar 37); (21, EAdd (EVar 32) (ELit 5912)); (22, EAdd (EVar 32) (ELit 2506)); (2, EVar 40)].


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma call_bt : forall regs m1 m X tt (ra' : word),
  FI m1 m X -> bt_safe X tt -> ret_ok ra' ->
  getr regs 10 = zw S -> getr regs 11 = zw (S + dsc_off tt) -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_build_tree) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ FI m1 m' (build_tree X tt)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r BT_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X tt ra' HF HS Hret' P10 P11 P2 P1. pose proof HF as (HB & HRC & HAG & MF & HGR).
  pose proof (build_tree_run6p_ok (Fmin S PB PBL SP 144) m m S p PBL X ra' SP tt regs MEMSET
                (BRH_min F S p PBL SP 144 HLb) (Fmin_S _ _ _ _ _) Hret' (BR_self F _ mem0 S p PBL m X HB) HRC HS
                (FI_call_frame m1 m X 144 HF ltac:(lia)) P10 P11 P2 P1) as (R & m' & Hms & HB' & HRC' & Q2 & Hfr).
  unfold A6P_BUILD_TREE in Hms. replace (zw AddrP.f_build_tree) with ((waddr! AddrP.f_build_tree) : word) in Hms by (apply bv_eq; reflexivity).
  destruct (FI_after m1 m m' X _ 144 HF ltac:(lia) HB' HRC') as [HF' HC].
  exists R, m'. split; [exact Hms|]. split; [exact HF'|]. split; [exact HC|]. split; [exact Q2 | exact Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma call_ib : forall regs m1 m X (ra' : word),
  FI m1 m X -> ret_ok ra' ->
  getr regs 10 = zw S -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_init_block) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ FI m1 m' (init_block X)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r IB_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HF Hret' P10 P1. pose proof HF as (HB & HRC & HAG & MF & HGR).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & _).
  pose proof (init_block_run6p_ok (Fmin S PB PBL SP 0) m m S p PBL X ra' regs
                (BRH_min F S p PBL SP 0 HLb) (Fmin_S _ _ _ _ _) Hret' (BR_self F _ mem0 S p PBL m X HB) P10 P1)
    as (R & m' & Hms & HB' & Hfr).
  unfold A6P_INIT_BLOCK in Hms. replace (zw AddrP.f_init_block) with ((waddr! AddrP.f_init_block) : word) in Hms by (apply bv_eq; reflexivity).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  destruct (FI_after m1 m m' X _ 0 HF ltac:(lia) HB' (rod_after m m' 0 ltac:(lia) HRC MS MP MF Hag)) as [HF' HC].
  exists R, m'. split; [exact Hms|]. split; [exact HF'|]. split; [exact HC | exact Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma tsb_src_now : forall m X,
  BRm m X -> ds_window X = ds_window ds -> (len <> 0 -> buf <> None) -> tsb_src F m p X buf bufp len.
Proof.
  intros m X HB EW Hb Hnz. rewrite EW.
  pose proof (fbh_src _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as Hsrc. unfold fb_src in Hsrc.
  destruct buf as [off|]; [| exfalso; exact (Hb Hnz eq_refl)].
  destruct Hsrc as (Hbp & Hnz' & Hrest). destruct (Hrest Hnz) as (Ho & Hoff & Hcells & Hrng & Hw1 & Hw2 & Hdisj).
  exists off. split; [reflexivity|]. split; [exact Hbp|]. split; [exact Ho|]. split; [exact Hoff|].
  split.
  { pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & Hag0 & _).
    pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hag1 & _).
    apply (cells_agree_out DPImg.psegs F mem m); [exact (agree_out_via F mem0 mem m Hag0 Hag1) | | cbn; lia | lia | lia | exact Hcells].
    intros x Hx. apply Hdisj. lia. }
  split; [exact Hrng|]. split; [exact Hw1|]. split; [exact Hw2 | exact Hdisj].
Qed.

Lemma tsb_src_min : forall m X K, 0 <= K <= 144 -> tsb_src F m p X buf bufp len -> tsb_src (Fmin S PB PBL SP K) m p X buf bufp len.
Proof.
  intros m X K HK H Hnz. destruct (H Hnz) as (off & A & B & C & D & E & G & I1 & I2 & J).
  exists off. repeat (split; [assumption|]).
  intros x Hx Hin. exact (J x Hx (Fmin_sub K x HK Hin)).
Qed.

Lemma call_tsb : forall regs m1 m X (ra' : word),
  FI m1 m X -> BINV PBL X -> ds_pending (tr_stored_block X buf len last) <= PBL ->
  ds_window X = ds_window ds -> (len <> 0 -> buf <> None) -> ret_ok ra' ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ FI m1 m' (tr_stored_block X buf len last)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r SB_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HF HBI Hroom EW Hb Hret' P10 P11 P12 P13 P2 P1. pose proof HF as (HB & HRC & HAG & MF & HGR).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & _).
  pose proof (tr_stored_block_run6p_ok (Fmin S PB PBL SP 32) m m S p PBL X ra' regs SP buf bufp len last MEMCPY
                (BRH_min F S p PBL SP 32 HLb) (Fmin_bu S PB PBL SP 32) Hret' (BR_self F _ mem0 S p PBL m X HB) HBI Hroom Hlast Hlen
                (FI_call_frame m1 m X 32 HF ltac:(lia))
                (tsb_src_min m X 32 ltac:(lia) (tsb_src_now m X HB EW Hb)) P10 P11 P12 P13 P2 P1)
    as (R & m' & Hms & HB' & Hfr).
  unfold A6P_TR_STORED_BLOCK in Hms. replace (zw AddrP.f__tr_stored_block) with ((waddr! AddrP.f__tr_stored_block) : word) in Hms by (apply bv_eq; reflexivity).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  destruct (FI_after m1 m m' X _ 32 HF ltac:(lia) HB' (rod_after m m' 32 ltac:(lia) HRC MS MP MF Hag)) as [HF' HC].
  exists R, m'. split; [exact Hms|]. split; [exact HF'|]. split; [exact HC | exact Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma call_st : forall regs m1 m X t mc (ra' : word),
  FI m1 m X -> ret_ok ra' ->
  (t = TL \/ t = TD) -> 0 <= mc /\ mc + 1 < tsize t ->
  (forall i, 0 <= i <= mc -> 0 <= Len X t i <= 15) ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl X t) i < 65536) ->
  (forall c, 0 <= c < 39 -> 0 <= arr_get (ds_bl_tree_fc X) c < 65536) ->
  (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X) c < 16) ->
  BINV PBL X -> 0 < PBL ->
  RefSendTree4.send_tree_safe PBL X t mc ->
  getr regs 10 = zw S -> getr regs 11 = zw (S + toff t) -> getr regs 12 = zw mc -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_send_tree) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ FI m1 m' (send_tree X t mc)
    /\ SendTree6_1p.PURE PBL X (send_tree X t mc)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r ST_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X t mc ra' HF Hret' Ht Hmc Hlen' Hdl Hbc Hbl HBI HPBL0 Hsafe P10 P11 P12 P2 P1.
  pose proof HF as (HB & HRC & HAG & MF & HGR).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & MS & MP & _).
  assert (HH' : STH (Fmin S PB PBL SP 80) m m S p PBL X ra' SP t mc).
  { refine {| sth_ret := Hret'; sth_L := BRH_min F S p PBL SP 80 HLb; sth_fr := FI_call_frame m1 m X 80 HF ltac:(lia);
              sth_br := BR_self F _ mem0 S p PBL m X HB; sth_t := Ht; sth_mc := Hmc;
              sth_len := Hlen'; sth_dl := Hdl; sth_bc := Hbc; sth_bl := Hbl; sth_binv := HBI; sth_pbl := HPBL0 |}. }
  destruct (send_tree_run _ m m S p PBL X ra' SP t mc HH' regs P10 P11 P12 P2 P1 Hsafe)
    as (R & m' & Hms & HB' & HPU & Q2 & Hfr).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & Hag & _).
  destruct (FI_after m1 m m' X _ 80 HF ltac:(lia) HB' (rod_after m m' 80 ltac:(lia) HRC MS MP MF Hag)) as [HF' HC].
  exists R, m'. split; [exact Hms|]. split; [exact HF'|]. split; [exact HPU|]. split; [exact HC|]. split; [exact Q2 | exact Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma call_cb : forall regs m1 m X LT DT lfc ldl dfc ddl (ra' : word),
  FI m1 m X -> ret_ok ra' ->
  compress_block_ok PBL X lfc ldl dfc ddl ->
  (forall m'' s', BR6p (Fmin S PB PBL SP 48) m S p PBL m'' s' ->
     (forall t, tree_fc s' t = tree_fc X t) -> (forall t, tree_dl s' t = tree_dl X t) -> trees_rod_clear6p m'' ->
     cells DPImg.psegs m'' LT 4 2 286 (arr_get lfc) /\ cells DPImg.psegs m'' (LT + 2) 4 2 286 (arr_get ldl)
     /\ cells DPImg.psegs m'' DT 4 2 30 (arr_get dfc) /\ cells DPImg.psegs m'' (DT + 2) 4 2 30 (arr_get ddl)) ->
  0 <= LT /\ LT + 1144 <= 2 ^ 63 -> 0 <= DT /\ DT + 120 <= 2 ^ 63 ->
  0 <= ds_sym_next X /\ ds_sym_next X + 3 < 2 ^ 31 -> 0 <= ds_lit_bufsize X < 2 ^ 32 -> 0 < PBL ->
  getr regs 10 = zw S -> getr regs 11 = zw LT -> getr regs 12 = zw DT -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_compress_block) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ FI m1 m' (compress_block X lfc ldl dfc ddl)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r CompressBlk6_1p.CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X LT DT lfc ldl dfc ddl ra' HF Hret' Hok HT HLT HDT Hsn HLB HPBL0 P10 P11 P12 P2 P1.
  pose proof HF as (HB & HRC & HAG & MF & HGR).
  assert (HH' : CBH (Fmin S PB PBL SP 48) m m S p PBL X ra' SP LT DT lfc ldl dfc ddl).
  { refine {| cbh_ret := Hret'; cbh_L := BRH_min F S p PBL SP 48 HLb; cbh_fr := FI_call_frame m1 m X 48 HF ltac:(lia);
              cbh_br := BR_self F _ mem0 S p PBL m X HB; cbh_rod := HRC; cbh_ok := Hok; cbh_T := HT;
              cbh_LT := HLT; cbh_DT := HDT; cbh_sn := Hsn; cbh_LB := HLB; cbh_PBL := HPBL0 |}. }
  destruct (compress_block_run _ m m S p PBL X ra' SP LT DT lfc ldl dfc ddl HH' regs P10 P11 P12 P2 P1)
    as (R & m' & Hms & HB' & HRC' & Q2 & Hfr).
  destruct (FI_after m1 m m' X _ 48 HF ltac:(lia) HB' HRC') as [HF' HC].
  exists R, m'. split; [exact Hms|]. split; [exact HF'|]. split; [exact HC|]. split; [exact Q2 | exact Hfr].
Qed.

End Walk.
End FXG.
