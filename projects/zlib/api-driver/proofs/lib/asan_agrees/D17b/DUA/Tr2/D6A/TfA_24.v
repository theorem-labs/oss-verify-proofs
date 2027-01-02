(*                     (                    ): r2 port of         D17b/D6A/TfA_24.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 24: the dynamic arm, from +0xd24 to
   the test of last (D6U/TFB6u_8's dyn_arm / dyn_tail): the four sends of send_all_trees' header, the bl_order loop,
   send_tree over dyn_ltree and dyn_dtree, compress_block over them, init_block; with the model facts the callees'
   contracts ask for (send_tree keeps BINV under send_tree_safe; the loop keeps the trees). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout TreeMem BitsLib BuildTreeLib TreesRod BitsModel BitsModel2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel CompressModel TreesTab RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require RefSendTree4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA RTlsA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a TreesApi6a TrApi6a RtCellsA Callee6a CalleeF6a CalleeFk6a DeflKitA6a TreesRod6a TrInitApi6a FrameA BtFrameFk6a TreesRodA6a TreesApiF6a TrStoredApi6a ShadowE1 ShadowSym TfA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA BtA_26 TfA_1w TfA_2 TfA_3 TfA_7 TfA_10 TfA_13 TfA_14 TfA_15 TfA_16 TfA_17 TfA_18 TfA_19 TfA_20 TfA_21 TfA_22 TfA_23.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TrStored6u TFB6u_1 TFB6u_3 TFB6u_4 TFB6u_5.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Section Asm.
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variable CI : list (Z * Z).
Hypothesis HFH : FrameHeapA.aheap_frame_a AHEAPa CI.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock) (st : AsanCtrl.astate).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 112).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_fi := (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).
Local Abbreviation KRW := (TfA_16.KRW S sp last).
Local Abbreviation LPC := (TfA_16.LPC last).
Local Abbreviation AH := (AHEAPa L RNG st LB).

Hypothesis HSM : stack_malloc_run6aPFk AHEAPa 1.
Hypothesis HFR : fake_release_a AHEAPa.
Hypothesis HAM : asan_memset_run6aFk.
Hypothesis HAC : asan_memcpy_run6aFk.
Hypothesis HBT : build_tree_run6aF AHEAPa GenBitlenModel.bt_safe.
Hypothesis HCB : compress_block_run6aF.
Hypothesis HST : send_tree_run6aF.
Hypothesis HIB : init_block_run6aF.
Hypothesis HTSB : tr_stored_block_run6aF.

(* the callees from the frame (TfA_2) *)
Local Abbreviation call_ibA := (TfA_2.call_ibA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAM HIB).
Local Abbreviation call_stA := (TfA_2.call_stA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HST).
Local Abbreviation call_cbA := (TfA_2.call_cbA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HCB).
Local Abbreviation call_tsbA := (TfA_2.call_tsbA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAC HTSB).
Local Abbreviation call_btA :=
  (TfA_2.call_btA AHEAPa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HSM HFR HAM HBT).

Local Abbreviation ibgA := (TfA_16.ibgA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation ltA := (TfA_16.ltA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation d1A := (TfA_19.d1A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation d2A := (TfA_19.d2A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation d3A := (TfA_20.d3A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation d4A := (TfA_20.d4A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation lloopA := (TfA_21.lloopA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation t1A := (TfA_22.t1A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation t2A := (TfA_22.t2A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation t3A := (TfA_22.t3A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation fiw_ahA := (TfA_23.fiw_ahA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH).
Local Abbreviation fiw_tmA := (TfA_23.fiw_tmA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation MIDCLOB := TfA_23.MIDCLOB.

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

(* the model: send_tree keeps BINV under send_tree_safe, the bl_order loop keeps BINV and the trees *)
Lemma stl_BINVA : forall f s t mc n pl c k mx mn, (mn = 3 \/ mn = 4) -> BINV PBL s ->
  send_tree_ok PBL f s t mc n pl c k mx mn -> BINV PBL (send_tree_loop f s t mc n pl c k mx mn).
Proof.
  induction f as [|f IH]; intros s t mc n pl c k mx mn Hmn HB Hok; [exact HB|].
  rewrite send_loop_S by lia. cbn [send_tree_ok] in Hok.
  destruct (n <=? mc); [|exact HB]. cbv zeta in Hok |- *.
  destruct ((k + 1 <? mx) && (c =? Len s t (n + 1))); [apply IH; assumption|].
  destruct (tree_counts c (Len s t (n + 1))) as [mx' mn'] eqn:E.
  destruct Hok as [Hs Hok']. apply IH; [| apply sbs_BINV; assumption | exact Hok'].
  unfold tree_counts in E. destruct (Z.eqb _ 0); [injection E; intros; lia|].
  destruct (Z.eqb _ _); injection E; intros; lia.
Qed.

Lemma st_BINVA : forall X t mc, BINV PBL X -> RefSendTree4.send_tree_safe PBL X t mc -> BINV PBL (send_tree X t mc).
Proof.
  intros X t mc HB Hs. unfold RefSendTree4.send_tree_safe, RefSendTree4.OK, RefSendTree3.cnts0 in Hs. unfold send_tree.
  replace (Z.to_nat (mc + 1 - 0)) with (Z.to_nat (mc + 1)) in Hs by (f_equal; lia).
  destruct (Len X t 0 =? 0); cbn [fst snd] in Hs; apply stl_BINVA; auto.
Qed.

Lemma st_tree_fcA : forall X t mc t', tree_fc (send_tree X t mc) t' = tree_fc X t'.
Proof.
  intros X t mc t'. unfold send_tree. destruct (Len X t 0 =? 0).
  - exact (proj1 (send_loop_tree_fc (Z.to_nat (mc + 1)) X t mc 0 (-1) (Len X t 0) 0 138 3 t' ltac:(lia))).
  - exact (proj1 (send_loop_tree_fc (Z.to_nat (mc + 1)) X t mc 0 (-1) (Len X t 0) 0 7 4 t' ltac:(lia))).
Qed.

Lemma sat_BINVA : forall f X b r, 0 <= r -> BINV PBL X -> sat_ok PBL f X b r -> BINV PBL (send_all_trees_loop f X b r).
Proof.
  induction f as [|f IH]; intros X b r Hr HB Hok; [exact HB|].
  rewrite sat_loop_step. rewrite sat_ok_step in Hok. destruct (r <? b); [|exact HB].
  destruct Hok as [Hroom Hok]. apply IH; [lia| |exact Hok].
  apply send_bits_BINV; [exact HB | lia | exact Hroom].
Qed.

Lemma sat_tree_fcA : forall f X b r t', tree_fc (send_all_trees_loop f X b r) t' = tree_fc X t'.
Proof.
  induction f as [|f IH]; intros; [reflexivity|]. rewrite sat_loop_step. destruct (r <? b); [|reflexivity].
  rewrite IH. apply sb_tree_fc.
Qed.

Lemma sat_tree_dlA : forall f X b r, ds_bl_tree_dl (send_all_trees_loop f X b r) = ds_bl_tree_dl X.
Proof.
  induction f as [|f IH]; intros; [reflexivity|]. rewrite sat_loop_step. destruct (r <? b); [|reflexivity].
  rewrite IH. exact (sb_tree_dl_TB X _ 3).
Qed.

Lemma fc_TB : forall Y, ds_bl_tree_fc Y = tree_fc Y TB. Proof. reflexivity. Qed.
Lemma fc_TL : forall Y, ds_dyn_ltree_fc Y = tree_fc Y TL. Proof. reflexivity. Qed.
Lemma fc_TD : forall Y, ds_dyn_dtree_fc Y = tree_fc Y TD. Proof. reflexivity. Qed.

(* the shadow footprint of a slice *)
Lemma shz_rng_subA : forall P n P' n', rng RNG (shadow_of P) (Z.of_nat (nshz P n)) -> 0 <= P -> P <= P' ->
  P' + n' <= P + n -> 0 < n' -> rng RNG (shadow_of P') (Z.of_nat (nshz P' n')).
Proof.
  intros P n P' n' H HP H1 H2 Hn. unfold shadow_of, nshz, SHB in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  eapply rng_sub; [exact H | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia].
Qed.

(* the dynamic trees, for compress_block: their cells, shadow, place and footprint *)
Lemma dyn_treesA : forall m1 m X13,
  FI m1 m X13 ->
  (forall m'' s', BR6a (TrStored6u.Fmin S PB PBL SP CB_FRAME6a) m S p PBL m'' s' ->
     (forall t, tree_fc s' t = tree_fc X13 t) -> (forall t, tree_dl s' t = tree_dl X13 t) -> trees_rod_clearA m'' ->
     cells s6a_segs m'' (S + 212) 4 2 286 (arr_get (ds_dyn_ltree_fc X13))
     /\ cells s6a_segs m'' (S + 212 + 2) 4 2 286 (arr_get (ds_dyn_ltree_dl X13))
     /\ cells s6a_segs m'' (S + 2504) 4 2 30 (arr_get (ds_dyn_dtree_fc X13))
     /\ cells s6a_segs m'' (S + 2504 + 2) 4 2 30 (arr_get (ds_dyn_dtree_dl X13)))
  /\ (0 <= S + 212 /\ S + 212 + 1144 <= 2 ^ 63) /\ (0 <= S + 2504 /\ S + 2504 + 120 <= 2 ^ 63)
  /\ (0 < S + 212 /\ (S + 212) mod 2 = 0) /\ (0 < S + 2504 /\ (S + 2504) mod 2 = 0)
  /\ shz0 s6a_segs m (S + 212) 1144 /\ shz0 s6a_segs m (S + 2504) 120
  /\ amem_rng (S + 212) 1144 /\ amem_rng (S + 2504) 120
  /\ rng RNG (shadow_of (S + 212)) (Z.of_nat (nshz (S + 212) 1144))
  /\ rng RNG (shadow_of (S + 2504)) (Z.of_nat (nshz (S + 2504) 120))
  /\ rng RNG (S + 212) 1144 /\ rng RNG (S + 2504) 120.
Proof.
  intros m1 m X13 HF.
  pose proof (TfA_1.tf_ranges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as ((HS1 & HS2) & _ & _ & AS & _ & _ & _ & _ & _ & _ & _ & _ & S8 & _).
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as ZS.
  pose proof (tfa_rS HH) as RS. pose proof (tfa_rSs HH) as RSs. unfold dsl_SIZE in *.
  split.
  { intros m'' s' HB'' Hfc'' Hdl'' _.
    pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB'') as (_ & Har'' & _).
    pose proof (arrays_fc s6a_segs _ _ _ TL Har'') as T1. pose proof (arrays_dl s6a_segs _ _ _ TL Har'') as T2.
    pose proof (arrays_fc s6a_segs _ _ _ TD Har'') as T3. pose proof (arrays_dl s6a_segs _ _ _ TD Har'') as T4.
    rewrite Hfc'' in T1, T3. rewrite Hdl'' in T2, T4. cbn [toff tsize tree_fc tree_dl] in T1, T2, T3, T4.
    split; [intros i Hi; apply T1; lia|]. split; [intros i Hi; apply T2; lia|].
    split; [intros i Hi; apply T3; lia|]. intros i Hi; apply T4; lia. }
  split; [lia|]. split; [lia|].
  split; [split; [lia | Z.div_mod_to_equations; lia]|]. split; [split; [lia | Z.div_mod_to_equations; lia]|].
  split; [eapply (shz0_sub m _ _ _ _ ZS); lia|]. split; [eapply (shz0_sub m _ _ _ _ ZS); lia|].
  split; [unfold amem_rng in *; lia|]. split; [unfold amem_rng in *; lia|].
  split; [eapply (shz_rng_subA S 5968); [exact RSs | lia | lia | lia | lia]|].
  split; [eapply (shz_rng_subA S 5968); [exact RSs | lia | lia | lia | lia]|].
  split; [eapply rng_sub; [exact RS | lia | lia] | eapply rng_sub; [exact RS | lia | lia]].
Qed.

(* the dynamic arm (+0xd24) *)
Lemma dyn_armA : forall regs m1 m X mb v,
  FI m1 m X -> AH m -> cell s6a_segs m TM 4 v -> KR regs -> getr regs 22 = zw (S + 5940) ->
  getr regs 13 = zw (ds_bi_valid X) -> getr regs 16 = zw ((S + 5940) / 2 ^ 3 + 2147450880) -> getr regs 15 = zw mb ->
  0 <= bufp < 2 ^ 64 -> 3 <= mb <= 18 -> 256 <= ds_l_max_code X -> dyn_ok PBL last X mb ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 2 ^ 15) ->
  (forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 2 ^ 15) ->
  (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc X) c < 2 ^ 15) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xd24)) : word) m s6a_rom) (mkst R LPC m' s6a_rom)
    /\ FI m1 m' (init_block (dyn_res last X mb)) /\ AH m' /\ cell s6a_segs m' TM 4 v /\ KRW R
    /\ (forall r : reg, reg_in r MIDCLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mb v HF HAH HTM HK P22 P13 P16 P15 Hbufp Hmb Hl256 HOK Hlfc Hdfc Hbfc.
  destruct HOK as ((HBI & Rm3 & Rm8 & Rm9 & Rm10 & Rsat) & Hlm & Hdm & Hty & HL & HD & HCBk).
  (* the four sends *)
  destruct (d1A regs m1 m X mb HF HK P22 P13 P16 P15 ltac:(lia) Hbufp HBI Rm3) as (R1 & ma & Hms1 & HF1 & HD1 & Hfr1).
  pose proof (send_bits_BINV PBL X (Z.shiftl DYN_TREES 1 + last) 3 HBI ltac:(lia) Rm3) as HBI7.
  assert (Hl7 : 256 <= ds_l_max_code (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) < 572) by (rewrite sb_lmc; lia).
  assert (Hd7 : 0 <= ds_d_max_code (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) < 60) by (rewrite sb_dmc; lia).
  assert (Hmb' : 0 <= mb <= 18) by lia.
  destruct (d2A R1 m1 ma _ mb (fiw_fi _ _ _ _ HF1) HD1 Hmb' Hbufp HBI7 Rm8 Hl7 Hd7)
    as (R2 & mb2 & Hms2 & HF2 & HD2 & Hfr2).
  rewrite ?sb_lmc, ?sb_dmc in HF2. rewrite ?sb_lmc, ?sb_dmc in HD2.
  pose proof (send_bits_BINV PBL _ (ds_l_max_code X + 1 - 257) 5 HBI7 ltac:(lia) Rm8) as HBI8.
  destruct (d3A R2 m1 mb2 _ mb _ _ (fiw_fi _ _ _ _ HF2) HD2 ltac:(lia) Hbufp HBI8 Rm9 ltac:(lia) ltac:(lia))
    as (R3' & mb3 & Hms3 & HF3 & HD3 & Hfr3).
  pose proof (send_bits_BINV PBL _ (ds_d_max_code X + 1 - 1) 5 HBI8 ltac:(lia) Rm9) as HBI9.
  destruct (d4A R3' m1 mb3 _ mb _ _ (fiw_fi _ _ _ _ HF3) HD3 Hmb Hbufp HBI9 Rm10 ltac:(lia) ltac:(lia))
    as (R4 & mb4 & Hms4 & HF4 & HL4 & Hfr4).
  pose proof (send_bits_BINV PBL _ (mb + 1 - 4) 4 HBI9 ltac:(lia) Rm10) as HBI10.
  (* the bl_order loop *)
  destruct HL as (HL1 & HL2 & HL3 & HL4' & HL5).
  assert (Hbl10 : forall c, 0 <= c < 19 ->
            0 <= arr_get (ds_bl_tree_dl (send_bits (send_bits (send_bits (send_bits X (Z.shiftl DYN_TREES 1 + last) 3)
                                              (ds_l_max_code X + 1 - 257) 5) (ds_d_max_code X + 1 - 1) 5)
                                              (mb + 1 - 4) 4)) c < 16).
  { intros c Hc. pose proof (HL4' c Hc) as H. rewrite sat_tree_dlA in H. exact H. }
  destruct (lloopA mb Hmb (ds_l_max_code X) (ds_d_max_code X) ltac:(lia) ltac:(lia) (Z.to_nat (mb + 1)) 19%nat 0 R4 m1 mb4 _
              ltac:(lia) ltac:(lia)
              ltac:(lia) ltac:(lia) Hbufp (fiw_fi _ _ _ _ HF4) HL4 HBI10 Rsat Hbl10)
    as (R5 & mb5 & Hms5 & HF5 & HL5' & Hfr5).
  pose proof (sat_BINVA 19 _ (mb + 1) 0 ltac:(lia) HBI10 Rsat) as HBI11.
  pose proof (fiw_ahA _ _ _ _ HF5 (fiw_ahA _ _ _ _ HF4 (fiw_ahA _ _ _ _ HF3 (fiw_ahA _ _ _ _ HF2
                (fiw_ahA _ _ _ _ HF1 HAH))))) as HAH5.
  pose proof (fiw_tmA _ _ _ _ _ HF5 (fiw_tmA _ _ _ _ _ HF4 (fiw_tmA _ _ _ _ _ HF3 (fiw_tmA _ _ _ _ _ HF2
                (fiw_tmA _ _ _ _ _ HF1 HTM))))) as HTM5.
  apply fiw_fi in HF5.
  (* send_tree over dyn_ltree *)
  destruct (t1A R5 m1 mb5 _ mb _ _ HF5 HL5' Hbufp ltac:(lia) ltac:(lia))
    as (R6 & Hms6 & HK6 & B24 & B19 & B20 & B10 & B11 & B12 & B1 & Hfr6).
  assert (HbcL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc (send_all_trees_loop 19 (send_bits (send_bits
            (send_bits (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) (ds_l_max_code X + 1 - 257) 5)
            (ds_d_max_code X + 1 - 1) 5) (mb + 1 - 4) 4) (mb + 1) 0)) c < 2 ^ 15).
  { intros c Hc. rewrite fc_TB, sat_tree_fcA, !sb_tree_fc, <- fc_TB. apply Hbfc. exact Hc. }
  destruct (call_stA R6 m1 mb5 _ TL (ds_l_max_code X) ((waddr! (AddrA.f__tr_flush_block + 0x137c)) : word) HF5 HAH5
              ltac:(apply ret_ok_even; reflexivity) ltac:(left; reflexivity) ltac:(change (tsize TL) with 573; lia)
              HL1 ltac:(change (tsize TL) with 573; exact HL2) HbcL HL4' HBI11 HL5
              B10 ltac:(cbn [toff]; exact B11) B12 ltac:(destruct HK6 as (_ & _ & _ & _ & _ & Q2); exact Q2)
              ltac:(rewrite B1; apply bv_eq; reflexivity))
    as (R7 & mb6 & Hms7 & HF7 & HAH7 & HTM7 & _ & Q2a & Hfr7).
  replace (zw A6A_SEND_TREE) with ((waddr! AddrA.f_send_tree) : word) in Hms7 by (apply bv_eq; reflexivity).
  pose proof (st_BINVA _ _ _ HBI11 HL5) as HBI12.
  assert (HK7 : KRW R7 /\ getr R7 24 = zw (S + 2047) /\ getr R7 19 = zw (ds_d_max_code X) /\ getr R7 20 = zw (S + 212)).
  { destruct HK6 as (Q8 & Q9 & Q18 & Q22 & Q23 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr7 by reflexivity; assumption. }
  destruct HK7 as (HK7 & C24 & C19 & C20).
  (* send_tree over dyn_dtree *)
  destruct (t2A R7 m1 mb6 _ _ HF7 HK7 C24 C19 C20 Hbufp ltac:(lia))
    as (R8' & Hms8 & HK8 & D20 & D21 & D10 & D11 & D12 & D1 & Hfr8).
  destruct HD as (HDd1 & HDd2 & HDd3 & HDd4 & HDd5).
  assert (HbcD : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc (send_tree (send_all_trees_loop 19 (send_bits
            (send_bits (send_bits (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) (ds_l_max_code X + 1 - 257) 5)
            (ds_d_max_code X + 1 - 1) 5) (mb + 1 - 4) 4) (mb + 1) 0) TL (ds_l_max_code X))) c < 2 ^ 15).
  { intros c Hc. rewrite fc_TB, st_tree_fcA, <- fc_TB. apply HbcL. exact Hc. }
  destruct (call_stA R8' m1 mb6 _ TD (ds_d_max_code X) ((waddr! (AddrA.f__tr_flush_block + 0x1390)) : word) HF7 HAH7
              ltac:(apply ret_ok_even; reflexivity) ltac:(right; reflexivity) ltac:(change (tsize TD) with 61; lia)
              HDd1 ltac:(change (tsize TD) with 61; exact HDd2) HbcD HDd4 HBI12 HDd5
              D10 ltac:(cbn [toff]; exact D11) D12 ltac:(destruct HK8 as (_ & _ & _ & _ & _ & Q2); exact Q2)
              ltac:(rewrite D1; apply bv_eq; reflexivity))
    as (R9 & mb7 & Hms9 & HF9 & HAH9 & HTM9 & _ & Q2b & Hfr9).
  replace (zw A6A_SEND_TREE) with ((waddr! AddrA.f_send_tree) : word) in Hms9 by (apply bv_eq; reflexivity).
  assert (HK9 : KRW R9 /\ getr R9 20 = zw (S + 212) /\ getr R9 21 = zw (S + 2504)).
  { destruct HK8 as (Q8 & Q9 & Q18 & Q22 & Q23 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr9 by reflexivity; assumption. }
  destruct HK9 as (HK9 & E20 & E21).
  (* compress_block over the dynamic trees *)
  destruct (t3A R9 m1 mb7 _ HF9 HK9 E20 E21 Hbufp) as (R10' & Hms10 & HK10 & F10 & F11 & F12 & F1 & Hfr10).
  destruct HCBk as (Hcb & _ & _ & Hsn & Hlb).
  match type of HF9 with FI _ _ ?X13 =>
    destruct (dyn_treesA m1 mb7 X13 HF9) as (HT & LB1 & LB2 & LT2 & DT2 & ZL & ZD & AL & AD & RLs & RDs & RL & RD);
    assert (Hlfc13 : forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X13) i < 2 ^ 15)
      by (intros i Hi; rewrite fc_TL, !st_tree_fcA, sat_tree_fcA, !sb_tree_fc, <- fc_TL;
          apply Hlfc; exact Hi);
    assert (Hdfc13 : forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X13) i < 2 ^ 15)
      by (intros i Hi; rewrite fc_TD, !st_tree_fcA, sat_tree_fcA, !sb_tree_fc, <- fc_TD;
          apply Hdfc; exact Hi)
  end.
  destruct (call_cbA R10' m1 mb7 _ (S + 212) (S + 2504) _ _ _ _ ((waddr! (AddrA.f__tr_flush_block + 0x13a0)) : word)
              HF9 HAH9 ltac:(apply ret_ok_even; reflexivity) Hcb HT LB1 LB2 Hsn Hlb LT2 DT2 Hlfc13 Hdfc13
              ZL ZD AL AD RLs RDs RL RD F10 F11 F12 ltac:(destruct HK10 as (_ & _ & _ & _ & _ & Q2); exact Q2)
              ltac:(rewrite F1; apply bv_eq; reflexivity))
    as (R11 & mb8 & Hms11 & HF11 & HAH11 & HTM11 & _ & Q2c & Hfr11).
  replace (zw A6A_COMPRESS_BLOCK) with ((waddr! AddrA.f_compress_block) : word) in Hms11 by (apply bv_eq; reflexivity).
  assert (HK11 : KRW R11).
  { destruct HK10 as (Q8 & Q9 & Q18 & Q22 & Q23 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr11 by reflexivity; assumption. }
  (* init_block, the test of last *)
  destruct (ibgA ((waddr! (AddrA.f__tr_flush_block + 0x13a0)) : word) (addr! (AddrA.f__tr_flush_block + 0x13a8)) R11 m1 mb8
              _ ltac:(right; right; split; reflexivity) HF11 HK11 Hbufp) as (R12 & Hms12 & HK12 & G10 & G1 & Hfr12).
  destruct (call_ibA R12 m1 mb8 _ ((waddr! (AddrA.f__tr_flush_block + 0x13a8)) : word) HF11 HAH11
              ltac:(apply ret_ok_even; reflexivity) G10 ltac:(rewrite G1; apply bv_eq; reflexivity)
              ltac:(destruct HK12 as (_ & _ & _ & _ & _ & Q2); exact Q2))
    as (R13 & mb9 & Hms13 & HF13 & HAH13 & HTM13 & _ & Hfr13).
  replace (zw A6A_INIT_BLOCK) with ((waddr! AddrA.f_init_block) : word) in Hms13 by (apply bv_eq; reflexivity).
  assert (HK13 : KRW R13).
  { destruct HK12 as (Q8 & Q9 & Q18 & Q22 & Q23 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr13 by reflexivity; assumption. }
  destruct (ltA ((waddr! (AddrA.f__tr_flush_block + 0x13a8)) : word) R13 m1 mb9 _ ltac:(right; right; reflexivity)
              HF13 HK13 Hbufp) as (R14 & Hms14 & HK14 & Hfr14).
  exists R14, mb9. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
    eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
    eapply mstepsF_trans; [exact Hms7|]. eapply mstepsF_trans; [exact Hms8|]. eapply mstepsF_trans; [exact Hms9|].
    eapply mstepsF_trans; [exact Hms10|]. eapply mstepsF_trans; [exact Hms11|]. eapply mstepsF_trans; [exact Hms12|].
    eapply mstepsF_trans; [exact Hms13 | exact Hms14]. }
  split; [unfold dyn_res; exact HF13|]. split; [exact HAH13|].
  split; [exact (HTM13 _ (HTM11 _ (HTM9 _ (HTM7 _ HTM5))))|]. split; [exact HK14|].
  intros r Hr. frw Hfr14 Hr. frw Hfr13 Hr. frw Hfr12 Hr. frw Hfr11 Hr. frw Hfr10 Hr. frw Hfr9 Hr. frw Hfr8 Hr.
  frw Hfr7 Hr. frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. reflexivity.
Qed.

End Walk.
End Asm.
End FXG.
