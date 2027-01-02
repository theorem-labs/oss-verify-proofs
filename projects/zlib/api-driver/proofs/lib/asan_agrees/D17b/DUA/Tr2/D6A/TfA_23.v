(*                     (                    ): r2 port of         D17b/D6A/TfA_23.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 23: the assembly's helpers (a walk
   stretch keeps the heap predicate and strm->data_type's cell) and two of the three arms, each from its set-up to the
   test of last (D6U/TFB6u_5's stored_arm / static_arm): _tr_stored_block, init_block; send_bits, compress_block over
   the static trees, init_block. The callees are Section hypotheses (TreesApiF6a / TrStoredApi6a contracts). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA BtA_26 TfA_1w TfA_2 TfA_3 TfA_7 TfA_10 TfA_13 TfA_14 TfA_15 TfA_16 TfA_17 TfA_18 TfA_19 TfA_20 TfA_21 TfA_22.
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

Local Abbreviation stb1A := (TfA_16.stb1A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation ibgA := (TfA_16.ibgA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation ltA := (TfA_16.ltA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation staA := (TfA_18.staA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).

(* what a stretch between calls may change of the registers: everything but x0, sp, gp, tp, s0, s1 *)
Definition MIDCLOB : list reg :=
  [1; 5; 6; 7; 8; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

(* a walk stretch between calls keeps the heap predicate and strm->data_type's cell *)
Lemma fiw_ahA : forall m1 m m' X', FIW m1 m m' X' -> AH m -> AH m'.
Proof.
  intros m1 m m' X' (_ & HA & HG) HAH.
  exact (BtA_26.heap_keep AHEAPa CI HFH L RNG st LB m m' _ HAH HA HG
           (TfA_1w.g2_client F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH CI)).
Qed.

Lemma fiw_tmA : forall m1 m m' X' v, FIW m1 m m' X' -> cell s6a_segs m TM 4 v -> cell s6a_segs m' TM 4 v.
Proof.
  intros m1 m m' X' v (_ & HA & _) Hc.
  pose proof (TfA_1.tf_ranges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & T1 & T2 & _).
  pose proof (tfa_strm HH) as (_ & T0 & T0' & _).
  apply (cell_agree_out s6a_segs _ m m' _ 4 v HA); [| lia | cbn; lia | exact Hc].
  intros x Hx Hin. unfold TfA_1w.G2 in Hin. cbn [in_franges] in Hin. cbn in Hx. unfold dsl_SIZE in *. lia.
Qed.

(* the stored arm (+0xc10): _tr_stored_block, init_block, the test of last *)
Lemma stored_armA : forall regs m1 m X v,
  FI m1 m X -> AH m -> cell s6a_segs m TM 4 v -> KR regs -> getr regs 22 = zw (S + 5940) -> 0 <= bufp < 2 ^ 64 ->
  BINV PBL X -> ds_pending (tr_stored_block X buf len last) <= PBL -> ds_window X = ds_window ds ->
  (len <> 0 -> buf <> None) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xc10)) : word) m s6a_rom) (mkst R LPC m' s6a_rom)
    /\ FI m1 m' (init_block (tr_stored_block X buf len last)) /\ AH m' /\ cell s6a_segs m' TM 4 v /\ KRW R
    /\ (forall r : reg, reg_in r MIDCLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X v HF HAH HTM HK P22 Hbufp HBI Hroom EW Hb.
  destruct (stb1A regs m1 m X HF HK P22 Hbufp) as (R0 & Hms0 & HK0 & A22 & A10 & A11 & A12 & A13 & A1 & Hfr0).
  destruct HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  destruct (call_tsbA R0 m1 m X ((waddr! (AddrA.f__tr_flush_block + 0xc24)) : word) HF HAH HBI Hroom EW Hb
              ltac:(apply ret_ok_even; reflexivity) A10 A11 A12 A13 K2 ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & ma & Hms1 & HF1 & HAH1 & HTM1 & _ & Hfr1).
  replace (zw A6A_TR_STORED_BLOCK) with ((waddr! AddrA.f__tr_stored_block) : word) in Hms1 by (apply bv_eq; reflexivity).
  assert (HK1 : KRW R1) by (unfold TfA_16.KRW; repeat split; rewrite Hfr1 by reflexivity; assumption).
  destruct (ibgA ((waddr! (AddrA.f__tr_flush_block + 0xc24)) : word) (addr! (AddrA.f__tr_flush_block + 0xc2c)) R1 m1 ma _
              ltac:(left; split; reflexivity) HF1 HK1 Hbufp) as (R2 & Hms2 & HK2 & B10 & B1 & Hfr2).
  destruct (call_ibA R2 m1 ma _ ((waddr! (AddrA.f__tr_flush_block + 0xc2c)) : word) HF1 HAH1
              ltac:(apply ret_ok_even; reflexivity) B10 ltac:(rewrite B1; apply bv_eq; reflexivity)
              ltac:(destruct HK2 as (_ & _ & _ & _ & _ & Q2); exact Q2))
    as (R3 & mb & Hms3 & HF3 & HAH3 & HTM3 & _ & Hfr3).
  replace (zw A6A_INIT_BLOCK) with ((waddr! AddrA.f_init_block) : word) in Hms3 by (apply bv_eq; reflexivity).
  assert (HK3 : KRW R3).
  { destruct HK2 as (Q8 & Q9 & Q18 & Q22 & Q23 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr3 by reflexivity; assumption. }
  destruct (ltA ((waddr! (AddrA.f__tr_flush_block + 0xc2c)) : word) R3 m1 mb _ ltac:(left; reflexivity) HF3 HK3 Hbufp)
    as (R4 & Hms4 & HK4 & Hfr4).
  exists R4, mb. split.
  { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split; [exact HF3|]. split; [exact HAH3|]. split; [exact (HTM3 _ (HTM1 _ HTM))|]. split; [exact HK4|].
  intros r Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. frw Hfr0 Hr. reflexivity.
Qed.

(* the static trees, for compress_block: their cells, shadow, place and footprint *)
Lemma static_treesA : forall m1 m X1,
  FI m1 m X1 ->
  (forall m'' s', BR6a (TrStored6u.Fmin S PB PBL SP CB_FRAME6a) m S p PBL m'' s' ->
     (forall t, tree_fc s' t = tree_fc X1 t) -> (forall t, tree_dl s' t = tree_dl X1 t) -> trees_rod_clearA m'' ->
     cells s6a_segs m'' AddrA.d_static_ltree 4 2 286 (arr_get static_ltree_fc)
     /\ cells s6a_segs m'' (AddrA.d_static_ltree + 2) 4 2 286 (arr_get static_ltree_dl)
     /\ cells s6a_segs m'' AddrA.d_static_dtree 4 2 30 (arr_get static_dtree_fc)
     /\ cells s6a_segs m'' (AddrA.d_static_dtree + 2) 4 2 30 (arr_get static_dtree_dl))
  /\ shz0 s6a_segs m AddrA.d_static_ltree 1144 /\ shz0 s6a_segs m AddrA.d_static_dtree 120
  /\ amem_rng AddrA.d_static_ltree 1144 /\ amem_rng AddrA.d_static_dtree 120
  /\ rng RNG (shadow_of AddrA.d_static_ltree) (Z.of_nat (nshz AddrA.d_static_ltree 1144))
  /\ rng RNG (shadow_of AddrA.d_static_dtree) (Z.of_nat (nshz AddrA.d_static_dtree 120))
  /\ rng RNG AddrA.d_static_ltree 1144 /\ rng RNG AddrA.d_static_dtree 120.
Proof.
  intros m1 m X1 HF.
  pose proof (TfA_1.fi_tab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as (T1 & T2 & _).
  pose proof (tfa_rT HH) as RT. pose proof (tfa_rI HH) as RI.
  split.
  { intros m'' s' _ _ _ HRC''.
    destruct (static_ltree_cellsA s6a_segs m'' trodA_ok6a HRC'') as [L1 L2].
    destruct (static_dtree_cellsA s6a_segs m'' trodA_ok6a HRC'') as [D1 D2].
    cbn [tr_static_ltree tr_static_dtree R6a] in L1, L2, D1, D2.
    split; [intros i Hi; apply L1; lia|]. split; [intros i Hi; apply L2; lia|]. split; [exact D1 | exact D2]. }
  split; [eapply (shz0_sub m _ _ _ _ T1); lia|]. split; [eapply (shz0_sub m _ _ _ _ T2); lia|].
  split; [unfold amem_rng, SHB; lia|]. split; [unfold amem_rng, SHB; lia|].
  split; [eapply rng_sub; [exact RT | apply Z.leb_le; vm_compute; reflexivity | apply Z.leb_le; vm_compute; reflexivity]|].
  split; [eapply rng_sub; [exact RT | apply Z.leb_le; vm_compute; reflexivity | apply Z.leb_le; vm_compute; reflexivity]|].
  split; [eapply rng_sub; [exact RI | lia | lia] | eapply rng_sub; [exact RI | lia | lia]].
Qed.

(* the static arm (+0xc4c): send_bits, compress_block over the static trees, init_block, the test of last *)
Lemma static_armA : forall regs m1 m X v,
  FI m1 m X -> AH m -> cell s6a_segs m TM 4 v -> KR regs -> getr regs 22 = zw (S + 5940) ->
  getr regs 13 = zw (ds_bi_valid X) -> getr regs 16 = zw ((S + 5940) / 2 ^ 3 + 2147450880) -> 0 <= bufp < 2 ^ 64 ->
  stat_ok PBL X last ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xc4c)) : word) m s6a_rom) (mkst R LPC m' s6a_rom)
    /\ FI m1 m' (init_block (compress_block (send_bits X (Z.shiftl STATIC_TREES 1 + last) 3)
                                static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl))
    /\ AH m' /\ cell s6a_segs m' TM 4 v /\ KRW R
    /\ (forall r : reg, reg_in r MIDCLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X v HF HAH HTM HK P22 P13 P16 Hbufp (HBI & Hroom & Hcb & Hsn & HLB).
  assert (HBI1 : BINV PBL (send_bits X (Z.shiftl STATIC_TREES 1 + last) 3))
    by (apply send_bits_BINV; [exact HBI | lia | exact Hroom]).
  destruct (staA regs m1 m X HF HK P22 P13 P16 Hbufp HBI ltac:(destruct HBI1 as (_ & _ & H); lia))
    as (R0 & ma & Hms0 & HF0 & HK0 & A10 & A11 & A12 & A1 & Hfr0).
  set (X1 := send_bits X (Z.shiftl STATIC_TREES 1 + last) 3) in *.
  pose proof (fiw_ahA _ _ _ _ HF0 HAH) as HAH0. pose proof (fiw_tmA _ _ _ _ _ HF0 HTM) as HTM0.
  apply fiw_fi in HF0.
  destruct (static_treesA m1 ma X1 HF0) as (HT & ZL & ZD & AL & AD & RLs & RDs & RL & RD).
  destruct (call_cbA R0 m1 ma X1 AddrA.d_static_ltree AddrA.d_static_dtree static_ltree_fc static_ltree_dl
              static_dtree_fc static_dtree_dl ((waddr! (AddrA.f__tr_flush_block + 0xe4c)) : word)
              HF0 HAH0 ltac:(apply ret_ok_even; reflexivity) Hcb HT ltac:(lia) ltac:(lia) Hsn HLB
              ltac:(split; [lia | reflexivity]) ltac:(split; [lia | reflexivity])
              ltac:(intros i Hi; pose proof (static_ltree_fc_bound i); lia)
              ltac:(intros i Hi; pose proof (static_dtree_fc_bound i); lia)
              ZL ZD AL AD RLs RDs RL RD A10 A11 A12 ltac:(destruct HK0 as (_ & _ & _ & _ & _ & Q2); exact Q2)
              ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & mb & Hms1 & HF1 & HAH1 & HTM1 & _ & Q2b & Hfr1).
  replace (zw A6A_COMPRESS_BLOCK) with ((waddr! AddrA.f_compress_block) : word) in Hms1 by (apply bv_eq; reflexivity).
  assert (HK1 : KRW R1).
  { destruct HK0 as (Q8 & Q9 & Q18 & Q22 & Q23 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr1 by reflexivity; assumption. }
  destruct (ibgA ((waddr! (AddrA.f__tr_flush_block + 0xe4c)) : word) (addr! (AddrA.f__tr_flush_block + 0xe54)) R1 m1 mb _
              ltac:(right; left; split; reflexivity) HF1 HK1 Hbufp) as (R2 & Hms2 & HK2 & B10 & B1 & Hfr2).
  destruct (call_ibA R2 m1 mb _ ((waddr! (AddrA.f__tr_flush_block + 0xe54)) : word) HF1 HAH1
              ltac:(apply ret_ok_even; reflexivity) B10 ltac:(rewrite B1; apply bv_eq; reflexivity)
              ltac:(destruct HK2 as (_ & _ & _ & _ & _ & Q2); exact Q2))
    as (R3 & mc & Hms3 & HF3 & HAH3 & HTM3 & _ & Hfr3).
  replace (zw A6A_INIT_BLOCK) with ((waddr! AddrA.f_init_block) : word) in Hms3 by (apply bv_eq; reflexivity).
  assert (HK3 : KRW R3).
  { destruct HK2 as (Q8 & Q9 & Q18 & Q22 & Q23 & Q2). unfold TfA_16.KRW.
    repeat split; rewrite Hfr3 by reflexivity; assumption. }
  destruct (ltA ((waddr! (AddrA.f__tr_flush_block + 0xe54)) : word) R3 m1 mc _ ltac:(right; left; reflexivity) HF3 HK3
              Hbufp) as (R4 & Hms4 & HK4 & Hfr4).
  exists R4, mc. split.
  { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split; [exact HF3|]. split; [exact HAH3|]. split; [exact (HTM3 _ (HTM1 _ HTM0))|]. split; [exact HK4|].
  intros r Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. frw Hfr0 Hr. reflexivity.
Qed.

End Walk.
End Asm.
End FXG.
