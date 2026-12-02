From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout TreeMem BitsLib BuildTreeLib TreesRod BitsModel BitsModel2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel
  CompressModel TreesTab RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefSendTree4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrInitApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrStoredApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_26. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_1w. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_10. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_14. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_15. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_17. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_18. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_19. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_21. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_22. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_23. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TfA_24.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TrStored6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_5.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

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
Local Abbreviation SP := (sp - 128).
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

Local Abbreviation dt_phaseA := (TfA_7.dt_phaseA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation gA := (TfA_16.gA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation s1phaseA := (TfA_10.s1phaseA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH).
Local Abbreviation s2phaseA := (TfA_13.s2phaseA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH).
Local Abbreviation blprobesA := (TfA_14.blprobesA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation sz1A := (TfA_15.sz1A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation sz2A := (TfA_15.sz2A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation lowA := (TfA_15.lowA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation wdA := (TfA_17.wdA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation epiA := (TfA_17.epiA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation fiw_ahA := (TfA_23.fiw_ahA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH).
Local Abbreviation fiw_tmA := (TfA_23.fiw_tmA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation stored_armA :=
  (TfA_23.stored_armA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAM HAC HIB HTSB).
Local Abbreviation static_armA :=
  (TfA_23.static_armA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAM HCB HIB).
Local Abbreviation dyn_armA :=
  (TfA_24.dyn_armA AHEAPa CI HFH F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB st HH HAM HCB HST HIB).
Local Abbreviation MIDCLOB := TfA_23.MIDCLOB.
Local Abbreviation SAVt := (TfA_3.SAVt sp).
Local Abbreviation ZR := (TfA_15.ZR S sp bufp len last).

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

Lemma match_someA {A} : forall (o : option Z) off (x y : A), o = Some off -> match o with Some _ => x | None => y end = x.
Proof using . intros o off x y ->. reflexivity. Qed.
Lemma match_noneA {A} : forall (o : option Z) (x y : A), o = None -> match o with Some _ => x | None => y end = y.
Proof using . intros o x y ->. reflexivity. Qed.

Lemma bufp_factsA :
  0 <= bufp < 2 ^ 64 /\ (bufp = 0 \/ 0 < bufp < 2 ^ 64)
  /\ ((buf = None /\ negb (bufp =? 0) = false) \/ (exists off, buf = Some off /\ negb (bufp =? 0) = true)).
Proof using HH.
  pose proof (tfa_src HH) as Hsrc. unfold fb_src6a in Hsrc.
  destruct buf as [off|].
  - destruct Hsrc as (_ & Hb & _). split; [lia|]. split; [lia|]. right. exists off. split; [reflexivity|].
    destruct (Z.eqb_spec bufp 0); [lia | reflexivity].
  - rewrite Hsrc. split; [lia|]. split; [lia|]. left. split; reflexivity.
Qed.

Lemma OLB0_rangeA : forall X6, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB0 X6 < 2 ^ 61.
Proof using . intros X6. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB0. destruct (_ || _); [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.SLB_range | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB_range]. Qed.

Lemma dyn_res_eqA : forall X mb,
  dyn_res last X mb =
   (let s := send_bits X (Z.shiftl DYN_TREES 1 + last) 3 in
    let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
    compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)).
Proof using .
  intros X mb. unfold dyn_res, send_all_trees. cbv zeta.
  rewrite !sb_lmc, !sb_dmc.
  replace (ds_l_max_code X + 1 - 1) with (ds_l_max_code X) by lia.
  replace (ds_d_max_code X + 1 - 1) with (ds_d_max_code X) by lia.
  reflexivity.
Qed.

(* the saved registers' cells cross the re-basing of the base memory: the dynamic arm's two slots are SP + 8 and
   SP + 16, the saves stand at SP + 24 and up *)
Lemma savt_rebaseA : forall (m1 m1' : word -> option byte) (regs0 : bvmap 5 word),
  SAVt m1 regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP + 8, 16)] m1 m1' -> SAVt m1' regs0.
Proof using HH.
  intros m1 m1' regs0 (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13) HA.
  pose proof (TfA_1.tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (SH1 & SH2).
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH1.
  assert (K : forall a v, cell s6a_segs m1 a 8 v -> SP + 24 <= a -> a + 8 <= sp -> cell s6a_segs m1' a 8 v).
  { intros a v Hc Ha1 Ha2.
    apply (cell_agree_out s6a_segs _ m1 m1' _ 8 v HA); [| lia | cbn; lia | exact Hc].
    intros x Hx Hin. cbn [in_franges] in Hin. cbn in Hx. lia. }
  unfold TfA_3.SAVt. repeat split; (eapply K; [eassumption | lia | lia]).
Qed.

(* the arm after the block sizes: the stored, the static or the dynamic one, by sto and sta *)
Lemma armsA : forall R5 m1 m4 X6 mb v,
  FI m1 m4 X6 -> AH m4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m4 TM 4 v -> ZR R5 mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.SLB X6) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB0 X6) ->
  0 <= bufp < 2 ^ 64 -> 3 <= mb <= 18 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL X6 ->
  let sto := (len + 4 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB0 X6) && match buf with Some _ => true | None => false end in
  let sta := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.SLB X6 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB0 X6 in
  (sto = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R5 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5940) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R5 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X6)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R5 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5940) / 2 ^ 3 + 2147450880)) ->
  (if sto then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk11.sto_ok PBL ds X6 buf len last else if sta then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk11.stat_ok PBL X6 last else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk9.dyn_ok PBL last X6 mb) ->
  256 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X6 ->
  (forall i, 0 <= i < 286 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc X6) i < 2 ^ 15) ->
  (forall i, 0 <= i < 30 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_fc X6) i < 2 ^ 15) ->
  (forall c, 0 <= c < 19 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X6) c < 2 ^ 15) ->
  let X7 := if sto then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block X6 buf len last
            else if sta
            then (let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X6 (Z.shiftl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.STATIC_TREES 1 + last) 3 in
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.compress_block s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.static_ltree_fc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.static_ltree_dl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.static_dtree_fc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.static_dtree_dl)
            else (let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X6 (Z.shiftl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.DYN_TREES 1 + last) 3 in
                  let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_all_trees s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code s + 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_d_max_code s + 1) (mb + 1) in
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.compress_block s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_dl s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_fc s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_dl s)) in
  exists R m1' m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TfA_15.SZPCA sto sta) m4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R LPC m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FI m1' m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.init_block X7) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP + 8, 16)] m1 m1' /\ AH m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' TM 4 v /\ KRW R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r MIDCLOB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R5 r).
Proof using HAC HAM HCB HFH HH HIB HST HTSB.
  intros R5 m1 m4 X6 mb v HF HAH HTM (HK & V15 & V11 & V12) Hbufp Hmb HBI. cbv zeta. intros HQ HDEC U256 Ulfc Udfc Ubfc.
  destruct (Sumbool.sumbool_of_bool ((len + 4 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB0 X6) && match buf with Some _ => true | None => false end))
    as [Hsto|Hsto]; rewrite Hsto in HQ, HDEC |- *; unfold TfA_15.SZPCA; cbv iota beta in HDEC |- *.
  - destruct HDEC as (_ & Hroom & EW).
    assert (Hb : buf <> None) by (intros En; rewrite (match_noneA buf true false En), Bool.andb_false_r in Hsto; discriminate Hsto).
    destruct (stored_armA R5 m1 m4 X6 v HF HAH HTM HK Hbufp HBI Hroom EW (fun _ => Hb))
      as (R6 & m6 & Hms6 & HF6 & HAH6 & HTM6 & HK6 & Hfr6).
    exists R6, m1, m6. split; [exact Hms6|]. split; [exact HF6|]. split; [apply agree_out_refl|].
    split; [exact HAH6|]. split; [exact HTM6|]. split; [exact HK6 | exact Hfr6].
  - destruct (HQ eq_refl) as (Q10 & Q7 & Q16).
    destruct (Sumbool.sumbool_of_bool (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.SLB X6 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB0 X6)) as [Hsta|Hsta]; rewrite Hsta in HDEC |- *;
      cbv iota beta in HDEC |- *.
    + destruct (static_armA R5 m1 m4 X6 v HF HAH HTM HK Q10 Q7 Q16 Hbufp HDEC)
        as (R6 & m6 & Hms6 & HF6 & HAH6 & HTM6 & HK6 & Hfr6).
      exists R6, m1, m6. split; [exact Hms6|]. split; [exact HF6|]. split; [apply agree_out_refl|].
      split; [exact HAH6|]. split; [exact HTM6|]. split; [exact HK6 | exact Hfr6].
    + destruct (dyn_armA R5 m1 m4 X6 mb v HF HAH HTM HK Q10 Q7 Q16 V15 Hbufp Hmb U256 HDEC Ulfc Udfc Ubfc)
        as (R6 & m1' & m6 & Hms6 & HF6 & HA6 & HAH6 & HTM6 & HK6 & Hfr6).
      exists R6, m1', m6. split; [exact Hms6|].
      split; [|split; [exact HA6|]; split; [exact HAH6|]; split; [exact HTM6|]; split; [exact HK6 | exact Hfr6]].
      rewrite (dyn_res_eqA X6 mb) in HF6. cbv zeta in HF6. exact HF6.
Qed.

(* level > 0: +0x98 to the test of last *)
Lemma hi_runA : forall R0 m1 v0 (X0 X1 X2 X3 X4 X5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (mb : Z) (X6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state),
  X0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_3.dt_st ds ->
  X1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.build_tree X0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL -> X2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.build_tree X1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TD -> X3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.scan_tree X2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X2) ->
  X4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.scan_tree X3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_d_max_code X3) -> X5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.build_tree X4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TB -> mb = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.build_bl_tree_loop 17 X5 18 ->
  X6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_opt_len X5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_opt_len X5 + 3 * (mb + 1) + 5 + 5 + 4)) ->
  FI m1 m1 ds -> AH m1 -> KR R0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 TM 4 v0 -> v0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_data_type (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) ->
  - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_data_type (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) < 2 ^ 31 ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_data_type (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) = 2 -> forall k, 0 <= k < 573 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc ds) k < 65536) ->
  let opt_lenb := Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_opt_len X6 + 3 + 7)) 3 in
  let static_lenb := Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_static_len X6 + 3 + 7)) 3 in
  let opt_lenb0 := if (static_lenb <=? opt_lenb) || (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strategy X6 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_FIXED) then static_lenb else opt_lenb in
  let sto := (len + 4 <=? opt_lenb0) && match buf with Some _ => true | None => false end in
  let sta := static_lenb =? opt_lenb0 in
  let X7 := if sto then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block X6 buf len last
            else if sta
            then (let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X6 (Z.shiftl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.STATIC_TREES 1 + last) 3 in
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.compress_block s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.static_ltree_fc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.static_ltree_dl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.static_dtree_fc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.static_dtree_dl)
            else (let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X6 (Z.shiftl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.DYN_TREES 1 + last) 3 in
                  let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_all_trees s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code s + 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_d_max_code s + 1) (mb + 1) in
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.compress_block s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_dl s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_fc s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_dl s)) in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.bt_safe X0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.bt_safe X1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TD ->
  (0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X2 + 1 < 573) -> (forall i, 0 <= i <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X2 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len X2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL i <= 15) ->
  (forall i, 0 <= i < 573 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_dl X2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TL) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X2) i < 65536) ->
  (0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_d_max_code X3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_d_max_code X3 + 1 < 61) -> (forall i, 0 <= i <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_d_max_code X3 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.Len X3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TD i <= 15) ->
  (forall i, 0 <= i < 61 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_dl X3 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TD) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X3) i < 65536) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GenBitlenModel.bt_safe X4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TB ->
  (forall k, 0 <= k < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_dl X5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.TB) k < 65536) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_opt_len X5 < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_static_len X5 < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strategy X5 <= 4 ->
  (if sto then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk11.sto_ok PBL ds X6 buf len last else if sta then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk11.stat_ok PBL X6 last else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk9.dyn_ok PBL last X6 mb) ->
  256 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X6 -> 3 <= mb ->
  (forall i, 0 <= i < 286 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_ltree_fc X6) i < 2 ^ 15) ->
  (forall i, 0 <= i < 30 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_dyn_dtree_fc X6) i < 2 ^ 15) ->
  (forall c, 0 <= c < 19 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_fc X6) c < 2 ^ 15) ->
  exists R m1' m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x98)) : word) m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R LPC m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FI m1' m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.init_block X7) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(SP + 8, 16)] m1 m1' /\ AH m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' TM 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_data_type (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X0)) /\ KRW R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r MIDCLOB = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 r).
Proof using HAC HAM HBT HCB HFH HFR HH HIB HSM HST HTSB.
  intros R0 m1 v0 X0 X1 X2 X3 X4 X5 mb X6 E0 E1 E2 E3 E4 E5 Emb E6 HF1 HAH1 HK0 P4 Cdt0 Ev0 Hdt HLF. cbv zeta.
  intros BT1 BT2 Hmcl L1 L2 L3 Hmcd M1 M2 M3 BT3 HBD HOL HSL HSTR HDEC U256 Umb Ulfc Udfc Ubfc.
  subst v0. pose proof bufp_factsA as (Hbufp & Hbz & Hbcase).
  (* detect_data_type, strm->data_type *)
  destruct (dt_phaseA R0 m1 m1 ds HF1 HK0 Hbufp Cdt0 Hdt HLF) as (R1 & mA & Hms1 & HFA & CdtA & HAgT & HGA & HK1 & Hfr1).
  rewrite <- E0 in HFA, CdtA.
  assert (HAHA : AH mA).
  { apply (BtA_26.heap_keep AHEAPa CI HFH L RNG st LB m1 mA _ HAH1 HAgT HGA).
    intros r [<-|[]]. exact (TfA_1.gc_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH CI _ ltac:(right; right; right; left; reflexivity)). }
  (* build_tree(s, l_desc) *)
  destruct (gA ((waddr! (AddrAU.f__tr_flush_block + 0x1fc)) : word) 857 (addr! (AddrAU.f__tr_flush_block + 0x208)) R1 m1 mA X0
              ltac:(left; repeat split; reflexivity) HFA HK1 Hbufp) as (R2 & Hms2 & HK2 & A10 & A11 & A1 & Hfr2).
  destruct HK2 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  destruct (call_btA R2 m1 mA X0 TL ((waddr! (AddrAU.f__tr_flush_block + 0x208)) : word) HFA HAHA BT1
              ltac:(apply ret_ok_even; reflexivity) A10 ltac:(rewrite A11; f_equal; cbn [dsc_off]; lia) K2
              ltac:(rewrite A1; apply bv_eq; reflexivity)
              ltac:(rewrite Hfr2 by reflexivity; rewrite Hfr1 by reflexivity; exact P4))
    as (R3 & mB & Hms3 & HFB & HAHB & HTMB & _ & Q2 & Hfr3).
  replace (zw A6A_BUILD_TREE) with ((waddr! AddrAU.f_build_tree) : word) in Hms3 by (apply bv_eq; reflexivity).
  rewrite <- E1 in HFB.
  assert (HK3 : KR R3) by (unfold TfA_3.KR; repeat split; rewrite Hfr3 by reflexivity; assumption).
  (* build_tree(s, d_desc) *)
  destruct (gA ((waddr! (AddrAU.f__tr_flush_block + 0x208)) : word) 881 (addr! (AddrAU.f__tr_flush_block + 0x214)) R3 m1 mB X1
              ltac:(right; left; repeat split; reflexivity) HFB HK3 Hbufp) as (R4 & Hms4 & HK4 & B10 & B11 & B1 & Hfr4).
  clear K8 K9 K20 K21 K23 K18 K24 K19 K2.
  destruct HK4 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  destruct (call_btA R4 m1 mB X1 TD ((waddr! (AddrAU.f__tr_flush_block + 0x214)) : word) HFB HAHB BT2
              ltac:(apply ret_ok_even; reflexivity) B10 ltac:(rewrite B11; f_equal; cbn [dsc_off]; lia) K2
              ltac:(rewrite B1; apply bv_eq; reflexivity)
              ltac:(rewrite Hfr4 by reflexivity; rewrite Hfr3 by reflexivity; rewrite Hfr2 by reflexivity;
                    rewrite Hfr1 by reflexivity; exact P4))
    as (R5 & mC & Hms5 & HFC & HAHC & HTMC & _ & Q2b & Hfr5).
  replace (zw A6A_BUILD_TREE) with ((waddr! AddrAU.f_build_tree) : word) in Hms5 by (apply bv_eq; reflexivity).
  rewrite <- E2 in HFC.
  assert (HK5 : KR R5) by (unfold TfA_3.KR; repeat split; rewrite Hfr5 by reflexivity; assumption).
  (* the two scan_tree calls *)
  destruct (s1phaseA R5 m1 mC X2 HFC HAHC HK5 Hbufp Hmcl L2 L1 L3) as (R6 & mD & Hms6 & HFD & HAHD & HTMD & HK6 & Hfr6).
  rewrite <- E3 in HFD.
  destruct (s2phaseA R6 m1 mD X3 HFD HAHD HK6 Hbufp Hmcd M2 M1 M3) as (R7 & mE & Hms7 & HFE & HAHE & HTME0 & HK7 & Hfr7).
  rewrite <- E4 in HFE.
  pose proof (HTME0 _ (HTMD _ (HTMC _ (HTMB _ CdtA)))) as HTME.
  (* build_tree(s, bl_desc) *)
  destruct (gA ((waddr! (AddrAU.f__tr_flush_block + 0x25c)) : word) 905 (addr! (AddrAU.f__tr_flush_block + 0x268)) R7 m1 mE X4
              ltac:(right; right; repeat split; reflexivity) HFE HK7 Hbufp) as (R8 & Hms8 & HK8 & C10 & C11 & C1 & Hfr8).
  clear K8 K9 K20 K21 K23 K18 K24 K19 K2.
  destruct HK8 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  destruct (call_btA R8 m1 mE X4 TB ((waddr! (AddrAU.f__tr_flush_block + 0x268)) : word) HFE HAHE BT3
              ltac:(apply ret_ok_even; reflexivity) C10 ltac:(rewrite C11; f_equal; cbn [dsc_off]; lia) K2
              ltac:(rewrite C1; apply bv_eq; reflexivity)
              ltac:(rewrite Hfr8 by reflexivity; rewrite Hfr7 by reflexivity; rewrite Hfr6 by reflexivity;
                    rewrite Hfr5 by reflexivity; rewrite Hfr4 by reflexivity; rewrite Hfr3 by reflexivity;
                    rewrite Hfr2 by reflexivity; rewrite Hfr1 by reflexivity; exact P4))
    as (R9 & mF & Hms9 & HFF & HAHF & HTMF & _ & Q2c & Hfr9).
  replace (zw A6A_BUILD_TREE) with ((waddr! AddrAU.f_build_tree) : word) in Hms9 by (apply bv_eq; reflexivity).
  rewrite <- E5 in HFF.
  assert (HK9 : KR R9) by (unfold TfA_3.KR; repeat split; rewrite Hfr9 by reflexivity; assumption).
  destruct (blprobesA R9 m1 mF X5 HFF HK9 Hbufp HBD) as (R10 & Hms10 & HK10 & Q15 & Hfr10).
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.mbv_eq X5), <- Emb in Q15.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.mbv_range X5) as Hmb. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.mbv_eq X5), <- Emb in Hmb.
  (* the block sizes, the arm *)
  destruct (sz1A R10 m1 mF X5 mb HFF HK10 Hbufp Q15 ltac:(lia) HOL HSL HSTR) as (R11 & mG & Hms11 & HFG & HZ11 & Hfr11).
  assert (EX6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.X6of X5 mb = X6) by (rewrite E6; reflexivity).
  rewrite EX6 in HFG, HZ11.
  pose proof (fiw_ahA _ _ _ _ HFG HAHF) as HAHG. pose proof (fiw_tmA _ _ _ _ _ HFG (HTMF _ HTME)) as HTMG.
  apply fiw_fi in HFG.
  assert (HBI6 : BINV PBL X6).
  { clear - HDEC. revert HDEC.
    lazymatch goal with |- (if ?b then _ else _) -> _ => destruct b end; [intros H; exact (proj1 H)|].
    lazymatch goal with |- (if ?b then _ else _) -> _ => destruct b end; intros H; [exact (proj1 H) | exact (proj1 (proj1 H))]. }
  assert (Hbv6 : 0 <= ds_bi_valid X6 <= 16) by (destruct HBI6 as (Hbv & _); exact Hbv).
  destruct (sz2A R11 m1 mG X6 mb _ _ HFG HZ11 Hbufp ltac:(lia) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.SLB_range X6) (OLB0_rangeA X6) Hbv6)
    as (R12 & Hms12 & HZ12 & HQ12 & Hfr12).
  assert (Ebuf : negb (bufp =? 0) = match buf with Some _ => true | None => false end).
  { destruct Hbcase as [[Eb En]|(off & Eb & En)]; rewrite En; symmetry;
      [exact (match_noneA buf true false Eb) | exact (match_someA buf off true false Eb)]. }
  rewrite Ebuf in Hms12, HQ12. clear Ebuf.
  destruct (armsA R12 m1 mG X6 mb _ HFG HAHG HTMG HZ12 Hbufp ltac:(lia) HBI6 HQ12 HDEC U256 Ulfc Udfc Ubfc)
    as (R13 & m1' & m13 & Hms13 & HF13 & HA13 & HAH13 & HTM13 & HK13 & Hfr13).
  exists R13, m1', m13. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
    eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
    eapply mstepsF_trans; [exact Hms7|]. eapply mstepsF_trans; [exact Hms8|]. eapply mstepsF_trans; [exact Hms9|].
    eapply mstepsF_trans; [exact Hms10|]. eapply mstepsF_trans; [exact Hms11|].
    eapply mstepsF_trans; [exact Hms12 | exact Hms13]. }
  split; [exact HF13|]. split; [exact HA13|]. split; [exact HAH13|]. split; [exact HTM13|]. split; [exact HK13|].
  intros r Hr. frw Hfr13 Hr. frw Hfr12 Hr. frw Hfr11 Hr. frw Hfr10 Hr. frw Hfr9 Hr. frw Hfr8 Hr. frw Hfr7 Hr.
  frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. reflexivity.
Qed.

(* level <= 0: +0x154 to the test of last (the stored and the static arm store nothing into the frame: the base
   memory stays m1) *)
Lemma lo_runA : forall R0 m1 v0,
  FI m1 m1 ds -> AH m1 -> cell s6a_segs m1 TM 4 v0 -> KR R0 ->
  match buf with Some _ => sto_ok PBL ds ds buf len last | None => stat_ok PBL ds last end ->
  exists R m',
    mstepsF s6a_segs RNG (mkst R0 ((waddr! (AddrAU.f__tr_flush_block + 0x154)) : word) m1 s6a_rom) (mkst R LPC m' s6a_rom)
    /\ FI m1 m' (init_block (match buf with
                             | Some _ => tr_stored_block ds buf len last
                             | None => compress_block (send_bits ds (Z.shiftl STATIC_TREES 1 + last) 3)
                                         static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
                             end))
    /\ AH m' /\ cell s6a_segs m' TM 4 v0 /\ KRW R
    /\ (forall r : reg, reg_in r MIDCLOB = false -> getr R r = getr R0 r).
Proof using HAC HAM HCB HFH HH HIB HTSB.
  intros R0 m1 v0 HF1 HAH1 HTM1 HK0 HDEC.
  pose proof bufp_factsA as (Hbufp & Hbz & Hbcase). pose proof (tfa_len HH) as Hln.
  destruct (lowA R0 m1 m1 ds HF1 HK0 Hbufp) as (R1 & Hms1 & HZ1 & Hfr1).
  assert (Hbv : 0 <= ds_bi_valid ds <= 16) by (pose proof (tfa_binv HH) as (A & _); exact A).
  destruct (sz2A R1 m1 m1 ds 0 (len + 5) (len + 5) HF1 HZ1 Hbufp ltac:(lia) ltac:(lia) ltac:(lia) Hbv)
    as (R2 & Hms2 & HZ2 & HQ2 & Hfr2).
  replace (len + 4 <=? len + 5) with true in Hms2, HQ2 by (symmetry; apply Z.leb_le; lia).
  rewrite Z.eqb_refl in Hms2. cbn [andb] in Hms2, HQ2. unfold TfA_15.SZPCA in Hms2.
  pose proof HZ2 as (HK2 & V15 & V11 & V12).
  destruct Hbcase as [[Eb En]|(off & Eb & En)]; rewrite En in Hms2, HQ2; cbv iota beta in Hms2;
    [rewrite (match_noneA buf _ _ Eb) in HDEC; rewrite (match_noneA buf _ _ Eb)
    |rewrite (match_someA buf off _ _ Eb) in HDEC; rewrite (match_someA buf off _ _ Eb)].
  - destruct (HQ2 eq_refl) as (Q10 & Q7 & Q16).
    destruct (static_armA R2 m1 m1 ds v0 HF1 HAH1 HTM1 HK2 Q10 Q7 Q16 Hbufp HDEC)
      as (R6 & m6 & Hms6 & HF6 & HAH6 & HTM6 & HK6 & Hfr6).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms6]|].
    split; [exact HF6|]. split; [exact HAH6|]. split; [exact HTM6|]. split; [exact HK6|].
    intros r Hr. frw Hfr6 Hr. frw Hfr2 Hr. frw Hfr1 Hr. reflexivity.
  - destruct HDEC as (HBI & Hroom & EW).
    destruct (stored_armA R2 m1 m1 ds v0 HF1 HAH1 HTM1 HK2 Hbufp HBI Hroom EW
                ltac:(intros _; rewrite Eb; discriminate))
      as (R6 & m6 & Hms6 & HF6 & HAH6 & HTM6 & HK6 & Hfr6).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms6]|].
    split; [exact HF6|]. split; [exact HAH6|]. split; [exact HTM6|]. split; [exact HK6|].
    intros r Hr. frw Hfr6 Hr. frw Hfr2 Hr. frw Hfr1 Hr. reflexivity.
Qed.

(* the tail: bi_windup when last, the epilogue *)
Lemma tail_runA : forall regs (regs0 : bvmap 5 word) m1 m X7 v,
  FI m1 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.init_block X7) -> AH m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m TM 4 v -> SAVt m1 regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1 = ra -> KRW regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefFlushBlk11.tail_ok PBL X7 last ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs LPC m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FI m1 m' (let X8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.init_block X7 in if negb (last =? 0) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.bi_windup X8 else X8)
    /\ AH m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' TM 4 v
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ra /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TfA_17.RST R regs0
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25;
                                  26; 27; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HFH HH.
  intros regs regs0 m1 m X7 v HF HAH HTM HSV P1 HK (HBI & Hroom). cbv zeta. unfold TfA_16.LPC.
  pose proof (tfa_len HH) as Hlen. pose proof bufp_factsA as (Hbufp & _).
  pose proof (TfA_3.SAVt_fi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH m1 m _ regs0 HF HSV) as HSVm.
  destruct (Z.eqb_spec last 0) as [El|El]; cbn [negb].
  - destruct HK as (K8 & K9 & K2).
    destruct (epiA regs regs0 m1 m _ HF HSVm P1 K2 Hbufp) as (R & Hms & Q1 & Q2 & HRS & Hfr).
    exists R, m. split; [exact Hms|]. split; [exact HF|]. split; [exact HAH|]. split; [exact HTM|].
    split; [exact Q1|]. split; [exact Q2|]. split; [exact HRS|].
    intros r Hr. apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - (* on the both image bi_windup's stretch runs to the function's own return: TfA_17.wdA ends at ra *)
    destruct (wdA regs regs0 m1 m _ HF HSVm P1 HK Hbufp HBI (Hroom El))
      as (R & m2 & Hms & HFW & Q1 & Q2 & HRS & Hfr).
    pose proof (fiw_ahA _ _ _ _ HFW HAH) as HAH2. pose proof (fiw_tmA _ _ _ _ _ HFW HTM) as HTM2.
    apply fiw_fi in HFW.
    exists R, m2. split; [exact Hms|]. split; [exact HFW|].
    split; [exact HAH2|]. split; [exact HTM2|]. split; [exact Q1|]. split; [exact Q2|]. split; [exact HRS | exact Hfr].
Qed.

End Walk.
End Asm.
End FXG.
