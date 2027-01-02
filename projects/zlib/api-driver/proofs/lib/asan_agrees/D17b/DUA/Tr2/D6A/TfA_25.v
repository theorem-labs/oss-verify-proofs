(*                     (                    ): r2 port of         D17b/D6A/TfA_25.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 25: the level > 0 run from +0x84 to
   the test of last (detect_data_type, the three build_tree calls, both inline scan_trees, the bl_order       , the
   block sizes, the arm), the level <= 0 run from +0x440, and the tail (bi_windup when last, the epilogue): D6U/TFB6u_8's
   hi_run / lo_run / tail_run over the ASan blocks, with the heap predicate and strm->data_type's cell carried. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA BtA_26 TfA_1w TfA_2 TfA_3 TfA_7 TfA_10 TfA_13 TfA_14 TfA_15 TfA_16 TfA_17 TfA_18 TfA_19 TfA_20 TfA_21 TfA_22 TfA_23 TfA_24.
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

Local Abbreviation dt_phaseA := (TfA_7.dt_phaseA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation gA := (TfA_16.gA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation s1phaseA := (TfA_10.s1phaseA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation s2phaseA := (TfA_13.s2phaseA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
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
Proof. intros o off x y ->. reflexivity. Qed.
Lemma match_noneA {A} : forall (o : option Z) (x y : A), o = None -> match o with Some _ => x | None => y end = y.
Proof. intros o x y ->. reflexivity. Qed.

Lemma bufp_factsA :
  0 <= bufp < 2 ^ 64 /\ (bufp = 0 \/ 0 < bufp < 2 ^ 64)
  /\ ((buf = None /\ negb (bufp =? 0) = false) \/ (exists off, buf = Some off /\ negb (bufp =? 0) = true)).
Proof.
  pose proof (tfa_src HH) as Hsrc. unfold fb_src6a in Hsrc.
  destruct buf as [off|].
  - destruct Hsrc as (_ & Hb & _). split; [lia|]. split; [lia|]. right. exists off. split; [reflexivity|].
    destruct (Z.eqb_spec bufp 0); [lia | reflexivity].
  - rewrite Hsrc. split; [lia|]. split; [lia|]. left. split; reflexivity.
Qed.

Lemma OLB0_rangeA : forall X6, 0 <= TFB6u_5.OLB0 X6 < 2 ^ 61.
Proof. intros X6. unfold TFB6u_5.OLB0. destruct (_ || _); [apply TFB6u_5.SLB_range | apply TFB6u_5.OLB_range]. Qed.

(* the dynamic arm's state in tr_flush_block's own words (D6U/TFB6u_8.dyn_res_eq) *)
Lemma dyn_res_eqA : forall X mb,
  dyn_res last X mb =
   (let s := send_bits X (Z.shiftl DYN_TREES 1 + last) 3 in
    let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
    compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)).
Proof.
  intros X mb. unfold dyn_res, send_all_trees. cbv zeta.
  rewrite !sb_lmc, !sb_dmc.
  replace (ds_l_max_code X + 1 - 1) with (ds_l_max_code X) by lia.
  replace (ds_d_max_code X + 1 - 1) with (ds_d_max_code X) by lia.
  reflexivity.
Qed.

(* the arm after the block sizes: the stored, the static or the dynamic one, by sto and sta *)
Lemma armsA : forall R5 m1 m4 X6 mb v,
  FI m1 m4 X6 -> AH m4 -> cell s6a_segs m4 TM 4 v -> ZR R5 mb (TFB6u_5.SLB X6) (TFB6u_5.OLB0 X6) ->
  getr R5 22 = zw (S + 5940) -> 0 <= bufp < 2 ^ 64 -> 3 <= mb <= 18 -> BINV PBL X6 ->
  let sto := (len + 4 <=? TFB6u_5.OLB0 X6) && match buf with Some _ => true | None => false end in
  let sta := TFB6u_5.SLB X6 =? TFB6u_5.OLB0 X6 in
  (sto = false -> getr R5 13 = zw (ds_bi_valid X6) /\ getr R5 16 = zw ((S + 5940) / 2 ^ 3 + 2147450880)) ->
  (if sto then sto_ok PBL ds X6 buf len last else if sta then stat_ok PBL X6 last else dyn_ok PBL last X6 mb) ->
  256 <= ds_l_max_code X6 ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X6) i < 2 ^ 15) ->
  (forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X6) i < 2 ^ 15) ->
  (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc X6) c < 2 ^ 15) ->
  let X7 := if sto then tr_stored_block X6 buf len last
            else if sta
            then (let s := send_bits X6 (Z.shiftl STATIC_TREES 1 + last) 3 in
                  compress_block s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl)
            else (let s := send_bits X6 (Z.shiftl DYN_TREES 1 + last) 3 in
                  let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
                  compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)) in
  exists R m',
    mstepsF s6a_segs RNG (mkst R5 (TfA_15.SZPCA sto sta) m4 s6a_rom) (mkst R LPC m' s6a_rom)
    /\ FI m1 m' (init_block X7) /\ AH m' /\ cell s6a_segs m' TM 4 v /\ KRW R
    /\ (forall r : reg, reg_in r MIDCLOB = false -> getr R r = getr R5 r).
Proof.
  intros R5 m1 m4 X6 mb v HF HAH HTM (HK & V15 & V11 & V12) P22 Hbufp Hmb HBI. cbv zeta. intros HQ HDEC U256 Ulfc Udfc Ubfc.
  destruct (Sumbool.sumbool_of_bool ((len + 4 <=? TFB6u_5.OLB0 X6) && match buf with Some _ => true | None => false end))
    as [Hsto|Hsto]; rewrite Hsto in HQ, HDEC |- *; unfold TfA_15.SZPCA; cbv iota beta in HDEC |- *.
  - destruct HDEC as (_ & Hroom & EW).
    assert (Hb : buf <> None) by (intros En; rewrite (match_noneA buf true false En), Bool.andb_false_r in Hsto; discriminate Hsto).
    exact (stored_armA R5 m1 m4 X6 v HF HAH HTM HK P22 Hbufp HBI Hroom EW (fun _ => Hb)).
  - destruct (HQ eq_refl) as (Q13 & Q16).
    destruct (Sumbool.sumbool_of_bool (TFB6u_5.SLB X6 =? TFB6u_5.OLB0 X6)) as [Hsta|Hsta]; rewrite Hsta in HDEC |- *;
      cbv iota beta in HDEC |- *.
    + exact (static_armA R5 m1 m4 X6 v HF HAH HTM HK P22 Q13 Q16 Hbufp HDEC).
    + destruct (dyn_armA R5 m1 m4 X6 mb v HF HAH HTM HK P22 Q13 Q16 V15 Hbufp Hmb U256 HDEC Ulfc Udfc Ubfc)
        as (R6 & m6 & Hms6 & HF6 & HAH6 & HTM6 & HK6 & Hfr6).
      exists R6, m6. split; [exact Hms6|]. split; [|split; [exact HAH6|]; split; [exact HTM6|]; split; [exact HK6 | exact Hfr6]].
      rewrite (dyn_res_eqA X6 mb) in HF6. cbv zeta in HF6. exact HF6.
Qed.

(* level > 0: +0x84 to the test of last *)
Lemma hi_runA : forall R0 m1 v0 (X0 X1 X2 X3 X4 X5 : deflate_state) (mb : Z) (X6 : deflate_state),
  X0 = TFB6u_3.dt_st ds ->
  X1 = build_tree X0 TL -> X2 = build_tree X1 TD -> X3 = scan_tree X2 TL (ds_l_max_code X2) ->
  X4 = scan_tree X3 TD (ds_d_max_code X3) -> X5 = build_tree X4 TB -> mb = build_bl_tree_loop 17 X5 18 ->
  X6 = set_opt_len X5 (wrap64 (ds_opt_len X5 + 3 * (mb + 1) + 5 + 5 + 4)) ->
  FI m1 m1 ds -> AH m1 -> KR R0 -> getr R0 4 = zw RATP_A ->
  cell s6a_segs m1 TM 4 v0 -> v0 = cs_data_type (ds_strm ds) ->
  - 2 ^ 31 <= cs_data_type (ds_strm ds) < 2 ^ 31 ->
  (cs_data_type (ds_strm ds) = 2 -> forall k, 0 <= k < 573 -> 0 <= arr_get (ds_dyn_ltree_fc ds) k < 65536) ->
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3 in
  let static_lenb := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3 in
  let opt_lenb0 := if (static_lenb <=? opt_lenb) || (ds_strategy X6 =? Z_FIXED) then static_lenb else opt_lenb in
  let sto := (len + 4 <=? opt_lenb0) && match buf with Some _ => true | None => false end in
  let sta := static_lenb =? opt_lenb0 in
  let X7 := if sto then tr_stored_block X6 buf len last
            else if sta
            then (let s := send_bits X6 (Z.shiftl STATIC_TREES 1 + last) 3 in
                  compress_block s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl)
            else (let s := send_bits X6 (Z.shiftl DYN_TREES 1 + last) 3 in
                  let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
                  compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)) in
  bt_safe X0 TL -> bt_safe X1 TD ->
  (0 <= ds_l_max_code X2 /\ ds_l_max_code X2 + 1 < 573) -> (forall i, 0 <= i <= ds_l_max_code X2 -> 0 <= Len X2 TL i <= 15) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536) ->
  (0 <= ds_d_max_code X3 /\ ds_d_max_code X3 + 1 < 61) -> (forall i, 0 <= i <= ds_d_max_code X3 -> 0 <= Len X3 TD i <= 15) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536) ->
  bt_safe X4 TB ->
  (forall k, 0 <= k < 39 -> 0 <= arr_get (tree_dl X5 TB) k < 65536) ->
  0 <= ds_opt_len X5 < 2 ^ 64 -> 0 <= ds_static_len X5 < 2 ^ 64 -> 0 <= ds_strategy X5 <= 4 ->
  (if sto then sto_ok PBL ds X6 buf len last else if sta then stat_ok PBL X6 last else dyn_ok PBL last X6 mb) ->
  256 <= ds_l_max_code X6 -> 3 <= mb ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X6) i < 2 ^ 15) ->
  (forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X6) i < 2 ^ 15) ->
  (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc X6) c < 2 ^ 15) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst R0 ((waddr! (AddrA.f__tr_flush_block + 0x84)) : word) m1 s6a_rom) (mkst R LPC m' s6a_rom)
    /\ FI m1 m' (init_block X7) /\ AH m' /\ cell s6a_segs m' TM 4 (cs_data_type (ds_strm X0)) /\ KRW R
    /\ (forall r : reg, reg_in r MIDCLOB = false -> getr R r = getr R0 r).
Proof.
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
  destruct (gA ((waddr! (AddrA.f__tr_flush_block + 0x3ac)) : word) 857 (addr! (AddrA.f__tr_flush_block + 0x3b8)) R1 m1 mA X0
              ltac:(left; repeat split; reflexivity) HFA HK1 Hbufp) as (R2 & Hms2 & HK2 & A10 & A11 & A1 & Hfr2).
  destruct HK2 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  destruct (call_btA R2 m1 mA X0 TL ((waddr! (AddrA.f__tr_flush_block + 0x3b8)) : word) HFA HAHA BT1
              ltac:(apply ret_ok_even; reflexivity) A10 ltac:(rewrite A11; f_equal; cbn [dsc_off]; lia) K2
              ltac:(rewrite A1; apply bv_eq; reflexivity)
              ltac:(rewrite Hfr2 by reflexivity; rewrite Hfr1 by reflexivity; exact P4))
    as (R3 & mB & Hms3 & HFB & HAHB & HTMB & _ & Q2 & Hfr3).
  replace (zw A6A_BUILD_TREE) with ((waddr! AddrA.f_build_tree) : word) in Hms3 by (apply bv_eq; reflexivity).
  rewrite <- E1 in HFB.
  assert (HK3 : KR R3) by (unfold TfA_3.KR; repeat split; rewrite Hfr3 by reflexivity; assumption).
  (* build_tree(s, d_desc) *)
  destruct (gA ((waddr! (AddrA.f__tr_flush_block + 0x3b8)) : word) 881 (addr! (AddrA.f__tr_flush_block + 0x3c4)) R3 m1 mB X1
              ltac:(right; left; repeat split; reflexivity) HFB HK3 Hbufp) as (R4 & Hms4 & HK4 & B10 & B11 & B1 & Hfr4).
  clear K8 K9 K20 K21 K23 K18 K24 K19 K2.
  destruct HK4 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  destruct (call_btA R4 m1 mB X1 TD ((waddr! (AddrA.f__tr_flush_block + 0x3c4)) : word) HFB HAHB BT2
              ltac:(apply ret_ok_even; reflexivity) B10 ltac:(rewrite B11; f_equal; cbn [dsc_off]; lia) K2
              ltac:(rewrite B1; apply bv_eq; reflexivity)
              ltac:(rewrite Hfr4 by reflexivity; rewrite Hfr3 by reflexivity; rewrite Hfr2 by reflexivity;
                    rewrite Hfr1 by reflexivity; exact P4))
    as (R5 & mC & Hms5 & HFC & HAHC & HTMC & _ & Q2b & Hfr5).
  replace (zw A6A_BUILD_TREE) with ((waddr! AddrA.f_build_tree) : word) in Hms5 by (apply bv_eq; reflexivity).
  rewrite <- E2 in HFC.
  assert (HK5 : KR R5) by (unfold TfA_3.KR; repeat split; rewrite Hfr5 by reflexivity; assumption).
  (* the two inline scan_trees *)
  destruct (s1phaseA R5 m1 mC X2 HFC HK5 Hbufp Hmcl L2 L1 L3) as (R6 & mD & Hms6 & HFD & HSK6 & Hfr6).
  rewrite <- E3 in HFD.
  destruct (s2phaseA R6 m1 mD X3 (fiw_fi _ _ _ _ HFD) HSK6 Hbufp Hmcd M2 M1 M3) as (R7 & mE & Hms7 & HFE & HSK7 & Hfr7).
  rewrite <- E4 in HFE.
  pose proof (fiw_ahA _ _ _ _ HFE (fiw_ahA _ _ _ _ HFD HAHC)) as HAHE.
  pose proof (fiw_tmA _ _ _ _ _ HFE (fiw_tmA _ _ _ _ _ HFD (HTMC _ (HTMB _ CdtA)))) as HTME.
  apply fiw_fi in HFE.
  destruct HSK7 as (HK7 & _).
  (* build_tree(s, bl_desc) *)
  destruct (gA ((waddr! (AddrA.f__tr_flush_block + 0x840)) : word) 905 (addr! (AddrA.f__tr_flush_block + 0x84c)) R7 m1 mE X4
              ltac:(right; right; repeat split; reflexivity) HFE HK7 Hbufp) as (R8 & Hms8 & HK8 & C10 & C11 & C1 & Hfr8).
  clear K8 K9 K20 K21 K23 K18 K24 K19 K2.
  destruct HK8 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  destruct (call_btA R8 m1 mE X4 TB ((waddr! (AddrA.f__tr_flush_block + 0x84c)) : word) HFE HAHE BT3
              ltac:(apply ret_ok_even; reflexivity) C10 ltac:(rewrite C11; f_equal; cbn [dsc_off]; lia) K2
              ltac:(rewrite C1; apply bv_eq; reflexivity)
              ltac:(rewrite Hfr8 by reflexivity; rewrite Hfr7 by reflexivity; rewrite Hfr6 by reflexivity;
                    rewrite Hfr5 by reflexivity; rewrite Hfr4 by reflexivity; rewrite Hfr3 by reflexivity;
                    rewrite Hfr2 by reflexivity; rewrite Hfr1 by reflexivity; exact P4))
    as (R9 & mF & Hms9 & HFF & HAHF & HTMF & _ & Q2c & Hfr9).
  replace (zw A6A_BUILD_TREE) with ((waddr! AddrA.f_build_tree) : word) in Hms9 by (apply bv_eq; reflexivity).
  rewrite <- E5 in HFF.
  assert (HK9 : KR R9) by (unfold TfA_3.KR; repeat split; rewrite Hfr9 by reflexivity; assumption).
  (* the bl_order         max_blindex *)
  destruct (blprobesA R9 m1 mF X5 HFF HK9 Hbufp HBD) as (R10 & Hms10 & HK10 & Q15 & Hfr10).
  rewrite <- (TFB6u_4.mbv_eq X5), <- Emb in Q15.
  pose proof (TFB6u_4.mbv_range X5) as Hmb. rewrite <- (TFB6u_4.mbv_eq X5), <- Emb in Hmb.
  (* the block sizes, the arm *)
  destruct (sz1A R10 m1 mF X5 mb HFF HK10 Hbufp Q15 ltac:(lia) HOL HSL HSTR) as (R11 & mG & Hms11 & HFG & HZ11 & Hfr11).
  assert (EX6 : TFB6u_5.X6of X5 mb = X6) by (rewrite E6; reflexivity).
  rewrite EX6 in HFG, HZ11.
  pose proof (fiw_ahA _ _ _ _ HFG HAHF) as HAHG. pose proof (fiw_tmA _ _ _ _ _ HFG (HTMF _ HTME)) as HTMG.
  apply fiw_fi in HFG.
  assert (HBI6 : BINV PBL X6).
  { clear - HDEC. revert HDEC.
    lazymatch goal with |- (if ?b then _ else _) -> _ => destruct b end; [intros H; exact (proj1 H)|].
    lazymatch goal with |- (if ?b then _ else _) -> _ => destruct b end; intros H; [exact (proj1 H) | exact (proj1 (proj1 H))]. }
  assert (Hbv6 : 0 <= ds_bi_valid X6 <= 16) by (destruct HBI6 as (Hbv & _); exact Hbv).
  destruct (sz2A R11 m1 mG X6 mb _ _ HFG HZ11 Hbufp ltac:(lia) (TFB6u_5.SLB_range X6) (OLB0_rangeA X6) Hbv6)
    as (R12 & Hms12 & HZ12 & Q22 & HQ12 & Hfr12).
  assert (Ebuf : negb (bufp =? 0) = match buf with Some _ => true | None => false end).
  { destruct Hbcase as [[Eb En]|(off & Eb & En)]; rewrite En; symmetry;
      [exact (match_noneA buf true false Eb) | exact (match_someA buf off true false Eb)]. }
  rewrite Ebuf in Hms12, HQ12. clear Ebuf.
  destruct (armsA R12 m1 mG X6 mb _ HFG HAHG HTMG HZ12 Q22 Hbufp ltac:(lia) HBI6 HQ12 HDEC U256 Ulfc Udfc Ubfc)
    as (R13 & m13 & Hms13 & HF13 & HAH13 & HTM13 & HK13 & Hfr13).
  exists R13, m13. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
    eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
    eapply mstepsF_trans; [exact Hms7|]. eapply mstepsF_trans; [exact Hms8|]. eapply mstepsF_trans; [exact Hms9|].
    eapply mstepsF_trans; [exact Hms10|]. eapply mstepsF_trans; [exact Hms11|].
    eapply mstepsF_trans; [exact Hms12 | exact Hms13]. }
  split; [exact HF13|]. split; [exact HAH13|]. split; [exact HTM13|]. split; [exact HK13|].
  intros r Hr. frw Hfr13 Hr. frw Hfr12 Hr. frw Hfr11 Hr. frw Hfr10 Hr. frw Hfr9 Hr. frw Hfr8 Hr. frw Hfr7 Hr.
  frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr. reflexivity.
Qed.

(* level <= 0: +0x440 to the test of last *)
Lemma lo_runA : forall R0 m1 v0,
  FI m1 m1 ds -> AH m1 -> cell s6a_segs m1 TM 4 v0 -> KR R0 ->
  match buf with Some _ => sto_ok PBL ds ds buf len last | None => stat_ok PBL ds last end ->
  exists R m',
    mstepsF s6a_segs RNG (mkst R0 ((waddr! (AddrA.f__tr_flush_block + 0x440)) : word) m1 s6a_rom) (mkst R LPC m' s6a_rom)
    /\ FI m1 m' (init_block (match buf with
                             | Some _ => tr_stored_block ds buf len last
                             | None => compress_block (send_bits ds (Z.shiftl STATIC_TREES 1 + last) 3)
                                         static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
                             end))
    /\ AH m' /\ cell s6a_segs m' TM 4 v0 /\ KRW R
    /\ (forall r : reg, reg_in r MIDCLOB = false -> getr R r = getr R0 r).
Proof.
  intros R0 m1 v0 HF1 HAH1 HTM1 HK0 HDEC.
  pose proof bufp_factsA as (Hbufp & Hbz & Hbcase). pose proof (tfa_len HH) as Hln.
  destruct (lowA R0 m1 m1 ds HF1 HK0 Hbufp) as (R1 & Hms1 & HZ1 & Hfr1).
  assert (Hbv : 0 <= ds_bi_valid ds <= 16) by (pose proof (tfa_binv HH) as (A & _); exact A).
  destruct (sz2A R1 m1 m1 ds 0 (len + 5) (len + 5) HF1 HZ1 Hbufp ltac:(lia) ltac:(lia) ltac:(lia) Hbv)
    as (R2 & Hms2 & HZ2 & Q22 & HQ2 & Hfr2).
  replace (len + 4 <=? len + 5) with true in Hms2, HQ2 by (symmetry; apply Z.leb_le; lia).
  rewrite Z.eqb_refl in Hms2. cbn [andb] in Hms2, HQ2. unfold TfA_15.SZPCA in Hms2.
  pose proof HZ2 as (HK2 & V15 & V11 & V12).
  destruct Hbcase as [[Eb En]|(off & Eb & En)]; rewrite En in Hms2, HQ2; cbv iota beta in Hms2;
    [rewrite (match_noneA buf _ _ Eb) in HDEC; rewrite (match_noneA buf _ _ Eb)
    |rewrite (match_someA buf off _ _ Eb) in HDEC; rewrite (match_someA buf off _ _ Eb)].
  - destruct (HQ2 eq_refl) as (Q13 & Q16).
    destruct (static_armA R2 m1 m1 ds v0 HF1 HAH1 HTM1 HK2 Q22 Q13 Q16 Hbufp HDEC)
      as (R6 & m6 & Hms6 & HF6 & HAH6 & HTM6 & HK6 & Hfr6).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms6]|].
    split; [exact HF6|]. split; [exact HAH6|]. split; [exact HTM6|]. split; [exact HK6|].
    intros r Hr. frw Hfr6 Hr. frw Hfr2 Hr. frw Hfr1 Hr. reflexivity.
  - destruct HDEC as (HBI & Hroom & EW).
    destruct (stored_armA R2 m1 m1 ds v0 HF1 HAH1 HTM1 HK2 Q22 Hbufp HBI Hroom EW
                ltac:(intros _; rewrite Eb; discriminate))
      as (R6 & m6 & Hms6 & HF6 & HAH6 & HTM6 & HK6 & Hfr6).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms6]|].
    split; [exact HF6|]. split; [exact HAH6|]. split; [exact HTM6|]. split; [exact HK6|].
    intros r Hr. frw Hfr6 Hr. frw Hfr2 Hr. frw Hfr1 Hr. reflexivity.
Qed.

(* the tail: bi_windup when last, the epilogue *)
Lemma tail_runA : forall regs (regs0 : bvmap 5 word) m1 m X7 v,
  FI m1 m (init_block X7) -> AH m -> cell s6a_segs m TM 4 v -> SAVt m1 regs0 -> getr regs0 1 = ra -> KRW regs ->
  tail_ok PBL X7 last ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs LPC m s6a_rom) (mkst R ra m' s6a_rom)
    /\ FI m1 m' (let X8 := init_block X7 in if negb (last =? 0) then bi_windup X8 else X8)
    /\ AH m' /\ cell s6a_segs m' TM 4 v
    /\ getr R 1 = ra /\ getr R 2 = zw sp /\ TfA_17.RST R regs0
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv
                          = false -> getr R r = getr regs r).
Proof.
  intros regs regs0 m1 m X7 v HF HAH HTM HSV P1 HK (HBI & Hroom). cbv zeta. unfold TfA_16.LPC.
  pose proof (tfa_len HH) as Hlen. pose proof bufp_factsA as (Hbufp & _).
  destruct HK as (K8 & K9 & K18 & K22 & K23 & K2).
  destruct (Z.eqb_spec last 0) as [El|El]; cbn [negb].
  - destruct (epiA regs regs0 m1 m _ HF (TfA_3.SAVt_fi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH m1 m _ regs0 HF HSV) P1 K2 Hbufp)
      as (R & Hms & Q1 & Q2 & HRS & Hfr).
    exists R, m. split; [exact Hms|]. split; [exact HF|]. split; [exact HAH|]. split; [exact HTM|].
    split; [exact Q1|]. split; [exact Q2|]. split; [exact HRS|].
    intros r Hr. apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (wdA regs m1 m _ HF ltac:(unfold TfA_16.KRW; repeat split; assumption) Hbufp HBI (Hroom El))
      as (R1 & m2 & Hms1 & HFW & HK1 & Hfr1).
    pose proof (fiw_ahA _ _ _ _ HFW HAH) as HAH2. pose proof (fiw_tmA _ _ _ _ _ HFW HTM) as HTM2.
    apply fiw_fi in HFW.
    destruct HK1 as (Q8 & Q9 & Q18 & Q22 & Q23 & Q2).
    destruct (epiA R1 regs0 m1 m2 _ HFW (TfA_3.SAVt_fi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH m1 m2 _ regs0 HFW HSV) P1 Q2
                Hbufp)
      as (R & Hms & Q1 & Q2' & HRS & Hfr).
    exists R, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms]|]. split; [exact HFW|].
    split; [exact HAH2|]. split; [exact HTM2|]. split; [exact Q1|]. split; [exact Q2'|]. split; [exact HRS|].
    intros r Hr. frw Hfr Hr. frw Hfr1 Hr. reflexivity.
Qed.

End Walk.
End Asm.
End FXG.
