(*            (shared C5               , rules               ):                         ,                 11-15 text                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 8: the main loop's last block (+0xd90:
   heap[k] = node, node++, the test) and the two inner loops of the inlined pqdownheap copies 2 and 3 as fuel loops
   over parts 5 and 7's blocks (as part 4's q_innerA), against U's pqdownheap_loop. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_7.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2 BuildTree6u_pq.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation U := (bt_upd ds t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - BT_FRAME6a) BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 320 <= sa <= sp - 288 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - BT_FRAME6a) BT_FRAME6a := bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation GB := (BtA_1.GB S).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp).
Local Abbreviation LOC := (BtA_1.LOC S sa t).
Local Abbreviation L1REGS := (BtA_1.L1REGS S t).
Local Abbreviation P2REGS := (BtA_1.P2REGS S sa t).
Local Abbreviation stF := (BuildTree6u_1.stF t).
Local Abbreviation FB := BuildTree6u_1.FB.
Local Abbreviation tsize_elems := (BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (BuildTree6u_1.toff_mod4 t).

Lemma ci_shz2 : forall m1 m X, CI m1 m X -> shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof. exact (BtA_1.ci_shz F mem0 mem S p PBL ds ra sp sa RNG HH). Qed.
Lemma LOC_keep2 : forall m1 m Fv FBa, agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof. exact (BtA_1.LOC_keep F mem0 mem S p PBL ds ra sp sa t RNG HH). Qed.
Lemma HRSd2 : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact (bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH)]. Qed.

(* open the invariant, as BtA_1's open_ci, with the layout's disjunctions folded *)
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz2 _ _ _ HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  clear Hsc Har;
  let HFf := fresh "HFf" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in let Hsp' := fresh "Hsp'" in
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP); unfold BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP;
  let APS := fresh "AP_SP" in assert (APS : apz S 5968 PB PBL) by (unfold apz; lia);
  let APF := fresh "AP_FS" in assert (APF : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia);
  let APP := fresh "AP_FP" in assert (APP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia);
  clear HD HfS HfP;
  let BS := fresh "BS" in
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47) by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia);
  let BF := fresh "BF" in
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47) by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, BT_FRAME6a in X; lia);
  let HAS5 := fresh "HAS5" in assert (HAS5 : amem_rng S 5968) by exact HAS;
  let HAS5' := fresh "HAS5'" in assert (HAS5' : amem_rng S 5968) by exact HAS;
  let HAF5 := fresh "HAF5" in assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF;
  let HRS5 := fresh "HRS5" in assert (HRS5 : rng RNG S 5968) by exact HRS;
  let HRF5 := fresh "HRF5" in assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF;
  let HRSd := fresh "HRSd" in pose proof HRSd2 as HRSd;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.

Section Lp.
Variables (FC DL : arr) (HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation W h hl := (U FC DL h hl HM DP BC OL SL MC).
Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.

Local Abbreviation smal := (BuildTree6u_pq.smal FC DP).
Local Abbreviation RHA := (BtA_5.RHA S sa t).
Local Abbreviation RXA := (BtA_5.RXA S sa t).
Local Abbreviation MREGS := (BtA_5.MREGS S sa t).
Local Abbreviation SHA := (BtA_7.SHA S sa t).
Local Abbreviation SXA := (BtA_7.SXA S sa t).

Lemma PQ_setB : forall hl h k w, BuildTree6u_pq.PQ t hl h -> 0 <= w < tsize t ->
  BuildTree6u_pq.PQ t hl (arr_set h k w).
Proof.
  intros hl h k w HP Hw i Hi. rewrite arr_get_set.
  destruct ((k =? i) && arr_inb h k); [exact Hw | apply HP; exact Hi].
Qed.

Lemma sel_rangeB : forall hl h j, 1 <= j <= hl -> j <= BuildTree6u_pq.sel FC hl DP h j <= hl
  /\ BuildTree6u_pq.sel FC hl DP h j <= j + 1.
Proof.
  intros hl h j Hj. unfold BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j hl); cbn [andb]; [destruct (BuildTree6u_pq.smal _ _ _ _)|]; lia.
Qed.

Lemma loop_S_selB : forall f hl h v k j, j <= hl ->
  pqdownheap_loop (Datatypes.S f) (W h hl) t v k j =
    if smal v (arr_get h (BuildTree6u_pq.sel FC hl DP h j)) then (W h hl, k)
    else pqdownheap_loop f (W (arr_set h k (arr_get h (BuildTree6u_pq.sel FC hl DP h j))) hl) t v
           (BuildTree6u_pq.sel FC hl DP h j) (BuildTree6u_pq.sel FC hl DP h j * 2).
Proof.
  intros f hl h v k j Hj. rewrite pqdownheap_loop_S. autorewrite with btupd.
  replace (j <=? hl) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  autorewrite with btupd. rewrite !BuildTree6u_pq.smaller_W. unfold BuildTree6u_pq.sel.
  destruct ((j <? hl) && smal (arr_get h (j + 1)) (arr_get h j)).
  - destruct (smal v (arr_get h (j + 1))); [reflexivity|]. autorewrite with btupd.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. reflexivity.
  - destruct (smal v (arr_get h j)); [reflexivity|]. autorewrite with btupd.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. reflexivity.
Qed.

Local Abbreviation CLOBRI := (BtA_5.CLOBR3 ++ BtA_5.CLOBR4).

(* the second copy's inner loop, +0x74c .. +0x9ac *)
Lemma r_innerA : forall fuel regs m1 m h hl' node n v j k,
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  RHA regs hl' node n v j k -> 1 <= k -> j = k * 2 -> j <= hl' -> hl' <= 572 -> 0 <= v < tsize t ->
  hl' < j * 2 ^ Z.of_nat fuel ->
  let '(s', k') := pqdownheap_loop fuel (W h hl') t v k j in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x74c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x9ac)) : word) m' s6a_rom)
    /\ CI m1 m' (W (ds_heap s') hl') /\ BuildTree6u_pq.PQ t hl' (ds_heap s') /\ arr_len (ds_heap s') = 573
    /\ RXA R node n v k' /\ 1 <= k' <= hl'
    /\ (forall r : reg, reg_in r CLOBRI = false -> getr R r = getr regs r).
Proof.
  induction fuel as [|f IH]; intros regs m1 m h hl' node n v j k HC HZ HPQ HLh HRg Hk Hjk Hj Hhl Hv Hfuel.
  - exfalso. change (2 ^ Z.of_nat 0) with 1 in Hfuel. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hfuel by lia.
    rewrite loop_S_selB by lia.
    pose proof (sel_rangeB hl' h j ltac:(lia)) as Hsel.
    destruct (BtA_5.r_hA F mem0 mem S p PBL ds ra sp sa t RNG HH FC DL HM DP BC OL SL MC RFC RDP LFC LDP
                regs m1 m h hl' node n v j k HC HZ HPQ HLh HRg Hk ltac:(lia) Hj Hhl Hv) as (R1 & Hms1 & HM1 & Hfr1).
    assert (Rw : 0 <= arr_get h (BuildTree6u_pq.sel FC hl' DP h j) < tsize t) by (apply HPQ; lia).
    pose proof (BtA_5.r_mA F mem0 mem S p PBL ds ra sp sa t RNG HH FC DL HM DP BC OL SL MC RFC RDP LFC LDP
                  R1 m1 m h hl' node n v (BuildTree6u_pq.sel FC hl' DP h j) k HC HZ HPQ HLh HM1
                  ltac:(lia) ltac:(lia) Hhl Hv) as HB.
    destruct (smal v (arr_get h (BuildTree6u_pq.sel FC hl' DP h j))).
    + destruct HB as (R2 & m2 & Hms2 & HC2 & HX2 & Hfr2). autorewrite with btupd.
      exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HC2|]. split; [exact HPQ|]. split; [exact HLh|]. split; [exact HX2|]. split; [lia|].
      intros r Hr. apply reg_in_app in Hr as [Hr1 Hr2]. rewrite (Hfr2 r Hr2). exact (Hfr1 r Hr1).
    + destruct (Z.leb_spec (2 * BuildTree6u_pq.sel FC hl' DP h j) hl') as [C4|C4].
      * destruct HB as (R2 & m2 & Hms2 & HC2 & HR2 & Hfr2).
        specialize (IH R2 m1 m2 (arr_set h k (arr_get h (BuildTree6u_pq.sel FC hl' DP h j))) hl' node n v
                       (2 * BuildTree6u_pq.sel FC hl' DP h j) (BuildTree6u_pq.sel FC hl' DP h j)
                       HC2 HZ (PQ_setB hl' h k _ HPQ Rw) ltac:(rewrite arr_len_set; exact HLh) HR2
                       ltac:(lia) ltac:(lia) C4 Hhl Hv ltac:(nia)).
        replace (BuildTree6u_pq.sel FC hl' DP h j * 2) with (2 * BuildTree6u_pq.sel FC hl' DP h j) by lia.
        destruct (pqdownheap_loop f _ t v _ (2 * BuildTree6u_pq.sel FC hl' DP h j)) as [s' k'].
        destruct IH as (R3 & m3 & Hms3 & HC3 & HP3 & HL3 & HX3 & Hk3 & Hfr3).
        exists R3, m3. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
        split; [exact HC3|]. split; [exact HP3|]. split; [exact HL3|]. split; [exact HX3|]. split; [exact Hk3|].
        intros r Hr. pose proof Hr as Hr0. apply reg_in_app in Hr as [Hr1 Hr2].
        rewrite (Hfr3 r Hr0), (Hfr2 r Hr2). exact (Hfr1 r Hr1).
      * destruct HB as (R2 & m2 & Hms2 & HC2 & HX2 & Hfr2).
        rewrite pqdownheap_loop_out by (autorewrite with btupd; lia). autorewrite with btupd.
        exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HC2|]. split; [exact (PQ_setB hl' h k _ HPQ Rw)|]. split; [rewrite arr_len_set; exact HLh|].
        split; [exact HX2|]. split; [lia|].
        intros r Hr. apply reg_in_app in Hr as [Hr1 Hr2]. rewrite (Hfr2 r Hr2). exact (Hfr1 r Hr1).
Qed.

Local Abbreviation CLOBSI := (BtA_7.CLOBS1 ++ BtA_7.CLOBS2).

(* the third copy's inner loop, +0xb40 .. +0xd90, v = node *)
Lemma s_innerA : forall fuel regs m1 m h hl' node j k,
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  SHA regs hl' node j k -> 1 <= k -> j = k * 2 -> j <= hl' -> hl' <= 572 -> 0 <= node < tsize t ->
  hl' < j * 2 ^ Z.of_nat fuel ->
  let '(s', k') := pqdownheap_loop fuel (W h hl') t node k j in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xb40)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0xd90)) : word) m' s6a_rom)
    /\ CI m1 m' (W (ds_heap s') hl') /\ BuildTree6u_pq.PQ t hl' (ds_heap s') /\ arr_len (ds_heap s') = 573
    /\ SXA R node k' /\ 1 <= k' <= hl'
    /\ (forall r : reg, reg_in r CLOBSI = false -> getr R r = getr regs r).
Proof.
  induction fuel as [|f IH]; intros regs m1 m h hl' node j k HC HZ HPQ HLh HRg Hk Hjk Hj Hhl Hv Hfuel.
  - exfalso. change (2 ^ Z.of_nat 0) with 1 in Hfuel. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hfuel by lia.
    rewrite loop_S_selB by lia.
    pose proof (sel_rangeB hl' h j ltac:(lia)) as Hsel.
    destruct (BtA_7.s_hA F mem0 mem S p PBL ds ra sp sa t RNG HH FC DL HM DP BC OL SL MC RFC RDP LFC LDP
                regs m1 m h hl' node j k HC HZ HPQ HLh HRg Hk ltac:(lia) Hj Hhl Hv) as (R1 & Hms1 & HM1 & Hfr1).
    assert (Rw : 0 <= arr_get h (BuildTree6u_pq.sel FC hl' DP h j) < tsize t) by (apply HPQ; lia).
    pose proof (BtA_7.s_mA F mem0 mem S p PBL ds ra sp sa t RNG HH FC DL HM DP BC OL SL MC RFC RDP LFC LDP
                  R1 m1 m h hl' node (BuildTree6u_pq.sel FC hl' DP h j) k HC HZ HPQ HLh HM1
                  ltac:(lia) ltac:(lia) Hhl Hv) as HB.
    destruct (smal node (arr_get h (BuildTree6u_pq.sel FC hl' DP h j))).
    + destruct HB as (R2 & m2 & Hms2 & HC2 & HX2 & Hfr2). autorewrite with btupd.
      exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HC2|]. split; [exact HPQ|]. split; [exact HLh|]. split; [exact HX2|]. split; [lia|].
      intros r Hr. apply reg_in_app in Hr as [Hr1 Hr2]. rewrite (Hfr2 r Hr2). exact (Hfr1 r Hr1).
    + destruct (Z.leb_spec (2 * BuildTree6u_pq.sel FC hl' DP h j) hl') as [C4|C4].
      * destruct HB as (R2 & m2 & Hms2 & HC2 & HR2 & Hfr2).
        specialize (IH R2 m1 m2 (arr_set h k (arr_get h (BuildTree6u_pq.sel FC hl' DP h j))) hl' node
                       (2 * BuildTree6u_pq.sel FC hl' DP h j) (BuildTree6u_pq.sel FC hl' DP h j)
                       HC2 HZ (PQ_setB hl' h k _ HPQ Rw) ltac:(rewrite arr_len_set; exact HLh) HR2
                       ltac:(lia) ltac:(lia) C4 Hhl Hv ltac:(nia)).
        replace (BuildTree6u_pq.sel FC hl' DP h j * 2) with (2 * BuildTree6u_pq.sel FC hl' DP h j) by lia.
        destruct (pqdownheap_loop f _ t node _ (2 * BuildTree6u_pq.sel FC hl' DP h j)) as [s' k'].
        destruct IH as (R3 & m3 & Hms3 & HC3 & HP3 & HL3 & HX3 & Hk3 & Hfr3).
        exists R3, m3. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
        split; [exact HC3|]. split; [exact HP3|]. split; [exact HL3|]. split; [exact HX3|]. split; [exact Hk3|].
        intros r Hr. pose proof Hr as Hr0. apply reg_in_app in Hr as [Hr1 Hr2].
        rewrite (Hfr3 r Hr0), (Hfr2 r Hr2). exact (Hfr1 r Hr1).
      * destruct HB as (R2 & m2 & Hms2 & HC2 & HX2 & Hfr2).
        rewrite pqdownheap_loop_out by (autorewrite with btupd; lia). autorewrite with btupd.
        exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HC2|]. split; [exact (PQ_setB hl' h k _ HPQ Rw)|]. split; [rewrite arr_len_set; exact HLh|].
        split; [exact HX2|]. split; [lia|].
        intros r Hr. apply reg_in_app in Hr as [Hr1 Hr2]. rewrite (Hfr2 r Hr2). exact (Hfr1 r Hr1).
Qed.

End Lp.
End Walk.
End FXG.
