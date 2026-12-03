(*            (shared C5               , rules               ):                         ,                 11-15 text                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 9: the main loop's last block (+0xd90:
   heap[k] = node, node++, the test), then the loop's compositions: pqremove (parts 5 and 8 against U's pqdownheap),
   the node (part 6), the second pqdownheap (parts 7 and 8), one iteration, and the loop against U's
   build_tree_loop4 (D6U/BuildTree6u_5's e_trip / e_loop shape). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_8.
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


(* the registers the main loop may change: its blocks' lists together *)
Definition CLOBE : list reg := [1; 5; 10; 14; 15; 16; 17; 19; 21; 22; 23; 25; 29]%bv.
(* one frame step: a block's frame list inside CLOBE *)
Local Ltac frc H r Hr := rewrite (H r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

Section Lp9.
Variables (FC DL : arr) (HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation W h hl := (U FC DL h hl HM DP BC OL SL MC).
Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.

Local Abbreviation MREGS := (BtA_5.MREGS S sa t).
Local Abbreviation NREGS := (BtA_6.NREGS S sa t).
Local Abbreviation SXA := (BtA_7.SXA S sa t).

(* ---------------- +0xd90: heap[k] = node, heap_len, node++, the test ---------------- *)
Definition SXP : list (Z * expr) :=
  [(14, EAdd (EAdd (EVar 32) (ELit 3008)) (EMul (ELit 4) (EVar 34))); (29, EVar 35); (13, EAdd (EVar 32) (ELit 3012));
   (6, EAdd (EShr (EAdd (EVar 32) (ELit 3012)) 3) (ELit 2147450880)); (12, ELit 1);
   (7, EAdd (EVar 32) (ELit 5308)); (27, EAdd (EVar 32) (ELit 3008)); (18, EVar 33); (26, ELit 2147450880);
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (11, EAdd (EVar 32) (ELit 5300));
   (9, EVar 37); (24, EAdd (EVar 32) (ELit 5304));
   (30, EAdd (EShr (EAdd (EVar 32) (ELit 5304)) 3) (ELit 2147450880))].
(* EVar 32 S, 33 T, 34 k, 35 node, 36 heap_len, 37 sa *)
Definition VBx : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 2 ^ 63)].
Definition ML : Z := (addr! (AddrA.f_build_tree + 0x6d4)).
Definition MX : Z := (addr! (AddrA.f_build_tree + 0xef8)).
Definition btCx : cfg := CFG FB [] [EVar 1%nat] [ML; MX] [].

Lemma s_xA : forall regs m1 m h hl node k,
  CI m1 m (W h hl) -> shz0 s6a_segs m1 S dsl_SIZE -> 1 <= k <= 572 -> 0 <= node < 599 -> 0 <= hl < 600 ->
  SXA regs node k ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xd90)) : word) m s6a_rom)
            (mkst R (if 1 <? hl then ((waddr! (AddrA.f_build_tree + 0x6d4)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0xef8)) : word)) m' s6a_rom)
    /\ CI m1 m' (W (arr_set h k node) hl)
    /\ MREGS R hl (node + 1)
    /\ (forall r : reg, reg_in r [10; 15; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl node k HC HZ Hk Hnode Hhl HR0.
  open_ci HC HZ.
  destruct HR0 as (P14 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30).
  destruct (Z.ltb_spec 1 hl) as [Ch|Ch].
  - run btCx VBx 20%nat [false; true] [RVal (ELit 0); RVal (EVar 36)] SXP [S; T; k; node; hl; sa] FC DL h DP BC.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHeap k]
      ltac:(split; [unfold BtA_5.MREGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
  - run btCx VBx 20%nat [false; false] [RVal (ELit 0); RVal (EVar 36)] SXP [S; T; k; node; hl; sa] FC DL h DP BC.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHeap k]
      ltac:(split; [unfold BtA_5.MREGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* ---------------- pqremove: +0x6d4 .. +0x9b0 against U's pqdownheap ---------------- *)
Lemma PQ_weak : forall hl hl' h, hl' <= hl -> BuildTree6u_pq.PQ t hl h -> BuildTree6u_pq.PQ t hl' h.
Proof. intros hl hl' h Hl HP i Hi. apply HP. lia. Qed.

Lemma e_removeA : forall regs m1 m h hl node,
  CI m1 m (W h hl) -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl h -> arr_len h = 573 ->
  2 <= hl <= 572 -> 0 <= node < 600 ->
  MREGS regs hl node ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x6d4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x9b0)) : word) m' s6a_rom)
    /\ CI m1 m' (W (ds_heap (pqdownheap (W (arr_set h 1 (arr_get h hl)) (hl - 1)) t 1)) (hl - 1))
    /\ BuildTree6u_pq.PQ t (hl - 1) (ds_heap (pqdownheap (W (arr_set h 1 (arr_get h hl)) (hl - 1)) t 1))
    /\ arr_len (ds_heap (pqdownheap (W (arr_set h 1 (arr_get h hl)) (hl - 1)) t 1)) = 573
    /\ NREGS R node (arr_get h 1)
    /\ (forall r : reg, reg_in r CLOBE = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl node HC HZ HPQ HLh Hhl Hnode HR0.
  assert (Rv : 0 <= arr_get h hl < tsize t) by (apply HPQ; lia).
  assert (Rn : 0 <= arr_get h 1 < tsize t) by (apply HPQ; lia).
  pose proof Htt as Htt'.
  destruct (BtA_5.r_pro1A F mem0 mem S p PBL ds ra sp sa t RNG HH FC DL HM DP BC OL SL MC
              regs m1 m h hl node HC HZ HLh Hhl Hnode ltac:(lia) HR0) as (R1 & m2 & Hms1 & HC1 & HR1 & Hfr1).
  destruct (BtA_5.r_pro2A F mem0 mem S p PBL ds ra sp sa t RNG HH FC DL HM DP BC OL SL MC
              R1 m1 m2 h hl node (arr_get h 1) HC1 HZ HLh Hhl Hnode ltac:(lia) ltac:(lia) HR1)
    as (R2 & m3 & Hms2 & HC2 & HR2 & Hfr2).
  assert (HPQ1 : BuildTree6u_pq.PQ t (hl - 1) (arr_set h 1 (arr_get h hl)))
    by (apply BtA_8.PQ_setB; [apply (PQ_weak hl); [lia | exact HPQ] | exact Rv]).
  assert (HL1 : arr_len (arr_set h 1 (arr_get h hl)) = 573) by (rewrite arr_len_set; exact HLh).
  unfold pqdownheap. autorewrite with btupd. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  rewrite arr_get_set_same by (rewrite HLh; lia).
  destruct (Z.leb_spec 3 hl) as [C3|C3].
  - replace (3 <=? hl) with true in Hms2, HR2 by (symmetry; apply Z.leb_le; lia).
    pose proof (BtA_8.r_innerA F mem0 mem S p PBL ds ra sp sa t RNG HH FC DL HM DP BC OL SL MC RFC RDP LFC LDP
                  32 R2 m1 m3 (arr_set h 1 (arr_get h hl)) (hl - 1) node (arr_get h 1) (arr_get h hl) 2 1
                  HC2 HZ HPQ1 HL1 HR2 ltac:(lia) eq_refl ltac:(lia) ltac:(lia) Rv
                  ltac:(change (2 ^ Z.of_nat 32) with 4294967296; lia)) as HI.
    replace (1 * 2) with 2 by lia.
    destruct (pqdownheap_loop 32 (W (arr_set h 1 (arr_get h hl)) (hl - 1)) t (arr_get h hl) 1 2) as [s' k'] eqn:EL.
    destruct HI as (R3 & m4 & Hms3 & HC3 & HP3 & HL3 & HX3 & Hk3 & Hfr3).
    destruct (BtA_6.n_x0A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 m1 m4 FC DL (ds_heap s') (hl - 1) HM DP BC OL SL MC
                node (arr_get h 1) (arr_get h hl) k' HC3 HZ Hnode ltac:(lia) ltac:(lia) ltac:(lia) HX3)
      as (R4 & m5 & Hms4 & HC4 & HR4 & Hfr4).
    rewrite heap_set_shape, ds_heap_set_heap.
    exists R4, m5. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    split; [exact HC4|]. split; [exact (BtA_8.PQ_setB _ _ _ _ _ HP3 Rv)|]. split; [rewrite arr_len_set; exact HL3|].
    split; [exact HR4|].
    intros r Hr. frc Hfr4 r Hr. frc Hfr3 r Hr. frc Hfr2 r Hr. frc Hfr1 r Hr. reflexivity.
  - replace (3 <=? hl) with false in Hms2, HR2 by (symmetry; apply Z.leb_gt; lia).
    replace hl with 2 in * by lia.
    rewrite pqdownheap_loop_out by (autorewrite with btupd; lia).
    destruct (BtA_6.n_x0A F mem0 mem S p PBL ds ra sp sa t RNG HH R2 m1 m3 FC DL (arr_set h 1 (arr_get h 2)) (2 - 1) HM DP
                BC OL SL MC node (arr_get h 1) (arr_get h 2) 1 HC2 HZ Hnode ltac:(lia) ltac:(lia) ltac:(lia) HR2)
      as (R4 & m5 & Hms4 & HC4 & HR4 & Hfr4).
    rewrite heap_set_shape, ds_heap_set_heap. autorewrite with btupd.
    exists R4, m5. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms4]|].
    split; [exact HC4|]. split; [exact (BtA_8.PQ_setB _ _ _ _ _ HPQ1 Rv)|]. split; [rewrite !arr_len_set; exact HLh|].
    split; [exact HR4|].
    intros r Hr. frc Hfr4 r Hr. frc Hfr2 r Hr. frc Hfr1 r Hr. reflexivity.
Qed.

End Lp9.

(* ---------------- one iteration of the main loop, and the loop, against U's build_tree_loop4 ---------------- *)
Section Ml.
Variables (BC : arr) (OL SL MC : Z).
Local Abbreviation W6 FC DL HP HL HM DP := (U FC DL HP HL HM DP BC OL SL MC).
Local Abbreviation MREGS := (BtA_5.MREGS S sa t).

Lemma pq_flatA : forall FC DL HP HL HM DP k,
  pqdownheap (W6 FC DL HP HL HM DP) t k = W6 FC DL (ds_heap (pqdownheap (W6 FC DL HP HL HM DP) t k)) HL HM DP.
Proof.
  intros. rewrite (pqdownheap_shape (W6 FC DL HP HL HM DP) t k) at 1. rewrite bt_set_heap. reflexivity.
Qed.

Definition RNGA (FC DP : arr) : Prop :=
  (forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256)
  /\ arr_len FC = tsize t /\ arr_len DP = 573.

Lemma RNGA_set : forall FC DP node a b, RNGA FC DP -> 0 <= node < tsize t ->
  RNGA (arr_set FC node (wrap16 a)) (arr_set DP node (wrap8 b)).
Proof.
  intros FC DP node a b (RF & RD & LF & LD) Hn.
  split; [|split; [|split; [rewrite arr_len_set; exact LF | rewrite arr_len_set; exact LD]]].
  - intros i Hi. rewrite arr_get_set. destruct (_ =? i); destruct (arr_inb FC _); cbn [andb];
      [pose proof (wrap16_range' a); lia | apply RF; exact Hi..].
  - intros i Hi. rewrite arr_get_set. destruct (_ =? i); destruct (arr_inb DP _); cbn [andb];
      [rewrite wrap8_mod'; apply Z.mod_pos_bound; lia | apply RD; exact Hi..].
Qed.

Lemma SXA_of_N3X : forall R hl' node, BtA_6.N3XREGS S sa t R hl' node -> BtA_7.SXA S sa t R node 1.
Proof.
  intros R hl' node ((P16 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30 & P22 & P15 & P5)
                     & P17 & P14).
  unfold BtA_7.SXA. repeat split; try assumption. rewrite P14. f_equal. lia.
Qed.

(* one iteration: pqremove, the node, pqdownheap(1), node++ and the test *)
Lemma tripA : forall regs m1 m FC DL h hl HM DP node,
  CI m1 m (W6 FC DL h hl HM DP) -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl h -> arr_len h = 573 ->
  RNGA FC DP -> arr_len DL = tsize t ->
  2 <= hl <= 572 -> 3 <= HM <= 573 -> 0 <= node < tsize t ->
  MREGS regs hl node ->
  let n := arr_get h 1 in
  let HP2 := ds_heap (pqdownheap (W6 FC DL (arr_set h 1 (arr_get h hl)) (hl - 1) HM DP) t 1) in
  let m_ := arr_get HP2 1 in
  let FC' := arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)) in
  let DL' := arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node) in
  let HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node in
  let DP' := arr_set DP node (wrap8 (BuildTree6u_5.dmax DP n m_ + 1)) in
  let tr := pqdownheap (W6 FC' DL' HP3 (hl - 1) (HM - 2) DP') t 1 in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x6d4)) : word) m s6a_rom)
            (mkst R (if 1 <? hl - 1 then ((waddr! (AddrA.f_build_tree + 0x6d4)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0xef8)) : word)) m' s6a_rom)
    /\ CI m1 m' (W6 FC' DL' (ds_heap tr) (hl - 1) (HM - 2) DP')
    /\ BuildTree6u_pq.PQ t (hl - 1) (ds_heap tr) /\ arr_len (ds_heap tr) = 573
    /\ MREGS R (hl - 1) (node + 1)
    /\ (forall r : reg, reg_in r CLOBE = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL h hl HM DP node HC HZ HPQ HLh HRN LDL Hhl Hhm Hnode HR0. cbv zeta.
  pose proof HRN as (RFC & RDP & LFC & LDP).
  pose proof Htt as Htt'. pose proof tsize_elems as Hte. pose proof elems_range as He.
  assert (Rn : 0 <= arr_get h 1 < tsize t) by (apply HPQ; lia).
  destruct (e_removeA FC DL HM DP BC OL SL MC RFC RDP LFC LDP regs m1 m h hl node HC HZ HPQ HLh Hhl ltac:(lia) HR0)
    as (R1 & m2 & Hms1 & HC1 & HP1 & HL1 & HR1 & Hfr1).
  set (HP2 := ds_heap (pqdownheap (W6 FC DL (arr_set h 1 (arr_get h hl)) (hl - 1) HM DP) t 1)) in *.
  assert (Rm : 0 <= arr_get HP2 1 < tsize t) by (apply HP1; lia).
  destruct (BtA_6.n_1A F mem0 mem S p PBL ds ra sp sa t RNG HH R1 m1 m2 FC DL HP2 (hl - 1) HM DP BC OL SL MC
              node (arr_get h 1) HC1 HZ HL1 ltac:(lia) ltac:(lia) ltac:(lia) Hhm HR1)
    as (R2 & m3 & Hms2 & HC2 & HR2 & Hfr2).
  destruct (BtA_6.n_2A F mem0 mem S p PBL ds ra sp sa t RNG HH R2 m1 m3 FC DL (arr_set HP2 (HM - 1) (arr_get h 1))
              (hl - 1) (HM - 1) DP BC OL SL MC node (arr_get h 1) (arr_get HP2 1) HC2 HZ
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HR2)
    as (R3 & m4 & Hms3 & HC3 & HR3 & Hfr3).
  replace (HM - 1 - 1) with (HM - 2) in HC3 by lia.
  destruct (BtA_6.n_3A F mem0 mem S p PBL ds ra sp sa t RNG HH R3 m1 m4 FC DL
              (arr_set (arr_set HP2 (HM - 1) (arr_get h 1)) (HM - 2) (arr_get HP2 1)) (hl - 1) (HM - 2) DP BC OL SL MC
              node (arr_get h 1) (arr_get HP2 1) HC3 HZ RFC RDP LFC LDP LDL Hnode Rn Rm ltac:(lia) HR3)
    as (R4 & m5 & Hms4 & HC4 & HR4 & Hfr4).
  set (FC' := arr_set FC node (wrap16 (arr_get FC (arr_get h 1) + arr_get FC (arr_get HP2 1)))) in *.
  set (DL' := arr_set (arr_set DL (arr_get HP2 1) (wrap16 node)) (arr_get h 1) (wrap16 node)) in *.
  set (HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) (arr_get h 1)) (HM - 2) (arr_get HP2 1)) 1 node) in *.
  set (DP' := arr_set DP node (wrap8 (BuildTree6u_5.dmax DP (arr_get h 1) (arr_get HP2 1) + 1))) in *.
  pose proof (RNGA_set FC DP node (arr_get FC (arr_get h 1) + arr_get FC (arr_get HP2 1))
                (BuildTree6u_5.dmax DP (arr_get h 1) (arr_get HP2 1) + 1) HRN Hnode) as HRN'.
  fold FC' DP' in HRN'. destruct HRN' as (RFC' & RDP' & LFC' & LDP').
  assert (HL3 : arr_len HP3 = 573) by (unfold HP3; rewrite !arr_len_set; exact HL1).
  assert (HPQ3 : BuildTree6u_pq.PQ t (hl - 1) HP3).
  { unfold HP3. apply BtA_8.PQ_setB; [| exact Hnode].
    intros i Hi. rewrite !arr_get_set.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; try lia; apply HP1; lia. }
  unfold pqdownheap. autorewrite with btupd. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  replace (arr_get HP3 1) with node by (unfold HP3; rewrite arr_get_set_same by (rewrite !arr_len_set, HL1; lia); reflexivity).
  destruct (Z.leb_spec 2 (hl - 1)) as [C2|C2].
  - replace (2 <=? hl - 1) with true in Hms4, HR4 by (symmetry; apply Z.leb_le; lia).
    destruct (BtA_7.s_proA F mem0 mem S p PBL ds ra sp sa t RNG HH R4 m5 (hl - 1) node ltac:(lia) Hnode HR4)
      as (R5 & Hms5 & HR5 & Hfr5).
    pose proof (BtA_8.s_innerA F mem0 mem S p PBL ds ra sp sa t RNG HH FC' DL' (HM - 2) DP' BC OL SL MC
                  RFC' RDP' LFC' LDP' 32 R5 m1 m5 HP3 (hl - 1) node 2 1 HC4 HZ HPQ3 HL3 HR5
                  ltac:(lia) eq_refl ltac:(lia) ltac:(lia) Hnode
                  ltac:(change (2 ^ Z.of_nat 32) with 4294967296; lia)) as HI.
    replace (1 * 2) with 2 by lia.
    destruct (pqdownheap_loop 32 (W6 FC' DL' HP3 (hl - 1) (HM - 2) DP') t node 1 2) as [s' k'] eqn:EL.
    destruct HI as (R6 & m6 & Hms6 & HC6 & HP6 & HL6 & HX6 & Hk6 & Hfr6).
    destruct (s_xA FC' DL' (HM - 2) DP' BC OL SL MC R6 m1 m6 (ds_heap s') (hl - 1) node k' HC6 HZ
                ltac:(lia) ltac:(lia) ltac:(lia) HX6) as (R7 & m7 & Hms7 & HC7 & HR7 & Hfr7).
    rewrite heap_set_shape, ds_heap_set_heap.
    exists R7, m7. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|].
      eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
    split; [exact HC7|]. split; [exact (BtA_8.PQ_setB _ _ _ _ _ HP6 Hnode)|].
    split; [rewrite arr_len_set; exact HL6|]. split; [exact HR7|].
    intros r Hr. frc Hfr7 r Hr. frc Hfr6 r Hr. frc Hfr5 r Hr. frc Hfr4 r Hr. frc Hfr3 r Hr. frc Hfr2 r Hr.
    exact (Hfr1 r Hr).
  - replace (2 <=? hl - 1) with false in Hms4, HR4 by (symmetry; apply Z.leb_gt; lia).
    replace (hl - 1) with 1 in * by lia.
    rewrite pqdownheap_loop_out by (autorewrite with btupd; lia).
    destruct (s_xA FC' DL' (HM - 2) DP' BC OL SL MC R4 m1 m5 HP3 1 node 1 HC4 HZ ltac:(lia) ltac:(lia) ltac:(lia)
                (SXA_of_N3X R4 1 node HR4)) as (R7 & m7 & Hms7 & HC7 & HR7 & Hfr7).
    rewrite heap_set_shape, ds_heap_set_heap. autorewrite with btupd.
    exists R7, m7. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms7]. }
    split; [exact HC7|]. split; [exact (BtA_8.PQ_setB _ _ _ _ _ HPQ3 Hnode)|].
    split; [rewrite arr_len_set; exact HL3|]. split; [exact HR7|].
    intros r Hr. frc Hfr7 r Hr. frc Hfr4 r Hr. frc Hfr3 r Hr. frc Hfr2 r Hr. exact (Hfr1 r Hr).
Qed.

Section Trip.
Variables (FC DL HP : arr) (HL HM : Z) (DP : arr) (node : Z).
Let n := arr_get HP 1.
Let HP1 := arr_set HP 1 (arr_get HP HL).
Let HP2 := ds_heap (pqdownheap (W6 FC DL HP1 (HL - 1) HM DP) t 1).
Let m_ := arr_get HP2 1.
Let FC' := arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)).
Let DL' := arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node).
Let HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node.
Let DP' := arr_set DP node (wrap8 (BuildTree6u_5.dmax DP n m_ + 1)).
Definition tripS : deflate_state := pqdownheap (W6 FC' DL' HP3 (HL - 1) (HM - 2) DP') t 1.

Lemma tripS_flat : tripS = W6 FC' DL' (ds_heap tripS) (HL - 1) (HM - 2) DP'.
Proof. unfold tripS. apply pq_flatA. Qed.

Lemma L4_stepA : forall f,
  build_tree_loop4 (Datatypes.S f) (W6 FC DL HP HL HM DP) t node =
    if 2 <=? HL - 1 then build_tree_loop4 f tripS t (node + 1) else tripS.
Proof.
  (*             speed (C5,    ): stage by stage with       's let-free unfolding lemma (      D6U/BuildTree6u_5          
     l1_bt4_unfold and its stage Definitions l1_bt_s*, used from there,    ), as its L4_step, instead of autorewriting the
     zeta-expanded goal of cbn [build_tree_loop4] (11.8 s u in my round d1) *)
  intros f. rewrite BuildTree6u_5.l1_bt4_unfold.
  unfold BuildTree6u_5.l1_bt_s1, BuildTree6u_5.l1_bt_s2, BuildTree6u_5.l1_bt_s3. unfold SMALLEST. autorewrite with btupd.
  rewrite (pq_flatA FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP).
  fold HP1. fold HP2.
  unfold BuildTree6u_5.l1_bt_s4, BuildTree6u_5.l1_bt_s5. autorewrite with btupd.
  unfold BuildTree6u_5.l1_bt_s8. autorewrite with btupd.
  unfold BuildTree6u_5.l1_bt_s9. autorewrite with btupd.
  unfold BuildTree6u_5.l1_bt_s10. autorewrite with btupd.
  unfold BuildTree6u_5.l1_bt_s12. unfold SMALLEST. autorewrite with btupd.
  unfold BuildTree6u_5.l1_bt_s13. unfold SMALLEST.
  unfold tripS. subst n m_ FC' DL' HP3 DP'. fold HP1. fold HP2.
  rewrite pqdownheap_heap_len, bt_heap_len. unfold BuildTree6u_5.dmax.
  replace (HM - 1 - 1) with (HM - 2) by lia. reflexivity.
Qed.
End Trip.

(* the main loop, +0x6d4 .. +0xef8 *)
Lemma e_loopA : forall f regs m1 m FC DL HP HL HM DP node,
  CI m1 m (W6 FC DL HP HL HM DP) -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t HL HP -> arr_len HP = 573 ->
  RNGA FC DP -> arr_len DL = tsize t ->
  MREGS regs HL node ->
  2 <= HL -> 2 * HL - 1 <= HM <= 573 -> 0 <= node -> node + HL <= tsize t ->
  HL - 1 <= Z.of_nat f ->
  exists R m' FC' DL' HP' HM' DP',
    build_tree_loop4 f (W6 FC DL HP HL HM DP) t node = W6 FC' DL' HP' 1 HM' DP'
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x6d4)) : word) m s6a_rom)
               (mkst R ((waddr! (AddrA.f_build_tree + 0xef8)) : word) m' s6a_rom)
    /\ CI m1 m' (W6 FC' DL' HP' 1 HM' DP') /\ BuildTree6u_pq.PQ t 1 HP' /\ arr_len HP' = 573
    /\ RNGA FC' DP' /\ arr_len DL' = tsize t
    /\ MREGS R 1 (node + HL - 1) /\ HM' = HM - 2 * (HL - 1)
    /\ (forall r : reg, reg_in r CLOBE = false -> getr R r = getr regs r).
Proof.
  induction f as [|f IH]; intros regs m1 m FC DL HP HL HM DP node HC HZ HPQ HLh HRN LDL HRE Hhl Hhm Hn0 Hnh Hf; [lia|].
  pose proof Htt as Htt'. pose proof tsize_elems as Hte. pose proof elems_range as He.
  assert (Hhl572 : HL <= 572) by lia.
  rewrite L4_stepA.
  destruct (tripA regs m1 m FC DL HP HL HM DP node HC HZ HPQ HLh HRN LDL ltac:(lia) ltac:(lia) ltac:(lia) HRE)
    as (R1 & m2 & Hms1 & HC1 & HP1 & HL1 & HR1 & Hfr1).
  pose proof (RNGA_set FC DP node
                (arr_get FC (arr_get HP 1)
                 + arr_get FC (arr_get (ds_heap (pqdownheap (W6 FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP) t 1)) 1))
                (BuildTree6u_5.dmax DP (arr_get HP 1)
                   (arr_get (ds_heap (pqdownheap (W6 FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP) t 1)) 1) + 1)
                HRN ltac:(lia)) as HRN1.
  assert (LDL1 : arr_len (arr_set (arr_set DL
             (arr_get (ds_heap (pqdownheap (W6 FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP) t 1)) 1)
             (wrap16 node)) (arr_get HP 1) (wrap16 node)) = tsize t) by (rewrite !arr_len_set; exact LDL).
  destruct (Z.leb_spec 2 (HL - 1)) as [C|C].
  - replace (1 <? HL - 1) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    rewrite (tripS_flat FC DL HP HL HM DP node).
    destruct (IH R1 m1 m2 _ _ _ (HL - 1) (HM - 2) _ (node + 1) HC1 HZ HP1 HL1 HRN1 LDL1 HR1 C
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m3 & FC' & DL' & HP' & HM' & DP' & E2 & Hms2 & HC2 & HP2 & HL2 & HRN2 & LDL2 & HR2 & EHM & Hfr2).
    exists R2, m3, FC', DL', HP', HM', DP'. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HP2|]. split; [exact HL2|]. split; [exact HRN2|]. split; [exact LDL2|].
    split; [replace (node + HL - 1) with (node + 1 + (HL - 1) - 1) by lia; exact HR2|].
    split; [lia|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - replace (1 <? HL - 1) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    assert (EHL : HL = 2) by lia.
    rewrite (tripS_flat FC DL HP HL HM DP node). unfold tripS. replace (HL - 1) with 1 in * by lia.
    eexists R1, m2, _, _, _, (HM - 2), _. split; [reflexivity|].
    split; [exact Hms1|]. split; [exact HC1|]. split; [exact HP1|]. split; [exact HL1|].
    split; [exact HRN1|]. split; [exact LDL1|].
    split; [replace (node + HL - 1) with (node + 1) by lia; exact HR1|].
    split; [lia | exact Hfr1].
Qed.

End Ml.

End Walk.
End FXG.
