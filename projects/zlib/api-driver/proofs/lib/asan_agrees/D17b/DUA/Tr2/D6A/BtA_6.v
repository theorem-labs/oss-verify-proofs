(*            (shared C5               , rules               ):                         ,                 11-15 text                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 6: the main loop's node (+0x9ac ..):
   heap[k] = v (pqremove's last store), m = heap[1], heap[          ] = n, heap[          ] = m, tree[node].Freq =
   Freq[n] + Freq[m], depth[node] = max(depth[n], depth[m]) + 1, Dad[m] = Dad[n] = node, heap[1] = node; then to the
   third pqdownheap copy. Split where symex's hull for S (heap[1] .. heap_max) would hold a store of another base. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2 BuildTree6u_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*             speed edition:      step 3, LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 (LiaFastL ed.4: liafast_deps keeps the Section dependencies) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      step 1 *)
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

Local Abbreviation RXA := (BtA_5.RXA S sa t).

Lemma wrap16_sx_add1 : forall a b, wrap16 (a + szwrap 16 b) = wrap16 (a + b).
Proof using S sa.   (*              arity as published (About old / new) under LiaFastL *)
  intros a b. rewrite !wrap16_mod.
  rewrite Z.add_mod, szwrap_eqm, <- Z.add_mod by lia. reflexivity.
Qed.

Lemma wrap16_sx_add2 : forall a b, wrap16 (szwrap 16 a + b) = wrap16 (b + a).
Proof using S sa. intros a b. rewrite Z.add_comm. apply wrap16_sx_add1. Qed.

(* the node's registers: n, node, &heap[1] and its shadow byte, 1, &depth, &heap, the tree, the shadow base,
   &heap_len and its shadow byte, sa, &heap_max and its shadow byte *)
Definition NREGS (R : bvmap 5 word) (node n : Z) : Prop :=
  getr R 5 = zw n /\ getr R 29 = zw node /\ getr R 13 = zw (S + 3012)
  /\ getr R 6 = zw ((S + 3012) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw 1 /\ getr R 7 = zw (S + 5308)
  /\ getr R 27 = zw (S + 3008) /\ getr R 18 = zw T /\ getr R 26 = zw 2147450880
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300) /\ getr R 9 = zw sa
  /\ getr R 24 = zw (S + 5304) /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880).
Definition NP : list (Z * expr) :=
  [(5, EVar 35); (29, EVar 36); (13, EAdd (EVar 32) (ELit 3012));
   (6, EAdd (EShr (EAdd (EVar 32) (ELit 3012)) 3) (ELit 2147450880)); (12, ELit 1);
   (7, EAdd (EVar 32) (ELit 5308)); (27, EAdd (EVar 32) (ELit 3008)); (18, EVar 33); (26, ELit 2147450880);
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (11, EAdd (EVar 32) (ELit 5300));
   (9, EVar 37); (24, EAdd (EVar 32) (ELit 5304));
   (30, EAdd (EShr (EAdd (EVar 32) (ELit 5304)) 3) (ELit 2147450880))].
(* EVar 32 S, 33 T, 34 the block's own (k / heap_max), 35 n, 36 node, 37 sa, 38 v / m *)
Definition VBn : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 2 ^ 63);
   (38%nat, 600)].

(* +0x9ac: heap[k] = v, pqremove's last store *)
Definition NX1 : Z := (addr! (AddrA.f_build_tree + 0x9b0)).
Definition btCn0 : cfg := CFG FB [] [EVar 1%nat] [NX1] [].

Lemma n_x0A : forall regs m1 m FC DL h hl HM DP BC OL SL MC node n v k,
  CI m1 m (U FC DL h hl HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  0 <= node < 600 -> 0 <= n < 600 -> 0 <= v < 600 -> 1 <= k <= 572 ->
  RXA regs node n v k ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x9ac)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x9b0)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC DL (arr_set h k v) hl HM DP BC OL SL MC)
    /\ NREGS R node n
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL h hl HM DP BC OL SL MC node n v k HC HZ Hnode Hn Hv Hk HR0.
  open_ci HC HZ.
  destruct HR0 as (P14 & P21 & P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30).
  run btCn0 VBn 10%nat (@nil bool) (@nil (option expr))
      (NP ++ [(14, EAdd (EAdd (EVar 32) (ELit 3008)) (EShl (EVar 34) 2)); (21, EVar 38)])
      [S; T; k; n; node; sa; v] FC DL h DP BC.
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHeap k]
    ltac:(split; [unfold NREGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* +0x9b0 .. +0x9f0: m = heap[1], heap[          ] = n *)
Definition NX2 : Z := (addr! (AddrA.f_build_tree + 0x9f0)).
Definition btCn1 : cfg := CFG FB [] [EVar 1%nat] [NX2] [].
Definition N1REGS (R : bvmap 5 word) (node n m_ : Z) : Prop := NREGS R node n /\ getr R 19 = zw m_.

Lemma n_1A : forall regs m1 m FC DL h hl HM DP BC OL SL MC node n,
  CI m1 m (U FC DL h hl HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE -> arr_len h = 573 ->
  0 <= node < 600 -> 0 <= n < 600 -> 0 <= arr_get h 1 < 573 -> 3 <= HM <= 573 ->
  NREGS regs node n ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x9b0)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x9f0)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC DL (arr_set h (HM - 1) n) hl (HM - 1) DP BC OL SL MC)
    /\ N1REGS R node n (arr_get h 1)
    /\ (forall r : reg, reg_in r [10; 14; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL h hl HM DP BC OL SL MC node n HC HZ HLh Hnode Hn Hm Hhm HR0.
  open_ci HC HZ.
  destruct HR0 as (P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30).
  assert (V1 : hv h 1 = arr_get h 1) by (apply hv_get; lia).
  run btCn1 VBn 30%nat [false; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (ELit 1)); RVal (EVar 34); RVal (ELit 0)]
      NP [S; T; HM; n; node; sa; 0] FC DL h DP BC.
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHm; KHeap (HM - 1)]
    ltac:(split; [unfold N1REGS, NREGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* +0x9f0 .. +0xa1c: heap[          ] = m *)
Definition NX3 : Z := (addr! (AddrA.f_build_tree + 0xa1c)).
Definition btCn2 : cfg := CFG FB [] [EVar 1%nat] [NX3] [].

Lemma n_2A : forall regs m1 m FC DL h hl HM DP BC OL SL MC node n m_,
  CI m1 m (U FC DL h hl HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  0 <= node < 600 -> 0 <= n < 600 -> 0 <= m_ < 600 -> 2 <= HM <= 572 ->
  N1REGS regs node n m_ ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x9f0)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0xa1c)) : word) m' s6a_rom)
    /\ CI m1 m' (U FC DL (arr_set h (HM - 1) m_) hl (HM - 1) DP BC OL SL MC)
    /\ N1REGS R node n m_
    /\ (forall r : reg, reg_in r [10; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ HC HZ Hnode Hn Hm Hhm HR0.
  open_ci HC HZ.
  destruct HR0 as ((P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30) & P19).
  run btCn2 VBn 30%nat [false] [RVal (EVar 34); RVal (ELit 0)]
      (NP ++ [(19, EVar 38)]) [S; T; HM; n; node; sa; m_] FC DL h DP BC.
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHm; KHeap (HM - 1)]
    ltac:(split; [unfold N1REGS, NREGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* +0xa1c ..: the node's Freq, depth, the two Dad links, heap[1] = node, heap_len's reload; to the third copy's set-up
   (+0xb38) when heap_len >= 2, else to its heap[1] = v store (+0xd90) *)
Definition N3REGS (R : bvmap 5 word) (hl' node : Z) : Prop :=
  getr R 16 = zw hl' /\ getr R 29 = zw node /\ getr R 13 = zw (S + 3012)
  /\ getr R 6 = zw ((S + 3012) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw 1 /\ getr R 7 = zw (S + 5308)
  /\ getr R 27 = zw (S + 3008) /\ getr R 18 = zw T /\ getr R 26 = zw 2147450880
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300) /\ getr R 9 = zw sa
  /\ getr R 24 = zw (S + 5304) /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880)
  (* the third copy's v = node: &tree[node]'s shadow byte, &depth[node] and its shadow byte *)
  /\ getr R 22 = zw ((T + 4 * node) / 2 ^ 3 + 2147450880) /\ getr R 15 = zw (S + 5308 + node)
  /\ getr R 5 = zw ((S + 5308 + node) / 2 ^ 3 + 2147450880).
Definition N3QREGS (R : bvmap 5 word) (hl' node : Z) : Prop :=
  N3REGS R hl' node /\ getr R 14 = zw (T + 4 * node).
Definition N3XREGS (R : bvmap 5 word) (hl' node : Z) : Prop :=
  N3REGS R hl' node /\ getr R 17 = zw 1 /\ getr R 14 = zw (S + 3012).

Definition NQ3 : Z := (addr! (AddrA.f_build_tree + 0xb38)).
Definition NX3b : Z := (addr! (AddrA.f_build_tree + 0xd90)).
Definition btCn3 : cfg := CFG FB [] [EVar 1%nat] [NQ3; NX3b] [].
Definition CLOBN3 : list reg := [5; 10; 14; 15; 16; 17; 19; 21; 22]%bv.

Local Ltac ceqn :=
  first [ reflexivity
        | f_equal; bt_nf; bt_vfix;
          first [ reflexivity | lia | rewrite wrap16_sx_add1; reflexivity | rewrite wrap16_sx_add2; reflexivity
                | rewrite wrap16_sx_add1; f_equal; lia
                | unfold BuildTree6u_5.dmax;
                  repeat match goal with |- context [if ?a <=? ?b then _ else _] => destruct (Z.leb_spec a b) end;
                  repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [reflexivity | f_equal; lia | lia] ] ].

Local Ltac finn Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceqn
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
                 | tregs ]
      end
  end.

Lemma n_3A : forall regs m1 m FC DL h hl HM DP BC OL SL MC node n m_,
  CI m1 m (U FC DL h hl HM DP BC OL SL MC) -> shz0 s6a_segs m1 S dsl_SIZE ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536) -> (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256) ->
  arr_len FC = tsize t -> arr_len DP = 573 -> arr_len DL = tsize t ->
  0 <= node < tsize t -> 0 <= n < tsize t -> 0 <= m_ < tsize t -> 1 <= hl <= 571 ->
  N1REGS regs node n m_ ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0xa1c)) : word) m s6a_rom)
            (mkst R (if 2 <=? hl then ((waddr! (AddrA.f_build_tree + 0xb38)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0xd90)) : word)) m' s6a_rom)
    /\ CI m1 m' (U (arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)))
                   (arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node)) (arr_set h 1 node) hl HM
                   (arr_set DP node (wrap8 (BuildTree6u_5.dmax DP n m_ + 1))) BC OL SL MC)
    /\ (if 2 <=? hl then N3QREGS R hl node else N3XREGS R hl node)
    /\ (forall r : reg, reg_in r CLOBN3 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC DL h hl HM DP BC OL SL MC node n m_ HC HZ RFC RDP LFC LDP LDL Hnode Hn Hm Hhl HR0.
  open_ci HC HZ.
  destruct HR0 as ((P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30) & P19).
  assert (PFn : pb FC n = arr_get FC n)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PFm : pb FC m_ = arr_get FC m_)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDn : wb DP n = arr_get DP n)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  assert (PDm : wb DP m_ = arr_get DP m_)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  pose proof (RDP n ltac:(lia)) as Rdn. pose proof (RDP m_ ltac:(lia)) as Rdm.
  destruct (Z.ltb_spec (arr_get DP m_) (arr_get DP n)) as [Cd|Cd];
    destruct (Z.leb_spec 2 hl) as [Ch|Ch].
  - run btCn3 VBn 100%nat [false; false; false; false; false; true; false; false; false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (ELit 0); RVal (EApp1 0 (EVar 38));
         RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35)); RVal (EApp1 3 (EVar 38)); RVal (ELit 0);
         RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34)]
        (NP ++ [(19, EVar 38)]) [S; T; hl; n; node; sa; m_] FC DL h DP BC.
    finn Hms HR Hfr HB HRC HAG MS MP MF HFf [KFc node; KDepth node; KDl m_; KDl n; KHeap 1]
      ltac:(split; [unfold N3QREGS, N3REGS; bt_regs_of HR Hfr; try (f_equal; f_equal; f_equal; lia) | bt_fr_weak Hfr]).
  - run btCn3 VBn 100%nat [false; false; false; false; false; true; false; false; false; false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (ELit 0); RVal (EApp1 0 (EVar 38));
         RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35)); RVal (EApp1 3 (EVar 38)); RVal (ELit 0);
         RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0)]
        (NP ++ [(19, EVar 38)]) [S; T; hl; n; node; sa; m_] FC DL h DP BC.
    finn Hms HR Hfr HB HRC HAG MS MP MF HFf [KFc node; KDepth node; KDl m_; KDl n; KHeap 1]
      ltac:(split; [unfold N3XREGS, N3REGS; bt_regs_of HR Hfr; try (f_equal; f_equal; f_equal; lia) | bt_fr_weak Hfr]).
  - run btCn3 VBn 100%nat [false; false; false; false; false; false; false; false; false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (ELit 0); RVal (EApp1 0 (EVar 38));
         RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35)); RVal (EApp1 3 (EVar 38)); RVal (ELit 0);
         RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34)]
        (NP ++ [(19, EVar 38)]) [S; T; hl; n; node; sa; m_] FC DL h DP BC.
    finn Hms HR Hfr HB HRC HAG MS MP MF HFf [KFc node; KDepth node; KDl m_; KDl n; KHeap 1]
      ltac:(split; [unfold N3QREGS, N3REGS; bt_regs_of HR Hfr; try (f_equal; f_equal; f_equal; lia) | bt_fr_weak Hfr]).
  - run btCn3 VBn 100%nat [false; false; false; false; false; false; false; false; false; false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (ELit 0); RVal (EApp1 0 (EVar 38));
         RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35)); RVal (EApp1 3 (EVar 38)); RVal (ELit 0);
         RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0)]
        (NP ++ [(19, EVar 38)]) [S; T; hl; n; node; sa; m_] FC DL h DP BC.
    finn Hms HR Hfr HB HRC HAG MS MP MF HFf [KFc node; KDepth node; KDl m_; KDl n; KHeap 1]
      ltac:(split; [unfold N3XREGS, N3REGS; bt_regs_of HR Hfr; try (f_equal; f_equal; f_equal; lia) | bt_fr_weak Hfr]).
Qed.

End Walk.
End FXG.
