(*            (shared C5               , rules               ):                         ,                 11-15 text                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 5: the main loop's pqremove (+0x6d4 ..):
   n = heap[1], heap[1] = heap[heap_len--], then pqdownheap(s, tree, 1) INLINED (the second copy; U calls it). The
   blocks r_pro1 / r_pro2 (the removal; split before heap[heap_len]'s read, as symex keeps one hull for S's accesses
   heap[1] .. heap_len), then the copy's selection / test / move, as part 4's. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require BuildTree6u_1 BuildTree6u_2 BuildTree6u_pq.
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

Section Rm.
Variables (FC DL : arr) (HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation W h hl := (U FC DL h hl HM DP BC OL SL MC).

(* the main loop's head, +0x6d4: heap_len, node, &heap[1] and its shadow byte, 1, &depth, &heap, the tree, the shadow
   base, &heap_len and its shadow byte, sa, &heap_max and its shadow byte *)
Definition MREGS (R : bvmap 5 word) (hl node : Z) : Prop :=
  getr R 15 = zw hl /\ getr R 29 = zw node /\ getr R 13 = zw (S + 3012)
  /\ getr R 6 = zw ((S + 3012) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw 1 /\ getr R 7 = zw (S + 5308)
  /\ getr R 27 = zw (S + 3008) /\ getr R 18 = zw T /\ getr R 26 = zw 2147450880
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300) /\ getr R 9 = zw sa
  /\ getr R 24 = zw (S + 5304) /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880).

Definition MP0 : list (Z * expr) :=
  [(15, EVar 34); (29, EVar 35); (13, EAdd (EVar 32) (ELit 3012));
   (6, EAdd (EShr (EAdd (EVar 32) (ELit 3012)) 3) (ELit 2147450880)); (12, ELit 1);
   (7, EAdd (EVar 32) (ELit 5308)); (27, EAdd (EVar 32) (ELit 3008)); (18, EVar 33); (26, ELit 2147450880);
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (11, EAdd (EVar 32) (ELit 5300));
   (9, EVar 36); (24, EAdd (EVar 32) (ELit 5304));
   (30, EAdd (EShr (EAdd (EVar 32) (ELit 5304)) 3) (ELit 2147450880))].

(* after the removal's first half, +0x6f4: n = heap[1], heap_len - 1, 4 heap_len *)
Definition R1REGS (R : bvmap 5 word) (hl node n : Z) : Prop :=
  MREGS R hl node /\ getr R 5 = zw n /\ getr R 16 = zw (hl - 1) /\ getr R 14 = zw (hl * 4).

Definition RP1 : Z := (addr! (AddrA.f_build_tree + 0x6f4)).
Definition btCr1 : cfg := CFG FB [] [EVar 1%nat] [RP1] [].
(* EVar 32 S, 33 T, 34 heap_len, 35 node, 36 sa *)
Definition VBr : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 2 ^ 63)].
Definition CLOBR1 : list reg := [5; 10; 14; 16]%bv.

Lemma r_pro1A : forall regs m1 m h hl node,
  CI m1 m (W h hl) -> shz0 s6a_segs m1 S dsl_SIZE -> arr_len h = 573 -> 2 <= hl <= 572 -> 0 <= node < 600 ->
  0 <= arr_get h 1 < 573 ->
  MREGS regs hl node ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x6d4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x6f4)) : word) m' s6a_rom)
    /\ CI m1 m' (W h (hl - 1))
    /\ R1REGS R hl node (arr_get h 1)
    /\ (forall r : reg, reg_in r CLOBR1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl node HC HZ HLh Hhl Hnode Hh1 HR0.
  open_ci HC HZ.
  destruct HR0 as (P15 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30).
  assert (V1 : hv h 1 = arr_get h 1) by (apply hv_get; lia).
  run btCr1 VBr 30%nat [false; false] [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (ELit 1))]
      MP0 [S; T; hl; node; sa] FC DL h DP BC.
  bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHl]
    ltac:(split; [unfold R1REGS, MREGS; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
  all: rewrite szwrap_small by lia; lia.
Qed.

(* the removal's second half, +0x6f4: v = heap[heap_len], heap[1] = v; to the copy's inner head (+0x74c: j = 2,
   k = 1) when heap_len >= 3, else to heap[1] = v's store (+0x9ac) with k = 1 *)
Definition RHA (R : bvmap 5 word) (hl' node n v j k : Z) : Prop :=
  getr R 22 = zw j /\ getr R 16 = zw hl' /\ getr R 19 = zw k /\ getr R 21 = zw v /\ getr R 15 = zw (T + 4 * v)
  /\ getr R 14 = zw (S + 5308 + v) /\ getr R 5 = zw n /\ getr R 29 = zw node /\ getr R 13 = zw (S + 3012)
  /\ getr R 6 = zw ((S + 3012) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw 1 /\ getr R 7 = zw (S + 5308)
  /\ getr R 27 = zw (S + 3008) /\ getr R 18 = zw T /\ getr R 26 = zw 2147450880
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300) /\ getr R 9 = zw sa
  /\ getr R 24 = zw (S + 5304) /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880).
(* at heap[k] = v's store, +0x9ac: &heap[k], k, v, n and MREGS's others but heap_len's *)
Definition RXA (R : bvmap 5 word) (node n v k : Z) : Prop :=
  getr R 14 = zw (S + 3008 + 4 * k) /\ getr R 21 = zw v /\ getr R 5 = zw n
  /\ getr R 29 = zw node /\ getr R 13 = zw (S + 3012)
  /\ getr R 6 = zw ((S + 3012) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw 1 /\ getr R 7 = zw (S + 5308)
  /\ getr R 27 = zw (S + 3008) /\ getr R 18 = zw T /\ getr R 26 = zw 2147450880
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300) /\ getr R 9 = zw sa
  /\ getr R 24 = zw (S + 5304) /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880).

Definition RI2 : Z := (addr! (AddrA.f_build_tree + 0x74c)).
Definition RX2 : Z := (addr! (AddrA.f_build_tree + 0x9ac)).
Definition btCr2 : cfg := CFG FB [] [EVar 1%nat] [RI2; RX2] [].
(* EVar 32 S, 33 T, 34 heap_len, 35 node, 36 sa, 37 n *)
Definition VBr2 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 2 ^ 63); (37%nat, 600)].
Definition MP2 : list (Z * expr) := MP0 ++ [(5, EVar 37); (14, EShl (EVar 34) 2)].
Definition CLOBR2 : list reg := [10; 14; 15; 17; 19; 21; 22]%bv.

Lemma r_pro2A : forall regs m1 m h hl node n,
  CI m1 m (W h (hl - 1)) -> shz0 s6a_segs m1 S dsl_SIZE -> arr_len h = 573 -> 2 <= hl <= 572 ->
  0 <= node < 600 -> 0 <= n < 600 -> 0 <= arr_get h hl < 573 ->
  R1REGS regs hl node n ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x6f4)) : word) m s6a_rom)
            (mkst R (if 3 <=? hl then ((waddr! (AddrA.f_build_tree + 0x74c)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x9ac)) : word)) m' s6a_rom)
    /\ CI m1 m' (W (arr_set h 1 (arr_get h hl)) (hl - 1))
    /\ (if 3 <=? hl then RHA R (hl - 1) node n (arr_get h hl) 2 1 else RXA R node n (arr_get h hl) 1)
    /\ (forall r : reg, reg_in r CLOBR2 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl node n HC HZ HLh Hhl Hnode Hn Hhv HR0.
  open_ci HC HZ.
  destruct HR0 as ((P15 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11 & P9 & P24 & P30) & P5 & P16 & P14).
  assert (Vhl : hv h hl = arr_get h hl) by (apply hv_get; lia).
  destruct (Z.leb_spec 3 hl) as [Ch|Ch].
  - run btCr2 VBr2 30%nat [false; true] [RVal (ELit 0); RVal (EApp1 2 (EVar 34))]
        MP2 [S; T; hl; node; sa; n] FC DL h DP BC.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHeap 1]
      ltac:(split; [unfold RHA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
    all: cbn [BuildTree6u_1.stF]; rewrite Vhl; reflexivity.
  - run btCr2 VBr2 30%nat [false; false; true] [RVal (ELit 0); RVal (EApp1 2 (EVar 34)); RVal (ELit 0)]
        MP2 [S; T; hl; node; sa; n] FC DL h DP BC.
    bt_blk_fin Hms HB HRC HAG MS MP MF HFf [KHeap 1]
      ltac:(split; [unfold RXA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
    all: cbn [BuildTree6u_1.stF]; rewrite Vhl; reflexivity.
Qed.

(* ---------------- the copy's selection, +0x74c .. +0x818: x17 = x22 = sel h j ---------------- *)
Lemma lor_even1' : forall k, Z.lor (2 * k) 1 = 2 * k + 1.
Proof using S sa.   (*              arity as published (About old / new) under LiaFastL *)
  intros k.
  assert (L : Z.land (2 * k) 1 = 0).
  { replace 1 with (Z.ones 1) by reflexivity. rewrite Z.land_ones by lia. rewrite Z.pow_1_r.
    rewrite Z.mul_comm. apply Z.mod_mul. lia. }
  rewrite <- (Z.lxor_lor _ _ L). rewrite <- (Z.add_nocarry_lxor _ _ L). reflexivity.
Qed.

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.

Local Ltac node h i V R PF PD :=
  assert (R : 0 <= arr_get h i < tsize t) by (match goal with Hr : BuildTree6u_pq.PQ _ _ h |- _ => apply Hr; lia end);
  assert (V : hv h i = arr_get h i) by (apply hv_get; lia);
  assert (PF : pb FC (arr_get h i) = arr_get FC (arr_get h i))
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]);
  assert (PD : wb DP (arr_get h i) = arr_get DP (arr_get h i))
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).

Definition RMA (R : bvmap 5 word) (node n v j' k : Z) : Prop :=
  getr R 17 = zw j' /\ getr R 22 = zw j' /\ getr R 19 = zw k /\ getr R 21 = zw v /\ getr R 15 = zw (T + 4 * v)
  /\ getr R 14 = zw (S + 5308 + v) /\ getr R 5 = zw n /\ getr R 29 = zw node /\ getr R 13 = zw (S + 3012)
  /\ getr R 6 = zw ((S + 3012) / 2 ^ 3 + 2147450880) /\ getr R 12 = zw 1 /\ getr R 7 = zw (S + 5308)
  /\ getr R 27 = zw (S + 3008) /\ getr R 18 = zw T /\ getr R 26 = zw 2147450880
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 11 = zw (S + 5300) /\ getr R 9 = zw sa
  /\ getr R 24 = zw (S + 5304) /\ getr R 30 = zw ((S + 5304) / 2 ^ 3 + 2147450880).

Definition RS2 : Z := (addr! (AddrA.f_build_tree + 0x818)).
Definition btCr3 : cfg := CFG FB [] [EVar 1%nat] [RS2] [].
(* EVar 32 S, 33 T, 34 j, 35 v, 36 k, 37 heap_len *)
Definition VBr3 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 600)].
Definition PPr3 : list (Z * expr) :=
  [(22, EVar 34); (16, EVar 37); (19, EVar 36); (21, EVar 35); (15, EAdd (EVar 33) (EShl (EVar 35) 2));
   (14, EAdd (EAdd (EVar 32) (ELit 5308)) (EVar 35)); (7, EAdd (EVar 32) (ELit 5308));
   (27, EAdd (EVar 32) (ELit 3008)); (18, EVar 33); (26, ELit 2147450880)].
Definition CLOBR3 : list reg := [1; 10; 16; 17; 22; 23; 25]%bv.

Lemma r_hA : forall regs m1 m h hl' node n v j k,
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  RHA regs hl' node n v j k -> 1 <= k -> j = 2 * k -> j <= hl' -> hl' <= 572 -> 0 <= v < tsize t ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x74c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x818)) : word) m s6a_rom)
    /\ RMA R node n v (BuildTree6u_pq.sel FC hl' DP h j) k
    /\ (forall r : reg, reg_in r CLOBR3 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl' node n v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hhl Hv.
  open_ci HC HZ.
  destruct HR0 as (P22 & P16 & P19 & P21 & P15 & P14 & P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11
                   & P9 & P24 & P30).
  node h j Vj Rj PFj PDj.
  unfold BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j hl') as [Cj|Cj]; cbn [andb].
  - node h (j + 1) Vj1 Rj1 PFj1 PDj1.
    pose proof (lor_even1' k) as Hor. rewrite <- Hjk in Hor.
    assert (S2j : stF FC DL h DP BC 2 j = arr_get h j) by (cbn [BuildTree6u_1.stF]; exact Vj).
    assert (S2j1 : stF FC DL h DP BC 2 (j + 1) = arr_get h (j + 1)) by (cbn [BuildTree6u_1.stF]; exact Vj1).
    unfold BuildTree6u_pq.smal.
    destruct (Z.ltb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C1|C1]; cbn [orb].
    + run btCr3 VBr3 40%nat [false; false; false; false; false; false]
          [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (EVar 34)))]
          PPr3 [S; T; j; v; k; hl'] FC DL h DP BC.
      bt_blk_nomem Hms ltac:(split; [unfold RMA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
    + destruct (Z.eqb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C2|C2]; cbn [andb].
      * destruct (Z.leb_spec (arr_get DP (arr_get h (j + 1))) (arr_get DP (arr_get h j))) as [C3|C3].
        -- run btCr3 VBr3 50%nat [false; false; false; false; false; true; false; false; false; true]
              [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 3 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 3 (EApp1 2 (EVar 34)))]
              PPr3 [S; T; j; v; k; hl'] FC DL h DP BC.
           bt_blk_nomem Hms ltac:(split; [unfold RMA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
        -- run btCr3 VBr3 50%nat [false; false; false; false; false; true; false; false; false; false]
              [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 3 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 3 (EApp1 2 (EVar 34)))]
              PPr3 [S; T; j; v; k; hl'] FC DL h DP BC.
           bt_blk_nomem Hms ltac:(split; [unfold RMA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
      * run btCr3 VBr3 40%nat [false; false; false; false; false; true; true]
            [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34)))]
            PPr3 [S; T; j; v; k; hl'] FC DL h DP BC.
        bt_blk_nomem Hms ltac:(split; [unfold RMA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
  - run btCr3 VBr3 20%nat [true] (@nil (option expr)) PPr3 [S; T; j; v; k; hl'] FC DL h DP BC.
    bt_blk_nomem Hms ltac:(split; [unfold RMA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* ---------------- the copy's test and move, +0x818: break / exit to heap[k] = v's store (+0x9ac), else on ---------------- *)
Definition btCr4 : cfg := CFG FB [] [EVar 1%nat] [RI2; RX2] [].
Definition PPr4 : list (Z * expr) :=
  [(17, EVar 34); (22, EVar 34); (19, EVar 36); (21, EVar 35); (15, EAdd (EVar 33) (EShl (EVar 35) 2));
   (14, EAdd (EAdd (EVar 32) (ELit 5308)) (EVar 35)); (7, EAdd (EVar 32) (ELit 5308));
   (27, EAdd (EVar 32) (ELit 3008)); (18, EVar 33); (11, EAdd (EVar 32) (ELit 5300));
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (26, ELit 2147450880)].
Definition CLOBR4 : list reg := [10; 14; 16; 17; 19; 22; 23]%bv.

Local Ltac ceqr := first [ reflexivity | f_equal; bt_nf; bt_vfix; first [reflexivity | lia] ].

Local Ltac finr Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceqr
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
                 | tregs ]
      end
  end.
Local Ltac finr0 Hms HB HRC HAG MF tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | tregs ]
  end.

Lemma r_mA : forall regs m1 m h hl' node n v j' k,
  CI m1 m (W h hl') -> shz0 s6a_segs m1 S dsl_SIZE -> BuildTree6u_pq.PQ t hl' h -> arr_len h = 573 ->
  RMA regs node n v j' k -> 1 <= k < j' -> j' <= hl' -> hl' <= 572 -> 0 <= v < tsize t ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x818)) : word) m s6a_rom)
            (mkst R (if BuildTree6u_pq.smal FC DP v (arr_get h j') then ((waddr! (AddrA.f_build_tree + 0x9ac)) : word)
                     else if 2 * j' <=? hl' then ((waddr! (AddrA.f_build_tree + 0x74c)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x9ac)) : word)) m' s6a_rom)
    /\ CI m1 m' (W (if BuildTree6u_pq.smal FC DP v (arr_get h j') then h else arr_set h k (arr_get h j')) hl')
    /\ (if BuildTree6u_pq.smal FC DP v (arr_get h j') then RXA R node n v k
        else if 2 * j' <=? hl' then RHA R hl' node n v (2 * j') j' else RXA R node n v j')
    /\ (forall r : reg, reg_in r CLOBR4 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h hl' node n v j' k HC HZ HPQ HLh HR0 Hk Hj Hhl Hv.
  open_ci HC HZ.
  destruct HR0 as (P17 & P22 & P19 & P21 & P15 & P14 & P5 & P29 & P13 & P6 & P12 & P7 & P27 & P18 & P26 & P28 & P11
                   & P9 & P24 & P30).
  node h j' Vj Rj PFj PDj.
  assert (S2j : stF FC DL h DP BC 2 j' = arr_get h j') by (cbn [BuildTree6u_1.stF]; exact Vj).
  assert (PFv : pb FC v = arr_get FC v)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDv : wb DP v = arr_get DP v)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  unfold BuildTree6u_pq.smal.
  destruct (Z.ltb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C1|C1]; cbn [orb].
  - run btCr4 VBr3 40%nat [false; false; false; true; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
         RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0)]
        PPr4 [S; T; j'; v; k; hl'] FC DL h DP BC.
    finr0 Hms HB HRC HAG MF ltac:(split; [unfold RXA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
  - destruct (Z.eqb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C2|C2]; cbn [andb].
    + destruct (Z.leb_spec (arr_get DP v) (arr_get DP (arr_get h j'))) as [C3|C3].
      * run btCr4 VBr3 50%nat [false; false; false; false; false; false; false; true; true]
            [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
             RVal (EApp1 3 (EApp1 2 (EVar 34))); RVal (ELit 0)]
            PPr4 [S; T; j'; v; k; hl'] FC DL h DP BC.
        finr0 Hms HB HRC HAG MF ltac:(split; [unfold RXA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
      * destruct (Z.leb_spec (2 * j') hl') as [C4|C4].
        -- run btCr4 VBr3 60%nat [false; false; false; false; false; false; false; false; false; false; true]
              [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
               RVal (EApp1 3 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
              PPr4 [S; T; j'; v; k; hl'] FC DL h DP BC.
           finr Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
             ltac:(split; [unfold RHA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
        -- run btCr4 VBr3 60%nat [false; false; false; false; false; false; false; false; false; false; false; false]
              [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
               RVal (EApp1 3 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0)]
              PPr4 [S; T; j'; v; k; hl'] FC DL h DP BC.
           finr Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
             ltac:(split; [unfold RXA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
    + destruct (Z.leb_spec (2 * j') hl') as [C4|C4].
      * run btCr4 VBr3 60%nat [false; false; false; false; true; false; false; true]
            [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
            PPr4 [S; T; j'; v; k; hl'] FC DL h DP BC.
        finr Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
          ltac:(split; [unfold RHA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
      * run btCr4 VBr3 60%nat [false; false; false; false; true; false; false; false; false]
            [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0)]
            PPr4 [S; T; j'; v; k; hl'] FC DL h DP BC.
        finr Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
          ltac:(split; [unfold RXA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

End Rm.
End Walk.
End FXG.
