(*            (shared C5               , rules               ):                         ,                 11-15 text                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan trees.c,          ): build_tree on the dsl ASan image, part 4: the pqdownheap set-up loop
   (+0x39c .. +0x68c), for n = heap_len / 2 down to 1, with pqdownheap(s, tree, n) INLINED (U calls it; D6U/
   BuildTree6u_pq / pq2 prove it once there). The blocks: q_proA (v = heap[n], j = 2n, the inner loop's head or its
   exit), q_hA (the child: sel, through smaller(heap[j+1], heap[j])), q_mA (smaller(v, heap[sel]) breaks, else
   heap[k] = heap[sel] and k = sel), q_xA (heap[k] = v, n--). U's model: BuildTree6u_pq's smal / sel / PQ. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtA_3.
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

Local Abbreviation Q0REGS := (BtA_3.Q0REGS S sa t).
Local Abbreviation pqF := BuildTree6u_pq.pqF.

Section Pq.
Variables (FC DL : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation W h := (U FC DL h HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis Hhl : 1 <= HL <= 572.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.

Local Abbreviation smal := (BuildTree6u_pq.smal FC DP).
Local Abbreviation sel := (BuildTree6u_pq.sel FC HL DP).
Local Abbreviation PQ := (BuildTree6u_pq.PQ t HL).

Local Ltac node h i V R PF PD :=
  assert (R : 0 <= arr_get h i < tsize t) by (match goal with Hr : PQ h |- _ => apply Hr; lia end);
  assert (V : hv h i = arr_get h i) by (apply hv_get; lia);
  assert (PF : pb FC (arr_get h i) = arr_get FC (arr_get h i))
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]);
  assert (PD : wb DP (arr_get h i) = arr_get DP (arr_get h i))
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).

(* the loop's invariant registers: &depth, &heap, the tree, &heap_len and its shadow byte, the shadow base, 1, the
   outer n, sa *)
Definition QBA (R : bvmap 5 word) (n : Z) : Prop :=
  getr R 12 = zw (S + 5308) /\ getr R 27 = zw (S + 3008) /\ getr R 18 = zw T /\ getr R 11 = zw (S + 5300)
  /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw 2147450880 /\ getr R 5 = zw 1
  /\ getr R 6 = zw n /\ getr R 9 = zw sa.
(* the inner loop's head, +0x3e4: j, heap_len, k, v, &depth[v], &tree[v] *)
Definition QHA (R : bvmap 5 word) (n v j k : Z) : Prop :=
  QBA R n /\ getr R 19 = zw j /\ getr R 10 = zw HL /\ getr R 31 = zw k /\ getr R 7 = zw v
  /\ getr R 13 = zw (S + 5308 + v) /\ getr R 14 = zw (T + 4 * v).

Definition QI : Z := (addr! (AddrA.f_build_tree + 0x3e4)).
Definition btCq0 : cfg := CFG FB [] [EVar 1%nat] [QI] [].
(* EVar 32 S, 33 T, 34 n, 35 HL, 36 sa *)
Definition VBq0 : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 2 ^ 63)].
Definition PPq0 : list (Z * expr) :=
  [(10, EVar 34); (5, ELit 1); (12, EAdd (EVar 32) (ELit 5308)); (27, EAdd (EVar 32) (ELit 3008));
   (11, EAdd (EVar 32) (ELit 5300)); (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880));
   (26, ELit 2147450880); (18, EVar 33); (9, EVar 36)].
Definition CLOBQ : list reg := [6; 7; 10; 13; 14; 16; 19; 31]%bv.

(* +0x39c .. +0x3e4: k = n, v = heap[n], j = 2n <= heap_len (n <= heap_len / 2 in the set-up loop) *)
(* the outer loop's head, +0x39c: n and QBA's registers but the outer n's own (set at the head) *)
Definition QPRE (R : bvmap 5 word) (n : Z) : Prop :=
  getr R 10 = zw n /\ getr R 5 = zw 1 /\ getr R 12 = zw (S + 5308) /\ getr R 27 = zw (S + 3008)
  /\ getr R 11 = zw (S + 5300) /\ getr R 28 = zw ((S + 5300) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw 2147450880
  /\ getr R 18 = zw T /\ getr R 9 = zw sa.

Lemma QPRE_of_Q0 : forall R n FBa, Q0REGS R n FBa -> QPRE R n.
Proof.
  intros R n FBa (P10 & P5 & P12 & P27 & P14 & P15 & P9 & P26 & P25 & P28 & P11 & P18 & P16 & P20 & P24 & P30 & P29).
  repeat split; assumption.
Qed.

Lemma q_proA : forall regs m1 m h n,
  CI m1 m (W h) -> shz0 s6a_segs m1 S dsl_SIZE -> PQ h -> arr_len h = 573 -> 1 <= n -> 2 * n <= HL ->
  QPRE regs n ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x39c)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x3e4)) : word) m s6a_rom)
    /\ QHA R n (arr_get h n) (2 * n) n
    /\ (forall r : reg, reg_in r CLOBQ = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h n HC HZ HPQ HLh Hn Hjn HR0.
  open_ci HC HZ.
  destruct HR0 as (P10 & P5 & P12 & P27 & P11 & P28 & P26 & P18 & P9).
  node h n Vn Rn PFn PDn.
  run btCq0 VBq0 40%nat [false; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (EVar 34)); RVal (EVar 35)]
      PPq0 [S; T; n; HL; sa] FC DL h DP BC.
  bt_blk_nomem Hms ltac:(split; [unfold QHA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* j | 1 on an even j (the code's ori) *)
Lemma lor_even1 : forall k, Z.lor (2 * k) 1 = 2 * k + 1.
Proof using S sa.   (*              arity as published (About old / new) under LiaFastL *)
  intros k.
  assert (L : Z.land (2 * k) 1 = 0).
  { replace 1 with (Z.ones 1) by reflexivity. rewrite Z.land_ones by lia. rewrite Z.pow_1_r.
    rewrite Z.mul_comm. apply Z.mod_mul. lia. }
  rewrite <- (Z.lxor_lor _ _ L). rewrite <- (Z.add_nocarry_lxor _ _ L). reflexivity.
Qed.

(* the inner loop's selection, +0x3e4 .. +0x4b0: x16 = x19 = sel h j *)
Definition QMA (R : bvmap 5 word) (n v j' k : Z) : Prop :=
  QBA R n /\ getr R 16 = zw j' /\ getr R 19 = zw j' /\ getr R 31 = zw k /\ getr R 7 = zw v
  /\ getr R 13 = zw (S + 5308 + v) /\ getr R 14 = zw (T + 4 * v).

Definition QS : Z := (addr! (AddrA.f_build_tree + 0x4b0)).
Definition btCq1 : cfg := CFG FB [] [EVar 1%nat] [QS] [].
(* EVar 32 S, 33 T, 34 j, 35 v, 36 k, 37 HL, 38 n, 39 sa *)
Definition VBq1 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 600); (38%nat, 600);
   (39%nat, 2 ^ 63)].
Definition PPq1 : list (Z * expr) :=
  [(19, EVar 34); (10, EVar 37); (31, EVar 36); (7, EVar 35); (13, EAdd (EAdd (EVar 32) (ELit 5308)) (EVar 35));
   (14, EAdd (EVar 33) (EShl (EVar 35) 2)); (12, EAdd (EVar 32) (ELit 5308)); (27, EAdd (EVar 32) (ELit 3008));
   (18, EVar 33); (11, EAdd (EVar 32) (ELit 5300));
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (26, ELit 2147450880)].
Definition CLOBQ1 : list reg := [10; 15; 16; 19; 21; 22; 23]%bv.

Lemma q_hA : forall regs m1 m h n v j k,
  CI m1 m (W h) -> shz0 s6a_segs m1 S dsl_SIZE -> PQ h -> arr_len h = 573 ->
  QHA regs n v j k -> 1 <= k -> j = 2 * k -> j <= HL -> 0 <= v < tsize t -> 0 <= n < 600 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x3e4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x4b0)) : word) m s6a_rom)
    /\ QMA R n v (sel h j) k
    /\ (forall r : reg, reg_in r CLOBQ1 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h n v j k HC HZ HPQ HLh HR0 Hk Hjk Hj Hv Hn.
  open_ci HC HZ.
  destruct HR0 as ((P12 & P27 & P18 & P11 & P28 & P26 & P5 & P6 & P9) & P19 & P10 & P31 & P7 & P13 & P14).
  node h j Vj Rj PFj PDj.
  unfold BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j HL) as [Cj|Cj]; cbn [andb].
  - node h (j + 1) Vj1 Rj1 PFj1 PDj1.
    pose proof (lor_even1 k) as Hor. rewrite <- Hjk in Hor.
    assert (S2j : stF FC DL h DP BC 2 j = arr_get h j) by (cbn [BuildTree6u_1.stF]; exact Vj).
    assert (S2j1 : stF FC DL h DP BC 2 (j + 1) = arr_get h (j + 1)) by (cbn [BuildTree6u_1.stF]; exact Vj1).
    unfold BuildTree6u_pq.smal.
    destruct (Z.ltb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C1|C1]; cbn [orb].
    + run btCq1 VBq1 40%nat [false; false; false; false; false; false]
          [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
           RVal (EApp1 0 (EApp1 2 (EVar 34)))]
          PPq1 [S; T; j; v; k; HL; n; sa] FC DL h DP BC.
      bt_blk_nomem Hms ltac:(split; [unfold QMA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
    + destruct (Z.eqb_spec (arr_get FC (arr_get h (j + 1))) (arr_get FC (arr_get h j))) as [C2|C2]; cbn [andb].
      * destruct (Z.leb_spec (arr_get DP (arr_get h (j + 1))) (arr_get DP (arr_get h j))) as [C3|C3].
        -- run btCq1 VBq1 50%nat [false; false; false; false; false; true; false; false; false; true]
              [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 3 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 3 (EApp1 2 (EVar 34)))]
              PPq1 [S; T; j; v; k; HL; n; sa] FC DL h DP BC.
           bt_blk_nomem Hms ltac:(split; [unfold QMA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
        -- run btCq1 VBq1 50%nat [false; false; false; false; false; true; false; false; false; false]
              [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0);
               RVal (EApp1 3 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 3 (EApp1 2 (EVar 34)))]
              PPq1 [S; T; j; v; k; HL; n; sa] FC DL h DP BC.
           bt_blk_nomem Hms ltac:(split; [unfold QMA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
      * run btCq1 VBq1 40%nat [false; false; false; false; false; true; true]
            [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 34) (ELit 1))); RVal (ELit 0); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EAdd (EVar 34) (ELit 1)))); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34)))]
            PPq1 [S; T; j; v; k; HL; n; sa] FC DL h DP BC.
        bt_blk_nomem Hms ltac:(split; [unfold QMA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
  - run btCq1 VBq1 20%nat [true] (@nil (option expr)) PPq1 [S; T; j; v; k; HL; n; sa] FC DL h DP BC.
    bt_blk_nomem Hms ltac:(split; [unfold QMA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* the inner loop's test and move, +0x4b0: smaller(v, heap[j']) breaks (to +0x630 with x16 = k); else
   heap[k] = heap[j'], k = j', j = 2 j', and back to the head (+0x3e4) while j <= heap_len, else to +0x630 *)
Definition QXA (R : bvmap 5 word) (n v k : Z) : Prop :=
  QBA R n /\ getr R 16 = zw k /\ getr R 7 = zw v.

Definition QX : Z := (addr! (AddrA.f_build_tree + 0x630)).
Definition btCq2 : cfg := CFG FB [] [EVar 1%nat] [QI; QX] [].
Definition PPq2 : list (Z * expr) :=
  [(16, EVar 34); (19, EVar 34); (31, EVar 36); (7, EVar 35); (13, EAdd (EAdd (EVar 32) (ELit 5308)) (EVar 35));
   (14, EAdd (EVar 33) (EShl (EVar 35) 2)); (12, EAdd (EVar 32) (ELit 5308)); (27, EAdd (EVar 32) (ELit 3008));
   (18, EVar 33); (11, EAdd (EVar 32) (ELit 5300));
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (26, ELit 2147450880)].
Definition CLOBQ2 : list reg := [10; 15; 16; 19; 21; 22; 31]%bv.

Local Ltac ceqm := first [ reflexivity | f_equal; bt_nf; bt_vfix; first [reflexivity | lia] ].

Local Ltac finm Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdT HB M ks ltac:(bt_oth HFf);
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; ceqm
                          | split; [ bt_rod_tower HRC MS MP MF
                                   | split; [ bt_ag_tower HAG
                                            | intros x Hx; repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
                 | tregs ]
      end
  end.

Lemma q_mA : forall regs m1 m h n v j' k,
  CI m1 m (W h) -> shz0 s6a_segs m1 S dsl_SIZE -> PQ h -> arr_len h = 573 ->
  QMA regs n v j' k -> 1 <= k < j' -> j' <= HL -> 0 <= v < tsize t -> 0 <= n < 600 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x4b0)) : word) m s6a_rom)
            (mkst R (if smal v (arr_get h j') then ((waddr! (AddrA.f_build_tree + 0x630)) : word)
                     else if 2 * j' <=? HL then ((waddr! (AddrA.f_build_tree + 0x3e4)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x630)) : word)) m' s6a_rom)
    /\ CI m1 m' (W (if smal v (arr_get h j') then h else arr_set h k (arr_get h j')))
    /\ (if smal v (arr_get h j') then QXA R n v k
        else if 2 * j' <=? HL then QHA R n v (2 * j') j' else QXA R n v j')
    /\ (forall r : reg, reg_in r CLOBQ2 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h n v j' k HC HZ HPQ HLh HR0 Hk Hj Hv Hn.
  open_ci HC HZ.
  destruct HR0 as ((P12 & P27 & P18 & P11 & P28 & P26 & P5 & P6 & P9) & P16 & P19 & P31 & P7 & P13 & P14).
  node h j' Vj Rj PFj PDj.
  assert (S2j : stF FC DL h DP BC 2 j' = arr_get h j') by (cbn [BuildTree6u_1.stF]; exact Vj).
  assert (PFv : pb FC v = arr_get FC v)
    by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
  assert (PDv : wb DP v = arr_get DP v)
    by (apply (wb_get DP); [intros q Hq; apply RDP; rewrite <- LDP; exact Hq | rewrite LDP; lia]).
  unfold BuildTree6u_pq.smal.
  destruct (Z.ltb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C1|C1]; cbn [orb].
  - (* Freq v < Freq w: break *)
    run btCq2 VBq1 40%nat [false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
         RVal (EApp1 0 (EApp1 2 (EVar 34)))]
        PPq2 [S; T; j'; v; k; HL; n; sa] FC DL h DP BC.
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [ split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]]
               | split; [unfold QXA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr] ]
    end.
  - destruct (Z.eqb_spec (arr_get FC v) (arr_get FC (arr_get h j'))) as [C2|C2]; cbn [andb].
    + destruct (Z.leb_spec (arr_get DP v) (arr_get DP (arr_get h j'))) as [C3|C3].
      * (* equal Freq, depth v <= depth w: break *)
        run btCq2 VBq1 50%nat [false; false; false; false; false; false; false; true]
            [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
             RVal (EApp1 3 (EApp1 2 (EVar 34)))]
            PPq2 [S; T; j'; v; k; HL; n; sa] FC DL h DP BC.
        lazymatch type of Hms with
        | mstepsF _ _ _ (mkst ?R _ ?M _) =>
            exists R, M; split; [exact Hms|]; clear Hms;
            split; [ split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]]
                   | split; [unfold QXA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr] ]
        end.
      * (* equal Freq, depth v > depth w: move *)
        destruct (Z.leb_spec (2 * j') HL) as [C4|C4].
        -- run btCq2 VBq1 60%nat [false; false; false; false; false; false; false; false; false; false; true]
              [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
               RVal (EApp1 3 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
              PPq2 [S; T; j'; v; k; HL; n; sa] FC DL h DP BC.
           finm Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
             ltac:(split; [unfold QHA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
        -- run btCq2 VBq1 60%nat [false; false; false; false; false; false; false; false; false; false; false]
              [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
               RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 3 (EVar 35));
               RVal (EApp1 3 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
              PPq2 [S; T; j'; v; k; HL; n; sa] FC DL h DP BC.
           finm Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
             ltac:(split; [unfold QXA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
    + (* Freq v > Freq w: move *)
      destruct (Z.leb_spec (2 * j') HL) as [C4|C4].
      * run btCq2 VBq1 60%nat [false; false; false; false; true; false; false; true]
            [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
            PPq2 [S; T; j'; v; k; HL; n; sa] FC DL h DP BC.
        finm Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
          ltac:(split; [unfold QHA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
      * run btCq2 VBq1 60%nat [false; false; false; false; true; false; false; false]
            [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35)); RVal (EApp1 2 (EVar 34)); RVal (ELit 0);
             RVal (EApp1 0 (EApp1 2 (EVar 34))); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37)]
            PPq2 [S; T; j'; v; k; HL; n; sa] FC DL h DP BC.
        finm Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
          ltac:(split; [unfold QXA, QBA; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* the inner loop's exit, +0x630: heap[k] = v, n - 1; back to the outer head (+0x39c) while n > 1, else on to the
   main loop (+0x68c) *)
Definition QE : Z := (addr! (AddrA.f_build_tree + 0x68c)).
Definition QH0 : Z := (addr! (AddrA.f_build_tree + 0x39c)).
Definition btCq3 : cfg := CFG FB [] [EVar 1%nat] [QH0; QE] [].
(* EVar 32 S, 33 T, 34 k, 35 v, 36 n, 37 sa *)
Definition VBq3 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (36%nat, 600); (37%nat, 2 ^ 63)].
Definition PPq3 : list (Z * expr) :=
  [(16, EVar 34); (7, EVar 35); (6, EVar 36); (5, ELit 1); (12, EAdd (EVar 32) (ELit 5308));
   (27, EAdd (EVar 32) (ELit 3008)); (11, EAdd (EVar 32) (ELit 5300));
   (28, EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); (26, ELit 2147450880); (18, EVar 33);
   (9, EVar 37)].
Definition CLOBQ3 : list reg := [10; 13; 16]%bv.

Lemma q_xA : forall regs m1 m h n v k,
  CI m1 m (W h) -> shz0 s6a_segs m1 S dsl_SIZE -> QXA regs n v k -> 1 <= k <= HL -> 1 <= n < 600 -> 0 <= v < 600 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x630)) : word) m s6a_rom)
            (mkst R (if 1 <? n then ((waddr! (AddrA.f_build_tree + 0x39c)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x68c)) : word)) m' s6a_rom)
    /\ CI m1 m' (W (arr_set h k v))
    /\ QPRE R (n - 1)
    /\ (forall r : reg, reg_in r CLOBQ3 = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h n v k HC HZ HR0 Hk Hn Hv.
  open_ci HC HZ.
  destruct HR0 as ((P12 & P27 & P18 & P11 & P28 & P26 & P5 & P6 & P9) & P16 & P7).
  destruct (Z.ltb_spec 1 n) as [Cn|Cn].
  - run btCq3 VBq3 30%nat [false; true] [RVal (ELit 0)] PPq3 [S; T; k; v; n; sa] FC DL h DP BC.
    finm Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
      ltac:(split; [unfold QPRE; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
  - run btCq3 VBq3 30%nat [false; false] [RVal (ELit 0)] PPq3 [S; T; k; v; n; sa] FC DL h DP BC.
    finm Hms HR Hfr HB HRC HAG MS MP MF HFf [KHeap k]
      ltac:(split; [unfold QPRE; bt_regs_of HR Hfr | bt_fr_weak Hfr]).
Qed.

(* ---------------- the compositions, as U's pq2 q_inner / pq_run and 3's d_loop ---------------- *)
Lemma PQ_set : forall h k w, PQ h -> 0 <= w < tsize t -> PQ (arr_set h k w).
Proof.
  intros h k w HP Hw i Hi. rewrite arr_get_set.
  destruct ((k =? i) && arr_inb h k); [exact Hw | apply HP; exact Hi].
Qed.

Lemma sel_rangeA : forall h j, 1 <= j <= HL -> j <= sel h j <= HL /\ sel h j <= j + 1.
Proof.
  intros h j Hj. unfold BuildTree6u_pq.sel.
  destruct (Z.ltb_spec j HL); cbn [andb]; [destruct (BuildTree6u_pq.smal _ _ _ _)|]; lia.
Qed.

Lemma loop_S_selA : forall f h v k j, j <= HL ->
  pqdownheap_loop (Datatypes.S f) (W h) t v k j =
    if smal v (arr_get h (sel h j)) then (W h, k)
    else pqdownheap_loop f (W (arr_set h k (arr_get h (sel h j)))) t v (sel h j) (sel h j * 2).
Proof.
  intros f h v k j Hj. rewrite pqdownheap_loop_S. autorewrite with btupd.
  replace (j <=? HL) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  autorewrite with btupd. rewrite !BuildTree6u_pq.smaller_W. unfold BuildTree6u_pq.sel.
  destruct ((j <? HL) && smal (arr_get h (j + 1)) (arr_get h j)).
  - destruct (smal v (arr_get h (j + 1))); [reflexivity|]. autorewrite with btupd.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. reflexivity.
  - destruct (smal v (arr_get h j)); [reflexivity|]. autorewrite with btupd.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. reflexivity.
Qed.

Lemma q_innerA : forall fuel regs m1 m h n v j k,
  CI m1 m (W h) -> shz0 s6a_segs m1 S dsl_SIZE -> PQ h -> arr_len h = 573 ->
  QHA regs n v j k -> 1 <= k -> j = k * 2 -> j <= HL -> 0 <= v < tsize t -> 0 <= n < 600 ->
  HL < j * 2 ^ Z.of_nat fuel ->
  let '(s', k') := pqdownheap_loop fuel (W h) t v k j in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x3e4)) : word) m s6a_rom)
            (mkst R ((waddr! (AddrA.f_build_tree + 0x630)) : word) m' s6a_rom)
    /\ CI m1 m' (W (ds_heap s')) /\ PQ (ds_heap s') /\ arr_len (ds_heap s') = 573
    /\ QXA R n v k' /\ 1 <= k' <= HL
    /\ (forall r : reg, reg_in r (CLOBQ1 ++ CLOBQ2) = false -> getr R r = getr regs r).
Proof.
  induction fuel as [|f IH]; intros regs m1 m h n v j k HC HZ HPQ HLh HRg Hk Hjk Hj Hv Hn Hfuel.
  - exfalso. change (2 ^ Z.of_nat 0) with 1 in Hfuel. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hfuel by lia.
    rewrite loop_S_selA by lia.
    pose proof (sel_rangeA h j ltac:(lia)) as Hsel.
    destruct (q_hA regs m1 m h n v j k HC HZ HPQ HLh HRg Hk ltac:(lia) Hj Hv Hn) as (R1 & Hms1 & HM1 & Hfr1).
    assert (Rw : 0 <= arr_get h (sel h j) < tsize t) by (apply HPQ; lia).
    pose proof (q_mA R1 m1 m h n v (sel h j) k HC HZ HPQ HLh HM1 ltac:(lia) ltac:(lia) Hv Hn) as HB.
    destruct (smal v (arr_get h (sel h j))).
    + destruct HB as (R2 & m2 & Hms2 & HC2 & HX2 & Hfr2). autorewrite with btupd.
      exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HC2|]. split; [exact HPQ|]. split; [exact HLh|]. split; [exact HX2|]. split; [lia|].
      intros r Hr. apply reg_in_app in Hr as [Hr1 Hr2]. rewrite (Hfr2 r Hr2). exact (Hfr1 r Hr1).
    + destruct (Z.leb_spec (2 * sel h j) HL) as [C4|C4].
      * destruct HB as (R2 & m2 & Hms2 & HC2 & HR2 & Hfr2).
        specialize (IH R2 m1 m2 (arr_set h k (arr_get h (sel h j))) n v (2 * sel h j) (sel h j)
                       HC2 HZ (PQ_set h k _ HPQ Rw) ltac:(rewrite arr_len_set; exact HLh) HR2
                       ltac:(lia) ltac:(lia) C4 Hv Hn ltac:(nia)).
        replace (sel h j * 2) with (2 * sel h j) by lia.
        destruct (pqdownheap_loop f _ t v (sel h j) (2 * sel h j)) as [s' k'].
        destruct IH as (R3 & m3 & Hms3 & HC3 & HP3 & HL3 & HX3 & Hk3 & Hfr3).
        exists R3, m3. split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
        split; [exact HC3|]. split; [exact HP3|]. split; [exact HL3|]. split; [exact HX3|]. split; [exact Hk3|].
        intros r Hr. pose proof Hr as Hr0. apply reg_in_app in Hr as [Hr1 Hr2].
        rewrite (Hfr3 r Hr0), (Hfr2 r Hr2). exact (Hfr1 r Hr1).
      * destruct HB as (R2 & m2 & Hms2 & HC2 & HX2 & Hfr2).
        rewrite pqdownheap_loop_out by (autorewrite with btupd; lia). autorewrite with btupd.
        exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HC2|]. split; [exact (PQ_set h k _ HPQ Rw)|]. split; [rewrite arr_len_set; exact HLh|].
        split; [exact HX2|]. split; [lia|].
        intros r Hr. apply reg_in_app in Hr as [Hr1 Hr2]. rewrite (Hfr2 r Hr2). exact (Hfr1 r Hr1).
Qed.

Definition CLOBQA : list reg := CLOBQ ++ (CLOBQ1 ++ CLOBQ2) ++ CLOBQ3.

(* one outer iteration: pqdownheap(s, tree, n) inlined, then n - 1 *)
Lemma pq_runA : forall regs m1 m h n,
  CI m1 m (W h) -> shz0 s6a_segs m1 S dsl_SIZE -> PQ h -> arr_len h = 573 -> QPRE regs n ->
  1 <= n -> n * 2 <= HL ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x39c)) : word) m s6a_rom)
            (mkst R (if 1 <? n then ((waddr! (AddrA.f_build_tree + 0x39c)) : word)
                     else ((waddr! (AddrA.f_build_tree + 0x68c)) : word)) m' s6a_rom)
    /\ CI m1 m' (W (ds_heap (pqdownheap (W h) t n))) /\ PQ (ds_heap (pqdownheap (W h) t n))
    /\ arr_len (ds_heap (pqdownheap (W h) t n)) = 573
    /\ QPRE R (n - 1)
    /\ (forall r : reg, reg_in r CLOBQA = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m h n HC HZ HPQ HLh HR0 Hn1 Hn2.
  assert (Rv : 0 <= arr_get h n < tsize t) by (apply HPQ; lia).
  destruct (q_proA regs m1 m h n HC HZ HPQ HLh ltac:(lia) ltac:(lia) HR0) as (R1 & Hms1 & HQ1 & Hfr1).
  replace (2 * n) with (n * 2) in HQ1 by lia.
  unfold pqdownheap. autorewrite with btupd. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  pose proof (q_innerA 32 R1 m1 m h n (arr_get h n) (n * 2) n HC HZ HPQ HLh HQ1 ltac:(lia) eq_refl ltac:(lia) Rv
                ltac:(lia) ltac:(change (2 ^ Z.of_nat 32) with 4294967296; lia)) as HI.
  destruct (pqdownheap_loop 32 (W h) t (arr_get h n) n (n * 2)) as [s' k'] eqn:EL.
  destruct HI as (R2 & m2 & Hms2 & HC2 & HP2 & HL2 & HX2 & Hk2 & Hfr2).
  rewrite heap_set_shape, ds_heap_set_heap.
  destruct (q_xA R2 m1 m2 (ds_heap s') n (arr_get h n) k' HC2 HZ HX2 Hk2 ltac:(lia) ltac:(lia))
    as (R3 & m3 & Hms3 & HC3 & HQ3 & Hfr3).
  exists R3, m3. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
  split; [exact HC3|]. split; [exact (PQ_set _ k' _ HP2 Rv)|]. split; [rewrite arr_len_set; exact HL2|].
  split; [exact HQ3|].
  intros r Hr. unfold CLOBQA in Hr.
  apply reg_in_app in Hr as [Ha Hr]. apply reg_in_app in Hr as [Hb Hc].
  rewrite (Hfr3 r Hc), (Hfr2 r Hb). exact (Hfr1 r Ha).
Qed.

(* the set-up loop: n = heap_len / 2 down to 1, U's build_tree_loop3 *)
Definition L3A (h : arr) (n : Z) : deflate_state := build_tree_loop3 (Z.to_nat n) (W h) t n.

Lemma d_loopA : forall k n regs m1 m h,
  n <= Z.of_nat k -> CI m1 m (W h) -> shz0 s6a_segs m1 S dsl_SIZE -> PQ h -> arr_len h = 573 -> QPRE regs n ->
  1 <= n -> n * 2 <= HL ->
  exists R m' h', L3A h n = W h'
    /\ mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_build_tree + 0x39c)) : word) m s6a_rom)
               (mkst R ((waddr! (AddrA.f_build_tree + 0x68c)) : word) m' s6a_rom)
    /\ CI m1 m' (W h') /\ PQ h' /\ arr_len h' = 573
    /\ QPRE R 0
    /\ (forall r : reg, reg_in r CLOBQA = false -> getr R r = getr regs r).
Proof.
  induction k as [|k IH]; intros n regs m1 m h Hk HC HZ HPQ HLh HR0 Hn1 Hn2; [lia|].
  unfold L3A. replace (Z.to_nat n) with (Datatypes.S (Z.to_nat (n - 1))) by lia.
  cbn [build_tree_loop3]. replace (1 <=? n) with true by (symmetry; apply Z.leb_le; lia).
  rewrite (pqdownheap_shape (W h) t n). autorewrite with btupd.
  destruct (pq_runA regs m1 m h n HC HZ HPQ HLh HR0 Hn1 Hn2) as (R1 & m2 & Hms1 & HC1 & HP1 & HL1 & HR1 & Hfr1).
  destruct (Z.ltb_spec 1 n) as [Cn|Cn].
  - destruct (IH (n - 1) R1 m1 m2 _ ltac:(lia) HC1 HZ HP1 HL1 HR1 ltac:(lia) ltac:(lia))
      as (R2 & m3 & h' & E2 & Hms2 & HC2 & HP2 & HL2 & HR2 & Hfr2).
    unfold L3A in E2. exists R2, m3, h'. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HP2|]. split; [exact HL2|]. split; [exact HR2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - replace (n - 1) with 0 in * by lia. replace (Z.to_nat 0) with 0%nat by lia. cbn [build_tree_loop3].
    eexists R1, m2, _. split; [reflexivity|]. split; [exact Hms1|].
    split; [exact HC1|]. split; [exact HP1|]. split; [exact HL1|]. split; [exact HR1 | exact Hfr1].
Qed.

End Pq.
End Walk.
End FXG.
