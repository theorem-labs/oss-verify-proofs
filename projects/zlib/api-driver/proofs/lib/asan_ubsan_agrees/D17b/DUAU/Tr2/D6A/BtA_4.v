From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtA_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require PqDownHeapB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require BuildTree6u_pq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.   
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac symex_read_hook ::= bt_read_hook.
Local Ltac symexF_acc_hook0 ::= bt_acc_hook.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Hypothesis HPQD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.PqDownHeapB6a.pqdownheap_run6aB.

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := bta_rF _ _ _ _ _ _ _ _ _ _ _ HH.
Let HHI : HIGHMEM_LO <= sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a := bta_hi _ _ _ _ _ _ _ _ _ _ _ HH.
Let HIMG : forall x, in_franges F x -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI) := bta_img _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation GB := (BtA_1.GB S sa).
Local Abbreviation CI := (BtA_1.CI F mem0 S p PBL sp sa).
Local Abbreviation LOC2 := (BtA_2.LOC2 S sa t).
Local Abbreviation stF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.stF t).
Local Abbreviation FB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.FB.
Local Abbreviation toff_mod4 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_1.toff_mod4 t).

(* the both image: the loops' memory keeps the shadow base's two cells (the callee re-loads the base: its
   contract asks them on the call's memory). The cells lie in the image; the loops write the state (in F, which
   lies apart from the image: bta_img, bta_FS) and the saves' window (in HighMem: bta_hi) *)
Lemma ci_shb : forall m1 m X, CI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m.
Proof using HFS HHI HIMG Hsa.
  intros m1 m X (_ & _ & HAG & _) [G V].
  pose proof HFS as HFS'. pose proof HIMG as HIMG'. pose proof HHI as HHI'. pose proof Hsa as Hsa'.
  unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in HHI'.
  assert (NI : forall x : word, DKBase6a.IMG6A_LO <= bv_unsigned x < DKBase6a.IMG6A_HI -> m x = m1 x).
  { intros x Hx. apply HAG. intros [H|[H|[]]]; cbn in H.
    - exact (HIMG' _ (HFS' _ H) Hx).
    - unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI in Hx. lia. }
  split; eapply DeflKitA6a.rw_cells_eq_on; [exact G | | exact V | ];
    intros x Hx; apply NI; cbn in Hx;
    unfold A_SHGOT, A_SHVAR, DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI in *; lia.
Qed.

(* the dispatch's two spills (BtA_2's LOC2) survive a stretch that writes the state and the saves' window only *)
Lemma LOC2_keepB : forall m1 m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out GB m1 m -> LOC2 m1 -> LOC2 m.
Proof using Hcf Hsa.
  intros m1 m HAG (C1 & C2).
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). pose proof Hsa as Hsa'.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HfS.
  split.
  - apply (cell_agree_out s6a_segs GB m1 m (sa + 304) 8 _ HAG); [| lia | cbn; lia | exact C1].
    intros x Hx [H|[H|[]]]; cbn in H; unfold dsl_SIZE in *; lia.
  - apply (cell_agree_out s6a_segs GB m1 m (sa + 288) 8 _ HAG); [| lia | cbn; lia | exact C2].
    intros x Hx [H|[H|[]]]; cbn in H; unfold dsl_SIZE in *; lia.
Qed.

Local Ltac run C vb fuel dirs rds pins pv FC DL HP DP BC := bt_run C vb fuel dirs rds pins pv (stF FC DL HP DP BC) RNG.
Local Ltac scm := match goal with | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => bt_side_closer end.
Local Ltac run_open C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_open OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end.

Local Abbreviation Q0REGS := (BtA_3.Q0REGS S sa t).

Section Pq.
Variables (FC DL : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation W h := (U FC DL h HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis Hhl : 1 <= HL <= 572.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.

(* the both image: the sp at the calls of pqdownheap: sa on the fake-frame path, sa - 96 on the real-stack
   path (the contract's premise) *)
Variable (SPq : Z).
Hypothesis HSPq : sa - 96 <= SPq <= sa.

Local Abbreviation PQ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_pq.PQ t HL).

(* the loop's head, f + 0x658 (l.131847-      ): n, 1, the state, the tree (in ra), sa, the call's sp *)
Definition QPRE (R : bvmap 5 word) (n : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw T /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sa /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPq.

Lemma QPRE_of_Q0 : forall R n mc, Q0REGS R n mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SPq -> QPRE R n.
Proof using .
  intros R n mc (P10 & P19 & P22 & P23 & P21 & P13 & P20 & P27 & P9 & P1) P2.
  repeat split; assumption.
Qed.

(* the stops: the loop's head, the callee's entry, the instruction behind the call, the loop's exit *)
Definition QH0 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x658)).
Definition QE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x678)).
Definition QCALL : Z := (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_pqdownheap).
Definition QRET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x66c)).
Definition btCq0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG FB [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat] [QCALL] [].
Definition btCq3 : cfg := CFG FB [] [EVar 1%nat] [QH0; QE] [].
(* EVar 32 S, 33 T, 34 n, 35 sa *)
Definition VBq0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 2 ^ 63)].
Definition PPq0 : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := [(10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32); (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33)].
Definition PPq3 : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := [(18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 1); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35)].
(* the registers one trip may change: the call's arguments, s2, ra (it comes back as the tree), and the callee's *)
Definition CLOBQA : list reg := [1; 10; 11; 12; 18]%bv ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.PqDownHeapB6a.PQ_CLOBB.

(* one trip: pqdownheap(s, tree, n) CALLED, then n - 1 *)
Lemma pq_runA : forall regs m1 m h n,
  CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 -> LOC2 m1 ->
  PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> QPRE regs n ->
  1 <= n -> n * 2 <= HL ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x658)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 1 <? n then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x658)) : word)
                     else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x678)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap (W h) t n))) /\ PQ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap (W h) t n))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_heap (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.pqdownheap (W h) t n)) = 573
    /\ QPRE R (n - 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HIMG HLb HPQD HRF HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  intros regs m1 m h n HC HZ HSB HL2 HPQ HLh HR0 Hn1 Hn2.
  destruct HR0 as (P10 & P19 & P22 & P1 & P9 & P2).
  pose proof (ci_shb _ _ _ HC HSB) as HSBm.
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. pose proof Htt as Htt'. pose proof Hsa as Hsa'.
  pose proof Hcf as (Hsp' & _). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in Hsp'.
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47)
    by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia).
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47)
    by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in X; lia).
  assert (HRF5 : rng RNG (sp - 4608) 4608) by exact HRF.
  (* run 1: the four moves and the jal, to the callee's entry *)
  assert (STEP1 : exists R1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_build_tree + 0x658)) : word) m s6a_rom)
            (mkst R1 ((waddr! AddrAU.f_pqdownheap) : word) m s6a_rom)
    /\ getr R1 10 = zw S /\ getr R1 11 = zw T /\ getr R1 12 = zw n /\ getr R1 18 = zw n /\ getr R1 1 = zw QRET
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 18]%bv = false -> getr R1 r = getr regs r)).
    (* site S1: the run opened, one sentence per assert, last goal first *)
  { run_open btCq0 VBq0 10%nat (@nil bool) (@nil (option expr)) PPq0 [S; T; n; sa] FC DL h DP BC.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
    8-10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
    5-7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
    1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
    bt_blk_nomem Hms ltac:(split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|];
                           split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]). }
  destruct STEP1 as (R1 & Hms1 & A10 & A11 & A12 & A18 & A1 & Hfr1).
  assert (EVT : (S + toff t) mod 2 = 0)
    by (pose proof HS8 as H8; pose proof toff_mod4 as H4; clear - H8 H4; Z.div_mod_to_equations; lia).
  assert (RET : ret_ok (zw QRET)) by (apply ret_ok_even; vm_compute; reflexivity).
  destruct (HPQD F mem0 mem S p PBL ds ra sp sa t RNG FC DL HL HM DP BC OL SL MC R1 m1 m h n (zw QRET) SPq
              HH RFC RDP Hhl LFC LDP HC HZ HSBm HPQ HLh ltac:(lia) EVT HSPq A10 A11 A12
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact P2) A1 RET)
    as (R2 & m2 & Hms2 & HC2 & HP2 & HLh2 & W2 & Hfr2).
  assert (B9 : getr R2 9 = zw sa) by (rewrite (Hfr2 9%bv eq_refl), (Hfr1 9%bv eq_refl); exact P9).
  assert (B18 : getr R2 18 = zw n) by (rewrite (Hfr2 18%bv eq_refl); exact A18).
  assert (B19 : getr R2 19 = zw 1) by (rewrite (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl); exact P19).
  assert (B22 : getr R2 22 = zw S) by (rewrite (Hfr2 22%bv eq_refl), (Hfr1 22%bv eq_refl); exact P22).
  pose proof HC2 as (_ & _ & HAG2 & _).
  destruct (LOC2_keepB m1 m2 HAG2 HL2) as (C304 & C288).
  (* run 2: the tree's address from its cell, n - 1, the test *)
  assert (EQR : zw QRET = ((waddr! (AddrAU.f_build_tree + 0x66c)) : word))
    by (unfold QRET; apply bv_eq; vm_compute; reflexivity).
  rewrite EQR in Hms2.
  assert (STEP3 : exists R3,
    mstepsF s6a_segs RNG (mkst R2 ((waddr! (AddrAU.f_build_tree + 0x66c)) : word) m2 s6a_rom)
            (mkst R3 (if 1 <? n then ((waddr! (AddrAU.f_build_tree + 0x658)) : word)
                      else ((waddr! (AddrAU.f_build_tree + 0x678)) : word)) m2 s6a_rom)
    /\ getr R3 10 = zw (n - 1) /\ getr R3 1 = zw T
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 18]%bv = false -> getr R3 r = getr R2 r)).
  { destruct (Z.ltb_spec 1 n) as [Cn|Cn].
      (* site S2: the run opened, one sentence per assert, last goal first *)
    - run_open btCq3 VBq0 10%nat [true] [RVal (EVar 33)] PPq3 [S; T; n; sa] FC DL h DP BC.
      6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
      6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
      5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
      8-10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      5-7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
      2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
      1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
      1-2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      bt_blk_nomem Hms ltac:(split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]).
      (* site S3: the run opened, one sentence per assert, last goal first *)
    - run_open btCq3 VBq0 10%nat [false] [RVal (EVar 33)] PPq3 [S; T; n; sa] FC DL h DP BC.
      6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
      6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
      5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
      8-10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      5-7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; scm).
      2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; scm).
      1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
      1-2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; scm).
      bt_blk_nomem Hms ltac:(split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]). }
  destruct STEP3 as (R3 & Hms3 & D10 & D1 & Hfr3).
  exists R3, m2. split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
  split; [exact HC2|]. split; [exact HP2|]. split; [exact HLh2|].
  split.
  { unfold QPRE. split; [exact D10|]. split; [rewrite (Hfr3 19%bv eq_refl); exact B19|].
    split; [rewrite (Hfr3 22%bv eq_refl); exact B22|]. split; [exact D1|].
    split; [rewrite (Hfr3 9%bv eq_refl); exact B9|]. rewrite (Hfr3 2%bv eq_refl). exact W2. }
  intros r Hr. unfold CLOBQA in Hr. apply reg_in_app in Hr as [Ha Hb].
  rewrite (Hfr3 r Ha), (Hfr2 r Hb). exact (Hfr1 r Ha).
Qed.

(* the set-up loop: n = heap_len / 2 down to 1, U's build_tree_loop3 *)
Definition L3A (h : arr) (n : Z) : deflate_state := build_tree_loop3 (Z.to_nat n) (W h) t n.

Lemma d_loopA : forall k n regs m1 m h,
  n <= Z.of_nat k -> CI m1 m (W h) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1 -> LOC2 m1 ->
  PQ h -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h = 573 -> QPRE regs n ->
  1 <= n -> n * 2 <= HL ->
  exists R m' h', L3A h n = W h'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x658)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_build_tree + 0x678)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (W h') /\ PQ h' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len h' = 573
    /\ QPRE R 0
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r CLOBQA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAF HAS HFS HHI HIMG HLb HPQD HRF HS8 HSPq Hcf Hhl Hsa LDP LFC RDP RFC.
  induction k as [|k IH]; intros n regs m1 m h Hk HC HZ HSB HL2 HPQ HLh HR0 Hn1 Hn2; [lia|].
  unfold L3A. replace (Z.to_nat n) with (Datatypes.S (Z.to_nat (n - 1))) by lia.
  cbn [build_tree_loop3]. replace (1 <=? n) with true by (symmetry; apply Z.leb_le; lia).
  rewrite (pqdownheap_shape (W h) t n). autorewrite with btupd.
  destruct (pq_runA regs m1 m h n HC HZ HSB HL2 HPQ HLh HR0 Hn1 Hn2) as (R1 & m2 & Hms1 & HC1 & HP1 & HL1 & HR1 & Hfr1).
  destruct (Z.ltb_spec 1 n) as [Cn|Cn].
  - destruct (IH (n - 1) R1 m1 m2 _ ltac:(lia) HC1 HZ HSB HL2 HP1 HL1 HR1 ltac:(lia) ltac:(lia))
      as (R2 & m3 & h' & E2 & Hms2 & HC2 & HP2 & HLh2 & HR2 & Hfr2).
    unfold L3A in E2. exists R2, m3, h'. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HP2|]. split; [exact HLh2|]. split; [exact HR2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - replace (n - 1) with 0 in * by lia. replace (Z.to_nat 0) with 0%nat by lia. cbn [build_tree_loop3].
    eexists R1, m2, _. split; [reflexivity|]. split; [exact Hms1|].
    split; [exact HC1|]. split; [exact HP1|]. split; [exact HL1|]. split; [exact HR1 | exact Hfr1].
Qed.

End Pq.
End Walk.
End FXG.
