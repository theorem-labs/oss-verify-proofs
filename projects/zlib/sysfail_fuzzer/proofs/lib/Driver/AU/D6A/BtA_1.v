(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate BtA_1 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/BuildTree6_1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result PriorityQueue.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DKBase6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A Require SymSplitF6a.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require BuildTree6u_1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
 
Local Ltac symex_read_hook ::=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              match v with
              | hv ?h ?i =>
                  match goal with H : cells sg m ?P 4 4%nat ?len (arr_get h) |- _ =>
                    eapply (hv_read sg m P len h i a H); [lia | arr_range_auto | lia] end
              | pb ?t ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get t) |- _ =>
                    eapply (pb_read4 sg m P len t i a H); [lia | arr_range_auto | lia] end
              | wb ?d ?i =>
                  match goal with H : cells sg m ?P 1 1%nat ?len (arr_get d) |- _ =>
                    eapply (wb_read1 sg m P len d i a H); [lia | arr_range_auto | lia] end
              | _ =>
              match goal with
              | H : cell sg m a n _ |- _ =>
                  eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto; lia
              | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
                  eapply (bytes_read_at sg m P len f (a - P) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
                  eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              | H : cells sg m ?P 4 4%nat ?len ?f |- _ =>
                  eapply (u32_read_at sg m P len f ((a - P) / 4) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              | H : cells sg m ?P 4 2%nat ?len ?f |- _ =>
                  eapply (fc_read_at sg m P len f ((a - P) / 4) a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end end
          end ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.




Record BTHa (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) (mem0 mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.ds_ptrs) (PBL : Z)
       (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (ra : word) (sp sa : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) : Prop := {
  bta_ret : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.ret_ok ra;
  bta_L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BitsLib.BRH F S p PBL;
  bta_FS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE;
  bta_al : S mod 8 = 0;
  bta_fr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApi6a.call_frame F mem S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.p_pending_buf p) PBL sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a;
  bta_br : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApi6a.BR6a F mem0 S p PBL mem ds;
  bta_rod : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRodA6a.trees_rod_clearA mem;
  bta_shz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs mem S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE;
  bta_amS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE;
  bta_amF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a;
  bta_sa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480;
  bta_rI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo);
  bta_rF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a;
  bta_rS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE;
  bta_rSs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE));
  

  bta_hi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a;
  

  bta_img : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges F x -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DKBase6a.IMG6A_HI) }.

 
Lemma shadow_disj_list : forall (G : franges) P len,
  Forall (fun r => amem_rng (fst r) (snd r)) G -> amem_rng P len -> 0 < len ->
  disj_franges G (shadow_of P) (Z.of_nat (nshz P len)).
Proof using.
  induction G as [|[a n] G IH]; intros P len HG HP Hl; [apply disj_franges_nil|].
  inversion HG as [|? ? Ha HG']; subst. intros x Hx [H|H].
  - exact (shadow_rng_apart a n P len Ha HP Hl x Hx (or_introl H)).
  - exact (IH P len HG' HP Hl x Hx H).
Qed.



Definition apz (a n b m : Z) : Prop := a + n <= b \/ b + m <= a.

Lemma apz_sub : forall a n b m x k y l,
  apz a n b m -> a <= x -> x + k <= a + n -> b <= y -> y + l <= b + m -> x + k <= y \/ y + l <= x.
Proof using. unfold apz. intros. lia. Qed.
Lemma apz_sub' : forall a n b m x k y l,
  apz a n b m -> b <= x -> x + k <= b + m -> a <= y -> y + l <= a + n -> x + k <= y \/ y + l <= x.
Proof using. unfold apz. intros. lia. Qed.



Lemma apz_in2 : forall a n b m x e y f, apz a n b m -> a <= x -> e <= a + n -> b <= y -> f <= b + m ->
  e <= y \/ f <= x.
Proof. unfold apz. intros. lia. Qed.
Lemma apz_in2' : forall a n b m x e y f, apz b m a n -> a <= x -> e <= a + n -> b <= y -> f <= b + m ->
  e <= y \/ f <= x.
Proof. unfold apz. intros. lia. Qed.
Lemma shpt_sep : forall a n b l x y e c1 c2, amem_rng a n -> amem_rng b l -> a <= x < a + n -> b <= y ->
  e <= b + l -> c2 = SHB -> c1 = c2 + 1 -> x / 2 ^ 3 + c1 <= y \/ e <= x / 2 ^ 3 + c2.
Proof. unfold amem_rng, SHB, HIGHMEM_LO. intros. subst. Z.div_mod_to_equations. lia. Qed.
 
Lemma sh_top_bnd : forall x c c', 0 <= x -> x < 2 ^ 47 -> c = SHB -> c' = c + 1 ->
  0 <= x / 2 ^ 3 + c /\ x / 2 ^ 3 + c' <= 2 ^ 64.
Proof. unfold SHB. intros. subst. Z.div_mod_to_equations. lia. Qed.


Definition bnd_pack (P : Prop) : Prop := P.
Lemma mk_bnd : forall P : Prop, P -> bnd_pack P.
Proof. intros P HP. exact HP. Qed.
Lemma shsh_sep : forall a n b m x c1 c2 c3, apz a n b m -> a <= x < a + n -> b mod 8 = 0 -> 8 * (c3 - c2) <= m ->
  c2 = SHB -> c1 = c2 + 1 -> x / 2 ^ 3 + c1 <= b / 2 ^ 3 + c2 \/ b / 2 ^ 3 + c3 <= x / 2 ^ 3 + c2.
Proof. unfold apz, SHB. intros. subst. Z.div_mod_to_equations. lia. Qed.

Lemma cell_write_same_eqmA : forall M a b (w : nat) v v',
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> Z_to_le_bytes w v' = Z_to_le_bytes w v ->
  cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof using. intros M a b w v v' -> Ha Hw E0. rewrite E0. apply cell_write_same; assumption. Qed.

 
Lemma shadow_apz : forall a n b m k,
  amem_rng a n -> amem_rng b m -> 0 <= k -> 8 * k <= n + 7 -> apz (a / 2 ^ 3 + 2147450880) k b m.
Proof using. unfold amem_rng, apz, SHB, HIGHMEM_LO. intros. Z.div_mod_to_equations. lia. Qed.

Lemma bt_shz_rng_div : forall RNG P n, 0 <= P -> 0 < n -> rng RNG (shadow_of P) (Z.of_nat (nshz P n)) ->
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof using.
  intros RNG P n HP Hn H. unfold shadow_of, nshz, SHB in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). exact H.
Qed.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp sa : Z).
Variable (t : tree_id).
Variable (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).
Local Abbreviation U := (bt_upd ds t).

Hypothesis HH : BTHa F mem0 mem S p PBL ds ra sp sa RNG.

Let HLb : BRH F S p PBL := bta_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bta_FS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bta_al _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a := bta_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := bta_amS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAF : amem_rng (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a := bta_amF _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsa : sa mod 32 = 0 /\ sp - 511 <= sa <= sp - 480 := bta_sa _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := bta_rS _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := bta_rSs _ _ _ _ _ _ _ _ _ _ _ HH.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

Local Abbreviation tsize_elems := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.elems_range t).
Local Abbreviation toff_mod4 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.toff_mod4 t).
Local Abbreviation stF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.stF t).
Local Abbreviation FB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.FB.



Definition GB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges := [(S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE); (sa - 192, 192)].

Definition CI (m1 m : word -> option byte) (X : deflate_state) : Prop :=
  Tree.PriorityQueue.workspace BRm trees_rod_clearA GB (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a m1 m X.

Lemma GB_am : Forall (fun r => amem_rng (fst r) (snd r)) GB.
Proof using HAF HAS Hsa.
  pose proof Hsa as Hsa'. pose proof HAS as HAS'. pose proof HAF as HAF'.
  unfold GB, amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in *.
  repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
Qed.

 
Lemma ci_shz : forall m1 m X, CI m1 m X -> shz0 s6a_segs m1 S dsl_SIZE -> shz0 s6a_segs m S dsl_SIZE.
Proof using HAF HAS Hsa.
  intros m1 m X (_ & _ & HAG & _) H.
  apply (shz0_agree s6a_segs GB m1 m S dsl_SIZE HAG); [| exact H].
  apply shadow_disj_list; [exact GB_am | exact HAS | unfold dsl_SIZE; lia].
Qed.



Definition LOC (m : word -> option byte) (Fv FBa : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 176) 8 Fv
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 184) 8 (FBa / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 216) 8 ((S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.dsc_off t) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 224) 8 ((S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.dsc_off t + 16) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 232) 8 (S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.dsc_off t + 16)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 240) 8 FBa
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 248) 8 (S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.dsc_off t)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 256) 8 0
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 264) 8 E
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 272) 8 (2 ^ 64 - 1 - T)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 280) 8 S
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 312) 8 (S + 5304)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 320) 8 (S + 5300)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 336) 8 ((S + 5300) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 344) 8 ((S + 5304) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 368) 8 FBa.

Lemma LOC_keep : forall m1 m Fv FBa, agree_out GB m1 m -> LOC m1 Fv FBa -> LOC m Fv FBa.
Proof using Hcf Hsa.
  intros m1 m Fv FBa HAG (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16).
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). pose proof Hsa as Hsa'.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HfS.
  assert (Ho : forall a, sa <= a -> a + 8 <= sa + 376 ->
                forall v, cell s6a_segs m1 a 8 v -> cell s6a_segs m a 8 v).
  { intros a Ha1 Ha2 v Hc.
    apply (cell_agree_out s6a_segs GB m1 m a 8 v HAG); [| lia | cbn; lia | exact Hc].
    intros x Hx [H|[H|[]]]; cbn in H; unfold dsl_SIZE in *; lia. }
  repeat split; (apply Ho; [lia | lia | assumption]).
Qed.

 
Lemma spill_keep : forall m1 m a v, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out GB m1 m -> sa <= a -> a + 8 <= sa + 376 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 a 8 v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a 8 v.
Proof using Hcf Hsa.
  intros m1 m a v HAG Ha1 Ha2 Hc.
  pose proof Hcf as (Hsp' & _ & _ & HfS & _). pose proof Hsa as Hsa'.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HfS.
  apply (cell_agree_out s6a_segs GB m1 m a 8 v HAG); [| lia | cbn; lia | exact Hc].
  intros x Hx [H|[H|[]]]; cbn in H; unfold dsl_SIZE in *; lia.
Qed.

Lemma HRS' : rng RNG S 5968.
Proof using HRS. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HLb HRSs. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply bt_shz_rng_div; [lia | lia | exact HRSs]. Qed.



Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  first [ (keep_arith; repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac bnd := first [lia | div_lia0].
 
Local Ltac apz_lia :=
  lazymatch goal with
  | |- _ \/ _ =>
      match goal with H : apz _ _ _ _ |- _ =>
        let X := fresh "X" in pose proof H as X; unfold apz in X; solve [lia] end
  end.
Local Ltac apz_div :=
  lazymatch goal with
  | |- _ \/ _ =>
      match goal with H : apz _ _ _ _ |- _ =>
        let X := fresh "X" in pose proof H as X; unfold apz in X; solve [Z.div_mod_to_equations; lia] end
  end.


Local Ltac zbase v := lazymatch v with ?u + _ => zbase u | ?u - _ => zbase u | _ => v end.


Local Ltac blia :=
  first [ match goal with B : bnd_pack _ |- _ => clear - B; unfold bnd_pack in B; lia end | lia ].
 
Local Ltac clia := match goal with B : bnd_pack _ |- _ => clear - B; unfold bnd_pack in B; lia end.
Local Ltac slin := first [ apply Z.le_refl | blia ].
Local Ltac sep_apz :=
  try unfold dsl_SIZE;
  lazymatch goal with
  | |- ?e <= ?y \/ ?f <= ?x =>
      let bx := zbase x in let bY := zbase y in
      first [ match goal with H : apz ?a _ ?b _ |- _ =>
                let ba := zbase a in let bb := zbase b in
                constr_eq ba bx; constr_eq bb bY;
                eapply (apz_in2 _ _ _ _ _ _ _ _ H); slin end
            | match goal with H : apz ?b _ ?a _ |- _ =>
                let ba := zbase a in let bb := zbase b in
                constr_eq ba bx; constr_eq bb bY;
                eapply (apz_in2' _ _ _ _ _ _ _ _ H); slin end ]
  end.
Local Ltac sep_sh :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + _ <= ?b / 2 ^ 3 + _ \/ _ =>
      let bx := zbase x in
      match goal with H : apz ?a _ ?b' _ |- _ =>
        constr_eq b' b; let ba := zbase a in constr_eq ba bx;
        eapply (shsh_sep _ _ _ _ _ _ _ _ H); [slin | assumption | slin | reflexivity | reflexivity] end
  | |- ?x / 2 ^ 3 + _ <= ?y \/ _ =>
      let bx := zbase x in let bY := zbase y in
      match goal with Ha : amem_rng ?a _ |- _ =>
        let ba := zbase a in constr_eq ba bx;
        match goal with Hb : amem_rng ?b _ |- _ =>
          let bb := zbase b in constr_eq bb bY;
          eapply (shpt_sep _ _ _ _ _ _ _ _ _ Ha Hb); [slin | slin | slin | reflexivity | reflexivity] end end
  end.
Local Ltac sep_fast := first [ sep_sh | sep_apz ].


Local Ltac sh_top := eapply sh_top_bnd; [lia | lia | reflexivity | reflexivity].
Local Ltac sto_fast :=
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.symex_store_ok; [blia | blia | lia |];
  let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
  first [ match goal with W : forall y : word, _ -> ?m y <> None |- ?m' x <> None =>
            apply W; match goal with B : bnd_pack _ |- _ => clear - Hx B; unfold bnd_pack in B; lia end end
        | match goal with W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia end ].


Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [?X / 2 ^ 3] =>
          

          first [ match goal with H : rng RNG (?Y / 2 ^ 3 + _) _ |- _ =>
                    lazymatch X with context [Y] =>
                      eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0] end end
                | eapply (rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | div_lia0]
                | match goal with H : rng RNG _ _ |- _ =>
                    eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0] end ]
      | _ =>
          

          let bA := zbase A in
          first [ match goal with H : rng RNG ?lo _ |- _ => let bl := zbase lo in constr_eq bl bA; acc_by H end
                | acc_by HRS' | match goal with H : rng RNG _ _ |- _ => acc_by H end ]
      end
  end.

Local Ltac nf := cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.stF].
Local Ltac vfix :=
  repeat match goal with H : hv ?hh ?e = _ |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with
         | H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H
         | H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H
         end.

Local Ltac side_closer :=
  try solve [ assumption
            | sep_fast    
            | nf; vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia | reflexivity
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | sh_rd
            | sh_sep
            | nf; symex_read_auto
            | nf; vfix; symex_read_auto
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | change (2 ^ 3) with 8 in *; zcond_close
            | intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]
            | symexF_acc
            | apz_lia
            | apz_div
            | div_lia0 ].

Local Ltac run_with C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

 
Local Ltac open_ci HC HZ :=
  let HSZ := fresh "HSZ" in pose proof (ci_shz _ _ _ HC HZ) as HSZ; unfold dsl_SIZE in HSZ;
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  pose proof (Tree.Result.read (Tree.PriorityQueue.locals HC)) as HAG;
  destruct HC as (HB & HRC & _ & MF); unfold mapped in MF;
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
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HASu := fresh "HASu" in pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HASu;
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hsp' := fresh "Hsp'" in pose proof (proj1 Hcf) as Hsp';
  let Hsa' := fresh "Hsa'" in pose proof Hsa as Hsa'.

Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_later;
                      apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac rod_tower HRC MS MP MF :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia | apply MF; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].

Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf; vfix;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true =>
                      apply bv_eq; vm_compute; reflexivity end end end
                  | idtac ] end ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac ci_tower HB HRC HAG MS MP MF HFf M ks :=
  br_fwdT HB M ks ltac:(oth HFf);
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
      split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
             | split; [ rod_tower HRC MS MP MF
                      | split; [ ag_tower HAG
                               | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                 repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
  end.

Local Ltac blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ ci_tower HB HRC HAG MS MP MF HFf M ks | tregs ]
  end.

 
Definition L1H : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x2b8)).
Definition L1X : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x3e0)).
Definition btC1 : cfg := CFG FB [] [EVar 1%nat] [L1H; L1X] [].

 
Definition VB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 300); (35%nat, 600); (36%nat, 600);
                            (37%nat, 2 ^ 63)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with btC1 VB1 fuel dirs rds pins pv FC DL HP DP BC.



Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.


Local Ltac go_fast :=
  lazymatch goal with
  | |- SymSplitF6a.symF_todo 0%nat (_ \/ _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; sep_fast] | (SymSplitF6a.symF_go; scm) ]
  | |- SymSplitF6a.symF_todo 3%nat (forall _, _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; intros; nf; first [apply pb_range | apply hv_range | apply wb_range]]
            | (SymSplitF6a.symF_go; scm) ]
  | |- SymSplitF6a.symF_todo 4%nat (0 <= _ / 2 ^ 3 + _ /\ _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; sh_top] | (SymSplitF6a.symF_go; scm) ]
  | |- SymSplitF6a.symF_todo 4%nat ((_ /\ _) /\ _ /\ _) =>
      first [ solve [unfold SymSplitF6a.symF_todo; split; [split; blia | split; [lia | sto_fast]]]
            | (SymSplitF6a.symF_go; scm) ]
  | |- SymSplitF6a.symF_todo _ _ => SymSplitF6a.symF_go; scm
  end.
Local Ltac run_with_open C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (stF FC DL HP DP BC) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
 
Local Ltac run1_open fuel dirs rds pins pv FC DL HP DP BC := run_with_open btC1 VB1 fuel dirs rds pins pv FC DL HP DP BC.



Definition L1REGS (R : bvmap 5 word) (n mc : Z) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 16 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (T + 4 * n) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (T + 4 * n + 2)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 7 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (4 * n + 2) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw E /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw mc /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 3008)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 7 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 573 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 30 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor (S + 3008) (-1))
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 31 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 5308) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.lxor (S + 5308) (-1)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 572
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sa /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw T.

Definition L1P : list (Z * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.expr) :=
  [(17, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35); (16, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35); (10, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35) 2));
   (6, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35) 2)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)); (7, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EShl (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35) 2) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2)); (15, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 34);
   (5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 3008)); (28, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 7); (29, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 573);
   (30, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 3008)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1))); (31, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 5308));
   (18, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 5308)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit (-1))); (19, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 572); (27, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (9, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37);
   (1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 33)].

Definition CLOB1 : list reg := [6; 7; 10; 11; 14; 16; 17; 21]%bv.



Local Abbreviation X0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.X0 ds t).
Local Abbreviation dsc_off_val := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.dsc_off_val t).

Definition btC0 : cfg := CFG FB [] [EVar 1%nat] [L1H] [].


Definition VB0 : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 300); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63);
                            (37%nat, 2 ^ 64); (38%nat, 2 ^ 63); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32)].
Definition PP0 : list (Z * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.expr) :=
  [(14, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 36); (18, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 38); (27, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.ELit 2147450880); (9, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 35); (10, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.EVar 37)].

Local Ltac oth0 HFf HFB HFBs :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
   
  lazymatch goal with
  | |- sub_franges _ _ _ =>
      first [ eapply sub_franges_mono; [exact HFf | clia | clia]
            | eapply sub_franges_mono; [exact HFB | clia | clia]
            | eapply sub_franges_mono; [exact HFBs | clia | clia]
            | eapply sub_franges_mono; [exact HFf | blia | blia]
            | eapply sub_franges_mono; [exact HFB | blia | blia]
            | eapply sub_franges_mono; [exact HFBs | blia | blia] ]
  | |- _ \/ _ => first [ sep_apz | unfold dsl_SIZE; apz_lia | lia | unfold dsl_SIZE in *; lia ]
  | |- _ => first [ blia | unfold dsl_SIZE in *; lia ]
  end.



Local Ltac br_fwd_rec2 HB Mstop M ks oth :=
  tryif constr_eq M Mstop then (let H := fresh "HBT" in pose proof HB as H)
  else
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          br_fwd_rec2 HB Mstop M1 rest oth;
          lazymatch goal with
          | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 (bt_upd _ _ _ _ _ _ _ _ _ _ _ _),
            HL : BRH ?F ?S ?p ?PBL, HFS : sub_franges ?F ?S dsl_SIZE |- _ =>
              let H2 := fresh "HBT" in
              lazymatch k with
              | KOther =>
                  pose proof (BRT_other sg AL AD AB F mem0 S p PBL HL _ _ M1 _ _ _ _ _ _ _ _ _ _ a bs H1) as H2;
                  specialize (H2 ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth) ltac:(oth))
              | _ => lazymatch bs with Z_to_le_bytes _ ?v => brT_one H1 H2 sg F mem0 S p PBL HL HFS M1 a v k end
              end;
              clear H1
          end
      end
  end.
Local Ltac br_fwd2 HB Mstop M ks oth :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in
  br_fwd_rec2 HB Mstop M ksr oth.
Local Ltac peel k M :=
  lazymatch k with 0%nat => M | Datatypes.S ?k' => lazymatch M with wbytes ?M1 _ _ => peel k' M1 end end.



Local Ltac loc_val :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia;
  first [ reflexivity | f_equal; lia
        | rewrite <- (Z_to_le_bytes_mod64 8 (Z.lxor (S + toff t) (-1))) by lia;
          rewrite lxor_m1_mod64 by lia; f_equal; lia
        | rewrite lxor_m1_mod64 by lia; f_equal; lia ].


Local Ltac loc_cell HC :=
  repeat (first [ lazymatch goal with |- cell _ ?M0 _ _ _ =>
                    lazymatch type of HC with cell _ ?M1 _ _ _ => constr_eq M0 M1; exact HC end end
                | lazymatch goal with
                  | |- cell _ (wbytes _ (zw ?b) _) ?a _ _ =>
                      constr_eq a b; apply cell_write_same_eqmA; [reflexivity | blia | cbn; blia | loc_val ]
                  end
                | apply cell_write_other;
                  [ | blia | cbn; blia | blia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; blia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
                    first [sep_apz | blia | apz_lia] ]
                | apply cell_write_same_eqmA; [lia | lia | cbn; lia | loc_val ] ]).



Definition P2REGS (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 2047) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 4 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 13 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.TreesRod.STP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRod6a.R6a t) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 4096.

 
Definition WP2 (FBa : Z) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges :=
  [(FBa, 24); (FBa / 2 ^ 3 + 2147450880, 12); (sa + 176, 200); (S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE)].

Definition CLOBP2 : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 25; 28; 29; 30; 31]%bv.

Lemma pro2 : forall regs m FBa Fv,
  BRm m ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRodA6a.trees_rod_clearA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesRodA6a.SDAa t) 32 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m FBa 24 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (FBa / 2 ^ 3 + 2147450880) 12 ->
  FBa mod 32 = 0 -> AddrAUS.img_hi <= FBa -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FBa 96 ->
  apz S 5968 FBa 96 -> apz PB PBL FBa 96 -> apz FBa 96 sa 376 ->
  apz S 5968 (FBa / 2 ^ 3 + 2147450880) 12 -> apz PB PBL (FBa / 2 ^ 3 + 2147450880) 12 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges F FBa 24 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.sub_franges F (FBa / 2 ^ 3 + 2147450880) 12 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG FBa 24 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (FBa / 2 ^ 3 + 2147450880) 12 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (AddrAUS.d_static_l_desc / 2 ^ 3 + 2147450880) 25 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m (sa + 280) 8 S ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FBa -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw Fv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sa -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.BuildTreeLib.dsc_off t) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2147450880 -> 0 <= Fv < 2 ^ 64 ->
  exists R m1,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0xa8)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x2b8)) : word) m1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CI m1 m1 X0
    /\ L1REGS R 0 (-1)
    /\ LOC m1 Fv FBa
    /\ P2REGS R
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out (WP2 FBa) m m1
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOBP2 = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRS HRSs HS8 Hcf Hsa.
  intros regs m FBa Fv HB0 HRC HSZ HSD MF MFB MFS H32 Himg HAFB Hap1 Hap2 Hap3 Hap4 Hap5 HFB HFBs RFB RFBs HRI HRIs
         HC280 P14 P10 P9 P18 P27 HFv.
  pose proof HLb as (HS' & HPB' & HD & _). unfold dsl_SIZE in HS', HD, HSZ.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof (BRT_start s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc F mem0 S p PBL ds t m HB0)
    as HB.
  destruct (BRT_desc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as (Cdyn & Csd).
  replace (match t with TL => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc | TD => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc | TB => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc end)
    with (SDAa t) in Csd by (destruct t; reflexivity).
  destruct (sdescA_cells s6a_segs m trodA_ok6a HRC t) as (Cst & Cex & Cbase & Celems & Cml).
  pose proof (mapped_rodA_apart s6a_segs m S 5968 trodA_ok6a HRC MS ltac:(lia) ltac:(lia)) as RODS.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in MF. unfold mapped in MF, MFB, MFS.
  pose proof (mapped_rodA_apart s6a_segs m (sp - 4608) 4608 trodA_ok6a HRC MF) as RODF.
  pose proof Hcf as (Hsp' & HFf & _ & HfS & HfP). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a, dsl_SIZE in Hsp', HFf, HfS, HfP.
  specialize (RODF ltac:(lia) ltac:(lia)). unfold SDL_A in RODS, RODF.
  assert (HSDA : AddrAUS.d_static_l_desc <= SDAa t /\ SDAa t + 32 <= (AddrAUS.d_static_bl_desc + 0x20)) by (destruct t; cbn; unfold SDL_A, SDD_A, SDB_A; lia).
  assert (HAD : amem_rng (SDAa t) 32) by (unfold amem_rng, SHB; lia).
  assert (HSTP : 0 <= STP R6a t < 2 ^ 32) by (destruct t; cbn; lia).
   
  assert (BS : 0 <= S /\ S + 5968 <= 2 ^ 47)
    by (pose proof HAS as X; unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in X; lia).
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47)
    by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in X; lia).
  assert (BFB : FBa + 96 <= 2 ^ 47) by (pose proof HAFB as X; unfold amem_rng, SHB, HIGHMEM_LO in X; lia).
  assert (AP_SP : apz S 5968 PB PBL) by (unfold apz; lia).
  assert (AP_FS : apz (sp - 4608) 4608 S 5968) by (unfold apz; lia).
  assert (AP_FP : apz (sp - 4608) 4608 PB PBL) by (unfold apz; lia).
  assert (AP_SD : apz S 5968 AddrAUS.d_static_l_desc 160) by (unfold apz; destruct RODS as [_ X]; lia).
  assert (AP_FD : apz (sp - 4608) 4608 AddrAUS.d_static_l_desc 160) by (unfold apz; destruct RODF as [_ X]; lia).
  assert (AP_DB : apz AddrAUS.d_static_l_desc 160 FBa 96) by (unfold apz; lia).
  clear RODS RODF HD HfS HfP.
  assert (AP_SSh : apz (S / 2 ^ 3 + 2147450880) 746 (FBa / 2 ^ 3 + 2147450880) 12).
  { pose proof HS8 as X1. pose proof H32 as X2. pose proof Hap1 as X3. pose proof BS as X4. pose proof Himg as X5.
    clear - X1 X2 X3 X4 X5. unfold apz in *. destruct X3; [left | right]; Z.div_mod_to_equations; lia. }
  assert (AP_DSh : apz (SDAa t / 2 ^ 3 + 2147450880) 4 (FBa / 2 ^ 3 + 2147450880) 12).
  { pose proof HSDA as X1. pose proof Himg as X2. clear - X1 X2. unfold apz. left. Z.div_mod_to_equations; lia. }
  pose proof Htt as Htt'. pose proof toff_mod4 as Htm. pose proof elems_range as He. pose proof tsize_elems as Hte.
  pose proof dsc_off_val as (Hdo & Hdo8). pose proof Hsa as Hsa'. pose proof HS8 as HS8'.
   
  assert (HAS5 : amem_rng S 5968) by exact HAS.
  assert (HAS5' : amem_rng S 5968) by exact HAS.    
  assert (HAF5 : amem_rng (sp - 4608) 4608) by exact HAF.
  assert (BFBd : 0 <= FBa / 2 ^ 3 <= 2 ^ 44) by (clear - BFB Himg; Z.div_mod_to_equations; lia).
  pose proof (bta_rF _ _ _ _ _ _ _ _ _ _ _ HH) as HRFw. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in HRFw.
  assert (AP_FbW : apz (FBa / 2 ^ 3 + 2147450880) 12 (sp - 4608) 4608)
    by (apply (shadow_apz FBa 96 (sp - 4608) 4608 12); [exact HAFB | exact HAF5 | lia | lia]).
  

  assert (UD8 : (S + dsc_off t) mod 8 = 0) by (clear - HS8' Hdo8; Z.div_mod_to_equations; lia).
  assert (USD8 : SDAa t mod 8 = 0) by (destruct t; reflexivity).
  assert (UT2 : (S + toff t) mod 2 = 0) by (clear - HS8' Htm; Z.div_mod_to_equations; lia).
  assert (UT2' : (S + toff t) mod 2 ^ 1 = 0) by exact UT2.
  assert (UHL : (S + 5300) mod 8 = 4) by (clear - HS8'; Z.div_mod_to_equations; lia).
  assert (UHL' : (S + 5300) mod 2 ^ 3 = 4) by exact UHL.
  

  assert (HFB8 : FBa mod 8 = 0) by (clear - H32; Z.div_mod_to_equations; lia).
  assert (HAsa : amem_rng (sa + 176) 200) by (clear - HAF5 Hsa'; unfold amem_rng in *; lia).
  assert (AP_Ssa : apz S 5968 (sa + 176) 200) by (clear - AP_FS Hsa'; unfold apz in *; lia).
  assert (AP_Psa : apz PB PBL (sa + 176) 200) by (clear - AP_FP Hsa'; unfold apz in *; lia).
  assert (AP_Fbsa : apz (FBa / 2 ^ 3 + 2147450880) 12 (sa + 176) 200) by (clear - AP_FbW Hsa'; unfold apz in *; lia).
  assert (AP_TB : apz (SDAa t) 32 FBa 96) by (clear - AP_DB HSDA; unfold apz in *; lia).
   
  assert (HRTs : rng RNG (SDAa t / 2 ^ 3 + 2147450880) 5)
    by (apply (rng_sub _ _ _ _ _ HRIs); clear - HSDA USD8; Z.div_mod_to_equations; lia).
  assert (HRsa : rng RNG (sa + 176) 200) by (apply (rng_sub _ _ _ _ _ HRFw); clear - Hsa'; lia).
   
  pose proof (mk_bnd _ (conj BS (conj BF (conj BFB (conj BFBd (conj Hsa' Himg)))))) as BND.
  (run_with_open btC0 VB0 120%nat [true; true; true; true; true; true; true; true; true; true; false; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 33); RVal (ELit 0); RVal (EVar 40);
       RVal (EVar 32); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0)]
      PP0 [S; T; E; sa; FBa; Fv; S + dsc_off t; SDAa t; STP R6a t]
      (tree_fc ds t) (tree_dl ds t) (ds_heap ds) (ds_depth ds) (ds_bl_count ds)).
  

  6: SymSplitF6a.symF_cut_acc.
  5: SymSplitF6a.symF_cut_sok.
  4: SymSplitF6a.symF_cut_fb.
  3: SymSplitF6a.symF_cut_vb.
  2: SymSplitF6a.symF_cut_pins.
  1: SymSplitF6a.symF_cut_sc.
   
   
  163-172: go_fast.
  162: go_fast.
  158-161: go_fast.
  157: go_fast.
  154-156: go_fast.
  151-153: go_fast.
  148-150: go_fast.
  143-147: go_fast.
  140-142: go_fast.
  138-139: go_fast.
  136-137: go_fast.
  134-135: go_fast.
  132-133: go_fast.
  125-131: go_fast.
  112-124: go_fast.
  97-111: go_fast.
  81-96: go_fast.
  65-80: go_fast.
  29-64: go_fast.
  28: go_fast.
  1-27: go_fast.
   
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    let M0 := peel 32%nat M in let M8 := peel 24%nat M in
    br_fwd2 HB M0 M8 [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther] ltac:(oth0 HFf HFB HFBs) end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    let M8 := peel 24%nat M in let M16 := peel 16%nat M in
    match goal with H8 : BR _ _ _ _ _ _ _ _ _ M8 _ |- _ =>
      br_fwd2 H8 M8 M16 [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther] ltac:(oth0 HFf HFB HFBs) end end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    let M16 := peel 16%nat M in let M24 := peel 8%nat M in
    match goal with H16 : BR _ _ _ _ _ _ _ _ _ M16 _ |- _ =>
      br_fwd2 H16 M16 M24 [KOther; KOther; KOther; KOther; KOther; KOther; KOther; KOther] ltac:(oth0 HFf HFB HFBs) end end.
  lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) =>
    let M24 := peel 8%nat M in
    match goal with H24 : BR _ _ _ _ _ _ _ _ _ M24 _ |- _ =>
      br_fwd2 H24 M24 M [KHl; KOther; KOther; KOther; KOther; KHm; KOther; KOther] ltac:(oth0 HFf HFB HFBs) end end.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [ first [ exact HB2
                                  | eapply BR_eqst; [exact HB2|]; clear HB2; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.X0; st_eqT;
                                    try reflexivity ]
                          | split; [ | split; [apply agree_out_refl|] ] ] |]
      end
  end.
  { apply (trees_rod_clearA_wr _ _ HRC).
    repeat (apply wr_ok_wbytes;
            [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
                 
                first [ apply MF; clear - Hx Hsa'; lia | apply MFB; clear - Hx; lia | apply MFS; clear - Hx; lia
                      | apply MS; clear - Hx; lia
                      | apply MS; lia | apply MP; lia | apply MF; lia | apply MFB; lia | apply MFS; lia]
              | blia | rewrite ?length_Z_to_le_bytes; cbn; blia ]).
    apply wr_ok_refl. }
  { unfold mapped. intros x Hx. repeat (apply wbytes_grows). apply MF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in Hx. lia. }
  split.
  { unfold L1REGS; regs_of HR Hfr. }
  split.
  { unfold LOC. repeat split.
    

    

    13-16: loc_cell HC280.
    12: loc_cell HC280.
    11: loc_cell HC280.
    8-10: loc_cell HC280.
    6-7: loc_cell HC280.
    3-5: loc_cell HC280.
    2: loc_cell HC280.
    1: loc_cell HC280. }
  split.
  { unfold P2REGS; regs_of HR Hfr. }
  split.
  { 

    do 16 (apply agree_out_wbytes;
            [ | blia | rewrite ?length_Z_to_le_bytes; cbn; blia
              | rewrite ?length_Z_to_le_bytes; unfold WP2;
                first [ apply sub_franges_here; cbn; clia
                      | apply sub_franges_later; apply sub_franges_here; cbn; clia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; clia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                        unfold dsl_SIZE; cbn; clia
                      | apply sub_franges_here; cbn; blia
                      | apply sub_franges_later; apply sub_franges_here; cbn; blia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; blia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                        unfold dsl_SIZE; cbn; blia ] ]).
    repeat (apply agree_out_wbytes;
            [ | blia | rewrite ?length_Z_to_le_bytes; cbn; blia
              | rewrite ?length_Z_to_le_bytes; unfold WP2;
                first [ apply sub_franges_here; cbn; clia
                      | apply sub_franges_later; apply sub_franges_here; cbn; clia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; clia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                        unfold dsl_SIZE; cbn; clia
                      | apply sub_franges_here; cbn; blia
                      | apply sub_franges_later; apply sub_franges_here; cbn; blia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; blia
                      | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here;
                        unfold dsl_SIZE; cbn; blia ] ]).
    apply agree_out_refl. }
  fr_weak Hfr.
  Optimize Proof.    
Qed.

Section Loop1.
Variables (FC BC : arr) (HM OL SL MC : Z).
Local Abbreviation V DL HP HL DP := (U FC DL HP HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.

Lemma l1_step : forall regs m1 m DL HP HL DP n mc Fv FBa,
  CI m1 m (V DL HP HL DP) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> 0 <= n < E -> 0 <= HL <= n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len HP = 573 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DP = 573 ->
  L1REGS regs n mc ->
  exists R m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x2b8)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if n + 1 =? E then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x3e0)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x2b8)) : word)) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (if negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get FC n =? 0)
                 then V DL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set HP (HL + 1) n) (HL + 1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set DP n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap8 0))
                 else V (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_set DL n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap16 0)) HP HL DP)
    /\ L1REGS R (n + 1) (if negb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get FC n =? 0) then n else mc)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOB1 = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRS HRSs HS8 Hcf Hsa RFC.
  intros regs m1 m DL HP HL DP n mc Fv FBa HC HZ HLOC Hn Hhl LDL LHP LDP HR0.
  open_ci HC HZ.
   
  destruct (LOC_keep _ _ _ _ HAG HLOC)
    as (C176 & C184 & C216 & C224 & C232 & C240 & C248 & C256 & C264 & C272 & C280 & C312 & C320 & C336 & C344 & C368).
  destruct HR0 as (P17 & P16 & P10 & P6 & P7 & P15 & P14 & P5 & P28 & P29 & P30 & P31 & P18 & P19 & P27 & P9 & P1).
  pose proof Hcf as (_ & HFf & _).
  pose proof (bta_rF _ _ _ _ _ _ _ _ _ _ _ HH) as HRFw. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in HRFw.
  assert (BF : 0 <= sp - 4608 /\ sp <= 2 ^ 47)
    by (pose proof HAF as X; unfold amem_rng, SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.BT_FRAME6a in X; lia).
  pose proof (mk_bnd _ (conj BF Hsa')) as BND.    
  assert (BSH : 0 <= (S + 5300) / 2 ^ 3 + 2147450880 < 2 ^ 63) by (clear - HASu; Z.div_mod_to_equations; lia).
  pose proof (RFC n ltac:(rewrite tsize_elems; lia)) as Rn.
  assert (Efc : pb FC n = arr_get FC n) by (unfold pb; apply Z.mod_small; exact Rn).
  destruct (Z.eqb_spec (arr_get FC n) 0) as [CZ|CZ]; destruct (Z.eqb_spec (n + 1) E) as [CE|CE]; cbn [negb].
  - (run1_open 30%nat [true; true; false; true; false; true]
        [RVal (ESub (ELit 18446744073709551615) (EVar 33)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35));
         RVal (ELit 0)] L1P
        [S; T; E; n; HL; sa] FC DL HP DP BC).
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
    3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
     
    50-57: go_fast.
    8-49: go_fast.
    1-7: go_fast.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl n] ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
  - (run1_open 30%nat [true; true; false; true; false; false]
        [RVal (ESub (ELit 18446744073709551615) (EVar 33)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35));
         RVal (ELit 0)] L1P
        [S; T; E; n; HL; sa] FC DL HP DP BC).
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
    3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
     
    50-57: go_fast.
    8-49: go_fast.
    1-7: go_fast.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl n] ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
  - (run1_open 53%nat [true; true; false; false; false; true; false; true; true; false; true; true; true; true]
        [RVal (ESub (ELit 18446744073709551615) (EVar 33)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35));
         RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 32) (ELit 5300)); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0)] L1P
        [S; T; E; n; HL; sa] FC DL HP DP BC).
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
    3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
     
    84-89: go_fast.
    75-83: go_fast.
    62-74: go_fast.
    25-61: go_fast.
    24: go_fast.
    23: go_fast.
    19-22: go_fast.
    18: go_fast.
    1-17: go_fast.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl; KHeap (HL + 1); KDepth n]
      ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
  - (run1_open 53%nat [true; true; false; false; false; true; false; true; true; false; true; true; true; false]
        [RVal (ESub (ELit 18446744073709551615) (EVar 33)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 0 (EVar 35));
         RVal (EAdd (EShr (EAdd (EVar 32) (ELit 5300)) 3) (ELit 2147450880)); RVal (ELit 0);
         RVal (EAdd (EVar 32) (ELit 5300)); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0)] L1P
        [S; T; E; n; HL; sa] FC DL HP DP BC).
    6: SymSplitF6a.symF_cut_acc. 5: SymSplitF6a.symF_cut_sok. 4: SymSplitF6a.symF_cut_fb.
    3: SymSplitF6a.symF_cut_vb. 2: SymSplitF6a.symF_cut_pins. 1: SymSplitF6a.symF_cut_sc.
     
    85-89: go_fast.
    78-84: go_fast.
    69-77: go_fast.
    28-68: go_fast.
    25-27: go_fast.
    24: go_fast.
    23: go_fast.
    19-22: go_fast.
    18: go_fast.
    3-17: go_fast.
    1-2: go_fast.
    blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl; KHeap (HL + 1); KDepth n]
      ltac:(split; [unfold L1REGS; regs_of HR Hfr | fr_weak Hfr]).
Qed.

 
Local Abbreviation L1 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.L1 t).

Lemma L1_step : forall DL HP HL DP n mc, 0 <= n < E ->
  L1 (V DL HP HL DP) n mc =
    if negb (arr_get FC n =? 0)
    then L1 (V DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0))) (n + 1) n
    else L1 (V (arr_set DL n (wrap16 0)) HP HL DP) (n + 1) mc.
Proof using S sa.
  intros DL HP HL DP n mc Hn. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.L1.
  replace (Z.to_nat (E - n)) with (Datatypes.S (Z.to_nat (E - (n + 1)))) by lia.
  cbn [build_tree_loop1]. replace (n <? E) with true by (symmetry; apply Z.ltb_lt; lia).
  rewrite bt_Freq. destruct (arr_get FC n =? 0); cbn [negb].
  - rewrite bt_set_Len. reflexivity.
  - rewrite bt_heap_len, bt_set_heap_len. autorewrite with btupd. reflexivity.
Qed.

Lemma L1_end : forall X mc, L1 X E mc = (X, mc).
Proof using S sa. intros. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.BuildTree6u_1.L1. replace (Z.to_nat (E - E)) with 0%nat by lia. reflexivity. Qed.

Lemma l1_loop : forall k n regs m1 m DL HP HL DP mc Fv FBa,
  E - n <= Z.of_nat k -> 0 <= n < E -> 0 <= HL <= n ->
  (mc = -1 /\ HL = 0 \/ 0 <= mc < n /\ 1 <= HL) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DL = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len HP = 573 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DP = 573 ->
  CI m1 m (V DL HP HL DP) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m1 S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.DSLayout.dsl_SIZE -> LOC m1 Fv FBa -> L1REGS regs n mc ->
  exists R m' DL' HP' HL' DP' mc',
    L1 (V DL HP HL DP) n mc = (V DL' HP' HL' DP', mc')
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x2b8)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_build_tree + 0x3e0)) : word) m' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ CI m1 m' (V DL' HP' HL' DP')
    /\ L1REGS R E mc'
    /\ 0 <= HL' <= E /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DL' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.TreeModel.tsize t /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len HP' = 573 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_len DP' = 573
    /\ (mc' = -1 /\ HL' = 0 \/ 0 <= mc' < E /\ 1 <= HL')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r CLOB1 = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof using HAF HAS HFS HLb HRS HRSs HS8 Hcf Hsa RFC.
  induction k as [|k IH]; intros n regs m1 m DL HP HL DP mc Fv FBa Hk Hn Hhl Hinv LDL LHP LDP HC HZ HLOC HR0; [lia|].
  pose proof tsize_elems as Hte.
  destruct (l1_step regs m1 m DL HP HL DP n mc Fv FBa HC HZ HLOC Hn Hhl LDL LHP LDP HR0)
    as (R1 & m2 & Hms1 & HC1 & HR1 & Hfr1).
  rewrite L1_step by lia.
  destruct (Z.eqb_spec (arr_get FC n) 0) as [CZ|CZ]; cbn [negb] in *;
    destruct (Z.eqb_spec (n + 1) E) as [CE|CE].
  - rewrite CE, L1_end. rewrite CE in HR1.
    exists R1, m2, (arr_set DL n (wrap16 0)), HP, HL, DP, mc.
    split; [reflexivity|]. split; [exact Hms1|]. split; [exact HC1|]. split; [exact HR1|].
    rewrite arr_len_set. repeat (split; [lia|]). exact Hfr1.
  - destruct (IH (n + 1) R1 m1 m2 (arr_set DL n (wrap16 0)) HP HL DP mc Fv FBa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                 ltac:(rewrite arr_len_set; exact LDL) LHP LDP HC1 HZ HLOC HR1)
      as (R2 & m3 & DL' & HP' & HL' & DP' & mc' & E2 & Hms2 & HC2 & HR2 & B1 & B2 & B3 & B4 & B5 & Hfr2).
    exists R2, m3, DL', HP', HL', DP', mc'. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC2|]. split; [exact HR2|].
    repeat (split; [assumption|]).
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - rewrite CE, L1_end. rewrite CE in HR1.
    exists R1, m2, DL, (arr_set HP (HL + 1) n), (HL + 1), (arr_set DP n (wrap8 0)), n.
    split; [reflexivity|]. split; [exact Hms1|]. split; [exact HC1|]. split; [exact HR1|].
    rewrite !arr_len_set. repeat (split; [lia|]). exact Hfr1.
  - destruct (IH (n + 1) R1 m1 m2 DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0)) n Fv FBa ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                 LDL ltac:(rewrite arr_len_set; exact LHP) ltac:(rewrite arr_len_set; exact LDP) HC1 HZ HLOC HR1)
      as (R2 & m3 & DL' & HP' & HL' & DP' & mc' & E2 & Hms2 & HC2 & HR2 & B1 & B2 & B3 & B4 & B5 & Hfr2).
    exists R2, m3, DL', HP', HL', DP', mc'. split; [exact E2|].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC2|]. split; [exact HR2|].
    repeat (split; [assumption|]).
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

End Loop1.
End Walk.
End FXG.
