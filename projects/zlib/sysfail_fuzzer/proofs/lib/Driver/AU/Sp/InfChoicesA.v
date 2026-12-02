(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA VmCells DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require VmU8S ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation choice := A_hsiteSA.choiceDA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DeflateChoicesA A_wantinfWA StreamChoiceBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ir2StmtS.
Definition read2 (d:DS) :=
  let '(bs,d1) := choice 8 d in let '(md,d2) := choice 5 d1 in (ZArmsGen.iwb_of (8+Z.of_N bs) md,d2).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
Lemma val_nonneg c p : 0<=VmU8S.u8_val c p.
Proof. unfold VmU8S.u8_val. destruct (mv_pc c <? mv_frame_end c);[apply USpTac.zbyte_at_range|lia]. Qed.
Lemma two hp pay cfg d c : vm_rel hp pay cfg d c -> vm_wf d ->
  read2 d = (A_wantinfWA.wiA_wb c (to_bytes (d_prog d)),sd_pc d (mv_pc (A_wantinfWA.wiA_v2 c))).
Proof.
  intros rel wf. destruct (DeflateChoicesA.draw hp pay cfg 8 d c rel wf eq_refl) as (e1 & r1 & w1).
  destruct (DeflateChoicesA.draw hp pay cfg 5 _ _ r1 w1 eq_refl) as (e2 & r2 & w2).
  unfold read2. rewrite e1,e2. unfold A_wantinfWA.wiA_wb. f_equal.
  f_equal.
  - rewrite N2Z.inj_mod,Z2N.id;[reflexivity|apply val_nonneg].
  - rewrite Z2N.inj_mod;[reflexivity|apply val_nonneg|lia].
Qed.
Lemma land15W : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x H. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma iwb_okW : forall bs md, 0 <= bs < 8 -> (md < 5)%N ->
  A_ir2StmtS.ir2_ok
    (ZArmsGen.iwb_of (8 + bs) md).
Proof.
  intros bs md Hb Hm.
  assert (MD : md = 0%N \/ md = 1%N \/ md = 2%N \/ md = 3%N \/ md = 4%N) by lia.
  unfold ZArmsGen.iwb_of,
    A_ir2StmtS.ir2_ok, A_ir2StmtS.ir2_bits.
  destruct MD as [->|[->|[->|[->| ->]]]]; cbn [N.eqb Pos.eqb].
  all: repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end.
  all: rewrite ?land15W by lia.
  all: split; [lia|].
  all: first [ (left; Z.div_mod_to_equations; lia) | (right; Z.div_mod_to_equations; lia) ].
Qed.

Lemma iwb_rangeW : forall bs md, 0 <= bs < 8 -> (md < 5)%N ->
  -15 <= ZArmsGen.iwb_of (8 + bs) md <= 47.
Proof.
  intros bs md Hb Hm.
  assert (MD : md = 0%N \/ md = 1%N \/ md = 2%N \/ md = 3%N \/ md = 4%N) by lia.
  unfold ZArmsGen.iwb_of.
  destruct MD as [->|[->|[->|[->| ->]]]]; cbn [N.eqb Pos.eqb]; lia.
Qed.

Lemma window c data : -15<=A_wantinfWA.wiA_wb c data<=47 /\ A_ir2StmtS.ir2_ok (A_wantinfWA.wiA_wb c data).
Proof.
 unfold A_wantinfWA.wiA_wb. split;[apply iwb_rangeW|apply iwb_okW];Z.div_mod_to_equations;lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
Section Bind.
Context {rc:RunConst.runConstT} {B:Type}.
Variable rest : Z -> DS -> M PStateA (B*DS).
Definition draws := bindD (dsl_choice 8) (fun bs => bindD (dsl_choice 5) (fun md =>
  rest (ZArmsGen.iwb_of (8+Z.of_N bs) md))).
Lemma run R d s Q ms wb d2 : read2 d=(wb,d2) ->
  implMDA R (rest wb d2) s Q ms -> implMDA R (draws d) s Q ms.
Proof.
 intros tuple finish. unfold draws. unfold read2 in tuple.
 do 2 (lazymatch goal with |- implMDA _ (bindD (dsl_choice ?n) _ ?d0) _ _ _ =>
    apply (A_hsiteSA.implMDA_run_bind R (dsl_choice n) (A_hsiteSA.choiceDA n));[intros;apply StreamChoiceBindA.choice_run|];
    cbv beta;destruct (A_hsiteSA.choiceDA n d0) as [?v ?next] eqn:?pick;cbn [fst snd] in * end).
 injection tuple as <- <-. exact finish.
Qed.
End Bind.
