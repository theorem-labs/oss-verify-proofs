(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack InfBackO.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowE1 FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZIBA Require IbPostKitA.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

 
Definition hidt (P : Prop) : Prop := P.
Ltac hide_t := repeat match goal with
  | H : ?A \/ ?B |- _ => change (hidt (A \/ B)) in H
  | H : ~ ?A |- _ => change (hidt (~ A)) in H
  end.
Ltac kill := first [ lia | match goal with N : hidt _ |- _ => unfold hidt in N; lia end
                         | match goal with N : hidt _, N' : hidt _ |- _ => unfold hidt in N, N'; lia end ].
 
Ltac kill_not := try unfold FrameA.fake_out, stk_out; cbn [MemRel.in_franges app];
  let D := fresh "D" in intros D; repeat (destruct D as [D|D]; [kill|]);
  match type of D with False => destruct D | _ => kill end.
 
Ltac split_not H :=
  match type of H with
  | ~ (?A \/ ?B) =>
      let N := fresh "N" in assert (N : hidt (~ A)) by exact (fun D => H (or_introl D));
      let H' := fresh "H" in assert (H' : ~ B) by exact (fun D => H (or_intror D));
      clear H; split_not H'
  | ~ False => clear H
  end.

 
Lemma sh_rng : forall x, 8 * (shadow_of x - 2147450880) <= x < 8 * (shadow_of x - 2147450880) + 8.
Proof. intros x. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma nshz_al8 : forall k n, 0 <= k -> 0 < n -> Z.of_nat (nshz (8 * k) (8 * n)) = n.
Proof.
  intros k n Hk Hn. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma mod_ex : forall x d, 0 < d -> x mod d = 0 -> exists k, x = d * k.
Proof. intros x d Hd H. exists (x / d). Z.div_mod_to_equations. lia. Qed.

Lemma fake_al : forall L, exists k, ABase.al_fake L = 4096 * k.
Proof. intros L. unfold ABase.al_fake. eexists. reflexivity. Qed.

Lemma in_dec : forall lo hi x : Z, (lo <= x < hi) \/ ~ (lo <= x < hi).
Proof. intros. lia. Qed.

Lemma shad_shadow : forall t, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad t = shadow_of t.
Proof.
  intros t. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB. lia.
Qed.

Lemma shz0_byte : forall (m : mem) P len x, shz0 psegsAS m P len ->
  shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) -> 2147450880 <= x ->
  m (Z_to_bv 64 x) = Some (Z_to_bv 8 0).
Proof.
  intros m P len x H Hx HX. unfold shz0, u8ro in H. destruct H as (H0 & H1 & H).
  rewrite repeat_length in H1, H.
  pose proof (H (Z.to_nat (x - shadow_of P)) ltac:(lia)) as B.
  rewrite nth_error_repeat in B by lia.
  replace (shadow_of P + Z.of_nat (Z.to_nat (x - shadow_of P))) with x in B by lia.
  rewrite ref_mrd_overlay in B by (rewrite wa_unsigned by lia; change AddrAS.img_hi with (addr! AddrAS.img_hi); lia).
  exact B.
Qed.
