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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbStk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require IbPostKitA.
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
 
Ltac kill_not := try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges app];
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

 
Lemma sh_rng : forall x, 8 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x - 2147450880) <= x < 8 * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x - 2147450880) + 8.
Proof. intros x. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. Qed.

Lemma nshz_al8 : forall k n, 0 <= k -> 0 < n -> Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (8 * k) (8 * n)) = n.
Proof.
  intros k n Hk Hn. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma mod_ex : forall x d, 0 < d -> x mod d = 0 -> exists k, x = d * k.
Proof. intros x d Hd H. exists (x / d). Z.div_mod_to_equations. lia. Qed.

Lemma fake_al : forall L, exists k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L = 4096 * k.
Proof. intros L. unfold ABase.al_fake. eexists. reflexivity. Qed.

Lemma in_dec : forall lo hi x : Z, (lo <= x < hi) \/ ~ (lo <= x < hi).
Proof. intros. lia. Qed.

Lemma shad_shadow : forall t, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad t = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of t.
Proof.
  intros t. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB. lia.
Qed.

Lemma shz0_byte : forall (m : mem) P len x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) -> 2147450880 <= x ->
  m (Z_to_bv 64 x) = Some (Z_to_bv 8 0).
Proof.
  intros m P len x H Hx HX. unfold shz0, u8ro in H. destruct H as (H0 & H1 & H).
  rewrite repeat_length in H1, H.
  pose proof (H (Z.to_nat (x - shadow_of P)) ltac:(lia)) as B.
  rewrite nth_error_repeat in B by lia.
  replace (shadow_of P + Z.of_nat (Z.to_nat (x - shadow_of P))) with x in B by lia.
  rewrite ref_mrd_overlay in B by (rewrite wa_unsigned by lia; change AddrAUS.img_hi with AddrAUS.img_hi; lia).
  exact B.
Qed.
