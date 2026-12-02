(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg AProto ABase AMalloc_iface ADepot_iface F_adepot AFake_iface ADslRanges AInstance AInstanceMSAU AInstanceFSAU AFreeAll.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFreeRecI ARecW2T8 F_amerge F_adorecW4 F_arta ASysUnmapP ASysRelP Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import AFreeIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC4. Context {rc : runConstT}.

Definition hull_row : Z * Z :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout,
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout).

Lemma hull_row_eq : hull_row = (AddrAUS.d_stdout__buf - 48, AddrAUS.d_stdout__buf + 1040).
Proof. vm_compute. reflexivity. Qed.

Definition ci_okb (iv : Z * Z) : bool :=
  (AddrAUS.img_lo <=? fst iv) && ((snd iv <=? ADEPOT_LO) || (ADEPOT_HI <=? fst iv)) && (snd iv <=? AIMG_HI)
  && ((snd iv <=? AINSTANCE + 728) || (AINSTANCE + 920 <=? fst iv))
  && ((snd iv <=? AddrAUS.d__ZN11__sanitizerL26internal_alloc_placeholderE)
      || (AddrAUS.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAUS.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <=? fst iv))
  && ((snd iv <=? AddrAUS.d__ZN11__sanitizerL30internal_allocator_initializedE)
      || (AddrAUS.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <=? fst iv))
  && ((snd iv <=? AINSTANCE) || (AINSTANCE + 728 <=? fst iv)).

Lemma ci_okb_sound : forall iv, ci_okb iv = true ->
  (AddrAUS.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
   /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
   /\ (snd iv <= AddrAUS.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrAUS.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAUS.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
   /\ (snd iv <= AddrAUS.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrAUS.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv))
  /\ (snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv).
Proof.
  intros iv H. unfold ci_okb in H.
  repeat match type of H with
         | _ && _ = true => apply andb_prop in H; destruct H as [H ?H]
         end.
  repeat match goal with
         | X : _ || _ = true |- _ => apply orb_prop in X
         end.
  repeat match goal with
         | X : (_ <=? _) = true |- _ => apply Z.leb_le in X
         | X : (_ <=? _) = true \/ (_ <=? _) = true |- _ => destruct X as [X|X]; apply Z.leb_le in X
         end.
  all: tauto.
Qed.

Lemma hull_okb : ci_okb hull_row = true.
Proof. vm_compute. reflexivity. Qed.

 
Lemma depot_row_okb : ci_okb (ADEPOT_LO, ADEPOT_LO + 8) = false.
Proof. vm_compute. reflexivity. Qed.

Fail Check (eq_refl : ci_okb (ADEPOT_LO, ADEPOT_LO + 8) = true).

Definition aci_H : list (Z * Z) := AInstanceMSAU.aci_I ++ [hull_row].

Lemma aheap_pres_app_l : forall (CI CI2 : list (Z * Z)) LB SP m m',
  aheap_pres (CI ++ CI2) LB SP m m' -> aheap_pres CI LB SP m m'.
Proof.
  intros CI CI2 LB SP m m' H a Ha Hc. apply H; [exact Ha|].
  unfold aclient_addr, in_ranges in *.
  destruct Hc as [Hc|[(iv & Hiv & Hr)|[Hc|(a' & Ha' & ->)]]].
  - left; exact Hc.
  - right; left. exists iv. split; [apply in_or_app; left; exact Hiv| exact Hr].
  - right; right; left; exact Hc.
  - right; right; right. exists a'. split; [|reflexivity].
    destruct Ha' as [X|[(iv & Hiv & Hr)|X]].
    + left; exact X.
    + right; left. exists iv. split; [apply in_or_app; left; exact Hiv| exact Hr].
    + right; right; exact X.
Qed.

Lemma hull_shad_addr : forall LB SP x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) <= x
    < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) ->
  0 <= x < 2^64 /\ aclient_addr aci_H LB SP x.
Proof.
  intros LB SP x Hx.
  assert (B0 : (fst hull_row) mod 8 = 0) by (vm_compute; reflexivity).
  assert (B1 : (snd hull_row) mod 8 = 0) by (vm_compute; reflexivity).
  assert (B2 : 0 <= fst hull_row) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (B3 : ASHOFF + snd hull_row / 8 <= 2^64) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (B4 : 0 <= ASHOFF) by (unfold ASHOFF; lia).
  unfold AsanEmbed.shad in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2^3) with 8 in Hx.
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) with (fst hull_row) in Hx.
  change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) with (snd hull_row) in Hx.
  assert (Hin : In hull_row aci_H) by (apply in_or_app; right; left; reflexivity).
  assert (AR : fst hull_row <= 8 * (x - ASHOFF) < snd hull_row /\ 0 <= x < 2^64).
  { revert Hx B0 B1 B2 B3. generalize (fst hull_row) (snd hull_row). intros R0 R1 Hx B0 B1 B2 B3.
    pose proof (Z.div_mod R0 8 ltac:(lia)) as D0. pose proof (Z.div_mod R1 8 ltac:(lia)) as D1.
    set (q0 := R0 / 8) in *. set (q1 := R1 / 8) in *. clearbody q0 q1. lia. }
  destruct AR as [AR1 AR2].
  split; [exact AR2|].
  unfold aclient_addr, in_ranges. right; right; right. exists (8 * (x - ASHOFF)). split.
  - right; left. exists hull_row. split; [exact Hin| exact AR1].
  - symmetry. apply shad_unshad.
Qed.

Theorem AHI_free_ishz : afree_ishz_stmt AInstanceMSAU.aci_I AHEAP_I.
Proof.
  assert (FT : afree_stmt aci_H AHEAP_I).
  { refine (afree_total adepot_iface AFAKE AHQ_laws aci_H _ _ AFreeRecI.adepot_mframe_I AFreeRecI.afake_mframe_AFAKE
             (ARecW2T8.rec_spec8 F_amerge.merge_spec
                (F_adorecW4.dorec_closed F_arta.rta_spec ASysUnmapP.unm_stmtA_ok ASysRelP.rel_stmtA_ok))).
    - apply Forall_app. split; [exact AInstanceFSAU.aci_okQ|].
      apply Forall_cons; [|apply Forall_nil]. exact (proj1 (ci_okb_sound hull_row hull_okb)).
    - apply Forall_app. split; [exact AInstanceMSAU.aci_ok2|].
      apply Forall_cons; [|apply Forall_nil]. exact (proj2 (ci_okb_sound hull_row hull_okb)). }
  unfold afree_ishz_stmt.
  intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m st LB p A n lo tr H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14.
  eapply implF_epost_mono.
  { exact (FT L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m st LB p A n lo tr H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14). }
  intros r RNG' ms' HQ. unfold afree_post in HQ. cbv beta in HQ. unfold afree_ishz_post. cbv beta.
  destruct HQ as (FPK & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & EQ & MI & ST & PR & AH).
  split; [exact FPK|].
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact EQ|]. split; [exact MI|]. split; [exact ST|].
  split; [exact (aheap_pres_app_l AInstanceMSAU.aci_I [hull_row] _ _ _ _ PR)|].
  split; [|exact AH].
  intros x Hx. destruct (hull_shad_addr (lb_remove p LB) (bv_unsigned sp) x Hx) as [Hr Hc]. exact (PR x Hr Hc).
Qed.

Theorem AI_of_free_ishz : forall FREE, AFREE_ISHZ (AInstanceFSAU.AI_of FREE).
Proof. intros FREE. unfold AFREE_ISHZ. exact AHI_free_ishz. Qed.

 
Lemma AI_of_DRV_ranges : forall FREE a, in_ranges drv_img_ranges a -> in_ranges (aci (AInstanceFSAU.AI_of FREE)) a.
Proof. intros FREE a (iv & Hin & Hr). exists iv. split; [apply AInstanceFSAU.AI_of_DRV_CI; exact Hin| exact Hr]. Qed.

 
Theorem AI_SA_free_ishz : AFREE_ISHZ AInstanceFSAU.AI_SA.
Proof. exact (AI_of_free_ishz AInstanceFSAU.AHI_free). Qed.

End CANSEC4.
