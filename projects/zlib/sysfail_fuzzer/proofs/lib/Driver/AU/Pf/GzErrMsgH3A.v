(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a CalleeSnp6a AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrMsgRo2A.
Import ListNotations.
Open Scope Z_scope.

 
Lemma gem_segs_eqA :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
Proof. split; reflexivity. Qed.

 
Lemma gem_img_constsA :
  2 ^ 16 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.seg0_hi = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.seg1_lo
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.seg1_lo + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= 2 ^ 60
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo mod 64 = 0.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))); first [apply Z.leb_le; vm_compute; reflexivity | vm_compute; reflexivity].
Qed.

 
Lemma gem_shad_eqA : forall x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad x = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x.
Proof.
  intros x. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
  assert (E : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
    by reflexivity.
  rewrite E. lia.
Qed.

 
Lemma gem_msg_a232A : forall (a : Z) (s : list Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzErrMsgRo2A.gem_msg_roA a s -> 232 <= a.
Proof.
  intros a s (R0 & _). pose proof gem_img_constsA as (K0 & _). lia.
Qed.



Lemma gem_win_shad_rngA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (a n : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi
     - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo <= a -> 0 < n ->
  a + n + 7 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.seg1_lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG a n.
Proof.
  intros RNG a n R A0 N0 A1.
  pose proof gem_img_constsA as (K0 & _ & K2 & _ & K4).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng. rewrite !gem_shad_eqA.
  assert (L0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo <= 64 * (a / 64)).
  { pose proof (Z.div_mod OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo 64 ltac:(lia)) as DM.
    pose proof (Z.div_le_mono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo a 64 ltac:(lia) A0) as DL.
    rewrite K4 in DM. lia. }
  assert (L1 : 64 * ((a + n + 63) / 64) <= a + n + 63) by (apply Z.mul_div_le; lia).
  assert (L2 : 0 <= 64 * (a / 64)) by lia.
  assert (S0 : Z.shiftr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo 3 <= Z.shiftr (64 * (a / 64)) 3)
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shr3_mono; lia).
  assert (S1 : Z.shiftr (64 * ((a + n + 63) / 64)) 3 <= Z.shiftr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi 3).
  { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shr3_mono; [| lia].
    apply Z.mul_nonneg_nonneg; [lia|]. apply Z.div_pos; lia. }
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub RNG _ _ _ _ R);
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of; lia.
Qed.

 
Lemma gem_zb_eqA : forall (s : list Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]
  = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes (s ++ [0]).
Proof.
  intros s. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.zbytes.
  rewrite map_app. reflexivity.
Qed.

Section GemAstrA.
  Context {rc : runConstT}.



Lemma gem_astr_okA : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (so : Z -> Z -> Prop)
    (m : word -> option byte) (a : Z) (s : list Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.cstr_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS so m a s ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m a
    (Z.of_nat (length s) + 1) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzErrMsgRo2A.gem_msg_roA a s ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (Z.of_nat (length s) + 1) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi
     - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok RNG m a s.
Proof.
  intros RNG so m a s C SZ RO AW R.
  destruct C as (B & F & _). destruct RO as (R0 & R1).
  pose proof gem_img_constsA as (K0 & K1 & K2 & K3 & K4).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.astr_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
    rewrite gem_zb_eqA. exact B.
  - exact F.
  - lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6a.A6A_RO_HI. lia.
  - replace (a + Z.of_nat (length s) + 1) with (a + (Z.of_nat (length s) + 1)) by lia.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_unpoisoned_of_shz m a (Z.of_nat (length s) + 1));
      [lia | lia | lia | exact SZ].
  - exact AW.
  - apply gem_win_shad_rngA; [exact R | lia | lia | lia].
Qed.
End GemAstrA.
