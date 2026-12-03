(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module ZB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
Lemma win_sh_of_A : forall RNG P n, ZB.win_shA RNG P n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbFp6a.win_sh RNG P n.
Proof. intros RNG P n H. unfold ZB.win_shA, shadow_of, SHB in H. unfold win_sh. rewrite !(Z.add_comm 2147450880). exact H. Qed.
Lemma sh_in : forall lo hi P len, 0 <= lo -> lo <= P -> P + len <= hi -> 0 < len -> hi mod 8 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of hi.
Proof.
  intros lo hi P len H0 H1 H2 H3 H4. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). split; Z.div_mod_to_equations; lia.
Qed.
Section E3fA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Lemma e3_fpA : forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (R0 : bvmap 5 word) (sp lo pv S w cp inp nin INN NN F : Z),
    0 <= lo -> lo + 17024 <= sp -> sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L mod 4096 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= F -> F mod 64 = 0 ->
    F + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of pv) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz pv 112)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG cp 48 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of cp) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz cp 48)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz S 7176)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG w 32768 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of w) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz w 32768)) -> ZB.win_shA RNG w 32768 ->
    (0 < INN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG inp INN /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of inp) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz inp INN)) /\ ZB.win_shA RNG inp INN) ->
    (0 < NN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG nin NN /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of nin) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz nin NN)) /\ ZB.win_shA RNG nin NN) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbFp6a.IBFP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBCV sp R0 pv S cp w 32768 nin inp INN NN F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of sp)) RNG.
  Proof.
    intros L RNG R0 sp lo pv S w cp inp nin INN NN F HL0 HLS HST HT FF F64 FT RS RSS RI RIS RFK RP RPS RC RCS RSt RStS
      RW RWS RWW RIN RNN.
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2). unfold IB_SAVE in Fa1.
    set (T := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) in *.
    set (FK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) in *.
    destruct RFK as (RF1 & RF2 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in FT, RF1, RF2.
    unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF in RF2.
    assert (T8 : T mod 8 = 0) by (clear - HT; Z.div_mod_to_equations; lia).
    assert (FK0 : 0 <= FK) by (destruct RF1 as (X & _); exact X).
    assert (SST : forall P len, lo <= P -> P + len <= T -> 0 < len -> rng RNG (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H1 H2 H3. destruct (sh_in lo T P len HL0 H1 H2 H3 T8) as (E1 & E2).
      eapply rng_sub; [exact RSS | lia | lia]. }
    constructor; cbn [bc_sp bc_R0 bc_ZP bc_S bc_CP bc_W bc_WN bc_NIN bc_INP bc_INN bc_NN bc_NF bc_CSP].
    - intros P len HPL. unfold ib_objs in HPL. cbn [bc_sp bc_R0 bc_ZP bc_S bc_CP bc_W bc_WN bc_NIN bc_INP bc_INN bc_NN
        bc_NF bc_CSP] in HPL. unfold IB_NFR, IB_CSTK in HPL.
      repeat destruct HPL as [HPL | HPL]; try (injection HPL as <- <-); try contradiction.
      + eapply rng_sub; [exact RS | lia | lia].
      + eapply rng_sub; [exact RF1 | lia | lia].
      + exact RP.
      + exact RSt.
      + exact RC.
      + exact RW.
      + eapply rng_sub; [exact RS | lia | lia].
    - intros H. exact (proj1 (RIN H)).
    - intros H. exact (proj1 (RNN H)).
    - exact RI.
    - intros P len HPL. unfold ib_objs in HPL. cbn [bc_sp bc_R0 bc_ZP bc_S bc_CP bc_W bc_WN bc_NIN bc_INP bc_INN bc_NN
        bc_NF bc_CSP] in HPL. unfold IB_NFR, IB_CSTK in HPL.
      destruct HPL as [HPL | [(HPL & H0) | (HPL & H0)]].
      + repeat destruct HPL as [HPL | HPL]; try (injection HPL as <- <-); try contradiction.
        * apply SST; lia.
        *
          eapply rng_sub; [exact RF2 | |].
          -- unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
             clear - FF FK0. Z.div_mod_to_equations. lia.
          -- unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
             assert (E : (F + 64 - 1) / 8 - F / 8 + 1 = 8) by (clear - F64; Z.div_mod_to_equations; lia).
             rewrite E. change (Z.of_nat (Z.to_nat 8)) with 8.
             clear - FT FF FK0 F64. Z.div_mod_to_equations. lia.
        * exact RPS.
        * exact RStS.
        * exact RCS.
        * exact RWS.
        * apply SST; lia.
      + injection HPL as <- <-. exact (proj1 (proj2 (RIN H0))).
      + injection HPL as <- <-. exact (proj1 (proj2 (RNN H0))).
    - replace (Z.of_nat (nshz AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo))) with (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo)
        by (vm_compute; reflexivity).
      exact RIS.
    - exact (win_sh_of_A RNG w 32768 RWW).
    - intros H. exact (win_sh_of_A RNG inp INN (proj2 (proj2 (RIN H)))).
    - intros H. exact (win_sh_of_A RNG nin NN (proj2 (proj2 (RNN H)))).
  Qed.
End E3fA.
