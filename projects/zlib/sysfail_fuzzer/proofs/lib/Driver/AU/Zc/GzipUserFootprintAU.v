(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInflateStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfWEA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 
Lemma wsr_shF : forall RNG P n, 0 <= P -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P n)).
Proof.
  intros RNG P n HP Hn H. unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in H.
  eapply rng_sub; [exact H | |]; unfold shadow_of, nshz, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    [ | rewrite Z2Nat.id by (Z.div_mod_to_equations; lia)]; Z.div_mod_to_equations; lia.
Qed.

 
Lemma sh_inF : forall lo hi P len, 0 <= lo -> lo <= P -> P + len <= hi -> 0 < len -> hi mod 8 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of hi.
Proof.
  intros lo hi P len H0 H1 H2 H3 H4. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). split; Z.div_mod_to_equations; lia.
Qed.

Section FpA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

   
  Lemma wsr_subF : forall RNG P n P' n', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' ->
    P' + n' <= P + n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n'.
  Proof using.
    intros RNG P n P' n' H P0 L1 L2 L3. unfold CalleeF6a.win_shad_rng in *.
    unfold AsanEmbed.shad, AsanEmbed.ASHOFF in *.
    eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia);
      change (2 ^ 3) with 8.
    - assert (64 * (P / 64) <= 64 * (P' / 64)) by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
      assert (64 * (P / 64) / 8 <= 64 * (P' / 64) / 8) by (apply Z.div_le_mono; lia). lia.
    - assert (64 * ((P' + n' + 63) / 64) <= 64 * ((P + n + 63) / 64))
        by (apply Z.mul_le_mono_nonneg_l; [lia| apply Z.div_le_mono; lia]).
      assert (64 * ((P' + n' + 63) / 64) / 8 <= 64 * ((P + n + 63) / 64) / 8) by (apply Z.div_le_mono; lia). lia.
  Qed.

  Lemma ent_fpA : forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (R0 : bvmap 5 word)
      (SP lo pv S inp n outp ocap W WN flush TOT0 F : Z),
    0 <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A <= SP -> SP <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L <= F -> F mod 64 = 0 -> F + 64 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
    0 <= pv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG pv 112 ->
    0 <= S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG S 7176 ->
    0 <= inp - 4 -> 0 < n -> inp + n < 2^47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG inp n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG inp n ->
    0 <= outp -> (0 < ocap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG outp ocap /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG outp ocap) ->
    0 <= W -> (0 < WN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG W WN /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG W WN) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.IAFP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcInfWEA.infw_cvZA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) RNG.
  Proof using.
    intros L RNG R0 SP lo pv S inp n outp ocap W WN flush TOT0 F HL0 HLS HST HT FF F64 FT RS RSS RI RIS RFK
      PV0 RP RPS S0 RSt RStS I0 N0 end_address RIN RINS O0 ROUT W0 RW.
    pose proof (fa_ofA_bounds SP) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    unfold A_infwStmt.INFW_STACK_A in HLS.
    set (T := ABase.al_top L) in *.
    set (FK := ABase.al_fake L) in *.
    destruct RFK as (RF1 & RF2 & _).
    unfold AFake_iface.FAKESZ in FT, RF1, RF2.
    unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF in RF2.
    assert (FK0 : 0 <= FK) by (destruct RF1 as (X & _); exact X).
     
    assert (SST : forall P len, lo <= P -> P + len <= T -> 0 < len -> rng RNG (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H1 H2 H3. destruct (sh_inF lo T P len HL0 H1 H2 H3 HT) as (E1 & E2).
      eapply rng_sub; [exact RSS | lia | lia]. }
    constructor; unfold ZcInfWEA.infw_cvZA;
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff ca_opq ca_NF ca_CSP
           ca_FK].
    all: try replace (inp - 4 + 4) with inp by lia; try replace (n + 4 - 4) with n by lia.
    - intros P len HPL. unfold ia_objs in HPL.
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_NF ca_CSP] in HPL. unfold IA_NFR, IA_CSTK in HPL.
      repeat destruct HPL as [HPL | HPL]; try (injection HPL as <- <-); try contradiction.
      + eapply rng_sub; [exact RS | lia | lia].
      + eapply rng_sub; [exact RF1 | lia | lia].
      + exact RP.
      + exact RSt.
      + eapply rng_sub; [exact RS | lia | lia].
    - intros _. exact RIN.
    - intros H. exact (proj1 (ROUT H)).
    - intros H. exact (proj1 (RW H)).
    - replace AddrAUS.img_lo with AddrAUS.img_lo by reflexivity. replace (AddrAUS.img_hi - AddrAUS.img_lo) with (AddrAUS.img_hi - AddrAUS.img_lo) by reflexivity.
      exact RI.
    all: try replace (inp - 4 + 4) with inp by lia; try replace (n + 4 - 4) with n by lia.
    - intros P len HPL. unfold ia_objs in HPL.
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_NF ca_CSP] in HPL. unfold IA_NFR, IA_CSTK in HPL.
      destruct HPL as [HPL | [(HPL & H0) | [(HPL & H0) | (HPL & H0)]]].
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
        * exact (wsr_shF RNG pv 112 PV0 ltac:(lia) RPS).
        * exact (wsr_shF RNG S 7176 S0 ltac:(lia) RStS).
        * apply SST; lia.
      + injection HPL as -> ->. exact (wsr_shF RNG inp n ltac:(lia) ltac:(lia) RINS).
      + injection HPL as -> ->. exact (wsr_shF RNG outp ocap O0 H0 (proj2 (ROUT H0))).
      + injection HPL as -> ->. exact (wsr_shF RNG W WN W0 H0 (proj2 (RW H0))).
    - replace (Z.of_nat (nshz AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo))) with (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo)
        by (vm_compute; reflexivity).
      replace AddrAUS.img_lo with AddrAUS.img_lo by reflexivity. exact RIS.
    -  
      intros P m H1 H2 H3. exact (wsr_subF RNG inp n P m RINS ltac:(lia) H1 ltac:(lia) ltac:(lia)).
    -  
      intros P m H1 H2 H3. exact (wsr_subF RNG outp ocap P m (proj2 (ROUT ltac:(lia))) O0 H1 ltac:(lia) H2).
    - lia.
  Qed.
End FpA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.

Lemma input_end rng mem p n : 0 < n -> GzInflCallSAU.gzi_slice_okAU rng mem p n ->
  p + n < 2^47.
Proof.
  intros positive slice. destruct (slice p n ltac:(lia) ltac:(lia) positive) as (_ & (space & _) & _).
  unfold LayoutA.amem_rng, SHB in space. lia.
Qed.
