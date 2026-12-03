(*                      (              ):       decimal IMAGE values written by name (                 , the rule of          's Zc twins): (addr! (AddrA.img_hi - AddrA.img_lo)) x2; the image bottom (the same value in
   r2) as AddrA.img_lo x3. No other change to the relabel_a1 + repath_a1 text. *)
(* reloc14 5bc2dbcf3c867a6c0e9152b5a9e232bd *)
(*         (ENT = A_infwJRe.infw_entry2A, part F): the call's footprint IAFP at ENT's call constants, the inflate twin of
   ZIB_A's ZIBA/IbE3fA.e3_fpA. The stack pieces and their shadow lie in the footprint of the stack to the run's top
   (zi_hook_preA), the hbuf frame and its shadow in the fake region's (afake_rng), strm / the state / the input / the
   output / the window and their shadow in their slices' (slice_okIA's rng and win_shad_rng, through wsr_shF), the image
   and its shadow in the image's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (*            addr! *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwStmt A_infwEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** a slice's window shadow footprint covers its shadow bytes *)
Lemma wsr_shF : forall RNG P n, 0 <= P -> 0 < n -> CalleeF6a.win_shad_rng RNG P n ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n HP Hn H. unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in H.
  eapply rng_sub; [exact H | |]; unfold shadow_of, nshz, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    [ | rewrite Z2Nat.id by (Z.div_mod_to_equations; lia)]; Z.div_mod_to_equations; lia.
Qed.

(** the shadow of a piece [P, P + len) of [lo, hi), 8-aligned hi, inside [shadow_of lo, shadow_of hi) *)
Lemma sh_inF : forall lo hi P len, 0 <= lo -> lo <= P -> P + len <= hi -> 0 < len -> hi mod 8 = 0 ->
  shadow_of lo <= shadow_of P /\ shadow_of P + Z.of_nat (nshz P len) <= shadow_of hi.
Proof.
  intros lo hi P len H0 H1 H2 H3 H4. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). split; Z.div_mod_to_equations; lia.
Qed.

Section FpA.
  Context {rc : runConstT}.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

  (** IAFP r11 (       ): a sub-range's 64-aligned shadow window (ZdSetDictBrA.wsr_subA, word for word) *)
  Lemma wsr_subF : forall RNG P n P' n', CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' ->
    P' + n' <= P + n -> CalleeF6a.win_shad_rng RNG P' n'.
  Proof.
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

  Lemma ent_fpA : forall (L : ABase.alayout) (RNG : footprint) (R0 : bvmap 5 word)
      (SP lo pv S inp n outp ocap W WN flush TOT0 F : Z),
    0 <= lo -> lo + A_infwStmt.INFW_STACK_A <= SP -> SP <= ABase.al_top L -> ABase.al_top L mod 8 = 0 ->
    ABase.al_fake L <= F -> F mod 64 = 0 -> F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ ->
    rng RNG lo (ABase.al_top L - lo) ->
    rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
    AFake_iface.afake_rng L RNG ->
    0 <= pv -> rng RNG pv 112 -> CalleeF6a.win_shad_rng RNG pv 112 ->
    0 <= S -> rng RNG S 7176 -> CalleeF6a.win_shad_rng RNG S 7176 ->
    0 <= inp - 4 -> 0 <= n -> rng RNG (inp - 4) (n + 4) -> CalleeF6a.win_shad_rng RNG (inp - 4) (n + 4) ->
    0 <= outp -> (0 < ocap -> rng RNG outp ocap /\ CalleeF6a.win_shad_rng RNG outp ocap) ->
    0 <= W -> (0 < WN -> rng RNG W WN /\ CalleeF6a.win_shad_rng RNG W WN) ->
    IAFP (A_infwEntry.infw_cvA R0 SP pv S inp outp W n ocap WN flush TOT0 F L) RNG.
  Proof.
    intros L RNG R0 SP lo pv S inp n outp ocap W WN flush TOT0 F HL0 HLS HST HT FF F64 FT RS RSS RI RIS RFK
      PV0 RP RPS S0 RSt RStS I0 N0 RIN RINS O0 ROUT W0 RW.
    pose proof (fa_ofA_bounds SP) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    unfold A_infwStmt.INFW_STACK_A in HLS.
    set (T := ABase.al_top L) in *.
    set (FK := ABase.al_fake L) in *.
    destruct RFK as (RF1 & RF2 & _).
    unfold AFake_iface.FAKESZ in FT, RF1, RF2.
    unfold AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF in RF2.
    assert (FK0 : 0 <= FK) by (destruct RF1 as (X & _); exact X).
    (* the stack objects' shadows inside the stack's *)
    assert (SST : forall P len, lo <= P -> P + len <= T -> 0 < len -> rng RNG (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H1 H2 H3. destruct (sh_inF lo T P len HL0 H1 H2 H3 HT) as (E1 & E2).
      eapply rng_sub; [exact RSS | lia | lia]. }
    constructor; unfold A_infwEntry.infw_cvA;
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff ca_opq ca_NF ca_CSP
           ca_FK].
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
    - replace AddrA.img_lo with AddrA.img_lo by reflexivity. replace (addr! (AddrA.img_hi - AddrA.img_lo)) with (AddrA.img_hi - AddrA.img_lo) by reflexivity.
      exact RI.
    - intros P len HPL. unfold ia_objs in HPL.
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_NF ca_CSP] in HPL. unfold IA_NFR, IA_CSTK in HPL.
      destruct HPL as [HPL | [(HPL & H0) | [(HPL & H0) | (HPL & H0)]]].
      + repeat destruct HPL as [HPL | HPL]; try (injection HPL as <- <-); try contradiction.
        * apply SST; lia.
        * (* the hbuf frame's 8 shadow bytes inside the fake region's *)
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
      + injection HPL as -> ->. exact (wsr_shF RNG (inp - 4) (n + 4) I0 ltac:(lia) RINS).
      + injection HPL as -> ->. exact (wsr_shF RNG outp ocap O0 H0 (proj2 (ROUT H0))).
      + injection HPL as -> ->. exact (wsr_shF RNG W WN W0 H0 (proj2 (RW H0))).
    - replace (Z.of_nat (nshz AddrA.img_lo (addr! (AddrA.img_hi - AddrA.img_lo)))) with (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)
        by (vm_compute; reflexivity).
      replace AddrA.img_lo with AddrA.img_lo by reflexivity. exact RIS.
    - (* IAFP r11: the input's sub-ranges *)
      intros P m H1 H2 H3. exact (wsr_subF RNG (inp - 4) (n + 4) P m RINS I0 H1 ltac:(lia) H2).
    - (* IAFP r11: the output's sub-ranges *)
      intros P m H1 H2 H3. exact (wsr_subF RNG outp ocap P m (proj2 (ROUT ltac:(lia))) O0 H1 ltac:(lia) H2).
  Qed.
End FpA.
