(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzOpenSAU RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLitFactsAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).



Definition GZ_STR_OUT_RO_A (str_out : Z -> Z -> Prop) : Prop :=
  forall a n : Z, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsAUS (Mem.wa x) = true) -> str_out a n.

 
Lemma gz_str_out_ro_trueA : GZ_STR_OUT_RO_A (fun _ _ => True).
Proof. intros a n _ _. exact I. Qed.

Section GzErrLitA.
  Variable sched_fp : Z -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable str_out : Z -> Z -> Prop.

   
  Hypothesis K_SOR : GZ_STR_OUT_RO_A str_out.
   
  Hypothesis K_LITSH : forall (m : mem) (a : Z) (s : list Z),
      glob_shzS m -> In (a, s) RoLitSAU.gz_ro_lits -> shz psegsAUS m a (Z.of_nat (length s) + 1).

  Lemma gz_err_lit_branchA :
    forall (RNG : ExecF.footprint) (m : mem) aclientS LBs (sp tp : word) (a : Z) (s : list Z) Lm (p : Z) g,
      In (a, s) RoLitSAU.gz_ro_lits ->
      Mem.mem_inv psegsAUS m -> glob_shzS m ->
      ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      ExecF.rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
      (forall x, GzOpenSAU.gz_error_xA Lm p g x -> AddrAUS.img_hi <= x) ->
      GzCallP.cstr_at psegsAUS str_out m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
      /\ exists slack : list byte,
           GzOpenS.msg_slack psegsAUS m a s slack
           /\ GzCallAU.gz_str_kept_roA psegsAUS sched_fp errno_addrA sys_fpA aclientS LBs sp tp a
                (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
           /\ GzOpenSAU.str_shA RNG m a (Z.of_nat (length s) + 1) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
           /\ GzOpenSAU.msg_avoids_xA Lm p g a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
           /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2 ^ 47.
  Proof.
    intros RNG m aclientS LBs sp tp a s Lm p g Hin MI GS RI RS HX.
    destruct (GzLitFactsAU.gz_lit_factsA a s m Hin MI)
      as (BY & FA & HA & HL & (slack & LS & BS) & RO & ILO & IHI & AM).
    assert (HI47 : AddrAUS.img_hi <= 2 ^ 47) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (HLO0 : 0 <= AddrAUS.img_lo) by (apply Z.leb_le; vm_compute; reflexivity).
    set (n := Z.of_nat (length s)) in *.
    assert (Hn : 0 <= n) by (unfold n; lia).
    split.
    { unfold GzCallP.cstr_at. fold n. split; [exact BY |]. split; [exact FA |].
      apply K_SOR; [lia |]. intros x Hx. apply RO. lia. }
    split; [exact HA |]. split; [exact HL |].
    exists slack. rewrite LS. change (Z.of_nat 7) with 7.
    split.
    { unfold GzOpenS.msg_slack. fold n. split; [exact BS |]. rewrite LS. change (Z.of_nat 7) with 7.
      pose proof (Z.mod_pos_bound (- (a + n + 1)) 8 ltac:(lia)). lia. }
    split.
    { intros x Hx. right. apply RO. lia. }
    split.
    { unfold GzOpenSAU.str_shA. split; [exact (K_LITSH m a s GS Hin) |].
      split; [replace (n + 1 + 7) with (n + 8) by lia; exact AM |].
      split.
      - eapply ExecF.rng_sub; [exact RI | lia | lia].
      - unfold nshz, shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        assert (D1 : AddrAUS.img_lo / 8 <= a / 8) by (apply Z.div_le_mono; lia).
        assert (D2 : a / 8 <= (a + (n + 1) - 1) / 8) by (apply Z.div_le_mono; lia).
        assert (D3 : (a + (n + 1) - 1) / 8 + 1 <= AddrAUS.img_hi / 8).
        { replace ((a + (n + 1) - 1) / 8 + 1) with ((a + (n + 1) - 1 + 1 * 8) / 8)
            by (rewrite Z.div_add by lia; reflexivity).
          apply Z.div_le_mono; lia. }
        rewrite Z2Nat.id by lia.
        eapply ExecF.rng_sub; [exact RS | lia | lia]. }
    split.
    { intros x Hx HXx. specialize (HX x HXx). lia. }
    lia.
  Qed.
End GzErrLitA.
