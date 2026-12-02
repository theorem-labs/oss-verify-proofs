(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32 H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s1_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Section SA27S1Pf.
  Context {rc : runConstT}.

   
  Lemma sa27_evtF_eq : forall (RNG : footprint) (Q : machine_state -> Prop) (s s' : machine_state),
    evtF psegsAS RNG Q s -> s = s' -> evtF psegsAS RNG Q s'.
  Proof. intros RNG Q s s' H E. subst s'. exact H. Qed.

   
  Lemma sa27_byte_eq : forall f g : Z -> Z, zforallb 256 0 (fun x => f x =? g x) = true ->
    forall b, 0 <= b < 256 -> f b = g b.
  Proof. intros f g H b Hb. apply Z.eqb_eq. exact (byte_cases (fun x => f x =? g x) H b Hb). Qed.

   
  Ltac sa27_bytefix b Hb g :=
    match goal with |- context [Z_to_bv 64 ?e] =>
      lazymatch e with context [b] => idtac end;
      lazymatch e with b => fail | _ => idtac end;
      let P := eval pattern b in e in
      lazymatch P with ?f b =>
        let E := fresh "E" in
        assert (E : f b = g b) by (apply (sa27_byte_eq f g); [vm_compute; reflexivity| exact Hb]);
        cbv beta in E; rewrite E; clear E
      end
    end.

   
  Ltac sa27_closeK K :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => eapply sa27_evtF_eq; [eapply (K mm)| ] end.

  Lemma sa27_s1 : sa27_s1_stmt.
  Proof.
    unfold sa27_s1_stmt.
    intros Q RNG SP S1 vA fl v P m F fc w72 w80 w112 x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25
      x26 x28 x29 x30 x31 FL V PB MI PRE SHB0 SZV0 SZP0 RV RP VIM PLP C72 C112 SEPV SEPP HS1 S1T FS1 FIM FV FVS FP FPS K.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (A_hgetA.amem_rng_bnd _ _ RP) as [_ PB47].
    pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47].
    pose proof (u8_val_range v P) as BR.
    pose proof (A_hgetA.nshz_alA vA 81 ltac:(lia) AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (A_hgetA.shadow_topA vA 648 RV ltac:(lia)) as [SV0 SVT].
    pose proof (A_hgetA.shadow_topA (mv_prog v) (mv_prog_len v) RP PLP) as [SP0 SPT].
    rewrite N81 in SVT. change (Z.of_nat 81) with 81 in SVT.
    pose proof SZV0 as SZV. unfold shz0, VSIZE in SZV. rewrite N81 in SZV.
    rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    pose proof SZP0 as (r & LAST & SZU).
    pose proof (A_hgetA.shz_len_divA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) as NBv.
    rewrite (A_hgetA.nshz_lenA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) in SPT, FPS.
    unfold shadow_of in SZV, SZU, FVS, FPS, SV0, SVT, SP0, SPT.
    pose proof (A_hgetA.shadow_side2A vA 648 _ _ _ _ RV SV0 SVT SP0 SPT) as SVR.
    assert (PB0 : id (u8ro psegsAS m (mv_prog v) P)) by exact PB.
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
      clearbody SPB.
    pose proof (rw_cells_bound _ _ _ _ C72) as C72B. pose proof (rw_cells_bound _ _ _ _ C112) as C112B.
    cbn [cells_size csize Nat.add] in C72B, C112B.
    pose proof (munch_refl [(vA + 16, vA + 24); (S1 + 72, S1 + 88); (S1 + 112, S1 + 120)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    assert (BO : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (S1 + 72, S1 + 88); (S1 + 112, S1 + 120)] x)
      by (intros x Hx; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in *; repeat split; try exact I; lia).
    assert (E16 : shadow_of (vA + 16) = SV + 2)
      by (unfold id in ESV; rewrite ESV; unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia).
    assert (E32 : shadow_of (vA + 32) = SV + 4)
      by (unfold id in ESV; rewrite ESV; unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia).
    assert (EK : Z.b2z (0 <? fl) + 1 = fl + 1) by (destruct FL as [-> | ->]; reflexivity).
    rewrite E16, E32 in K.
    vat_open V.
    unfold SA27_RET_FLAG.
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_true.
    zstep.
    zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV 4. zstep. zstep. if_true.
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV 0. fix0. zstep. zstep. if_true.
      shz_rd SZV 2. zstep. zstep. if_true.
      zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZPc : shz psegsAS mc (mv_prog v) (mv_prog_len v))
          by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]) end.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        destruct (shz_read psegsAS mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                    SZPc ltac:(lia)) as (ks & RDP & AOK) end.
      unfold shadow_of in RDP. clear SZPc.
      set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB).
      { unfold QS. unfold id in EPB, NBR. rewrite EPB, NBR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia).
        assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia).
        lia. }
      zstep.
      assert (EPC : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT); reflexivity).
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      assert (EU : u8_val v P = bv_unsigned b)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT); exact ZB).
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. if_true.
        pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
        pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
        assert (EBv : b = Z_to_bv 8 (bv_unsigned b))
          by (apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256; symmetry; apply Z.mod_small; lia).
        rewrite EBv in RB. clear EBv.
        set (bb := bv_unsigned b) in *. clearbody bb. clear NB1 ZB.
        zstep. try sa27_bytefix bb RBb (fun x : Z => x).
        zstep. zstep. sa27_bytefix bb RBb (fun x : Z => x * 171).
        zstep. sa27_bytefix bb RBb (fun x : Z => x / 3).
        zstep. sa27_bytefix bb RBb (fun x : Z => 2 * (x / 3)).
        zstep. sa27_bytefix bb RBb (fun x : Z => x - x / 3).
        zstep. sa27_bytefix bb RBb (fun x : Z => x mod 3).
        zstep. sa27_bytefix bb RBb (fun x : Z => x mod 3).
        zstep. zstep.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite EK in *.
        sa27_closeK K.
        * rewrite EPC. vat_close. exact V.
        * exact PB.
        * exact MI.
        * unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
          pose proof SHB0 as [GOT0 SHV0].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT0, SHV0.
          pose proof HS1 as HS1u. unfold HIGHMEM_LO in HS1u.
          split.
          -- eapply rw_cells_munch; [exact GOT0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
          -- eapply rw_cells_munch; [exact SHV0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
        * eapply shz0_munch; [lia| lia| lia| exact BO| exact SZV0| exact MU].
        * eapply shz_munch; [lia| lia| lia| exact BO| exact SZP0| exact MU].
        * rewrite EU. exact C72.
        * exact C112.
        * exact MU.
        * exact WM.
        * reflexivity.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        lazymatch goal with |- context [if negb true then ?a else ?c] => change (if negb true then a else c) with c end.
        zstep.
        pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
        pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
        assert (EBv : b = Z_to_bv 8 (bv_unsigned b))
          by (apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256; symmetry; apply Z.mod_small; lia).
        rewrite EBv in RB. clear EBv.
        set (bb := bv_unsigned b) in *. clearbody bb. clear NB1 ZB.
        zstep. try sa27_bytefix bb RBb (fun x : Z => x).
        zstep. zstep. sa27_bytefix bb RBb (fun x : Z => x * 171).
        zstep. sa27_bytefix bb RBb (fun x : Z => x / 3).
        zstep. sa27_bytefix bb RBb (fun x : Z => 2 * (x / 3)).
        zstep. sa27_bytefix bb RBb (fun x : Z => x - x / 3).
        zstep. sa27_bytefix bb RBb (fun x : Z => x mod 3).
        zstep. sa27_bytefix bb RBb (fun x : Z => x mod 3).
        zstep. zstep.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite EK in *.
        sa27_closeK K.
        * rewrite EPC. vat_close. exact V.
        * exact PB.
        * exact MI.
        * unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
          pose proof SHB0 as [GOT0 SHV0].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT0, SHV0.
          pose proof HS1 as HS1u. unfold HIGHMEM_LO in HS1u.
          split.
          -- eapply rw_cells_munch; [exact GOT0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
          -- eapply rw_cells_munch; [exact SHV0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
        * eapply shz0_munch; [lia| lia| lia| exact BO| exact SZV0| exact MU].
        * eapply shz_munch; [lia| lia| lia| exact BO| exact SZP0| exact MU].
        * rewrite EU. exact C72.
        * exact C112.
        * exact MU.
        * exact WM.
        * reflexivity.
    - brF_f K2. clear K2.
      zstep. zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      assert (EPC : u8_pc v = mv_pc v)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      rewrite EK in *.
      sa27_closeK K.
      + rewrite EPC. vat_close. exact V.
      + exact PB.
      + exact MI.
      + unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
        pose proof SHB0 as [GOT0 SHV0].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT0, SHV0.
        pose proof HS1 as HS1u. unfold HIGHMEM_LO in HS1u.
        split.
        * eapply rw_cells_munch; [exact GOT0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
        * eapply rw_cells_munch; [exact SHV0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
      + eapply shz0_munch; [lia| lia| lia| exact BO| exact SZV0| exact MU].
      + eapply shz_munch; [lia| lia| lia| exact BO| exact SZP0| exact MU].
      + rewrite EU. exact C72.
      + exact C112.
      + exact MU.
      + exact WM.
      + reflexivity.
  Qed.
End SA27S1Pf.
