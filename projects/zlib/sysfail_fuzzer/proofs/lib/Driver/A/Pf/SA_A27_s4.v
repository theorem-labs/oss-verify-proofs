(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SA_A27_s4 to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/F_rsrvshadow.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32 H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s1_stmt SA_A27_s2_stmt SA_A27_s3_stmt SA_A27_s4_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Section SA27S4Pf.
  Context {rc : runConstT}.

   
  Lemma sa27s4_evtF_eq : forall (RNG : footprint) (Q : machine_state -> Prop) (s s' : machine_state),
    evtF psegsAS RNG Q s -> s = s' -> evtF psegsAS RNG Q s'.
  Proof. intros RNG Q s s' H E. subst s'. exact H. Qed.

   
  Lemma sa27s4_byte_eq : forall f g : Z -> Z, zforallb 256 0 (fun x => f x =? g x) = true ->
    forall b, 0 <= b < 256 -> f b = g b.
  Proof. intros f g H b Hb. apply Z.eqb_eq. exact (byte_cases (fun x => f x =? g x) H b Hb). Qed.

   
  Lemma sa27s4_remu_lit : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
    mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
  Proof.
    intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
    replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
    apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
  Qed.

   
  Ltac sa27_bytefix b Hb g :=
    match goal with |- context [Z_to_bv 64 ?e] =>
      lazymatch e with context [b] => idtac end;
      lazymatch e with b => fail | _ => idtac end;
      let P := eval pattern b in e in
      lazymatch P with ?f b =>
        let E := fresh "E" in
        assert (E : f b = g b) by (apply (sa27s4_byte_eq f g); [vm_compute; reflexivity| exact Hb]);
        cbv beta in E; rewrite E; clear E
      end
    end.

   
  Ltac sa27_zfix :=
    unfold sa27_newn in *;
    repeat match goal with |- context [?a mod 18446744073709551616] => rewrite (Z.mod_small a 18446744073709551616) by lia end;
    repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
    repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) end;
    cbv beta iota delta [Z.b2z];
    lia.

   
  Ltac sa27_meq :=
    first [ reflexivity
          | f_equal; try reflexivity;
            try (cbv beta delta [mkR]);
            repeat (match goal with |- TNode _ _ _ = TNode _ _ _ => f_equal | |- Some _ = Some _ => f_equal end);
            try reflexivity;
            try (lazymatch goal with |- Z_to_bv 64 _ = Z_to_bv 64 _ => f_equal; sa27_zfix end) ].

  Definition SA27_S4_JOIN : Z := (addr! (AddrAS.f_dsl_step + 0x4a3c)).    

   
  Lemma sa27_s4_tail : forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA n o16 l16 md mk : Z) (v : vmc) (P : list byte)
      (m m1 : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x15 x16 x17 x18 x19 x21 x28 x29 x30 x31 a0 a2 : word),
    0 < n < 2 ^ 64 -> 0 <= o16 < 2 ^ 64 -> 0 <= l16 < 2 ^ 64 -> 0 <= md < 2 ^ 64 -> 0 <= mk < 2 ^ 64 ->
    VAT psegsAS m1 vA (set_pc v (u8_pc v)) -> u8ro psegsAS m1 (mv_prog v) P -> mem_inv psegsAS m1 ->
    shbase_ok psegsAS m -> shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> 0 < mv_prog_len v -> u8_pre vA v P -> AddrAS.img_hi <= vA ->
    rw_cells psegsAS m1 (S1 + 56) [C8 (Z_to_bv 64 o16)] -> rw_cells psegsAS m1 (S1 + 80) [C8 (Z_to_bv 64 md)] ->
    munch [(vA + 16, vA + 24)] m m1 -> wmono psegsAS m m1 ->
    (S1 + 120 <= vA \/ vA + VSIZE <= S1 + 48) -> (S1 + 120 <= mv_prog v \/ mv_prog v + mv_prog_len v <= S1 + 48) ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 -> rng RNG (S1 + 48) 72 ->
    (md <> 1 -> 65536 < n -> forall m' : word -> option byte,
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shbase_ok psegsAS m' -> shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       forall y10 y11 y12 y13 y14 : word,
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) y10 y11 y12 y13 y14 x15 x16 x17 x18 x19
                  (Z_to_bv 64 vA) x21 (Z_to_bv 64 n) (Z_to_bv 64 (shadow_of (vA + 16))) (Z_to_bv 64 (o16 mod n)) (Z_to_bv 64 n)
                  (Z_to_bv 64 (vA + 32)) (Z_to_bv 64 SHB) x28 x29 x30 x31)
             F (Z_to_bv 64 SA27_DEPI) fc None m' (seg_rom psegsAS))) ->
    (md = 1 \/ n <= 65536 -> forall m' : word -> option byte,
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shbase_ok psegsAS m' -> shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       rw_cells psegsAS m' (S1 + 56) [C8 (Z_to_bv 64 mk)] ->
       munch [(vA + 16, vA + 24); (S1 + 56, S1 + 64)] m m' -> wmono psegsAS m m' ->
       forall y12 y13 y14 : word,
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 SA27_RET_ZAL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 vA)
                  (Z_to_bv 64 (sa27_newn md (o16 mod n) n)) y12 y13 y14 x15 x16 x17 x18 x19
                  (Z_to_bv 64 vA) x21 (Z_to_bv 64 n) (Z_to_bv 64 l16) (Z_to_bv 64 (o16 mod n))
                  (Z_to_bv 64 (sa27_newn md (o16 mod n) n)) (Z_to_bv 64 md) (Z_to_bv 64 SHB) x28 x29 x30 x31)
             F (Z_to_bv 64 AddrAS.f_dsl_zalloc) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) a0 (Z_to_bv 64 1) a2 (Z_to_bv 64 mk) (Z_to_bv 64 l16)
               x15 x16 x17 x18 x19 (Z_to_bv 64 vA) x21 (Z_to_bv 64 n) (Z_to_bv 64 (shadow_of (vA + 16)))
               (Z_to_bv 64 (shadow_of (vA + 32))) (Z_to_bv 64 (vA + 16)) (Z_to_bv 64 (vA + 32)) (Z_to_bv 64 SHB) x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_S4_JOIN) fc None m1 (seg_rom psegsAS)).
  Proof.
    intros Q RNG SP S1 vA n o16 l16 md mk v P m m1 F fc x1 x3 x4 x5 x6 x7 x8 x15 x16 x17 x18 x19 x21 x28 x29 x30 x31 a0 a2
      NR OR LR MR KR V1 PB MI SHB0 SZV0 SZP0 RV RP PLP PRE VIM C56 C80 MU WM SEPV SEPP HS1 S1T FS KS K.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    unfold VSIZE in *.
    pose proof (A_hgetA.amem_rng_bnd _ _ RP) as [PP0 PB47].
    pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47].
    pose proof (rw_cells_bound _ _ _ _ C56) as C56B. pose proof (rw_cells_bound _ _ _ _ C80) as C80B.
    cbn [cells_size csize Nat.add] in C56B, C80B.
    assert (BO1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24)] x)
      by (intros x Hx; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in *; repeat split; try exact I; lia).
    assert (BO2 : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (S1 + 56, S1 + 64)] x)
      by (intros x Hx; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in *; repeat split; try exact I; lia).
    pose proof HS1 as HS1u. unfold HIGHMEM_LO in HS1u.
    pose proof SHB0 as [GOT0 SHV0].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR in GOT0, SHV0.
    vat_open V1.
    unfold SA27_S4_JOIN.
    zstep. zstep. rewrite (sa27s4_remu_lit o16 n) by lia.
    zstep. zstep.
    destruct (Z.eq_dec md 1) as [M1|MN].
    - subst md. if_false.
      zstep. zstep. zstep.
      assert (SUB : sub_fp [(vA + 16, vA + 24)] [(vA + 16, vA + 24); (S1 + 56, S1 + 64)])
        by (intros x Hx; cbn [outside] in *; tauto).
      pose proof (munch_weaken _ _ _ _ SUB MU) as MU2. clear MU SUB.
      zstep. zstep. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply sa27s4_evtF_eq; [eapply (K (or_introl eq_refl) mm)| ] end.
      + vat_close. exact V1.
      + exact PB.
      + exact MI.
      + unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
        split.
        * eapply rw_cells_munch; [exact GOT0| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
        * eapply rw_cells_munch; [exact SHV0| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
      + eapply shz0_munch; [lia| lia| lia| exact BO2| exact SZV0| exact MU2].
      + eapply shz_munch; [lia| lia| lia| exact BO2| exact SZP0| exact MU2].
      + exact C56.
      + exact MU2.
      + exact WM.
      + sa27_meq.
    - brF_t B0. clear B0.
      zstep. zstep. zstep.
      destruct (Z.ltb_spec 65536 n) as [CAP|NCAP].
      + brF_t B1. clear B1.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
          eapply sa27s4_evtF_eq; [eapply (KS MN CAP mm)| ] end.
        * vat_close. exact V1.
        * exact PB.
        * exact MI.
        * unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
          split.
          -- eapply rw_cells_munch; [exact GOT0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
          -- eapply rw_cells_munch; [exact SHV0| exact MU|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
        * eapply shz0_munch; [lia| lia| lia| exact BO1| exact SZV0| exact MU].
        * eapply shz_munch; [lia| lia| lia| exact BO1| exact SZP0| exact MU].
        * exact MU.
        * exact WM.
        * sa27_meq.
      + brF_f B1. clear B1.
        assert (SUB : sub_fp [(vA + 16, vA + 24)] [(vA + 16, vA + 24); (S1 + 56, S1 + 64)])
          by (intros x Hx; cbn [outside] in *; tauto).
        pose proof (munch_weaken _ _ _ _ SUB MU) as MU2. clear MU SUB.
        zstep. zstep. zstep. zstep. zstep. zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
          eapply sa27s4_evtF_eq; [eapply (K (or_intror NCAP) mm)| ] end.
        * vat_close. exact V1.
        * exact PB.
        * exact MI.
        * unfold shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.A_SHVAR.
          split.
          -- eapply rw_cells_munch; [exact GOT0| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
          -- eapply rw_cells_munch; [exact SHV0| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside]. repeat split; try exact I; lia.
        * eapply shz0_munch; [lia| lia| lia| exact BO2| exact SZV0| exact MU2].
        * eapply shz_munch; [lia| lia| lia| exact BO2| exact SZP0| exact MU2].
        * exact C56.
        * exact MU2.
        * exact WM.
        * sa27_meq.
  Qed.

   
  Ltac sa27_join Q RNG SP S1 vA n o16 l16 md v P m V PB EPC :=
    lazymatch goal with
    | |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply sa27s4_evtF_eq;
      [ eapply (sa27_s4_tail Q RNG SP S1 vA n o16 l16 md (sa27_mask v P) v P m mm);
        [ assumption | assumption | assumption | assumption | assumption
        | rewrite EPC; vat_close; exact V | exact PB | assumption
        | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption
        | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption | assumption
        | eassumption | eassumption ]
      | sa27_meq ]
    end.

  Lemma sa27_s4 : sa27_s4_stmt.
  Proof.
    unfold sa27_s4_stmt.
    intros Q RNG SP S1 vA n o16 l16 md v P m F fc x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x28 x29 x30 x31
      NR OR LR MR V PB MI PRE SHB0 SZV0 SZP0 RV RP VIM PLP C56 C80 SEPV SEPP HS1 S1T FS FIM FV FVS FP FPS KS K.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (A_hgetA.amem_rng_bnd _ _ RP) as [_ PB47].
    pose proof (A_hgetA.amem_rng_bnd _ _ RV) as [VA0 VA47].
    pose proof (u8_val_range v P) as BR.
    assert (MKR : 0 <= sa27_mask v P < 2 ^ 64)
      by (unfold sa27_mask; pose proof (Z.mod_pos_bound (u8_val v P) 255 ltac:(lia)); lia).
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
    pose proof (rw_cells_bound _ _ _ _ C56) as C56B. pose proof (rw_cells_bound _ _ _ _ C80) as C80B.
    cbn [cells_size csize Nat.add] in C56B, C80B.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    assert (E16 : shadow_of (vA + 16) = SV + 2)
      by (unfold id in ESV; rewrite ESV; unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia).
    assert (E32 : shadow_of (vA + 32) = SV + 4)
      by (unfold id in ESV; rewrite ESV; unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia).
    rewrite E16, E32.
    vat_open V.
    unfold SA27_RET_U16B.
    shz_rd SZV 2. zstep. zstep. if_true.
    zstep. shz_rd SZV 4. zstep. zstep. if_true.
    zstep. zstep. zstep. zstep. zstep.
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
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
      assert (EBv : b = Z_to_bv 8 (bv_unsigned b))
        by (apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256; symmetry; apply Z.mod_small; lia).
      rewrite EBv in RB. clear EBv.
      set (bb := bv_unsigned b) in *. clearbody bb. clear NB1 ZB.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. if_true.
        zstep. try sa27_bytefix bb RBb (fun x : Z => x).
        zstep. try sa27_bytefix bb RBb (fun x : Z => x).
        zstep. zstep.
        destruct (Z.eq_dec bb 255) as [B255|BN].
        * rewrite B255 in *. if_true. zstep. zstep.
          assert (EM : sa27_mask v P = 1) by (unfold sa27_mask; rewrite EU; reflexivity).
          sa27_join Q RNG SP S1 vA n o16 l16 md v P m V PB EPC.
        * brF_f B3. clear B3. zstep. zstep. try sa27_bytefix bb RBb (fun x : Z => x + 1).
          assert (EM : sa27_mask v P = bb + 1) by (unfold sa27_mask; rewrite EU; rewrite Z.mod_small by lia; lia).
          sa27_join Q RNG SP S1 vA n o16 l16 md v P m V PB EPC.
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        lazymatch goal with |- context [if negb true then ?a else ?c] => change (if negb true then a else c) with c end.
        zstep.
        zstep. try sa27_bytefix bb RBb (fun x : Z => x).
        zstep. try sa27_bytefix bb RBb (fun x : Z => x).
        zstep. zstep.
        destruct (Z.eq_dec bb 255) as [B255|BN].
        * rewrite B255 in *. if_true. zstep. zstep.
          assert (EM : sa27_mask v P = 1) by (unfold sa27_mask; rewrite EU; reflexivity).
          sa27_join Q RNG SP S1 vA n o16 l16 md v P m V PB EPC.
        * brF_f B3. clear B3. zstep. zstep. try sa27_bytefix bb RBb (fun x : Z => x + 1).
          assert (EM : sa27_mask v P = bb + 1) by (unfold sa27_mask; rewrite EU; rewrite Z.mod_small by lia; lia).
          sa27_join Q RNG SP S1 vA n o16 l16 md v P m V PB EPC.
    - brF_f K2. clear K2.
      zstep.
      assert (EPC : u8_pc v = mv_pc v)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      assert (EM : sa27_mask v P = 1) by (unfold sa27_mask; rewrite EU; reflexivity).
      sa27_join Q RNG SP S1 vA n o16 l16 md v P m V PB EPC.
  Qed.
End SA27S4Pf.
