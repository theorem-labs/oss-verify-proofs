(* reloc14 f4abe80cc132a56b3d343be336318c68 *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* RELOCATED (from the old checksum_fuzzer ubsan target) -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
(* PORTED by                                  port-file        zu0      nu0 from                                        
   Addresses/idents were rewritten mechanically; see the port report. *)
(* [comment removed for export]




 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code U0Fuzz_crcA U0Fuzz_crcB.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkMathCrc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U0Fuzz_crcD () := KReplay.lz_vm "#$S>C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!tkD!v$>1Z!uy/!tk-4True01C!t'@4BvWf!sIA7Z_to_bvC;!u^U4D17b2DU2Ck:U0FuzzBase4CTABC56Stdlib6ZArith6BinInt1Z3div!sC=sub!wQ83and00!s^<2le!va@1!s`>t!sB<6modulo!sF<Bdiv_le_upper_boundI!wq=0!x529Datatypes4list01I4!t6&9micromega:ZM!s1';!tK%!w`$!zn4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKi!vP4!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!#4Q:1!va=bool!z7?!sF$1!tZA=!tZ0C!yQ<4fi!ts4!zV32K!{JM3!wRD5Psatz!#5v3!tC,3nat!xB8!tB;2!tBK6!tBA!u^O1!}b@2!}DF8!sJF5!{@I3!|2E!t`G3!v=<6option!sl8!t725!#8u<mul!{u:x01I!#=HU6CatSim6msteps00C:!sjU5WorldMTgt_checksum_fuzzer_dsl_!sQ$1M?loaded_segments!#?F`mkst!#=Pa;!#=P$_crcB3UBH!#;U<of_na!#;u=to!sF@3add!udW7FuzzLib6lkeeps!uemA3UKB!wF`6regupd!#?b?3K!#@_;1K!zie2I!|yC!#FAW7WalkTac>step_beq_ft_pc!wCkode=W_crc32_z_xe8!t#oF!t#/!#;CA2!tGoD!uH0!xe78eq_ind_r!~Uac_eq!|v=eqb!tK83no!}T=7eqb_neq!#8+E7!#7bD4!#9eH1!#GV75False!zvY5FuzzZ<mod_small_64!#<N?3!t3]9zc_eq_mo!#5+XSeqExec9getr_zero!#QX=N00!#O+@;bv_unsigned!sPA5bv_eq!#5L`v_addi!#V+H6!t>$b!tcA9bv_!u3&!tg_9step!tj%!#4Vyc!#4Vzc!vl;?!s<2>!v|$!sE+8is_ecall!#4vzc!#3Q76!#4v$!w,zf0!w,z!t#qD!t#{!v%/4!v%{4!v%{4!v%{!#>cz!t#q!v%/8!#6fcndi!#5ifn!#5i{f!#5iz!t#q!w\/c!#A;;4la!#5'o>!vG-10!#3&n>F!t$|D!t$|!v+04!v+|4!v+|4!v+|8!v+|8!v+|8!v+|c!v+|c!v+|c!#7N_7v_auip!#4I<6shiftl!t3`:!#8[$!t6$!x%z1!#5;{1!#5;{1!#x3`5v_mu!w_a8!w_$mul!w]|!#6l{1!#6l{1!#6l{1!#6l{1!#6l{18!zcc!#eUY!zc2ad!#AW{1!#8E{1!#8E{1!#6H{2!#6H{2!#6H{2!#D]{2!#4o{2!#4o{2!#4o{2!#4o{2!#4o{2!#D]{2!#3>{2!#3>{2!#3>{3!#3>{3!#3>{30!#u`e1!#l9\7z!#iI%!#l7V!#v$%@getr_!#x_$s_hit!$0e<prod!$0e>!sF$1!$%zC!ug^;!ug&_sub!sl]6z!#?<[!vT'A!vT0miss!t]a!#HXY!sg%:land_3!#r1Z!yb-!#`Eb8!we&!}$c!$B5-BTAB!#l;77f_equal!$7B5;ZifyClasses;rew_iff_re!$B`=max!snB5mkrel!#{e8!t,%fl!siEapp!|o<3nat!$>w78ZifyInst@!$-J$_!$-1$!#|<>8max_spec!$IY8or!t789SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW1!$9MJ4!#}0=3Pol!$8{7!#}u26!wCB6!wC$2!sLB3inj!wH?7Inj_Z_Z!$#2D!#}9W!$2S&:!$2S$_up!$3B_;!sm&!zZ$!snV<RefMemcpyLib?not_in_regs_dec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

Lemma mod4_add20 : forall a k, a mod 4 = 0 -> (a + 20 * k) mod 4 = 0.
Proof. intros a k H. replace (a + 20 * k) with (a + (5 * k) * 4) by lia. rewrite Z.mod_add by lia. exact H. Qed.

Section CRCD.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Ltac notrap F D := stepb_ft F D ltac:(zcond).
  Lemma rng32_64' : forall x, 0 <= x < two32 -> 0 <= x < two64.
  Proof. intros. lia. Qed.
  Ltac crc_rng := first [ assumption | apply crc_byte_range; crc_rng | apply crc_bytes_range; crc_rng
                         | apply rng32_64'; crc_rng | lia ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  Ltac lwu_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lwu with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres ].

  (* ===================================================================== *)
  (** ** the alignment pre-loop                                              *)
  (* ===================================================================== *)

  (** one iteration         -> states+0x3c *)
  Lemma ual_step : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 17 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 16 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 1 ->
    0 <= c < two32 -> adr0 <= a < adr0 + len0 -> 2 <= n < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x74)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0xb4)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 17 = Z_to_bv 64 (a + 1) /\ getr r 5 = Z_to_bv 64 (a + 1)
      /\ getr r 16 = Z_to_bv 64 (n - 1) /\ getr r 14 = Z_to_bv 64 (crc_byte c (BA a))
      /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 1
      /\ getr r 11 = Z_to_bv 64 (a + 1) /\ getr r 12 = Z_to_bv 64 (n - 1)
      /\ getr r 6 = Z_to_bv 64 ((a + 1) mod 4)
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R17 R5 R16 R14 R13 R15 Hc Ha Hn.
    destruct (rd1 m BA adr0 len0 Hrd Hba a Ha) as (b & Hb & Eb).
    eexists. split.
    - notrap F_crc32_z_x74 D_crc32_z_x74.
      lbu_pl F_crc32_z_x78 D_crc32_z_x78 Hb Eb.
      stepz F_crc32_z_x7c D_crc32_z_x7c. stepz F_crc32_z_x80 D_crc32_z_x80. stepz F_crc32_z_x84 D_crc32_z_x84. stepz F_crc32_z_x88 D_crc32_z_x88.
      lwu_ctab F_crc32_z_x8c D_crc32_z_x8c (Z.land (Z.lxor (BA a) c) 255).
      stepz F_crc32_z_x90 D_crc32_z_x90.
      stepi F_crc32_z_x94 D_crc32_z_x94; znorm. rewrite (zv_srli c 8) by crc_rng.
      stepz F_crc32_z_x98 D_crc32_z_x98.
      stepz F_crc32_z_x9c D_crc32_z_x9c.
      change (Z.lxor (Z.shiftr c 8) (ctab (Z.land (Z.lxor (BA a) c) 255))) with (crc_byte c (BA a)).
      stepz F_crc32_z_xa0 D_crc32_z_xa0.
      stepb_ft F_crc32_z_xa4 D_crc32_z_xa4 ltac:(zcond).
      stepz F_crc32_z_xa8 D_crc32_z_xa8. rewrite land_3_mod.
      stepz F_crc32_z_xac D_crc32_z_xac. stepz F_crc32_z_xb0 D_crc32_z_xb0.
      apply mst_refl.
    - post.
  Qed.

  Lemma ual_loop : forall (k : nat) regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 17 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 16 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 1 ->
    0 <= c < two32 -> adr0 <= a -> a + Z.of_nat k <= adr0 + len0 -> Z.of_nat k + 1 <= n < two64 ->
    a mod 4 <> 0 -> align4 a = Z.of_nat k ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x74)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0xc8)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + Z.of_nat k) /\ getr r 5 = Z_to_bv 64 (a + Z.of_nat k)
      /\ getr r 12 = Z_to_bv 64 (n - Z.of_nat k)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a k))
      /\ lkeeps UKB regs r.
  Proof.
    induction k as [|k IH]; intros regs c a n R10 R17 R5 R16 R14 R13 R15 Hc Ha Hak Hn Hmod Hal.
    - exfalso. apply Hmod. apply (proj2 (align4_zero a)). exact Hal.
    - destruct (ual_step regs c a n R10 R17 R5 R16 R14 R13 R15 Hc ltac:(lia) ltac:(lia))
        as (r1 & M1 & S10 & S17 & S5 & S16 & S14 & S13 & S15 & S11 & S12 & S6 & K1).
      destruct (align4_cases a Hmod) as [[Ha1 Hz] | (Ha23 & Hnz & Hal')].
      + assert (k = 0%nat) by lia. subst k.
        eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
        * eapply msteps_trans; [exact M1|].
          stepb_ft F_crc32_z_xb4 D_crc32_z_xb4 ltac:(rwR; rewrite Hz; zcond).
          stepj F_crc32_z_xb8 D_crc32_z_xb8.
          apply mst_refl.
        * post.
        * post.
        * post.
        * post.
        * gres. rewrite S14. cbn [bl]. rewrite crc_bytes_cons, crc_bytes_nil. reflexivity.
        * solve_kb.
      + pose proof (Z.mod_pos_bound (a + 1) 4 ltac:(lia)) as Hm4.
        destruct (IH r1 (crc_byte c (BA a)) (a + 1) (n - 1) S10 S17 S5 S16 S14 S13 S15 ltac:(crc_rng)
                    ltac:(lia) ltac:(lia) ltac:(lia) Hnz ltac:(lia)) as (r2 & M2 & T10 & T11 & T5 & T12 & T14 & K2).
        exists r2. split; [|split; [|split; [|split; [|split; [|split]]]]].
        * eapply msteps_trans; [exact M1|].
          stepb_tk F_crc32_z_xb4 D_crc32_z_xb4 ltac:(zcond).
          exact M2.
        * exact T10.
        * rewrite T11. zbv.
        * rewrite T5. zbv.
        * rewrite T12. zbv.
        * rewrite T14. cbn [bl]. rewrite crc_bytes_cons. reflexivity.
        * solve_kb.
  Qed.

  (**         -> states+0x50 *)
  Lemma ual_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 23 <= n < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x58)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0xc8)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + align4 a) /\ getr r 5 = Z_to_bv 64 (a + align4 a)
      /\ getr r 12 = Z_to_bv 64 (n - align4 a)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat (align4 a))))
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R11 R12 R14 Hc Ha Han Hn.
    pose proof (align4_range a) as Har. pose proof (Z.mod_pos_bound a 4 ltac:(lia)) as Hm4.
    destruct (Z.eq_dec (a mod 4) 0) as [Hz | Hnz].
    - pose proof (proj1 (align4_zero a) Hz) as Ha0'.
      eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + stepz F_crc32_z_x58 D_crc32_z_x58. rewrite land_3_mod, Hz.
        stepb_tk F_crc32_z_x5c D_crc32_z_x5c ltac:(zcond).
        stepz F_crc32_z_xc4 D_crc32_z_xc4.
        apply mst_refl.
      + post.
      + post.
      + post.
      + post.
      + gres. rewrite R14, Ha0'. cbn [Z.to_nat bl]. rewrite crc_bytes_nil. reflexivity.
      + solve_kb.
    - eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_crc32_z + 0x74)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 17 = Z_to_bv 64 a /\ getr r 5 = Z_to_bv 64 a
                         /\ getr r 16 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 1 /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepz F_crc32_z_x58 D_crc32_z_x58. rewrite land_3_mod.
          stepb_ft F_crc32_z_x5c D_crc32_z_x5c ltac:(zcond).
          stepz F_crc32_z_x60 D_crc32_z_x60. stepz F_crc32_z_x64 D_crc32_z_x64. stepz F_crc32_z_x68 D_crc32_z_x68. stepz F_crc32_z_x6c D_crc32_z_x6c.
          stepz F_crc32_z_x70 D_crc32_z_x70.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S17 & S5 & S16 & S14 & S13 & S15 & K1).
      destruct (ual_loop (Z.to_nat (align4 a)) r1 c a n S10 S17 S5 S16 S14 S13 S15 Hc Ha ltac:(lia) ltac:(lia) Hnz ltac:(lia))
        as (r2 & M2 & T10 & T11 & T5 & T12 & T14 & K2).
      exists r2. split; [exact M2|]. rewrite Z2Nat.id in T11, T5, T12 by lia.
      repeat split; try assumption. solve_kb.
  Qed.

  (* ===================================================================== *)
  (** ** blks = len / 20, spilled to [sp + 0]                                *)
  (* ===================================================================== *)

  (** states+0x50 -> states+0x70 (the [beqz t2]); memory gets the spill *)
  Lemma ublks_calc : forall regs (c a n spv : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c -> getr regs 2 = Z_to_bv 64 spv ->
    0 <= n < two64 -> store_ok USEGS m (Z_to_bv 64 spv) 8 = true ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0xc8)) : word) m rom)
                (mkst r ((waddr! (AddrU.f_crc32_z + 0xe8)) : word) (wbytes m (Z_to_bv 64 spv) (word_to_le_bytes 8 (Z_to_bv 64 (n / 20)))) rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 5 = Z_to_bv 64 a
      /\ getr r 12 = Z_to_bv 64 n /\ getr r 14 = Z_to_bv 64 c /\ getr r 2 = Z_to_bv 64 spv
      /\ getr r 13 = Z_to_bv 64 (n / 20) /\ getr r 7 = Z_to_bv 64 (n / 20 - 1)
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n spv R10 R11 R5 R12 R14 R2 Hn Hst.
    pose proof (mulhu_range n MAGIC20 ltac:(lia) ltac:(unfold MAGIC20; lia)) as Hm.
    eexists. split.
    - stepz F_crc32_z_xc8 D_crc32_z_xc8. stepz F_crc32_z_xcc D_crc32_z_xcc. stepz F_crc32_z_xd0 D_crc32_z_xd0. stepz F_crc32_z_xd4 D_crc32_z_xd4.
      replace (Z_to_bv 64 79228162529021732852511591629) with (Z_to_bv 64 14757395258967641293)
        by (apply zv_eq; vm_compute; reflexivity).
      stepi F_crc32_z_xd8 D_crc32_z_xd8; znorm. rewrite (zv_mulhu n 14757395258967641293) by lia.
      stepi F_crc32_z_xdc D_crc32_z_xdc; znorm. change 14757395258967641293 with MAGIC20.
      rewrite (zv_srli (n * MAGIC20 / two64) 4) by exact Hm. rewrite (magic20_div n) by lia.
      stepz F_crc32_z_xe0 D_crc32_z_xe0.
      chain_step;
      [ reflexivity
      | eapply step_sd_at with (a := Z_to_bv 64 spv);
        [ exact F_crc32_z_xe4 | reflexivity | exact D_crc32_z_xe4
        | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
        | gres; reflexivity
        | exact Hst ]
      | step_simpl ].
      apply mst_refl.
    - post.
  Qed.

  (** blks >= 2: states+0x70 -> states+0xbc, lanes and table pointers initialised *)
  Lemma ublks_init2 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (n / 20) -> getr regs 7 = Z_to_bv 64 (n / 20 - 1) ->
    0 <= n < two64 -> 2 <= n / 20 -> a mod 4 = 0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0xe8)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x134)) : word) m rom)
      /\ UBH r c 0 0 0 0 a
      /\ getr r 7 = Z_to_bv 64 (Z.of_nat (Z.to_nat (n / 20 - 1)))
      /\ getr r 5 = Z_to_bv 64 (a + 20 * Z.of_nat (Z.to_nat (n / 20 - 1)))
      /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U0Fuzz_crcD ()) [] "#'Nqp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q!s%$g003jS1?Q1<g004DS1@f3g005FS1AQ!tC$5iS1B!t1$!tV$CO1S1Dg006GS1Eg006cS1FQ15Q1DO2dO3O2g007FS1GQ1;g007lO2S1HO3Q!t5$Q1@f4Q!t'$Q1BQ11!s~$O1S1IQ1EQ!sq&I!sq$S1JO2Q!so$f2O2!si/5!si-!tf$K!sd-K!sd&L!sd+3O2S1M!sg/6!sg-!v`%1!vc+NO1S1OO1S1P!s|-P!uU&Q!so17!so11!so/QO1S1RO1S1S!so-S!so+!tj$6!uP18!v;1!tZ$TO1S1U!si-U!uX&V!sl'g009;S1Wf!tW+!wo$XO1S1YO!v[29!t1-!tq$Z!t%-Z!t%&[!t%/XS1\Q1Wf6Q1YO2!s_$3O1!s~%g00:5S1]g00:PS1^g00:lS1_f7!xy$;JS1`f7!w/-!s%~!s%p:O1!x5%aO1S1bO1S1c!s9%!s$~!s$-S1dO2O2Q1^!v['!ym&eQ1Wf8!wQ$O2!xE$>g00;fS1ff:!sR$!~e$gO2Q1_!wg$<Ff:Q1Yf:Q!}j$=2S1hg00=NS1ig00=nS1jO1g00>ZS1kQ!s3&?:S1lQ1>!s3%XS1m!s3'@6S1ng00@ZS1o!s;'AES1pg00AdS1qQ1qg00BDS1rg00BdS1s!tu%COS1tQ1>Q1_O2S1ug00D2S1vQ!s<&YO2S1wO4g00DYS1xO7g00E9Q!t6&Q1rO2S1yg00E[f0f2g00FMS1zg00FgS1{g00GGS1|O2S1}!v;$!s9$gf0f!vL$|O3dg00HS!tR%f1O3O4S1~i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2Q1`Q1_!t}$f0i237__arith!sD$3i247liafas!sU%4!|o$hp-0!u{%I2S20Q1jg00IRS21g00J>S22!sD%JgS23O2S24g00KFS25g00L2S26Q1>Q24Q!sO'L[S27Q27Q2!y0%28!}G&M:S29!y4%i!x<$O3Q!xF,MfS2:Q1>f1O2S2;Q!xF,NDS2<!w1,pQ!x7$Q!x2$NhS2=!sB7Q1n!s=9s!w%$ug00OLS2>g00P3S2?!s<$!uV$@O4Q!xP&PVS2A!sm7f3O6!sH$Q:S2BQ1qO1!t?A2@Q!t:$Q\S2C!t:$wQ2@O3!t:&O8Q1yQ1~!xV%!xJ%!xA%i254__x1pB0125i264__p!s4%6!x$%Q1]!}D$_f0O2f1!}R$f1g00R?S2DQ1Yf1O2O2pB1000pB1125!s+$6f0Q1`f<Q1dO2f<f4O3!y>'7;!y>&_de!z$%7O5!t3$W!}i$O2f:O2g00R\Q1=!s%$]g00S6S2Eg00T:S2Fg00UdS2Gp,2fxf?Q1AQ1;!#:x01!s/-!s%5T!#4%32H!s5/Q1EO3S2Ip,1mp,3romO5Q!t>'0!t>4!t8/!#6X7RO1S2J!t?1KO1S2LO1S2M!s=/N!tJ&O!tJ/O3!u|%VfS2Pf0f>!}A$!s%&f=O7!wo$!#;5&0!#;5&Z!sr&Q!#:y,X5S2Rg00XUS2SQ!#;+$<!#44$2T!#;/+S2U!t^%VO2S2W!tO$!t06K!t0&X!t0-Y5S2Yf=Q!y7$Q2VO2O2O2S2Z!sk;P!sk&!#<p'f<O2S2\!sV;D!sV&]O2Q!#BG$!sL7e!sL&^O2Q1@f?Q2^O2S2!#8n$YRS2`g00ZUS2af?f0O3!tu%!s$'i281r!{q$8g00[dS2bQ!s%Uf>!#@k0QO1S2cO1S2d!tl&e!uh%!#8k$2fO3S2g!sZ-9O1S2h!sR&iQ!sG%j!s{18O1S2kO1S2l!sO&m!sO&n!sO-NO1S2o!sG&p!sG&q!sG,2JO1S2r!sG&s!sG&tQ2X!tp'!y9$uO3S2v!tO0!uG%wO1S2x!se&y!x{+\hS2z!}#$S2{O2S2|O3S2}!sg-!u5$~!s_%30!t;&2zQ!uI$31O2S32O3S33!ul17O1S34O1S35!sb&6!sb,11!#D>$3!sL$8O2S39O3S3:!sj-2Q!se%;O1S3<!sj&=!uc'!#3R-2!~7<!tr%>!~7/!~C03?O2S3@O3S3A!vh,2DQ1Wf!vp&3B!s-&CO2S3DO3S3EQ!tV9!tS/!#59,3>O1S3F!tQ;GO2S3HO3S3I!tQ-Yf<Q!tA%JO2S3KO3S3L!w$03!#Km$3M!v9&N!taL!s2$!v9%O!td9O!xE$PO3S3Q!tC,!wt%R!t>&S!t>-1!wN7!uy/!t64S3!#82'S3UO2S3VO3S3W!{6-\Q3J!wB&XO2S3YO3S3Z!t]'Y!tU&[!um6!t&,O2S3\O3S3]Q!u#0!v?D2Q3;!u&3!s$-2S3^O3S3_g00]FS3`Q2EQ2F!#9z'>Q!#:;0S3a!sB'Q3_Q!#940S3b!#5{$2PQ3_f=!#93/<!#930!sd$QO2S3c!yA'RQ!#8w$3BQ!#8m+3dO1S3eO1S3fO!}V$g!sm4!vt$h!z0/!#8a$3fO2S3iO2S3j!sb%k!sb4[O2S3l!sb%f;O2S3mO3S3n!sO4]O2S3oQ1!{H$p!sE4^O2S3qQ1@f>!s3&rO3S3sQ2`Q2af>Q3_O3S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zg00]aS3{Q2FQ!w0,!#8+%!#>H1!{d%HO1S3|O1S3}!xC'S3~!#Q,&;Q3~!#Q,$40!#?J/3bQ1zg00^eQ1<O1S41Q2B!s1$O2S42g00_!xT&2F!xs2g00`RQ1[!{#'_!#RB,_!t;&!#6B$0!#76$44!{;1!#3H'S45!sb&44Q45!sb$Q40g00akQ1z!#K#$cDS46O2S47g00cdg00e=S48Q1<Q2f!wG$!#KP%e[S49!#<p%QO2f0O2Q46O3i291bpB0129Q!s^%!y?%3dO2S4:!si+Q49f0Q2f!s]&!sX-{g00f]S4;Q1fQ3dQ1!s`$<Q1f!ut$!s4$=O2Q1{!sp%f0!sh3>!s]$>!t7';f0Q!sX$!tn%:1z!sR$:!sR&1_!sR/Q2U!uB+!sM&!#\T%]!sv,1!sI+g00g:S4!sf%>f2f1O3O1S4?!#Gc$Q!s@+1f0O3S4@O1!sm,!#HJ$!t8%1000S4AQ4?!sF,3f2!sF0g00gS!tK%f0n20010!s#$12!s-%0i2;1y!u+$;i2<1x!s1$<!u7&4ApB112;!s+$<f0Q2U!ye'h!sI$!#My$!#Mw&Q!#Mh+Q!#Mc8!#MGA!#Rf$eO2S4BQ2>Q!#M='S4CQ!#Lq%g00h4!t&Tg00hXS4D!#M=%!t8&!#4s'4EO3S4Fg00i;S4GQ1u!#MJ&6!#ML<!#MD$!so$^Q1e!xO$!x$$Q1\f1!t+/H!#W4&ib!#M8'!#M>'f0Q1Wf!#UV%4If5O2!#M9$!#M&%3i2=1H!s3$=Q4=g00j?S4J!wO-!wL2!#W`%!wQ,!#QrWQ2>!u},!sSD!#Wl+!|{$K!v]'7!v[;!#P_'Q1_O!#VR'dO2O2f0!uv-4O2O6Q4<Q4J!}Y$!#VK+!x9$0Q1jQ25Q!#Uw%2!s+$7Q28O1S4LO2S4M!sB4!w[$Q24O3O3Q29!#V%9kFS4NQ1>Q!s+%!#V5$2O2S4Of2!w&'O4f!w6+O4!{c`2@!{X$!yV%7O2S4P!wC'!#US&!s}:!|&,!sH;!xp:!#Vu94O6!tyA4PQ1vQ!xS/!tN+!z%\4F!z%H4F!tI2O8O8!}YCi2>4__x!s4%>!#W}0>Q1^f0!#Wx%Q1ef!}g$QQ1]f4Q1`f3!zS&!zn-\f3!~;/R!z}%4R!sP&!~@2!#X^0>!#Xd+^!#T`$2f=Q1Wf=!~^&Sf2f4f5O6!~b0!{j$9Q4:Q2fO2g00kd!{t$_!s@$!#@b$QO2S4T!x+%@!#P~+_!#F=$4U!s^$lhS4Vf>O1O6g00mnS4WQ16f0O1Q16f1O1!#:S&6f2O1!#9y$!#5'$g00nLS4X!#9Y&Xf3f1O2O3S4Y!#:X%!#5S$4X!#:D&Xf2f0!#kG'6f3O1!#;5$!#:Z&ZQ4Y!sB&4O1!t$$!#:V+o6f2!tO%!#:X:?2b!xB%?i2@2b!#]G$@i2A1n!s1$AS4[Q!uW44Z!wJ$?!s+$@!s+$AS4\f0!#Q^$oZS4]Q2IQ1gO2S4^!#C`%3!#QO%4_Q1zQ1>Q3~!#8='4XQ1;Q4^!uj$!s1$_O2O3dO4!#7\$O@Q!#D`$!#D]+4_!#\@6Q1{Q1=g010^S4`!x,$!x3$2d!#CI+2d!#CI%aQ43O3f>!#V\$4aQ4]!xg%43O2g011KS4bQ10Q1OO1S4cQ1AQ4c!#D=+!s2$!sr&dO2S4eO2O3n!w-'20001Q4]Q40!v%&f!#Ew242g0123S4g!#E`,!#FF-g013:S4h!tl$3Q4dg014S!#Dh&15lS4iQ4hO1!u#$6lO=Q4[Q!wR&!#Gy31Q!#Gi,4j!wV&k!tr$_!tr&l!wd&4j!wd3k!wd,l!wd0!sM$<!t<&!s}$!#Hh%4j!v<&mQ4fO3g018ES4nQ1<Q4kQ1<!#NH0Q2bf@Q2e!wM&@Q4UO2S4oQ4bQ!wC1O3O2S4pO2O3f0!xu8!#\NT!tL+2fO3S4qQ!#[j&4rQ!#[L%Q!#[3%Q!#Zr%Q2XQ2uO3Q2yQ2|O3Q30Q32O3Q36Q39O3Q3=Q3@!sN%!#WU'4S!#4V%s!~6$3=Q3H!sI0Yf>Q4sO2S4t!sH%NQ3PO3Q3SQ3V!sP/1\Q4tQ!#wI'3[Q3\!sN&^O3!#Qo24u!#H}/!#Jy&!wH;f0Q4pO2S4vO3Q4k!w'0!sqOf0!sf@!~40Q2bf?!wI,w!s^3!~B0Q!~=0h!~=-h!z3&x!~=$Q4wQ2bQ4wQ4x!yp%!s2$3O2Q!}f<m!{r&y!yrk4w!ye'!ybp2T!yb&z!yb<=Q4zO2S4{!ybE{!ybKQ42Q!#4`+!vm$m!#4a/8aS4|!w6$!#4a%::!#4a$Q4iQ4|!#4\%;S!#4\@!#4_$|O1S4!#4d,!#9<%50!wp$k!wp%51!#4d&!#9J250!#4d'51!#4d=!#VN,4!#VN%52Q4yO3Q!#4_$50!{J7Q2bfA!zq+53Q2i!y{&53Q4UO2Q!#4Ur!t2%!t=%4!yd'S55!#4KhI!yg%56!yg<?Q56O2S57!ygD57!#4KK58!#3X14o!w48!w#&vO3Q5!vp1!sh,S5!#4E,5!#4Q@!sw%f0!sv?!#4R14r!sQ3!#4E=l!#4E,l!yl&:!#4E%rQ2b!st$:!#4E&r!#4E91!#4E$52!{S&;!#6L1!}F3rQ52!}F0<lS5<!t7$!}F&>E!}F,5<!}F&?^!#>|B!}>-5=!}>&>!ti$!#@p%5?!}>&5=!}>3>!}>,?!}>=!s}$!}>&5=!vP&@Q5;!}>,>!}>:Q2bfB!}A'!|2,AQ2m!}I'A!}Iv!t/%!t:%B!};'S5C!}>`1Wf?!|K$!}E&D!}E<@Q5DO2S5E!}EEE!}EMF!}E21@f!vZ%S5G!|V9!w,%!}O$>!|W1!sr+S5H!}O-H!}OBAQ2m!}O%!sv;!}O255!sQ3!}O>o!}O-o!y}&I!}O%55!tN$5Q5I!yN'5!}OB@!{d&J!#3I1!}O255Q5@!}O0A7S5K!t7$!}O&BP!}O-K!}O&Ci!#;oC!s%'2KO1S5LO1S5MO1S5N!}g,O!}g&P!u%$>!u%&Q!}g'O!}g3P!}g,Q!}g>O!}g-O!vh&RQ5J!}g,P!}g=Q2bfC!}j3!|^,SQ2p!wJ'S!}rs!t+%!t7%T!}d'S5U!}g[@!}b&V!s-&W!}j<AQ5WO2S5X!}jEX!}jMY!}j5B!}j&Z!|q9!v}%!}j$P!zx1!sr+S5[!}j-[!}jBSQ2p!}j%!sv;!}j3C!sQ3!}j>r!}j-r!z$&\!}j&C!tN$CQ5\g01EBS5!yK%CQ1LO2!#PO0!#{J$!$:S$5^!#Ty+5^!sz&_!w7%!~F6R!|C&`!#4@1!#Tv$FF!~H,CQ5R!~H0GMS5aQ5\Q1LQ5_g01Hf!~H-a!~H&J?!#<qB!~0/b!~0&c!tk$P!tk&d!~0'b!~03c!~0,d!~0>b!~0-b!v2&eQ5`!~0,c!~0@Q2bfD!~3;!}&,fQ2sQ!wn&fQ2X!wn2!wa$O3O2S5g!~Qh!t?%!tJ%h!~C'S5i!~FSA!#=/-j!~C<BQ5jO2S5k!~CEk!~CMl!~C5C!#~\$5m!}J9!w,&f0Q!vf%Q5c!z|1!sy4GQ1;fAO2S5n!syD^!syMg01KXfA!sZ$S5oO2!t'=!#3J$!s{@>Q1ffA!{Y&pQ1>!tv;!uE%0O2S5q!s|>:S5r!#z:+5r!#4W2U!s`3!#4W7LQ43O3S5sQ5U!tQ$U!s:$!{K%U!#?+%!#4;-Y!#b%,Y!|z&t!#4-;e!uf&u!#6\1!#?N2UQ5e!#4+/L6S5v!tm%Q5tg01M!#?N-v!#4+%Nj!#T?E!#?>$w!#44+!$9_%5y!tq$c!tq&z!#44&x!#442y!#44+z!#44=x!#44,x!v8&{Q5u!#44+y!#44BQ2bfE!#47B!~s,|Q2X!wr'|!#?T%!wr3!#4?$}!#4?d!t<%!#41$~!#41&S60!#44JB!#44,61!#44;CQ61O2S62!#44C62!#44K63!#444D!#?Q$64!~49!vz&f0Q!v[%Q5!#_B0!sy,S65!#?L+!s2+!uG'Q1!$RV$!#3D:|Q2X!#3D$!t-;!~73i!sQ3!#?h=x!#?h,!zR&66!#?h%i!tN$iQ66!yZ'i!~N6B!$9q0!$Kq&2!|^$S67O1S68!|j'O1S69!#3#+69!tA&:!#3#;{!}4%6!#Ux05l!#3#2iQ5{!#3#/PDS6<!u2$3Q6:g01Q^!#3#+6!#Ux&S8!#@,C!~w,6!#Ux%6!#Ux$y!ti&!#Ux&6!#Ux26!#Ux+6!#Ux=6!#Ux,6!#Ux%6@Q6!#Ux+6>!~wFQ2bfF!~zK!}a+6AQ2y!xN&6A!#3&4!wu$O3O2S6B!#3&a!t9%!~t%C!~t'S6D!~wCC!~w/E!~w<DQ6EO2S6F!~wEF!~wMG!~w5E!~w&H!w[8!vo'f0Q!vP%Q6!#Tr0!sy,S6I!~w-I!~w01\!~w$U!~w<!t6$!~w$!t-<!~w260!sQ3!~w>~!~w-!#gd%6J!~w%60!tN$0Q6J!yO'0!~w?!~}'67!|T%KO1S6L!|b'M!~m-M!t7&N!~m;6!#W>%6!#l+063!~m260Q6!#W>0TRS6P!u$$3Q6Ng01Ul!~m-P!~m&WF!#W>F1Q5LO1S6QO1S6R!~},S!~}&T!ty$!#W6%6U!~}'S!~}3T!~},U!~}>S!~}-!$oT$S6VQ6O!~},T!~}IQ2bfG!#3$R!}j,WQ30!x_'W!#305M!#30'X!#30^!t6%!~z%Y!~z'S6Z!~};D!~}/[!~}<EQ6[O2S6\!~}E\!~}M]!~}5F!~}&^!}m9!vd&f0Q!vE%Q6T!{21!sy+S6_!~}-_!~}62l!~}=WQ30!~}%!t-;!~}3D!sQ3!~}=35!~},3!$I:$S6`!~}&D!tN$DQ6`!yD'D!#>v@6K!|R,a!~m-a!t#&b!~m<V!|r&!#L706G!~m3DQ6V!~m0X`S6d!tp$3Q6bg01Z!#wv,6d!~m&[T!#>\B!~]/!$aJ%6f!ti$T!ti&g!~]'e!~]3f!~],g!~]>e!~]-e!v0&hQ6c!~],f!~]LQ2bfH!~`[!}M,iQ3!#DB&6i!~h6a!~h+j!~h\!t3%!#>V>E!~W/k!~W<FQ6kO2S6l!~WEl!~WMm!~W5G!~W&!#Vb8!vS'f0Q!v4%Q6!$5S0!sy,S6o!~W-o!~W63R!~W=iQ36!~W%!t-;!~W3Z!sQ3!~W><!~W-<!zL&p!#Uz$6qQ6Z!tQ$ZQ6pg01\nS6rQ6hg01^3S6sQ!$92%XO1S6tQ1AQ6t!~g'2!s+-!s%7!#Jb&S6u!}$'!s$/S6v!tg&6tQ6v!tg&wO2Q1P!#3D;h!}Y&x!#5w1!#d'$^S!#3F+ZQ6h!#3F/_[S6yQ6pQ6wg01a5!#3C,y!#3C%bOO<!#VzC!#?&$z!u=,{!#3K%|!tp$f!tp&}!#3K&{!#3K2|!#3K+}!#3K={!#3K,{!v<&~Q6x!#3K+|!#3KNQ2bfI!#3Nb!#=r'70Q3=Q6rQ6fQ!y<%!y4+!xE$!%1U$!x6$S71!#3VV!t0%3@O3S72!#3N2F!#3N,73!#3N;GQ73O2S74!#3NC74!#3NK75!#3N+!yA,3@Q7!$1v&3?!xa23@!xa+7!$1v7!sd$!xG+3@!xGSJ!xGm6Q3=!#4:$|!wyT6!wy,7!wy3G!wt&!%1,$S79O2S7:O3S7;!x&8HQ!sI%<!x&E<!x&M=!#6O972!uf;!#6O$5sQ72!uZ$2Q1Lg01ciS7>Q1@!s7$VO2!s1'L!#4i;~!~w%7?!t5075!#4i$dl!#4i'72Q6~!#4i/f2S7@Q1LQ1V!tL%gL!#4l+7@!#4l%hf!#A1C!#4d+7A!#4d$7B!tk$|!tk&C!{%&7A!{%27B!{%,C!#4d<!s}$!#4d%7A!#4d$7DQ7?!{C+7B!{CRQ2bfK!{Fk!z_,EQ2XQ!x1&E!#;q%1U!v3&F!x?&E!#o=$7G!#AJU!t0%!{i/H!#4d-HO2S7IO3S7J!{f'S7K!{i0IQ!sL%L!{iEL!{iMM!#A=4JQ7FO2S7N!wa8!vI'f0Q!v#%Q7B!{&1!sy32u!so@Q1@fK!tA$!$Un%!svC!u^%78O2S7O!trC2u!szH7:!so=f0!sg@!#3A1;!sQ3!#3A06qQ7;!t%$;Q6!$+x&!s2$!#Mv5!#?N,!s%%37!#Al17P!#N,+7!%Gy$S7Q!#3|:7D!~7&R!uC1=!#N,17;Q7D!#3z/j@S7SQ6pQ6pQ7Qg01kZ!#3z,S!#3z%m4!$24H2LO1S7TO1S7U!uA,V!|}&W!ty$B!ty&X!#42&V!#422W!#42+X!#42=V!#42,V!v@&YQ7R!#42+W!#42TQ2bfL!#45r!#3$2I!#3$-ZO2S7[O3S7\Q3=!yO'\Q3=!yO2!y%$O3O2S7]!#4WR!t&%!#4+$^!#4+/JQ!tP%_O2S7`O3S7a!#42@_!#42Lb!}C2!#A$9!uo'f0Q!uP%Q7W!{-1b!#3072YQ3?!|+$!#N09!t#$!~D%!sw<!~D2K!sQ3!#>_4K!t%$K!#=9$nNS7c!wx$KQ!%T5$!s1%!#>_;7Y!{f&d!#3~1!#>_$oQ!}c,KQ7Y!}c/20WS7eQ1LQ1J!tL$221!}c-e!}c%23K!#>_B!}S/f!}S&g!tk$W!tk&h!}S'f!}S3g!}S,h!}S>f!}S-f!}S&iQ7d!}S,g!}SXQ2bfM!}V~!}V$J!}V/jO2S7kO!#KA'S7lQ2XQ!xd&l!#?:&I!vf&m!xr&l!#?:%n!}aP!t&%!}S+KQ!tM%oO2S7pO3S7q!}S'S7r!}V9o!}VMs!#>b4LQ7mO2S7t!|_9!uq&f0Q!uO%Q7g!{,1!sy37[!so@Q1@fM!tA$!#>b&!svB!u^$fJO2S7u!tqDk!tqI`!so=!#3C$!sg<!#3C1a!sQ3!#3C0!#ZM/M!#ZM,!#pl%7v!#e~$7a!tN$aQ7v!#8]&a!#?-8bO1S7w!#>h,w!sp&x!#4,;i!~@&!$#o07b!#>h2aQ7i!#4'/4eS7zQ7vQ6pQ7xg02!#|M%!#4'$z!#4'%7Y!$1NE!#>`${!#43+|!|K&}!tq$g!tq&~!#43&|!#432}!#43+~!#43=|!#43,|!v8%80Q7!$^g+7}!#43ZQ2bfN!#46~Q1WfK!#46,81O2S82O!#XQ8LQ!sF%3O2S84O3S85Q3N!yT&85!#?35w!#?3&86!#4PL!s|%3PO3S87!#4,&S88!#40/83!#40K89!#>`2!#}Q8!uD'f0Q!t}%Q7}!t~0!so4!#>`+G!{|$!#>`9!t#$!~C%!sw<!~C2r!sQ3!~C>R!~C-R!z?&!$_:$S8;Q7rQ2bQ7rQ8!$_=&7r!~F86uO1S8<!~F,8!#f_%8=!~F;8!$]|%8!$#>07s!~F3rQ80!~F093S8?Q8:Q6pQ8=g02:M!~F,8?!~F&;g!#?KC!~>,8@!~>%8A!~>$}!ti&B!~>&8@!~>28A!~>+8B!~>=!s}$!~>&8@!v0&CQ8>!~>+8A!~>^Q2bfO!~A~!~A$L!~A/DO2S8E!~A:MQ!sF%FO2S8GO!#V$'S8HQ3S!~I'H!~I5!yO$!~I%I!~IJ!sy%!~;%J!~;1!$0p&S8KO3S8L!~ADM!~AJ!u<&f0Q!tu%Q8A!}H1M!~A>8<!~A=HQ3S!~A$!sw=!~A188!sQ3!~A15sQ88!t%$8!$GY+!s2$!#UA:!$/{'8N!}{-N!zq&O!}{<C!|8&!$Vv089!}{288Q8C!}{0=AS8QQ1LQ1LQ8Og02>[!}{-Q!}{&@5!#U,E2MO1S8!#|<+8!$/s%8T!tq$!$LF%8!$/s&8!$/s28!$/s+8!$/s=8!$/s,8!$/s%8VQ8P!~',T!~'aQ2bfP!~-~!~-$M!~-/WO2S8X!~-:NQ!sF%!sP$ZO!#a03S8[Q!$I['!s2$!~63N!~6+\!~6G!sv%!~$,Y!~$+]O3S8^!~$'S8_!~'<`!}:28!$k%8!u1'f0Q!tj%Q8!$-?0!so5K!so=!}s%!sg<!}s2L!sQ3!#=6<!$R1'!s2$!z2&!%6$$Q8L!tN$LQ8!%6&%!s2$:!~@63O1!~3,!s7&!sr&!$/F;8!$/F%8!$/F08M!~83LQ8!$/F/2AOS8dQ8aQ8:Q8bg02Bi!~8-!$/F%2DC!#=5B!~0/!$/F%8f!ti$!$/F%8!$/F&8!$/F28!$/F+8!$/F=8!$/F,8!$/F%8hQ8!$/F+8f!~0dQ2bfQ!~3~!~3$N!~3/iO2S8j!~3:OQ!sF%kO2S8lO!#l=@8!$_3&S8mO3S8nQ3[!z&'nQ3S!z&<!~S%o!~SD!sx%!~2%p!~2<q!#=72V!}A9!tm&f0Q!tI%Q8!$,r0!so4!#=7+U!{~,!#=<:nQ3[!~G%!s|<!~G2_!sQ3!~G18;Q8_!t%$_!#H/+!s2$O!$:O7a!{r%r!#=7,!$l$%8s!}}<!$-#%8t!#4K1!}}3_Q8!$,}/2E]S8u!}z$:Q8sg02G7!}}-u!}}&HQ!}}12O!tD$!$,S%8v!}X&2N!}X22O!}X,v!}X=2N!}X,2!#?t$Q8t!}U+2O!}UgQ2bfR!}X~!}X$O!}X/wO!#S,:PQ8wO2S8x!sH%!}R?x!#Q{3S8y!#H7,y!}W5!yR$!}R%z!}RA!sp%!}D8{!}DJy!#GU+!%;X$!so1Q!so4!}D/8r!}?=y!#GU&!sw<g02Ik!{=$qO2Q4]Q3V!sx$g02JoS8|!t0+6!vH$p!vH$g02L1S8}fQQ20g02M>Q16Q15O1S8~Q1<O2S9!s>$^S91Q!s9$!w?&4S92Q20Q90Q!s@+2XQ8mO4!s=3!x8%4S93!s@4!xZ$4S94!sq7l!sq6!yU$4S95!sW7j!sW9@!s=6!zw$!s=5!{>$!t[5!{]$!tr72u!s=6!|C$!s=5p!s=9m!s=9i!s=9!}g$4Q1iQ90O1O3S96O3S97O3S98O3S99O3S9:O3S9;O3S9<O3S9=O3O3S9>O3!s$/!w^%Q47Q1zQ41g02N>S9!$5%$VO2O2S9@O6O6Q8vf0!%Ws%=O7!yq&!#91'Q!yq%!#9A+!yv%^!}@%8}fP!wq7]!uR,!y++!xs8Z!sO,!xb8XO4Q!uP1!uN,!u6'g!u638GQ2z!$AO$9A!{l$N`S9BQ8FQ9AQ1Y!#7h&Y!s5%O2O2O!%Z3$Q8J!#Ij$8}fO!u8IG!u8BE!u82!s[%!w^+Q!wY%8G!tT$!uF$U!wV4HQ8<!wQ&!#S}%!t{%7!#Vw$8}fN!tr@4!trB2!tr0!}=%!tp33H!yK%C!ts%B!ts67w!ts+7w!ts'7q!ts+M!tJ67p!tjA7k!tj-!th,!tU&7~!tU07cQ7uQ7[!xb$Of!#|V%O6Q7tfG!t]&^!xO+L!tF@[!tF+S9D!s8%!v137[!w{+!t$%7m!tH$PgS9EfLQ9DQ7mQ4!ys%7h!vP4@Q7P!vP&!#|A%!so%J!vP+K!th7I!th&!#5T$!wn4@!tc+7X!v<1>Q7OQ2u!tr$R5Q!$>-%O6Q7NfA!tJ&7!v=+JQ9>!#5[$!t132u!un07Q7FO2Q9E!sY%7F!ui+C!tN11!s5,Q6}!v,32fQ38O2Q9BQ1_Q38Q3R!}_,!s5$!}_+6nQ4VfGO1!tP%6Y!$S<$9EfGQ9=Q4U!tP'6g!t471!t4,1Q2l!t4-1!$[K%!sc%^Q4VfF!t4+C!t4+FQ9<!t4/U!t462{!t4+2{Q1U!t4,!s5$!t4,HQ4VfE!t4'5~!t4+EQ9;!t4/?!t461Y!yW%!$uM&6Q64Q4VfD!sv+h!sv+DQ9:!sv-5z!sv05pf6O6Q5og02S6fA!sg$5]Q5nQ5^!yI$T;!%&|%O6Q5mf=!t/&T!yH%9EfCQ99Q2X!t/+d!u#7_O2S9Fg02U=Q2fO1S9GO6Q5ZQ4VfB!u++B!u++BQ98!u+/Q!s{09FQ!sf%GQ4V!u'&1@Q54!sf+AQ97!sf/?!sf84oQ4Vf@!sf'4q!sf+@Q96!sf/1!sf81@f?!$ZY%Vf?!sm$4l!sP/O7Q3`!&-q2!#X`%!#`k%9HO2S9I!#Dc$f=O2S9JO3S9K!&/P3pO2S9LQ2fO3S9M!sE4mO2S9N!sE&O!sE4iO2S9P!sE&Q!sE4eO2S9R!sE&S!sE37!t'$TQ2\O3S9U!sE33!u,$V!u:%g02VCS9WO2S9XO3S9Y!sU4NO2S9Z!#GN+9W!#s@%S9[O3S9\!sX4[O2S9]!sX01BQ1c!#RF$S9^O3S9_!s]4SO2S9`!s]42!s%:!&:k6!t,$aO3S9b!vS4yO2S9c!$lI$9d!tL40O2S9e!$`~$9f!sE46O2S9g!$OL$9h!t$1sO2S9!#O#$S9jO2S9kO2S9lO2S9!wR$nO2S9oO2S9!y,$qO2S9rO2S9!s`$tO2S9uO2S9vO2Q3yQ3`Q9KQ9v!$,U+>Q!z8%w!s6$?Q1<f!&Bz%f>O2!#KG&S9x!sY&9JQ9xQ1z!s2%O2Q9wf6O6Q9IQ9Ef>!#:Q2!#N3$!#={'!#Ju63Y!#D^I3K!#>l@3D!#D^3!#=X$yQ9H!}y'3`Q9MQ9u!uE&!&4q+<!&4'$!ug+!%3j$<Q2fO2S9{Q9LQ8}f>Q9y!#Ie$!#;^3f!y:%|O6!t5&OQ9t!t5,9zQ9{Q9N!sl,m!sl&!sY-QQ9s!sY4P!sY,i!sY5SQ9r!sY4R!sY,e!sY5UQ9q!xp/!~5%}!v$/9J!v$,~!t,'\Q9~!v4'\O2Q9}f9O6Q9T!xi%9y!#A$,3`Q9YQ9p!#t2/!t++X!#S1'!y`&XO2Q9V!u++!#Cq23`Q9\Q9!$f>&3P!st0[!st3[O2Q9Z!st,NQ3P!#Aa3P!#@V'3`Q9_Q9n!t+'\!t+0^!t+3^O2Q9]!t+,[Q3\!t+4\!t+0bQ9m!t+'^!t+0a!t+3aO2Q9`!t+,SQ3^!t+4^!t+0dQ9l!wj'|!t+/2|!t+22|O2Q9c!y4,yQ2|!{04|!t+0fQ9k!u2'2!t+/32!t+232O2Q9e!u2,0Q32!u242!t+0hQ9j!t+'9!t+09!t+39O2Q9g!t+,6Q39!t+49!t++!{z3i!ul,s!{z0O4!s$;Q3`Q3gQ3!#5S&4T!v|0W!|2+:0!sH':Q:0g02WRS:1Q1>!sV$>Q5q!sO$:S:2Q3dQ3fg02WoS:!&'C%!s:%O!s4,g02XZS:4Q1_!&A^$:5O3g02Y7S:6Q!&/?%?!&0T%>f0!t+$<!s9-Q1>g02Y\Q4@O!&&W$;!sJ%S:7!t<$!%O/&!t+%8Q3fQ:5g02Z:S:9g02Z_S:!&@w'>Q2RQ2R!t90!s1,!%q6%>Q2Rf0O1O!&'{$<Q3eQ:5Q:9Q1>Q!sr+2S!sa/!sz$Q!u^$f0!s_'g02[!v1%dQ:8O<O<S:;O!s=$k!v/,<g02\MS:=Q1]!&9V%3d!#el':5Q3!&t:%]Q1^!&0\&!sD,1_!&[P$S:!tN&Q2UO2S:?!vX%\gf!%,K%:@!&2&%>O2S:A!&3+&gO2!s1'ff!%/q$!&2z0S:Bg02]X!&>9&:CQ!sd,Y!sd+5V!s]3Dp-0!s%%!wE-!&;O/g02^IS:E!s1%_!&;@$z!&4`&:FQ4MO3Q24O!&;F:!&;;%4Of1!&;F/3O2S:Gf3!&;:+!&;<Cg02_SS:H!&:7e5O!&:7A!&<+%2!u`+IQ4G!&9Q+O7!&:?W4F!&AB0!tl:6O6S:J!&;U0!&=Gq!&<6E!uy&4O2!t}B7O6S:K!t{-!uzC4GQ:I!&ma'!&<dD!s+$>i2B4__x!#5^$B!s+$6i2C4__p!sN%Ci2D4__p!sH%!{B7!}x$f!#5R%f1Q1\f0!#bQ+S:L!}}-:L!}}$f4O2O2Q4!#L-$!}T$4O2f7!#qK+R!&nI$1!&=ABB!&=G$!s+$C!s+$Df0Q1`f@!&Fi$:M!tf&3Q1_O3S:N!&FJ&\Q5!#dX,O2S:Of@f3Q5Vf4f7f8O9!vL$3i2E7__sat1!#Ou$Ei2F!s7&7!s7$Fi2G3z15!s3$Gi2H3H!s3&HO4O6Q!&>3%3c!#BD'2Q!#BD,3kQ3w!#<0&Y!#:>/Z!#<0'!#:&':2Q3XQ3jQ!#9q+XQ3j!#9q+XQ!&Z_,:5O2S:PO2S:QO3Q!#9qF:7!sx$!$ab&3XO2!t=$Qg02`7S:R!xg,!#54+Y!#9P9!#8x-Y!sV'z!#5M$`]S:!&{1$>g02a@S:TQ2Y!&Rj$O4O2i2I1m!sc$I!s+$Af<f<!sd%f<O2Q3iQ:PQ!t^9D!t^FD!t^/Q!tY'Q:TQ2D!tT,!tO/Q1Y!#hN+1YO2!#<c$Q:;OBOBO<Q:<Q:>Q:!#:A$@Q:BQ:CQ!#8^7!#8a+1Q24!&M8,4Q:E!se$F!&M$+4L!|W%UO!&M$&O2!se=U!sJ,!#9-'!#904!s+$!#8t%f2!#95%4O2O4f1Q:G!&MCD!#9$P:J!#8hG1!#3;'VQ4GQ!&Uf$:IQ4EO3S:W!#8v`:W!#8v0:K!#8[F!#6u@BQ2>!#6u+!#9,~!s2$N!#9,C8O6!#9&KD!}1&dS:X!wK$@Q!'#~$:IQ1w!yL%wO3Q4GQ!sG21wQ:VO3!'$I,!#9fJ!s+$Bi2J4__x4!s4$J!s+$6!s+$C!s+$!|@:!#9_$4!#7w%2Q4H!#9P,!&Zc$2f5!{`%^Q1ef!&O~-f5O2f8!#9W'1\Q2Yf3Q2Df!%,x&!~1%!s<&Q1Y!sq%!#9|MJ!#:&7:MQ:NQ!#9S+A!#9U%:!#9U$!#9J$!#9?$!#98$!#91,3h!#Lb+XQ3Y!#MD3Y!#NJ-3nQ3!#[`/2[O2S:!#9J0\!#Lb+Z!#9l&mQ:Z!#Nc&mO2Q:Yf7O6Q3l!#:P+[!#:P-pQ3u!t60]O2S:[!t6/1H!t6,\!sR'HQ:\!t6&1HO2Q:[f:O6Q3o!t6,]!t6/sQ3!#Yw&3r!u<0_!#Pj2rO2Q3q!sn,^!sn&g02bGS:]!&mZ%]!#T>%!s7+Z!#UU%!s7+W!w0&!s7+Q!#zR%!s7+L!#W6%!s7+I!#]s$!s7,E!#XN%!s7+A!#]u$!s7,:!#r]%!s7+!$0~%!s7+2}!#T+%!s7+v!#UC%!s7+t!#r>%!s7+q!#Rw%!s7+n!#^$%!s7+j!#]K%!s7+g!#]%%!s7&f>!#\^$g02cN!s8$O2g02dVS:^!s@$aQ1}O3O7Q:^!s`$!s60m!s62p!s62s!s62X!s6'S:_!s9&y!sI130!s626!s62=!si,`O7Q!sn%!s0,^Q3N!sX2S!sX,a!sN/[!sN/aO7!#VE0zeO4O4i2K3Hq!#5+$Ki2L3Hal!zE$Li2M2H!&p3$Mi2N2H!&X0$Ni2O2R7!s2$Oi2P3R1!zv%Pi2Q3R1!#5W$Qi2R3R1!#5~$Ri2S2R!#6+$Si2T3R1!#UV$Ti2U3R1!#@N$U!s+$Ai2V1a!s1$Vi2W1c!s1$Wi2X4regs!s4$Xo").
Qed.

  (** blks = 1: states+0x70 -> errmsgstr+0xd4 (zero lanes 1..4, alignment re-check falls through) *)
  Lemma ublks_init1 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 5 = Z_to_bv 64 a ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 7 = Z_to_bv 64 (n / 20 - 1) -> n / 20 = 1 -> a mod 4 = 0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0xe8)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x32c)) : word) m rom)
      /\ (getr r 14 = Z_to_bv 64 c /\ getr r 6 = Z_to_bv 64 0 /\ getr r 17 = Z_to_bv 64 0
          /\ getr r 16 = Z_to_bv 64 0 /\ getr r 15 = Z_to_bv 64 0)
      /\ getr r 11 = Z_to_bv 64 a /\ getr r 12 = Z_to_bv 64 n /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R11 R5 R12 R14 R7 Hb Hal.
    rewrite Hb in R7.
    eexists. split.
    - stepb_tk F_crc32_z_xe8 D_crc32_z_xe8 ltac:(zcond).
      stepz F_crc32_z_x314 D_crc32_z_x314. stepz F_crc32_z_x318 D_crc32_z_x318. stepz F_crc32_z_x31c D_crc32_z_x31c. stepz F_crc32_z_x320 D_crc32_z_x320.
      stepz F_crc32_z_x324 D_crc32_z_x324. rewrite land_3_mod, Hal.
      notrap F_crc32_z_x328 D_crc32_z_x328.
      apply mst_refl.
    - post.
  Qed.

  (** after the main loop: errmsgstr+0xac -> errmsgstr+0xd4 (cursor := end pointer, alignment re-check) *)
  Lemma upost_loop : forall regs (x0 x1 x2 x3 x4 e : Z),
    getr regs 14 = Z_to_bv 64 x0 -> getr regs 6 = Z_to_bv 64 x1 -> getr regs 17 = Z_to_bv 64 x2 ->
    getr regs 16 = Z_to_bv 64 x3 -> getr regs 15 = Z_to_bv 64 x4 -> getr regs 5 = Z_to_bv 64 e ->
    e mod 4 = 0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x304)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x32c)) : word) m rom)
      /\ (getr r 14 = Z_to_bv 64 x0 /\ getr r 6 = Z_to_bv 64 x1 /\ getr r 17 = Z_to_bv 64 x2
          /\ getr r 16 = Z_to_bv 64 x3 /\ getr r 15 = Z_to_bv 64 x4)
      /\ getr r 11 = Z_to_bv 64 e /\ getr r 12 = getr regs 12 /\ getr r 10 = getr regs 10 /\ getr r 2 = getr regs 2
      /\ lkeeps UKB regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 e R14 R6 R17 R16 R15 R5 He.
    eexists. split.
    - stepz F_crc32_z_x304 D_crc32_z_x304.
      stepz F_crc32_z_x308 D_crc32_z_x308. rewrite land_3_mod, He.
      stepb_tk F_crc32_z_x30c D_crc32_z_x30c ltac:(zcond).
      apply mst_refl.
    - post.
  Qed.
End CRCD.
End FXG.
