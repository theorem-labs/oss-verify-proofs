(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S0Fuzz_crc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 43 of its 352 lines of code are new or changed and 68 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzW/S1/S0Fuzz_crc.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.S1 Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac
  FuzzLib FuzzZ FuzzCk FuzzMem S0FuzzBase S0Fuzz_code S0FuzzIface FuzzCrcLib
  S0Fuzz_crcA S0Fuzz_crcB S0Fuzz_crcC S0Fuzz_crcD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.S1 Require Import LiaFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.S1.cks Require Import CkTables CkModel CkMathCrc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S0Fuzz_crc () := KReplay.lz_vm "#$,cC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic2eq00C89OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only8PropExec4getrK!uGD!v\>1Z!vU/!t}-4True01!u#i5Hoare6ret_okC!t~@7Z_to_bv!vb83and00C56Stdlib6ZArith6BinInt1Z2le!u`@1!s`>t!sB<3pow!sC=add!yE<4bool00!|9;?!s<2>!|I$!sE+8store_okC:!wJhWorldJSrc_zlib_!sc-_repro1M?loaded_segments!ul=subK!ul;3nat!yk4!sE21K!vRA1!uji3GzW2S1:S0FuzzBase6img_ok!}X:x!~Z>4list!}xt3rdnK!#3uB!vL>!tc$2!sFB1C;!vlu_crc3GFX2m9!t,~X6m9_imgI!#4R<0I4!ze&9micromega:ZM!s1';!zz%!te$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!#3\=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!{Z>!v>$!t8J5!}3D2!wn<8B!up&C!z?@CZ!sT$Checker_sound!#<a72eq01!srA=!sr0C!zm<4find!#6Bo7FuzzMem>readable_grows!~Y~X8m9!t3~!t3-frame!vLp5Frame9!t#$_mo!~'>prod00K!sFA!#7g~X7pro_runI!#:xg6CatSim6msteps!#Fptmkst!#Dp@4BvWf!vOp3cks7CkModel7crc_pre!#@/z4CTAB!}puLib6lkeep!|[~FX2PK!w?|=crc32_z_model!#52w8bytes_a!#J&<6to_nat!tLp<RefMemcpyLib8!wj$_c!#5J~X8body_run!t3~X4crcT!x||3M32!wLp;!u4,A2KBC!#=768eq_ind_r!#=U8or01I!s@;!#Uk85False!#D:,5Lists4List2In!t6<2!#9G;3nat!#S%=6of_nat!#B>D4!sIE7!sIE3!#E8E6C!#Ba;length!#SFY@word_to_le_!~7$!#:%h7CatExecD!tk%_N!t10!#4EoWalkTac9layer_out!u8q6w!v5oSeqExec?rdn_!t#%_hit8!xoF3!#=f@;bv_unsigned!tzktepTac6u_Z2bv!w{x=!uz&!x&$!y-y!w1/ski!#e=,!#3L$7ListDef6Forall!#MI-!sG9!#Ylrum!tx&@!tx-out_Z!#FN~7epi_run!#5Z;4lxor!#A=~2EK!#OG9x!#Zj3!#c_,1K!#HPv2!z:x>step_beq_ft_pc!#<yxode7W_1cb38!t/}F!t/%!#boA2!tO}D!uX&!#M?qc_eq!#f?<eqb!#@q73no!#F|<7eqb_neq!#7zE7!#YuH!#3xp5FuzzZ5zc_!tr8!#aK:2!tzD5Psatz06!sOK2!tLN!#]?6!#bS+3!sD@1!#=Rp9getr_zero!#u6=N00!#=F@5bv_eq!{5r6v_addiC!#5xn<!#5x$_tran!#oR<6eq_dec!#H?16Specif7sum!#rC%!#QGv?!#QG&!#]9$!#aS6;ZifyClasses;rew_iff_rev!~Y=max!snB5mkrel!#Lq8!t,%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!so?@!#Le$_!#Tm$!#5p>8max_spec!#>_~:crcT!#Wou!#VI/<callee_saved!x;86!#R-$!sB<sym!sB87and!s_<9False_!#hNr!#;y%Iface?S0_!#[T&stmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section GFX.
Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.


Section BODY.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.
  Hypothesis Hl0 : 0 <= len0.

  #[local] Abbreviation BA := (byte_at RSEGS m).

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Definition crcT (c : Z) : Z :=
    let '(cT, aT, nT) := tail_entry BA adr0 len0 c in crc_bytes cT (bl BA aT (Z.to_nat nT)).

  Lemma crcT_model : forall c, Z.lxor (crcT c) M32 = crc32_z_model adr0 c (bytes_at RSEGS m adr0 (Z.to_nat len0)).
  Proof.
    intros c. unfold crcT. rewrite <- bl_bytes_at. rewrite (crc32_z_bridge BA (byte_at_range RSEGS m)) by exact Hl0.
    destruct (tail_entry BA adr0 len0 c) as [[cT aT] nT]. reflexivity.
  Qed.


  Lemma body_run : forall regs (c : Z),
    getr regs 14 = Z_to_bv 64 (crc_pre c) -> getr regs 10 = Z_to_bv 64 CTAB ->
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 -> getr regs 13 = Z_to_bv 64 23 ->
    exists r, msteps RSEGS (mkst regs (0x1cf64 : word) m rom) (mkst r (0x1d554 : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crcT c)
      /\ getr r 13 = Z_to_bv 64 M32
      /\ lkeeps KB regs r.
  Proof.
    intros regs c R14 R10 R11 R12 R13.
    pose proof (crc_pre_range32 c) as Hc0. unfold crcT, tail_entry.
    destruct (Z.ltb_spec len0 23) as [Hs | Hb].
    -
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x1d400 : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 14 = Z_to_bv 64 (crc_pre c)
                         /\ getr r 12 = Z_to_bv 64 len0 /\ lkeeps KB regs r)).
      { eexists. split.
        - stepb_tk F_1cb7c D_1cb7c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & K1).
      destruct (tail_run m rom adr0 len0 Himg Hrd Hnw Ha0 r1 (crc_pre c) adr0 len0 S10 S11 S14 S12 Hc0
                  ltac:(lia) ltac:(lia) Hl0) as (r2 & M2 & T14 & T13 & K2).
      exists r2. split; [exact M2|]. split; [exact T14|]. split; [exact T13 | solve_kb].
    -
      pose proof (align4_range adr0) as Hna. set (na := align4 adr0) in *.
      eapply (runs_trans RSEGS _ (fun r => mkst r (0x1cf68 : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 12 = Z_to_bv 64 len0
                         /\ getr r 14 = Z_to_bv 64 (crc_pre c) /\ lkeeps KB regs r)).
      { eexists. split.
        - stepb_ft F_1cb7c D_1cb7c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S12 & S14 & K1).
      destruct (al_run m rom adr0 len0 Himg Hrd Ha0 r1 (crc_pre c) adr0 len0 S10 S11 S12 S14 Hc0
                  ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & M2 & T10 & T11 & T12 & T14 & K2).
      fold na in T11, T12, T14.
      set (c1 := crc_bytes (crc_pre c) (bl BA adr0 (Z.to_nat na))) in *.
      assert (Hc1 : 0 <= c1 < two32) by (subst c1; apply crc_bytes_range; exact Hc0).
      set (a1 := adr0 + na) in *. set (n1 := len0 - na) in *.
      set (blks := n1 / 20).
      assert (Hb1 : 1 <= blks) by (subst blks; apply Z.div_le_lower_bound; lia).
      assert (Hb2 : 20 * blks <= n1) by (subst blks; apply Z.mul_div_le; lia).
      destruct (Z.eq_dec blks 1) as [Hone | Hmany].
      +
        destruct (blks_run1 m rom r2 c1 a1 n1 T10 T11 T12 T14 ltac:(lia) ltac:(subst blks; exact Hone))
          as (r3 & M3 & L3 & U11 & U13 & U12 & U10 & K3).
        destruct (last_run m rom adr0 len0 Himg Hrd Hnw Ha0 r3 (c1, 0, 0, 0, 0) a1 n1 (n1 / 20 * -20)
                    L3 U11 U10 U12 U13 ltac:(lia) ltac:(lia)) as (r4 & M4 & V14 & V11 & V10 & V12 & K4).
        destruct (tail_run m rom adr0 len0 Himg Hrd Hnw Ha0 r4 _ (a1 + 20) (n1 / 20 * -20 + n1) V10 V11 V14 V12
                    (mlastx_range _ _ _) ltac:(lia) ltac:(lia) ltac:(lia)) as (r5 & M5 & W14 & W13 & K5).
        exists r5. split; [|split; [|split]].
        * eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          eapply msteps_trans; [exact M4 | exact M5].
        * rewrite W14. rewrite Hone. change (Z.to_nat (1 - 1)) with 0%nat. cbn [mrun].
          replace (a1 + 20 * (1 - 1)) with a1 by lia. replace (a1 + 20) with (a1 + 20 * (1 - 1) + 20) by lia.
          replace (n1 / 20 * -20 + n1) with (n1 - 20 * 1) by lia. reflexivity.
        * exact W13.
        * apply KBC_KB in K4. solve_kb.
      +
        destruct (blks_run2 m rom r2 c1 a1 n1 T10 T11 T12 T14 ltac:(lia) ltac:(lia))
          as (r3 & M3 & HB3 & U6 & U13 & U12 & U10 & K3).
        fold blks in U6, U13.
        set (k := Z.to_nat (blks - 1)) in *.
        destruct (bloop m rom adr0 len0 Himg Hrd Hnw Ha0 k r3 (c1, 0, 0, 0, 0) a1 HB3
                    ltac:(cbn; lia) U6 ltac:(lia) ltac:(lia) ltac:(lia)) as (r4 & M4 & HB4 & K4).
        destruct (mrun BA k a1 (c1, 0, 0, 0, 0)) as [[[[z0 z1] z2] z3] z4] eqn:Ex.
        destruct HB4 as (V14 & V5 & V17 & V16 & V15 & V11 & _).
        assert (V6 : getr r4 6 = Z_to_bv 64 (a1 + 20 * Z.of_nat k)) by (rewrite (K4 6%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact U6).
        assert (V13 : getr r4 13 = Z_to_bv 64 (blks * -20)) by (rewrite (K4 13%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact U13).
        assert (V12 : getr r4 12 = Z_to_bv 64 n1) by (rewrite (K4 12%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact U12).
        assert (V10 : getr r4 10 = Z_to_bv 64 CTAB) by (rewrite (K4 10%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact U10).
        eapply (runs_trans RSEGS _ (fun r => mkst r (0x1d1e0 : word) m rom)
                 (fun r => (getr r 14 = Z_to_bv 64 z0 /\ getr r 5 = Z_to_bv 64 z1 /\ getr r 17 = Z_to_bv 64 z2
                            /\ getr r 16 = Z_to_bv 64 z3 /\ getr r 15 = Z_to_bv 64 z4)
                           /\ getr r 11 = Z_to_bv 64 (a1 + 20 * Z.of_nat k) /\ getr r 10 = Z_to_bv 64 CTAB
                           /\ getr r 12 = Z_to_bv 64 n1 /\ getr r 13 = Z_to_bv 64 (blks * -20)
                           /\ lkeeps KB regs r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|]. eapply msteps_trans; [exact M4|].
            stepz F_1cdd8 D_1cdd8.
            stepz F_1cddc D_1cddc.
            apply mst_refl.
          - apply KBB_KB in K4. post. }
        cbv beta. intros r5 (L5 & W11 & W10 & W12 & W13 & K5).
        destruct (last_run m rom adr0 len0 Himg Hrd Hnw Ha0 r5 (z0, z1, z2, z3, z4) (a1 + 20 * Z.of_nat k) n1 (blks * -20)
                    L5 W11 W10 W12 W13 ltac:(lia) ltac:(lia)) as (r6 & M6 & X14 & X11 & X10 & X12 & K6).
        destruct (tail_run m rom adr0 len0 Himg Hrd Hnw Ha0 r6 _ (a1 + 20 * Z.of_nat k + 20) (blks * -20 + n1) X10 X11 X14 X12
                    (mlastx_range _ _ _) ltac:(lia) ltac:(lia) ltac:(lia)) as (r7 & M7 & Y14 & Y13 & K7).
        exists r7. split; [|split; [|split]].
        * eapply msteps_trans; [exact M6 | exact M7].
        * rewrite Y14.
          replace (a1 + 20 * (blks - 1)) with (a1 + 20 * Z.of_nat k) by lia.
          replace (blks * -20 + n1) with (n1 - 20 * blks) by lia. reflexivity.
        * exact Y13.
        * apply KBC_KB in K6. solve_kb.
  Qed.
End BODY.


#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).

Definition m9 (m : word -> option byte) (usp : Z) (regs : bvmap 5 word) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m
    (Z_to_bv 64 (usp - 8)) (W8 (getr regs 8)))
    (Z_to_bv 64 (usp - 16)) (W8 (getr regs 9)))
    (Z_to_bv 64 (usp - 24)) (W8 (getr regs 18)))
    (Z_to_bv 64 (usp - 32)) (W8 (getr regs 19)))
    (Z_to_bv 64 (usp - 40)) (W8 (getr regs 20)))
    (Z_to_bv 64 (usp - 48)) (W8 (getr regs 21)))
    (Z_to_bv 64 (usp - 56)) (W8 (getr regs 22)))
    (Z_to_bv 64 (usp - 64)) (W8 (getr regs 23)))
    (Z_to_bv 64 (usp - 72)) (W8 (getr regs 24)).

Lemma stk8 : forall (m m' : word -> option byte) (usp z : Z),
  store_ok RSEGS m (Z_to_bv 64 (usp - 80)) 80 = true -> 80 <= usp < two64 -> mem_grows m m' ->
  usp - 80 <= z -> z + 8 <= usp -> store_ok RSEGS m' (Z_to_bv 64 z) 8 = true.
Proof.
  intros m m' usp z Hstk Husp Hg Hlo Hhi.
  eapply store_ok_mono; [exact Hg|].
  eapply (store_ok_sub RSEGS m (Z_to_bv 64 (usp - 80)) _ 80 8);
    [u_norm; lia | exact Hstk | u_norm; lia
    | u_norm; change (Z.of_nat 8) with 8%Z; change (Z.of_nat 80%nat) with 80%Z; lia].
Qed.

Ltac grows := repeat (first [ apply mem_grows_refl | eapply mem_grows_trans; [| apply wbytes_grows] ]).

Lemma m9_grows : forall m usp regs, mem_grows m (m9 m usp regs).
Proof. intros. unfold m9. grows. Qed.

Lemma m9_frame : forall m usp regs, 80 <= usp < two64 ->
  frame_mod m (m9 m usp regs) [(Z_to_bv 64 (usp - 80), 80%Z)].
Proof.
  intros m usp regs Husp. unfold m9.
  repeat (eapply frame_mod_trans_same;
    [| eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia];
       intros a [Ha _]; split; [|exact I]; rewrite lenW8; change (Z.of_nat 8) with 8%Z;
       intros Hin; apply Ha; unfold in_rng in *; revert Hin; u_norm; lia ]).
  apply frame_mod_refl.
Qed.

Lemma m9_img : forall m usp regs, 80 <= usp < two64 ->
  store_ok RSEGS m (Z_to_bv 64 (usp - 80)) 80 = true -> img_ok m -> img_ok (m9 m usp regs).
Proof.
  intros m usp regs Husp Hstk Hi.
  pose proof (store_ok_off_ro m (usp - 80) 80%nat Hstk ltac:(lia) ltac:(change (Z.of_nat 80%nat) with 80%Z; lia)
                ltac:(change (Z.of_nat 80%nat) with 80%Z; lia) Hi) as Hro.
  change (Z.of_nat 80%nat) with 80%Z in Hro. unfold RO_LO, RO_HI in Hro.
  unfold m9.
  repeat (apply img_ok_wbytes; [ | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; unfold RO_LO, RO_HI; lia
                                 | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia ]).
  exact Hi.
Qed.

Section TOP.
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Ltac sdz F D aa oktac :=
    chain_step;
    [ reflexivity
    | eapply step_sd_at with (a := aa);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
      | gres; reflexivity
      | oktac ]
    | step_simpl ].

  Ltac ldz F D vv E :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of E with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact E
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  Definition PK : list reg := [1; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

  Lemma pro_run : forall regs m rom (usp c adr len : Z),
    getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 c ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    80 <= usp < two64 -> store_ok RSEGS m (Z_to_bv 64 (usp - 80)) 80 = true ->
    exists r, msteps RSEGS (mkst regs (0x1cf24 : word) m rom) (mkst r (0x1cf64 : word) (m9 m usp regs) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 80) /\ getr r 14 = Z_to_bv 64 (crc_pre c) /\ getr r 10 = Z_to_bv 64 CTAB
      /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len /\ getr r 13 = Z_to_bv 64 23
      /\ lkeeps PK regs r.
  Proof.
    intros regs m rom usp c adr len R2 R10 R11 R12 Husp Hstk.
    eexists. split.
    - stepz F_1cb3c D_1cb3c.
      sdz F_1cb40 D_1cb40 (Z_to_bv 64 (usp - 8)) ltac:(apply (stk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1cb44 D_1cb44 (Z_to_bv 64 (usp - 16)) ltac:(apply (stk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1cb48 D_1cb48 (Z_to_bv 64 (usp - 24)) ltac:(apply (stk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1cb4c D_1cb4c (Z_to_bv 64 (usp - 32)) ltac:(apply (stk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1cb50 D_1cb50 (Z_to_bv 64 (usp - 40)) ltac:(apply (stk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1cb54 D_1cb54 (Z_to_bv 64 (usp - 48)) ltac:(apply (stk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1cb58 D_1cb58 (Z_to_bv 64 (usp - 56)) ltac:(apply (stk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1cb5c D_1cb5c (Z_to_bv 64 (usp - 64)) ltac:(apply (stk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_1cb60 D_1cb60 (Z_to_bv 64 (usp - 72)) ltac:(apply (stk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      stepz F_1cb64 D_1cb64.
      stepz F_1cb68 D_1cb68.
      stepi F_1cb6c D_1cb6c; gres; match goal with |- context [v_auipc ?p ?i] => wlit_closed (v_auipc p i) end.
      stepz F_1cb70 D_1cb70.
      stepz F_1cb74 D_1cb74. rewrite crc_pre_machine.
      stepz F_1cb78 D_1cb78.
      apply mst_refl.
    - unfold PK. post.
  Qed.

  Definition EK : list reg := [1; 3; 4; 25; 26; 27]%bv.

  Lemma epi_run : forall regs M rom (retw : word) (usp x : Z) (v8 v9 v18 v19 v20 v21 v22 v23 v24 : word),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 (usp - 80) ->
    getr regs 14 = Z_to_bv 64 x -> getr regs 13 = Z_to_bv 64 M32 -> 80 <= usp < two64 ->
    rdn RSEGS M (Z_to_bv 64 (usp - 8)) 8 = Some (W8 v8) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 16)) 8 = Some (W8 v9) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 24)) 8 = Some (W8 v18) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 32)) 8 = Some (W8 v19) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 40)) 8 = Some (W8 v20) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 48)) 8 = Some (W8 v21) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 56)) 8 = Some (W8 v22) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 64)) 8 = Some (W8 v23) ->
    rdn RSEGS M (Z_to_bv 64 (usp - 72)) 8 = Some (W8 v24) ->
    exists r, msteps RSEGS (mkst regs (0x1d554 : word) M rom) (mkst r retw M rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lxor x M32) /\ getr r 2 = Z_to_bv 64 usp
      /\ getr r 8 = v8 /\ getr r 9 = v9 /\ getr r 18 = v18 /\ getr r 19 = v19 /\ getr r 20 = v20
      /\ getr r 21 = v21 /\ getr r 22 = v22 /\ getr r 23 = v23 /\ getr r 24 = v24
      /\ lkeeps EK regs r.
  Proof.
    intros regs M rom retw usp x v8 v9 v18 v19 v20 v21 v22 v23 v24 R1 Hret R2 R14 R13 Husp E8 E9 E18 E19 E20 E21 E22 E23 E24.
    eexists. split.
    - stepz F_1d16c D_1d16c.
      ldz F_1d170 D_1d170 v8 E8.
      ldz F_1d174 D_1d174 v9 E9.
      ldz F_1d178 D_1d178 v18 E18.
      ldz F_1d17c D_1d17c v19 E19.
      ldz F_1d180 D_1d180 v20 E20.
      ldz F_1d184 D_1d184 v21 E21.
      ldz F_1d188 D_1d188 v22 E22.
      ldz F_1d18c D_1d18c v23 E23.
      ldz F_1d190 D_1d190 v24 E24.
      stepz F_1d194 D_1d194.
      stepret F_1d198 D_1d198 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - unfold EK. post.
  Qed.
End TOP.


Ltac kb_chain :=
  repeat match goal with
    | K : lkeeps _ ?a ?b |- getr ?b ?r = _ => rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto]))
    end.

Theorem s0_crc32_z : S0_crc32_z_stmt.
Proof.
  ltac2:(KReplay.run1z (kr_t_S0Fuzz_crc ()) [] "#2:Zp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1pB1000S1AQ1A!sO&nS1BQ!s%'g004LS1C!sB%4fS1Df7g006:S1EQ!tu$6]S1F!t`$g007;S1GO3S1HO2f4O3g007Wf5O1Q!sj$Q1Df9Q!s`$Q1F!u@/IQ!s^%JO2S1Kg008jS1LQ1<f5O2S1MO3!sh,:!sh1!vO$NO1S1O!sk&PO2Q!sY1;!sY-1!sY&QO1S1R!sY&S!sY4<!t412!s_$!t|&TO1S1UO1S1V!sf&WO2S1X!si$g009PS1Yg009kS1Zg00:GS1[f8O2S1\g00:eS1]f8g00;AQ1I!t1$!w}$^O2S1_O2O2Q1ZQ!vu&f8O2Q1\Q1]g00;^S1`f:f9O2Q1_O2Q1Y!sQ'!y3+!v&$aO1S1b!t}%cf=O2Q1]f=Q!t+'Cg00<;S1dg00<[g00=[S1efAQ!w;$g00?TS1ff>Q1cO2O2g00@1S1gQ!s%~!s%~!s%Yg00@PS1h!vc%iO1S1jO1S1kO1!s$%S1l!s1'!s$~!s$Q4g00@oS1mO3!yZ/<!yi&`f>!x{%ff@!xJ&!~b%g00AOS1nfCO1!~Z$!yn%[f0O2S1oQ1]f0f?!xz&BnS1pQ1@!s%$CQ1?g00CHS1qQ1@O1S1rO1S1sg00ChS1tQ1efG!yo%Q1`fBf2!zB%gQ!vz$4g00E;S1uQ1rg00E]S1vQ1@f0g00F=S1w!s{$O3O2S1xO3i201bpB0120!u2'i211ipB1121g00F]S1yfEfBfFO3Q1Ag00H<fFfCfGQ1Gg00I_S1z!uZ$wg00J;S1{O1Q1qQ1{O1g00JgS1|Q1Bf1O2S1}g00KES1~Q1B!sE$KcS20g00LGS21!s;'M2S22g00MQS23Q23g00N1S24g00NQS25Q!sQ&Q22Q!sG$Q!sB$O5S26!sB;YS27!#7&$PDS28!u$$cO2S29g00PgS2:g00QNS2;!sA$3O2S2<!vm$R1S2=O7S2>Q!t,9Q!t$$Q2<g00RQS2?Q!t-&F!#9d6!s%~!s%d;!{zF!s$vS2@O2S2AO4Q!w0%BO7S2Cg00S8S2DQ23O1Q2CO8g00SZ!wI,4O2S2Eg00T<f0f2g00TnS2FQ1dQ1mO2!|\$dg00UHf0f!|4$mO3dg00V4!wf$[f1O3O4S2Gi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|H$5S2H!~C-c!~C$2I!~C$Q!uP%JO2S2K!sH,1!#98$1!sE$!}/'!}&$5S2Lf0fEf7O2i267__arith!tE$6i27;liafast_de!ti%7f4f2O6Q1nf0!|K$VSQ1efGf1fBfAg00X7fGfDfHO3f2O7!tw'!#42%B!#3C$!#4,-sQ!#3k$4!#3k+E!#3k2Q1xO3!#3=0!#38'Y\fHfEfIQ1GQ1zQ2HQ!uH$Gf9O2!u=%!u-%!|j$[AS2MfHf2Q1vg00\^S2NQ1=Q1BO2S2Og00]>S2P!s9%!t_'ffE!#6l%Q1cO4Q1wQ2OO1S2QO3O3g00]^fJfIfHfFfEfDfCf@f?f>f=f8f7O=!ue$>!s%$Yg00_BS2RQ1eg00`XS2Sp,2fxfKQ1E!t;$!#@?-!s/5!s%+!s8/3!{<'TO1S2U!{N/V!s1,W!s1,X!#6I$alS2YQ1<Q2XO2dO3S2ZQ1=efJfIO5Q!th'0!th@1Q!t2,!t/,[Q1GQ!t&&[!t&$Q1=eS2\Q1yfJfGfKO3fIO5O3!y3$!#C<&0!#C<&I!sf'5Q1I!tj&]O2S2^!wZ,G!wZ&!sj;FQ!v-%_!sr,2_!sr$O2S2`!#Ab'bOS2afFO1!sq=O!t]-O!si+b!si+d!}8$c!se;R!se-R!uD&dO2!se%fEO2S2e!sb;V!sb-V!tI&!s_&D!ur?11Q1!uu$fO1S2g!uz-g!u7+h!vk'!sU%Q!x&%iO2S2j!{>$eMS2kg00fiS2lfKf0O3!w8$!s$+i281r!}N$8!~5&!{N&Q!{I$!yZ+L!yZ&!z8$O3S2mfKfJ!y{6!yP$O3S2nQ1yfKfHfLO3fJ!y@7JO2S2o!x~,H!x~A!xv$O3S2pO2S2q!s^&2afG!xh9PO2S2rQ2cO3S2s!sD3SO2S2t!wO&F!sf7WO2S2uQ!xH<!wZ$O3S2vO2S2wQ2jO3S2xQ2kQ2lfL!w25!w,%!w'-pQ!#O`%!w43N!}h42Q!~],!tE&yfMfL!wH-1fKf0fL!w041!v%&z!{T+hHS2{fHfIg00ioS2|Q1efMfHg00kMS2}!vp$4!u5$3!#5I$kmS2~fNf1O2Q2MfMf0Q1vQ2OQ!#6h4J!x4&S30!#6k$!#6c$!z,'92m'!v#$9!v/'O2f0!z28NQ2m!uZ20Q!yn%MfJfNO3!ud32oQ30!s70!y=-I!y=,!x}/!xs+HO2S31!sd0u!sA&G!s_+!xM'N!xM5!u75OQ2mfNfM!wk/!u7&NfKfOO3fM!wu7JO2S32!vq,K!|#91Q!{q$33!uZ,J!{q32zQ!#5,31!{d$!uQ&I!s}61WO2Q!v%1!t=%vO2S34!{P$!u~&Of1!u~1!{EGRQ2yfQfP!z{0Of0fP!x=2!zq&Q2{fLfMQ!zg%QfLQ2}fK!zb0Q2~fR!z]'Q!z]>N!z]+5!z]5!zW6!u01QQ2mfPfO!u0-3!x@&PfMfQO3fO!x@44!x@&6Q3!sA5!x1%7!x1,M!#4|54!}y%38!x;54!x;/LO2S39!sH5W!sH+K!t&6!xE%:!xE/Rf4!xE3!sY-5!uG&;!vu,O!za95!uV&<!uV,N!uV65!uV&=!uV55!uV/M!s`7!zk$9!tG5!uL$>!uL/Sf5!uL/!ziGVQ2yfUfT!zi0Sf0fT!zi=PfQ!zi&UfPQ2}fO!zi4V!zi'U!zi>R!#F2/!zfB!up+7!wc$!sl,Q!w`98!w`$!w],Q!w]68!w]$!wZ58!wZ/!x#$?!sH5!z2,O!tK7!wd$@!wd/Vf8!wd1!sW-9!t|2R!t|69!t|:9!t|/Q!s]7!yX$!u939!tr&A!tr/Wf9!tr,!yVGZQ2yfYfX!yV0Wf0fX!yV=TfU!yV&YfTQ2}fS!yV4Z!yV'Y!yV>V!yVX;!w12T!w16<!w1:<!w1/TO2S3B!sH0X!sA&S!sx62vO2!w1/Zf<!w1/!sR-=!tL:=!tL/U!t14=!xW&B!s>4!tI3[f=!tI'!xRG^Q2yf]f\!xR0[f0f\!xR=XfY!xR&]fXQ2}fW!xR4^!xR']!xR>Z!xRX?!v`:@!v`/XO2S3C!sH5!~7,W!w&4@!vj4^f@!vj,!sP-A!t9/Y!so4A!ws&!tN3A!t/4_fA!t/%!wqGbQ2yfaf`!wq0_f0f`!wq=\f]!wq&af\Q2}f[!wq4b!wq'a!wq>^!wqXC!vF/[O2S3D!v12D!vI&!s>5!vI3bfD!vI'!sN-E!xA/\!wP4E!sm4cfEO3!w6IfQ2yfefd!w60cf0fd!w6=`fa!w6&ef`Q2}f_!w64f!w6'e!w6>b!w6XG!v+/^!v+4H!v+4ffH!v+%!sL-I!sL4gfIO3!vPGjQ2yfifh!vP0gf0fh!vP=dfe!vP&ifdQ2}fc!vP4j!vP'i!vP>f!vPXK!uc4jfLO3g00mPfTfifefdfSfRfZ!#`o%1BQ1wQ!#ld-Q1}Q!#lP%Q20!#jP8!#jg?!#j\'3O1O2S3EQ2:Q2<!#gE&3FQ!#g;'!snF!|u$G!si2HO8Q2EQ2G!#fp$!#fd$!#f[$!v4$5S3I!sd$!#rT+0O2S3J!#r#%!tf$K!#f7/3Lf0fgf^O!#cm/f[fMfffAf=f9f5f1O@!yN-!#S&5\fUfj!#`}E!s+=2T!#a72!s$/S3M!#aC+3M!#aC+3N!tH%!zU0!#_}+o5S3OfUfffefgO4!|Y1!#]Q&g010VS3PO2S3Q!yW$g0123S3R!#Si-!z5'!v#>OQ2nfVfk!v#6!u6$O3S3S!sG%!tV0!#Uw&3OfVfgfffh!ty4wQ3QO3S3TQ2kQ3RfO!tg3!~6GoQ2yfnfm!~60lf0fm!~6=ifj!~6&nfiQ2}fh!~64o!~6'n!~6>k!~6P!v{6QQ2nfX!u300Q3S!s9%!vm;Xfifhfj!vm,!v_+Q!v_,!t:5RQ2nfYfn!#Y'/3S!s9%!t:/!#XF'3OfYfjfifk!x%334Q!yl&Q3RfR!#WR&!wvGsQ2yfrfq!wv0pf0fq!wv=mfn!wv&rfmQ2}fl!wv4s!wv'r!wv>o!wvO!u,1TQ2nf[fp!#WG/3S!s9%!v907!v\,\fmflfn!v\4:!v\/U!#Ui&!sG-<!sj,]fnfmfo!sj4>!sj/V!#T/$!wFGwQ2yfvfu!wF0tf0fu!wF=qfr!wF&vfqQ2}fp!wF4w!wF'v!wF>s!#;NW7!#MO-3Of_fpfofq!v04@!v0/Y!#RS$!sE-A!sE/Zf9O!#>uG{Q2yfzfy!vM0xf0fy!vM=ufv!vM&zfuQ2}ft!vM4{!vM'z!vM>w!#PvZvO2!uc/]f<O3g013OS3U!sL&^Q1HO2S3V!s6$CQ1=f0fz!#yA&S3WQ!sQ+|!sQ$Q3WftQ3VfAQ1Hg013mS3X!s`$6Q15O1S3YQ1HQ1HO3S3Zg014GS3[Q1CQ3Y!#q303!#k2+3\!sW&]Q!sR67O1S3^!sP&_!sP&`!sP78O1S3a!sP&b!sP$Q!tK9!sz$cO1S3d!sU&e!sU<2Q!sP%fO1S3!#nS%3h!t+>3c!#=n$i!sR&j!sR<aO1S3k!sM&l!u#?NO1S3mO1S3n!sU&o!u#>!#tY%3p!sR&q!sR82!to'r!sq?UO1S3sO1S3t!sU&u!tw?U!xE-v!s~>2f!sO-w!sx>!sO0x!sO$g014aS3y!{l%S3z!s/%!s$3Q2F!ss$!{H${!s]$5>S3|!s;%Q2lO3eS3}O2O6Q!#Wg$H!|R%HQ3XQ3Z!t^-J!to+!zb%3`Q!tD%S3~O2Q3{O3Q!t#+3RO3eS40!t#%!}G'=!uL-3!uG$!#zU&!#G~&dO3O2fyO3!}',_!#bL%!}S+!~u,z!~u&!}c'fWQ1Df>!sW$f1Q1Jg015US41!u:'HQ1J!w'0J!s7$S42!s:,3\!sK23_!s73v!s73w!s73x!s7&y!wQ,S43O2Q3XQ42Q43!w_'JO2O3!vX,J!vX%!vU1>Q2]O!#eF,y!um+Q3Ug015oS44Q1lQ44Q1Y!s%$ZQ1[Q1ff{Q3aO2S45O2Q1]Q45!$Cf%S46!sN'`Q45g016NS47Q1lO1S48O2S49!sQ$S4:!sz5!#In'3f!#I7%4;O2S4<!t4&<!t4+=!t4-<Q47f0O1O2S4>!$Er$3[Q1ZQ49Q!sa%ZQ4>Q45!{#/i2:1n!xL$:!#OB_C!#N]+!$<Y7!s=<!#O3>3GQ2:g016nS4?Q1BQ2<!#OG%!w<%@O3S4!$8P'4B!stA4AQ2?g017Q!#P7,IO2Q1<O3S4C!sn+DO7S4E!u$Wg0184S4F!t=&!to%GQ2:Q!t,-H!vAtQ!v<24;O2O3S4I!tB+J!v9BIQ2?!tr/KO7S4L!t`X!ut&I!ut&M!ut2Ng018WS4O!t$V!ub%!uL'!sSB!tG%!y4'!s$-!#U[A!vh$K!}K31!z1&PO2S4Q!}<$P!}w&RO2S4S!}?-P!sR&T!sG&U!ss5!~-%VO2S4W!ss$V!sR&XO2S4Y!ss-V!ss&Z!sG&[!~3'TQ4V!~3&ZQ4P!~3/!#WI-f0f|fn!#WF0!t^3z!t2&\!#3f%\!$Q\'!tU+\Q!#4d$]!$RS+!sg0!uG%^!sg&^!sg5^!sg&_!#4H/]Q!sZ%ZQ4_Q4\!u;/eg019;S4`Q1@g019[S4aQ1lQ1Df~Q3uO2S4bO2S4cO2g01:cS4dQ1lQ4bO2O6g01<FS4e!uB$lQ2P!~K$r!tU$cO4!#;F$!#7{:|!v,&f!uD&f!#6m'g!uG-f!uG&h!w_&i!sm51^O2S4j!sm&j!sm+k!sm-j!#7\,l!v:0hQ!sa%ZQ4lQ4f!xO1!#7W~!#7W$!#5X<!#4p~!#4p%1^!#4p$m!#3>'n!~MBm!#4p1oO7S4p!#4p^m!#4p%q!#4p1rQ!#4k]m!#4kHq!#4kc!#4@$!#4&6!zT%sO2S4t!zW$s!{$&!|b$v!zZ-s!{o&w!sG&x!#4&,s!zY&w!#4&@}foO2S4y!#4,2!#AV$!#A37!tm$z!|C&z!#3P4z!}/&{!#@r2z!ta&{!#@r1eQ4`Q1@Q!#3F&p+01@Q3rO2S4|O2S4}O2Q!#3D%|O2O6Q4eQ45!#3?0zQ4}!#3?B}!vN&~!u3&~!~P'50!u6-~!u6%51!vt%5!#6L3}!#L-&UO1O1S53O2S54!sz%54!sz+5!sz,54!#3L+56!v6/51Q!sa%ZQ56Q4~O!#3L~!#3L~!#3LV53O2O3S57!}r'58!slA57!#3L059O7S5:!#3L]57!#3L$5;!#3L05<!#3L]!uG+!uDB;!#3L}!zT%=O2S5>!zW$!$iQ$S5?O2S5@!zZ-=!{|%5A!sG&B!#3L+5=!zY&A!#3L@~fpO2S5C!#3L3g!s+$!#<i5!tm%D!|C&D!#3L35D!}<&E!#<b1!sZ%ZQ5E!#<b1!#3L6AQ3qO2S5FO2S5G!#3L'5F!#3L'f!#3L/5DQ5G!#3LB~!vN&H!u3&H!~P+I!u6-H!u6&J!vt&!#F03~!#\H&s!#3L$LO2S5M!sz&M!sz+N!sz-M!#3L,O!#3L/JQ!sa%ZQ5OQ5HO!#3L~!#3L~!#3LWL!#3L$P!}r+Q!}-BP!#3L1RO7S5S!#3L^P!#3L%T!#3L1U!#3L^P!#3LHT!#3L~!zT$VO2S5W!zW$!#Lv%5XO2S5!#Lv,5!#Lv%5!#Lv%5!#Lv,5!#Lv%5!#Lv@p+01@f!}f$\!#3O2!#=7$!#<y6!tp%]!|F&]!#3O4]!}?&^!#<e2]!td&^!#<e1!#3O6BQ3oO2S5!uQ$`!#3O+_!#3O'~!#3O0]Q5`!#3OA!#@u%!vT$a!u6&a!~V+b!u9-a!u9&c!vz&d!sp81FQ1bO1S5eO2S5!#M3%5!#M3'5!#M3,5f!#3P,h!v70cQ!sa%ZQ5hQ5aO!#3P~!#3P~!#3PWe!#3P$i!}v+j!}2Bi!#3P1kO7S5l!#3P^i!#3P%m!#3P1n!#3P^i!#3PHm!#3P~!zT$!|S$p!zW$o!{3&!~O$r!zZ-o!{z&!#Le%5t!#3P,o!zY&s!#3PCAfrO2S5u!#3P3I!s+$!#<}5!tp%v!|F&v!|F+w!tj-v!}@&x!tj&y!#<o,v!tj&x!#<o1!#3V6CQ3lO2S5zO2S5{!#3V+z!#3V&5H!#3V0vQ5{!#3VEA!vZ&|!u<&|!u<+}!u<-|!u<&!#Ln$S60!sp81FQ1:O1S61O2S62!sx%62!sx'63!sx,62!#3V+64!#3V/~Q!sa%ZQ64Q5|O!#3V~!#3V~!#3VV61O2O3S65!}|'66!slA65!#3V067O7S68!#3V]65!#3V$69!#3V06:!#3V]!uG+!uDB9!#3V}!zT%;O2S6<!zW$;!{3&=O2S6>!zZ-;!{z%6?!sG&@!#3V+6;!zY&?!#3VCBfsO2S6A!#3V3b!s+$!#=%8!ts%B!|I&B!|I+C!tm-B!}C%6!#Lr$S6E!#<x+!s`%ZQ6D!#<x1!#3Y6DQ3jO2S6FO2S6!#LZ+6!#LZ'5a!#3Y/6BQ6G!#3YE!#r'%6!#L]%6!#L]'6!#L],6!#L]%6!#L]%6K!sp9tO2S6L!sp&L!sp+M!sp-L!#3Q,N!#3Q-6JQ!sa%ZQ6NQ6!#LS~!#LS~!#LSX3t!#3Q$O!}w+P!}3BO!#3Q1QO7S6R!#3Q^O!#3Q%S!#3Q1T!#3Q^O!#3QHS!#3Q}!zT%UO2S6V!zW$U!{'&WO2S6X!zZ-U!{r&Y!sG&Z!#3Q,U!zY&Y!#3QCCf!t?$[!#3Q3}Q1YQ!#<|9!ts%!#r`%6!#r`&S6]!tm-!#rc%6!#LY$S6_!#<s,\!tm&^!#<s1!#3Q6EQ3hO2S6`O2S6a!#3Q+`!#3Q'|!#3Q0\Q6a!#3QEC!v]&b!u<&b!u<&!u9-b!u9&!#LY$!sj81FQ19O1S6dO2S6e!sr&e!v0+f!su-e!#3S,g!#3S/cQ!sa%ZQ6gQ6bO!#3S~!#3S~!#3SV6d!#3S$h!}y+i!}5Bh!#3S1jO7S6k!#3S^h!#3S%l!#3S1m!#3S^h!#3SHl!#?~~!zT$nO2S6o!zW$n!}C&pO2S6q!zZ-n!{t&r!sG&s!#3S,n!zY&r!#3SCDfuO2S6t!#3S2!#=4$!#<v9!ts%u!|I&u!|I+!#sc,6u!}@&!#sc%6x!#<u,u!tm&w!#<u1!#3S6FQ3eO2S6yO2S6z!#3S+y!#3S&6!#LY06uQ6zO4O3Q1wQ2N!s<%O2S6{O1S6|Q1qQ!s1%}Q1vQ6{!s`,!uT%D!uT$!tQ0H!tQ$O2O4f0O3Q!s`;EQ3t!s`2IQ3h!s`FF!#Cp%~!sc0J!#Bp$70O2S71!siBG!#Q6$7!tN1KQ3l!wa$73!sfBHQ5L!u32L!#]K$74O2S75O4S76!si@IQ53!si2M!#j_$77O2O4S78!sf@JQ1^!sf2NQ3r!v^%S79!sc@KQ4;!sc2OQ3u!sc':!sc'3U!%Ee'g01=eS7;!sR%!$=u&!up&aO2S7<O2S7=!s{0PQ3bO2S7>O2O3S7?Q7=Q1lO4!s|$CQ1sf0Q1uQ1r!s\0Q!s\&@!t^$3i2;1o!~r$;g01?:S7AQ1e!tV%7=Q7>!tu$BQ7<!uZ$ZQ1`f0!tb$!|[$i2<1z!se$<S7B!#9_$p-0Q!#9bX!#7&7g01@XS7C!sB7f3O6S7DQ2BO7S7E!#:I'4!$doCi2=4__p!%LR$=!u%'Yf1Q2JO2S7FQ4U!#4Q-!s+$=f0!uy$c!y#$O2!s,$p+01@O3S7G!#4g-g01A<S7HQ1<Q7=O2S7Ig01AfS7J!vj$!vGvQ2>Q7DO7S7K!v#,B!v#C!uw2Q2If1O2S7LQ4Q!uw9]!{u%2@!uw1!#7]0!uV`!x8/D!u7P7FQ4R!u,5Q!wc1O3O6!#8k%7I!{3,eO5!}E+C;S7MQ7?f0O2!|g'g01D^S7NQ1ef0Q7?!x7$lg01FCS7OQ6{Q4e!s:%O2S7P!~v3L!~v5P!$8m$7QO2O4f1f@Q!sn%!sc7!#4@3P!$,/$7R!sc$2f?!sc>!#5e3P!#5e%S!sc$3f>!sc?L!sc5oO2S7T!sc$4f=!sc?e!sc5!v>$U!sc$5f<!sc>61!sc5jO2S7V!sc$6f;!sc>!#;I3P!#J'$7W!sc$7f:!tH?d!sc5eO2S7XO2S7YO4f8f9g01FdS7Z!sk%O2O6!s$5i2>4PLL7!z8$>i2?4PLL!zF%?i2@4PLL5!s4$@i2A4PLL4!s4$Ai2B4PLL!{Q%Bi2C4PLL!{e%Ci2D4PLL1!s4$Di2E4PLL0!s4$Ei2F3PLL!s3$Fi2G3P!t<&Gi2H3P!t;&Hi2I3P!t:&Ii2J3P!t9&Ji2K3P!t8&Ki2L3P!t7&Li2M3P!t6&Mi2N2P!t5%N!#9e$!|J%Q1yf}fzf~O!$jQ&4\O2S7[!#::%!#://f~Q3!#Kw&3e!sm/fgQ!sY<!$V9$3a!$V4+3a!%RG$7!$Bv&!$AlA6dO2S7!#vi%7!#vi&S7^!#Dd+7!#vl%7!$D5$S7`!sm54;O2S7!#uH%7!#uH'7!#uH,7a!#Nv+7c!#Nv-7_Q!sa%ZQ7cQ7]!#ER+!#Nv~!#Nv+!#Lc<6m!#O8;!$N#;4N!#L\W!#L/%!$M?N!#M1'!#L\V!#K}$6sQ1YQ!$L'$!$Km'6r!$Km-6n!wV1!#9H+Q!$>a4!y+/{!ys&d!y+&d!#Up37d!yp&e!#Up'!$Xl2!sE$f!yD0e!$Xh'7fQ7d!tl/!$>t9uO2S7gO2S7h!#Kr'7g!#Kr&7!s6$!#5N'4<Q7h!$>tD!uR%i!uR&i!{X+j!uU-i!u6&k!|G&l!sm51^O2S7m!sm&m!sm+n!sm-m!|G-o!v%0kQ!sa%ZQ7oQ7iO!|G~!|Gl!$IV;!$HsY!|G&!$HsN!|Gmv!s+$x!|G-!$H2+!|G>!$;\4!#6o$!#6Y$!$Pz2!yZ$p!#601!$Pv&7p!#601!$;:9rO2S7qO2S7r!{j,q!{j+]!{j1jQ7r!$;:D!{j%s!z{&s!z{+t!z{-s!u6&!#W7$S7v!sm553O2S7w!sm&w!sm+x!sm-w!{j-y!v%0uQ!sa%ZQ7yQ7sO!{j~!{jk!$Et<!$E9Y!{j%!$E9O!{jl!$Df$!$DP'6r!$DP-!{j?!$7w3!#6:$!#5|$!$M@2!yZ$z!#5S1!$M<&7z!#5S1!$7U9!{e${O2S7|!{j,{!{j+i!{j054Q7|!$7UG!{m%}!z~&}!z~+~!z~-}!u9%80!{m%81!sp85LO2S8!$&u%8!$&u'8!$&u,8!$&u,8!$&u/80Q!sa%ZQ84Q7}O!{p~!{pl!$B@;!$A]Y!{p&!$A]N!{pm!x@$5!#A},!$@t,!{p?!$4?3!#6@$!#6&$!$Id2!y]$5!#5Y1!$I`&85!#5Y1!$3o9oO2S86O2S87!{p+86!{p+s!{p1MQ87!$3oG!{p$88!z~&8!z~+9!z~-8!u9&:!{p&;!sp85eO2S8!$v;%8!$v;'8!#DM,8!$v;,8!$v;/8:Q!sa%ZQ8>Q88O!{p~!{pl!$>`;!$=}Y!{p&!$=}N!{pmr!s+$t!{p-!$=<+!{p>!$0Y4!#6C$!#6,$!$F+2!y]$!$1x%8@!#5\+!$F'&8?!#5\1!$019lO2S8AO2S8B!{s,A!{s+}!{s1fQ8B!{s7!#pw$6x!{56!$8D$S8C!{5&C!{5+D!{5-C!{5-!$X0/6wQ!sa%ZQ8EQ6u!{5~!{5l!$:?<!$9\Y!{5%!$9\O!{5l!$91$!$8s'6r!$8s-!{5?!$+=3!#5`$!#5J$!$Ac2!{5$F!{5&G!#4y+!$Ab&8F!#4y1!$'m9jO2S8HO2S8I!{5,H!{5'88!{5062Q8I!{58!$&Q1!tl$!$7p$!{H6C!$-J$8K!{H&K!{H+L!{H-K!{H-M!#7W/JQ!sa%ZQ8MQ6e!{H~!{Hm!$66;!$5SY!{H&!$5SN!{HmX!s+$Z!{H-!$4j+!{H?!$$24!#5],!$=Z2!yZ$!$=V$S8O!#54+!$=Y&8N!#541!$#b9hO2S8PO2S8Q!{H,P!$#b'u!{H1LQ8Q!{H$6|!#zH;D!#jB4H!#~eHE!#ka4I!}:$!$#GE!#@s$R!sc0J!#:-%SO2S8T!$#GDLO2S8U!si0K!#Cf%VO2S8W!$#JD!#ox2L!#M@$8XO2O4S8Y!$#GA!#qE3M!#Vl$8Z!sf%[!$#GA!#rj3N!#~b+8\!#~b5Q7;Q!#~`$N!#~`/KQ3aO2O!$#W3!#jv$3S8]!sU2!#F,$^O2S8_!s[3!wa$`!s^%aQ8_!$#797YO!%Aa&;Q7AQ1eQ8]Q8_Q8`!#~n%8^Q!#~Nc!#xU,6m!#xUR6s!#}U@M!#z\$Mf~O3S8b!~/0!#}M$8!}g$cQ7JQ8^!uAc!#}%+6i!uAQLQ6o!#|w=M!#|w'!uA$!#4G0!wElj!wETp!#|t5!w,1!#|t,8c!#|t5Q7MQ8af0O2!zG+!#|j&8a!wY$lQ!#|e'!s5$O2S8dQ7:f1!#zn'8d!}13K!}q5O!$1R'f2!#zk'!s`7!#3;3OQ3q!s`&3!#zh'!s`8L!s`5o!s`&4!#ze'!s`8e!s`5l!s`&5!#zb'!s`7!#7I3O!#7I+6f9!s`>!#8e3O!#8e%S8eO4f7f8Q!#{<$8d!#{<6!xN$?!s+$@!s+$!#LO$B!s+$!#g'$D!s+$E!s+$F!s+$H!s+$I!s+$J!s+$K!s+$!#yZ$M!s+$!#y`3~f{p!$,U$!#5;%7dO2S8f!#y06!sO$!$;F&!#yf3hQ!s\?!#yi%d!#yi,d!#yi$8g!sv'!#pH@!#DX$h!#DX%h!#DX'i!#DX,h!#>k%!%<-$S8k!sm54;O2S8l!sm&l!sm+m!sm-l!#EG,n!#EG/jQ!sa%ZQ8nQ8!#>#$!s$&!#EG~!#EG'!#Dk>!s@:!#yitS!#yiTO!#EG^!#E;&!#yi5Y!#yi/U!wV1!#pH?!y+/|!ys&o!y+&!#v+$O!#yi,8o!yp&p!#L9'!$$32!sE$q!yD0p!$$/'8qQ8o!tl/!#p}9uO2S8rO2S8s!#Ey+r!#NC'oQ!#Ey-7aQ8s!%,9E!uR$t!uR&t!{X+u!uU-t!u6&!$ni$S8w!sm51^O2S8x!sm&x!sm+y!sm-x!|G-!#k</8vQ!sa%ZQ8zQ8tO!|G~!|Gl!#yisS!#yiT!|Gl!#yi1Y!#yi/!|G>!#p}3!#6o$!#6Y$!$#V2!yZ${!#601!$#R&8{!#601!#p}9!{e$|O2S8!%BK+8!%BK'8h!{j1mQ8}!%%TH!{m$!%BN%8!%BN'9!%BN,8!%BN%9!%BN%9!#WZ6@!#yo$93!sp%93!sp+4!sp,93!{p,9!#k</91Q!sa%ZQ95Q8!%BD~!%BD7!{pW!#yotS!#yoT!{pk!#yo2Y!#yo/!{p>!#p}3!#6@$!#6&$!$#\2!y]$6!#5Y1!$#X&96!#5Y1!#p}9qO2S97O2S98!{p+97!{p+t!{p1wQ98!#_y7]!s+$_!{26A!#U_$99!{2&9!{2+:!{2-9!{2-;!uI/6^Q!sa%ZQ9;Q6\!{2~!{2m!#y1sS!#y1T!{2l!#y11Y!#y1/!{2=!#p?4!#5]$!#5G$!#~v2!{2$!#vJ$S9=!#4v+!#~u&9<!#4v1!#p?9oO2S9>O2S9?!{5,>!{5+!%:U082Q9?!{58M!tr$O!{56!%65$S9@!{5&@!{5+A!{5-@!{5-B!}X0NQ!sa%ZQ9BQ6L!{5~!{5m!#xNsS!#xNT!{5l!#xN1Y!#xN/!{5>!#p?3!#5J-!#~;2!{5$!#vJ$S9D!#4y+!#~:&9C!#4y1!#p?9lO2S9EO2S9F!{5,E!#gu'!%gt08<Q9F!{57!#oP2!tl$G!zU%!{H5C!#xa$9!%%x%9!%%x'9!%%x,9H!{H-J!#?c/GQ!sa%ZQ9!#pJ$!{H~!{Hj!#xatS!#xaT!{Hk!#xa2Y!#xa/!{H>!#p?4!#5],!#~N2!yZ$!#vJ$S9L!#54+!#~M&9K!#541!#p?9jO2S9MO2S9N!{H,M!{H+L!{H1CQ9N!#p?D!#_:3H!#o]HE!#`V4I!#`V+!#p?ALO2S9O!sc0J!#:-%PO2S9Q!#p?D!#c?2K!#c?%S9RO4S9S!#p<A!#da3L!#LW$9TO2O4S9U!#p<A!#oT3M!#V'$9V!sf%W!#oW;!#oZ%M!#o'/J!#oZ6N!#oZ'!sR26d!sR7!#a>$3S9X!t%3tO2S9YO2S9Z!s[3hO2S9[!s^%\Q9Z!#p-98e!#p-39XQ9ZQ9[!#p-%9Y!#p-pT!#kgSZ!#p-@L!#mk$Lf}O3S9]!}v0!#p-$9ZO2S9^Q7JQ9Y!#p-mP!#p-SV!#p-=L!#p-'!uA$!#460!wElQ!wETW!#p-5!w,1!#p-,9^!#p-99\f0O2!zG+!#p-&9\!wY$!#p-,!s5$O2S9_Q8\f1!#nj'9_Q79f2!#n@'9_!}s3J!#3C4N!#o\-:!s`?L!s`5!#o\+9!s`?e!s`5!#o\+8!s`>!#7H3N!#7H%S9`O4f6f7!#nz%9_!#nz4!w@$!#nrL!#nlPp+01@f|p+01A!#4S'8oO2S9a!#n9:A!$&n&!#no3iQ!s\?!#no%!';Q,3!';Q$S9!$jO'!$WMA1O2S9c!#C0%c!#C0'd!#C0,c!#=C%!$bh$S9f!sm54;O2S9g!sm&g!sm+h!sm-g!#Cw,i!#Cw/eQ!sa%ZQ9iQ9!&?R$!s$&!#Cw~!#Cw'!#CC>!s@:!#not9!#noT5!#Cw^!#Ck&!#no5?!#no/;!wV1!#eN?!y+/}!ys&!&2N%9!&2N&!y%-!$`O%9k!#Ji'!#u92!sE$!&2f/9k!#u5'9lQ9j!tl/!#f'9uO2S9mO2S9n!#DQ+m!#DQ&9jQ!#DQ/lQ9n!#U&7C!s+$EQ!#L`4@!#n7$9!#qR%9!#qR&S9p!ud-o!{g-!#q:/6DQ!sa%ZQ9qQ6BO!{g~!{gl!#n7s9!#n7T!{gl!#n71?!#n7/!{g>!#eE3!#67$!#5y$!#s|2!{2$r!#5P1!#sx&9r!#5P1!#eE9rO2S9sO2S9t!{2,s!{2+c!{21xQ9t!{283!to$G!{26A!#mQ%!%@|%9!%@|'9!%@|,9u!{2-w!uI/8FQ!sa%ZQ9wQ62!{2~!{2l!#mQt9!#mQT!{2k!#mQ2?!#mQ/!{2=!#eE4!#5G-!#s>2!{2$x!#4s2!#s:&x!#4s1!#eB9qO2S9yO2S9!%Ff+9!%Ff+B!{2093Q9z!#]37D!to$L!{26!&${$S9{!{2&{!{2+|!uE-{!{2-}!}U0KQ!sa%ZQ9}Q8C!{2~!{2m!#mQs9!#mQT!{2l!#mQ1?!#mQ/!{2>!#eB4!#5G,!#s>2!{2$!%r:%:0!#4v,!#s=&~!#4v1!#eB9oO2S:1O2S:2!{5+:1!{5+2!{519Q:2!{57!#dS28O2S:3!#AW'!{H2C!#md$:!&AE%:!&AE':!$s',:!&AE,:!#x>/:3Q!sa%ZQ:6Q9H!{H~!{Hm!#mds9!#mdT!{Hl!#md1?!#md/!{H>!#eB3!#5]-!#sQ2!yZ$7!{H&8!#54,!#sP%:7!#541!#eB9lO2S:9O2S::!{H,9!#us'C!{H1@Q::!#eBD!#UZ3H!#d`HE!#Vv4I!#Vv+!#eBA3O2S:;!sc0J!#:-$:<O2S:=!#eBC!#dZ3K!%Ti+:>!#e?A!#dW3L!#Kk$:?!sf%@!#dW>!#dZ%L!#cW/I!#dZ6M!%T4$:A!#d]3I!#d]6M!$U0$:B!sU63t!sU7hO2S:CO2O3S:D!t/31O2S:EO2S:F!s^3jO2S:G!s^%HQ:F!#e799`!#e73:DQ:FQ:G!#e7%:E!#e7p:!#`pS@!#e7@K!#bt$Kf|O3S:I!}k0!#e7$:FO2S:JQ7JQ:E!#e7m6!#e7S<!#e7=K!#e7'!uA$!#4'0!wEl7!wET=!#e75!w,1!#e7,:J!#e79:Hf0O2!zG+!#e7&:H!wY$!#e7,!s5$O2S:KQ9Wf1!#dE':KQ8[f2!#cs':KQ78f3!#cI':K!#p<4!#4m3M!#?%%L!#dh%7!sc?e!sc5!tg$MO2S:NO4f5f6!#d1%:K!#d12!v8$!#d%F!#c{NAf}p+01B!#3B'9!~E$O!#cE:B!#vR&!#c{3jQ!s\?!#c{%i!#c{,i!#c{$:!%lj&!#B33!${e$8@!#Ax5@!#cC$:Q!#Ax%Q!#Ax'R!#Ax,Q!#Ax,S!#RN/?Q!sa%ZQ:SQ5!&he~!&he7!#AD?!#Z@:!#cCr!&@X%!#cCN!#BM'!#AxV!#Al'!#cC45s!#cC-5!$QF/!#ZZA!&?`$5yQ1YQ!#i028O2S:T!xg/5x!#i+':TQ5v!t7/!#ZZ9uO2S:UO2S:V!#Au+U!#Au&5vQ!#Au/gQ:V!#RN7=!to$D!{26A!#bf$:W!{2&W!{2+!&&t,:W!{2-Y!#RN/CQ!sa%ZQ:YQ8<!{2~!{2m!#bfr!{2&!#bfN!{2m!#bf05s!#bf-!{2>!&;m5!#5G,!#hS2!{2$Z!#4s1!#hO&:Z!#4s1!#ZZ9rO2S:[O2S:\!{2,[!{2+!&`v09oQ:\!#RK7AQ1YQ:8!{26!&h}$S:!%^~%:!%^~':!%^~,:]!{2-!&|9/:7Q!sa%ZQ:_Q9@!{2~!{2l!#bfs!{2%!#bfO!{2l!#bf15s!#bf-!{2?!%274!#5G,!#hS2!{2$`!#R8%a!#4v+!#hR&:`!#4v1!#ZZ9qO2S:bO2S:c!{5,b!#R8'<!{51uQ:!'%l7!#Yk2!tl$d!#ZZ=LO2S:!&6Q%:!&6Q':!%2~,:!&6Q,:!&6Q/:dQ!sa%ZQ:gQ:4!{H~!{Hm!#b|r!{H&!#b|N!{Hm!#b|05s!#b|-!{H?!#ZZ3!#5]-!#hi2!yZ$!'/{%:i!#54+!#hh&:h!#541!#ZZ9oO2S:jO2S:k!{H,j!#s?'@!{H1{Q:k!#ZZEL!#ZZ4!#YxFE!$344I!$34+!#ZZ@!#Yo3J!#:'%l!#Y2$m!#ZWA!#Yr3K!%/y+:n!#YoA!#Yr%K!#X:/H!#Yr6L!#Yr%o!#YC3H!#Yr6L!#Yr%p!sU6!#Yr5L!#Yr%q!t+71!sU7!xh$r!#Yi$s!sX2!#gi$tO2S:u!s^3lO2S:v!s^%wQ:u!#ZI9:N!#ZI4sQ:uQ:v!#ZI&t!#ZIo5n!#V&R5t!#ZI@J!#X-$Jf{O3S:x!}Z0!#ZI%uO2S:yQ7JQ:t!#ZIl5!%/^QLQ5p!#ZI=J!#ZI'!uA$!#3r0!wElk!wETq!#ZI6!w,0!#ZI-y!#ZI:w!#ZI$u!#ZI1w!wY$!#ZI-t!#ZI%zQ:@f1!#Z%+zQ9Uf2!#YT+zQ8Yf3f6!s6,76f4f5!#Y4&z!#Y40!ty$!#Y+@!#X~HBf~p+01C!}w+5vO2S:{!#XH-5{!#Xl4kQ!sJ1!#Ps0!#Xl%k!#Xl,k!#Xl%!&Q>&!#HT4:Q1YQ:!&Rg8!#Xl$!%eX%:!%eX':!%eX,:}!#@2+;0!#P`/~Q!sa%ZQ;0Q99!#:F-!#@2~!#@2'!#?V>!#Xl~!#Xl/T!#XlTP!#@2^!#?~&!#Xl5Z!#Xl/V!wV1!#P`?!$jO$9=!yA$!#^Y18O2S;1!xg0<!#^U';!$jc$!s$,!#P`9uO2S;2O2S;3!#@/';2!#HQ'!#|,0:QQ;3!#P`7|!to$i!{26!'G,$S;!#{r%;!#{r';!#I,,;!#{r,;!#{r0hQ!sa%ZQ;6Q9{!{2~!{2m!#XlsT!#XlT!{2l!#Xl1Z!#Xl/!{2>!#P`3!#5G-!#^Y2!{2$7!#4s2!#^U%;7!#4s1!#P]9rO2S;!sp$9!{2,8!#H;'9!{21WQ;9!#P]7!#On1!sw$:!#P]=3O2S;;!{E&;!{E+<!{E-;!{E-=!u\/;:Q!sa%ZQ;=Q:e!{E~!{El!#Y#tT!#Y#T!{Ek!#Y#2Z!#Y#/!{E>!#P]4!#5Z,!#^l2!yZ$!%r0$S;?!#51+!#^k&;>!#511!#P]9qO2S;@O2S;A!{H,@!{H+{!{H1]Q;A!#P]E3!#P]4!#O{FE!#O{4I!%N'+!#P]@!#Ou3J!#:$%BO2O4S;C!#OxD!#O{%J!#Ml/G!#O{6K!$hK8G!#Ox6K!$hK'!s~3t!sR7h!s~91!sR7j!sR072O2Q73O3S;!$'J&8UO2S;EQ8WO3S;FQ;E!#O]975!#O]3;DQ;EQ8V!#O]%8U!#O]pU!#K>S[!#O]@I!#MB$IfzO3S;G!|Z0!#O]$;EO2S;HQ7JQ8U!#O]mQ!#O]SW!#O]=I!#O]'!uA$!~r1!wElR!wETX!#O]5!w,1!#O],;H!#O]9;Ff0O2!zG+!#O]&;F!wY$!%ZA-U!#O]$;IQ:nf1!#O=';IQ:>f2f5!s6,9Sf3f4!#OM%;I!#OM-!tg$!#OE:!#O?BCp+01@p+01D!$f?+2O2S;J!#Nv-9?!#OB4lQ!sJ1!#GI0!#OB%n!#OB,n!#OB$;!%$t&!#?&4^Q1YQ;?!#>o5!'u/$S;!'+N%;!'+N';!%mr,;!'+N,;!'+N/;>Q!sa%ZQ;NQ:!&P%~!&P%7!#>;?!#OB~!#OB/;!#OBT7!#>o^!#>c&!#OB5A!#OB/=!wV1!#G6@v!yA$a!s+$!#U/18O2S;!'Wd/:`!#U'+OQ9!%s\CE!#<@%PO2S;!%s\+;!%s\'9!%s\0:}Q;Q!#G66!#FG2!ti$R!#G6<!#OU$S!{E&S!{E+T!sm-S!{E-U!{E0RQ!sa%ZQ;UQ;;!{E~!{Em!#OUs;!#OUT!{El!#OU1A!#OU/!{E>!#G63!#5Z-!#UB2!yZ$!'Xt%;W!#51,!#UA&V!#511!#G69rO2S;XO2S;Y!{H,X!{H':!&O&0;4Q;Y!#G6D!#FT3H!#FTHE!#FT4I!#oK'!#FNG!#FQ%I!#D}/F!#FQ6J!#oN$;Z!#ET3F!#FT6J!#oN$;[!sU6!#FW5J!#oN$;\!sU-6~O2Q71!#<I+RO2Q8T!$>u+OO2Q9QO3S;!%z3&:;O2S;^Q:=O3S;_Q;^!$JP:R!#FN4]Q;^Q:<!#o,&;!#FNp<!#B/SB!#FN@H!#D3$HfyO3S;`!{r0!#FN%^O2S;aQ7JQ:;!#FNm8!#FNS>!#FN=H!#FN'!uA$!~21!wEl9!wET?!#FN6!w,0!#FN-a!#FN:_!#FN$^!#FN1_!wY$!#o,-;!#FN%bQ;Cf1f4!#F>&bQ:mf2f3!#F>&b!#F>+!tU$!#F64!#F0<!|z$Ap+01E!|U,uO2S;c!#Ed-:c!#F04mQ!sJ1!#>70!#F0%p!#F0,p!#F0%!&gC&3!#48C!#4;%E!~^'H!#3'1F!#S\26uO2Q6z!s6,LO2Q8Q!#38+CO2Q9N!ua,@O2Q::!s6,{O2Q:k!s6+:]O2Q;AO3S;e!s9&;4O2S;fQ;YO3S;gQ;f!#3X9!tw/G!#7e%S;h!#3m4eQ;fQ;X!#3m%;4!#3mo4r!{NS4x!#3m@D!}R%DfuO3S;i!}U0!#3m%fO2S;jQ7JQ;4!#3ml4!#~7QLQ4t!#3m=D!#3m'!uA$!u>0!wEmo!wETu!#3m6!w,0!#3m-j!#3m7;Q;g!zn'L!|C5!~?$kO2S;lO3!{$'g01GE!zO$lQ;gQ;L!x'$l!#HY3!#Gj18O2S;m!#HY<!#Px$n!#HY%!%~n$O!%1A,;n!#HV,!&pW/;mQ!s^%ZQ;oQ;S!#Bj-!#HV~!#HV&!#Gz?!#Pu~!#Pu-!+9w%!+H9Om!#HV]!#HJ'!#Pu44w!+Fg/!&lC1!#HV?!#HJ$;W!s+$!#Vb1!yW$!&pW/;V!#V^+pQ;!$@-/!#HS&;l!#H;+kO2O6O7!+VH%!#;#0Ep+01B!{^$!{Q,!#7H%;Y!#:t4n!sJ2!|H1!+_2,!,UX&!$\0%;!#h}$2O3!#7}%!#:n=F!#:<&b!}Q2G!#:n3e!sH5!#gB08K!sH5!#g809H!sH5!#g-0:4!sH5l!sH1!tV6o!sH0;;!sH5q!sH1SO2Q;h!s6,nO2S;r!sU,uO2S;s!#;M&n!#;MpN!#7-S!#gdAE!#92$EfvO3S;!{X1!#;M%rO2S;uQ7JQ;n!#;MmJ!#;MS!#gd>E!#;M'!uA$!}p1!wElK!wET!#gd7!w,0!#;M-u!#;M1!~f4Fp!#ev&GO3Q;r!~B5;!#5#$!~n2o!sR8!zr'!#Fd%t!#Fd,t!~n&!$`e&3g01HnfHfp!tU+Ep!$-v$O!s:%Bp!#HR&CO4!t%&HQ7\O2!s3+8g!s3-9b!s3-:P!s3/|!s3-;K!s3/d!s3/q!s3/vO2f:f~f9f@f<fuf8f7f6f5f4f3f2f1f0ON!,+Z=IQ3Nfq!v+$!,$`-!ub$!s>+O!+v4-!,fh'1JRS;wQ3O!sN%C!v&+DO4Q3P!#3C&!s_+!,h}%p!}3%!sA/1Df0!vO/I!s3$!sH4!vd-I!s3$!sH4!vy-I!s3$!sH4!w6-I!s3$!sH5|!sH/|!sH6!w`-I!s3$!sH5d!sH/d!sH7q!sH/q!sH7v!sH/v!sH$2kg01K0S;xfIf!,^t3!s$,!}D$!,2C@JQ3Sfrp+01H!xg3G!s>+!x-0r!#8G&!xb$!sI$!tl$!xg$E!xb9o!xb,!,g?6!#\p$yQ;Z!sA5eO2S;zQ;[!sA5hO2S;{Q;\!sA5jO2S;|Q70!sA5lO2S;}Q8S!sA5oO2S;~Q9P!sA5qO2S<0Q:<!sA5rO2S<1Q:l!sA5uO2S<2Q;B!+}h$;xfJ!wvE!,$kEp!%c9$yp+01Kp+01!,mN-1!yB$!x2%J!,$z;p!#4u&G!,%$$!sq+FQ2}!x9%!,%11!tC$!,%4%!sT$f!,%7;p+01H!,5ybLQ3Sft!uT3!uM$I!s>+!zY>tp!#7P/G!zYDH!sA1;yQ:o!s70zQ:p!s70{Q:q!s70|Q:r!s70}Q:v!s70~Q74!s7/<0Q8X!s701Q9T!s702Q:?!yW+L!yW?!vc5MQ3Sfu!wu$!y93J!s>+!y98!vc%!sI$G!vh+H!vc8!,jx&!wa$!~>41!~>$Q:A!s>5eO2Q:B!s>5hO2Q:C!s>5jO2Q:G!s>5lO2Q:M!s>5oO2Q:L!s>5qO2Q77!s>5rO2Q8Z!s>5uO2Q9V!wJ+M!,ki2!wH/!}sHP!}s&Op+01N!w`3M!{L%N!}s@J!x'$!}s,!sq$J!}s&I!}s7P!}s-O!}sAL!,;v\OQ3Sfw!u=$!,;y-!s|$!s>+!yT08!z00x!uS+I!uX$!z096!z0,L!z044!z0%7>!s>5eO2Q7X!s>5hO2Q7W!s>5jO2Q7V!s>5lO2Q7U!s>5oO2Q7T!s>5!z0$S!s>5rO2Q7R!s>5uO2Q7Q!z0+P!,mT2!z0/!v3+=!vg0!#8l,!vE%!vg8;!vg,!,lz6!vg%@!s>5e!#?}'Q!#R'$!sH4h!sH/h!sH7j!sH/j!sH7l!sH/l!sH7o!sH/o!sH7q!sH/q!sH7r!sH/r!sH7u!sH/u!sH$!w_%Q!,og0!w]/!~gHT!~g&Sp+01R!~g3Q!~g%R!~g@Np+01O!~g,!sq$N!~g&M!~g7T!~g-S!~gAP!,C?Y!-Q%$!zL-!ty$!t@$L!tn$!zL8!,oN$!,p{'!tO$!sH63!#IV+T!#Yb$!sH4e!sH/e!sH7h!sH/h!sH7j!sH/j!sH7l!sH/l!sH7o!sH/o!sH7q!sH/q!sH7r!sH/r!sH7u!sH/!z]/T!,r`0!z]/!sh+K!w3,!,r&6!w3-U!w379!w3/U!w379!w3/U!w379!w3/U!w379!w3/U!w379!w3/U!w379!w3/U!w379!w3/U!w379!w3/U!w31U!,ty-!w1/!~hHX!~h&Wp+01V!~h3U!~h%V!~h@Rp+01S!~h,!sq$R!~h&Q!~h7X!~h-W!~hAT!,KZY!~,1!,tV6!yx-X!yx7<!yx/X!yx7<!yx/X!yx7<!yx/X!yx7<!yx/X!yx7<!yx/X!yx7<!yx/X!yx7<!yx/X!yx7<!yx/X!yx1X!,wh-O!~'7Df=!vn/Y!vn7=!vn/Y!vn7=!vn/Y!vn7=!vn/Y!vn7=!vn/Y!vn7=!vn/Y!vn7=!vn/Y!vn7=!vn/Y!vn7=!vn/Y!vn1Y!,z5+O!}fS\!}f&[p+01Z!}f3Y!}f%Z!}f@Vp+01W!}f,!sq$V!}f&U!}f7\!}f-[!}fAX!}fX?!yT/[!yT7@!yT/\!yT7@!yT/\!yT7@!yT/\!yT7@!yT/\!yT7@!yT/\!yT7@!yT/\!yT7@!yT/\!yT7@!yT/\!yT1\!,|w+O!}B9A!vJ/]!vJ7A!vJ/]!vJ7A!vJ/]!vJ7A!vJ/]!vJ7A!vJ/]!vJ7A!vJ/]!vJ7A!vJ/]!vJ7A!vJ/]!vJ1]!-#:&!|vT`!|v&_p+01^!|v3]!|v%^!|v@Zp!{3$!|v+!sq$Z!|v&Y!|v7`!|v-_!|vA\!|vXC!y0/_!y07D!y0/`!y07D!y0/`!y07D!y0/`!y07D!y0/`!y07D!y0/`!y07D!y0/`!y07D!y0/`!y01`!-%y&!|R:E!u~/a!u~7E!u~/a!u~7E!u~/a!u~7E!u~/a!u~7E!u~/a!u~7E!u~/a!u~7E!u~/a!u~1a!-+2$!|-Td!|-&cp+01b!|-3a!|-%b!|-@^p!zC$!|-+!sq$^!|-&]!|-7d!|--c!|-A`!|-XG!xd/c!xd7H!xd/d!xd7H!xd/d!xd7H!xd/d!xd7H!xd/d!xd7H!xd/d!xd7H!xd/d!xd1d!--j$!{b:I!uZ/e!uZ7I!uZ/e!uZ7I!uZ/e!uZ7I!uZ/e!uZ7I!uZ/e!uZ7I!uZ/e!uZ1efI!uZ/!{>Jh!{>&gp+01f!{>3e!{>%f!{>@bp!yS$!{>+!sq$b!{>&a!{>7h!{>-g!{>Ad!{>XK!x@/g!x@7L!x@/h!x@7L!x@/h!x@7L!x@/h!x@7L!x@/h!x@7L!x@/h!x@1hfL!x@1!s^-M!u6/i!u67M!u6/i!u67M!u6/i!u67M!u6/i!u67M!u6/i!u61ifM!u6,!zNJl!zN&kp+01j!zN3i!zN%j!zN@!yN$g!zN,!sq$f!zN&e!zN7l!zN-k!zNAh!zNXO!wt/k!wt7P!wt/l!wt7P!wt/l!wt7P!wt/l!wt7P!wt/l!wt1lfP!wt/!s\-Q!tj/m!tj7Q!tj/m!tj7Q!tj/m!tj7Q!tj/m!tj1mfQ!tj'!y^I20!y^&op+01n!y^3m!y^%n!y^@j!ws%!y^+!sq$j!y^&i!y^620!y^-o!y^Al!y^XS!wP/o!wP7T!wP-20!wP7T!wP-20!wP7T!wP-20!wP1pfT!wP,!sZ-U!tF/1!tF7U!tF/1!tF7U!tF/1!tF1qfU!tF%!xnJ4!xn%23p+022!xn221!xn$22!xn@n!w'%!xn'!sq$1n!xn&m!xn74!xn,23!xn@20!xnXW!w+/3!w+7X!w+/4!w+7X!w+/4!w+1tfX!w+'!sX-Y!sz/5!sz7Y!sz/5!sz1ufYO3!w~L8!w~&7p+026!w~3!+lL$26!w~?22!v;%!w~+!sq$2!w~%21!w~78!w~-7!w~A4!w~X[!v`/7!v`7\!v`/8!v`1xf\O3!wZ2]!sV/9!sV1yf]O3!w6J<!w6&;p+02:!w639!w6%:!w6@6!uK%!w6+!sq$6!w6&5!w67<!w6-;!w6A8!w6X_!v</;!v<1|f`O3g01LOS<3!vAG?!vA&>p+02=!vA3<!vA%=!vA@9!vd$!vA,!sq$9!vA&8!vA'S<4!vD/?!vD->!vDA;!vDJfaQ<3!ua>>!ua&=!uP$!ua-b!t4$!ua%<!ua11Dfb!#z#-!uh%8!uX&!uh'!sx$8!uh&7!uh,5!uh/>fb!uh+=!uhA:!uhBp+01fg01LiS<6!u_5=!u_&<!uN$O5S<7!ub+a!t-$p!#Dx%!sD%8!uh2a!-qo$<9!uk07!u[&!uk'!t+$7!uk&6!{p,S<:!uk,=faO2S<;!un&<!tG$!uq?9!uq6S<<O2S<=O2g01MDQ1eQ!uH,!ug&Z!ug/Q<8Q2FQ1?Q1=O1Q2D!s-$!se$NZ!s\$!x#'!vH0g01P>Q2d!-61&!/5E'5Q1!/5E&EQ10Q2fO1S<>!-1K+!-S~'3m!-Sk/<?!si&<>Q<?!si%2Zg01Q_!to$dg01S@S<@!tj$S!'sZ$!$0Q&1[O2S<A!s7$!/?h$1UAS<B!~X&>Q1SO2f0O2Q<@!$lx%0!sg/!wf$O2S<C!si+Q<Bf0Q<A!sZ5dg01VUS<!#7k%1[O2Q1d!s\%f0!sT/1!/W,$Y!sx'Df1!tS+g01W2S<E!sB$Bf2f1O3O1S<F!$T1$Q!s@+1f0O3O1!sj,2!~n$!t5%1000S<GQ<F!sF,3f2!sF0g01WK!tH%f0n20010!s#$12!s-%0i2O1y!u%$Oi2P1x!s1$!%$r$BQ<GpB112O!s+$P!~X%8!x_&!$g,Z!-\}+g01WlS<H!$ezT2<g01XPS<IQ3GO!$eR%6!$eJF3J!vx'Q1[O3S<JQ3y!$XG'!$XM'!#;9%p+021O2!$XR0i2Q1!'nZ$QQ<BQ<C!y?$g01Y7!y''!$Zf0!s%%vQ1{g01ZPS<Kg01[<S<L!-5N$[eS<M!sJ$jO2Q!s<$Q!s7&iO2!s1'h!#3;$N!yT$\NS<OO2!wE'O3!wG'g01]:S<!x/$!s+%!/Ou$3O2f3g01]XS<Q!vu$O4f1!sC&2O2S<RO4!$l0C!$k/8!+|995O!,NQA!/Ob%7O2Q2?Q!/KV'O7!$m>+0!$l-UF!y8%!t,'!-L;%2S<SO3!t70!t5`!,8L$<S!srJ!-e[-!vd93HQ2BO7O8!s$%!{1Ai2R4__x!#;-$Ri2S4__x!#4$$S!s+$=!z;1Yf3Q1]f2!/Lp%Q1]Q1`f1f2O!s9%!$sI$f!&lC%!-Fr%f3O2S<!$t+'[f!%ed$f4!/M^2!s+5!$ax&R!s+$S!$fK32;O2p!#DU&!#>e$p+01m!#N1+p+020O8!$dL4!#3y3!{6&!z{,5!x<[!#3R'!sSE!zn2!wr9!vX+!#:B%U!w>$[!v]&f!+uO$6i2T7!/Pu%!s7$TO4O6!#:[%!-}l$!#45$!s:-!#<f+O3O2g01^6!s@$O1O6g01_NS<VQ16f0O1Q16f1O1!#:#&6f2O1!#9M$!#5_$Q7H!#9'%!s/$!,YM$<!$i6%!sI,!#9n$!s/$0!#I>$!ss$3O1!#:\$!#:+&XQ<W!sB&4O1!t$$!#:$+_l!$cf%3!#:&:U2b!{:%Ui2V2b!,/t$V!s+$:Q!uJ4<X!yo$U!s+$V!s+$:f0!$cq$`PQ2yQ3^O2S<YQ2mQ2!~v%XO2!uL+Q1<Q<Y!uN$Q1<Q2mO2O3dO!+zc$QO@g01afS<Z!#Df4mp!#A}-!sB,1_Q2n!#Dd0[Q<8p+01[Q!so%<[!#E;'}Q3S!sS/Q<8fyf]O6O6O7Q<6Q<:Q<=!#@{/;wQ3O!sZ+!#S#$!|R$!$C'%S<\O!-QH/<5!#@N/B!#E|8!su&!#E|0Q1B!sm%!tJ%f0O2S<]!sx,<g01c@!sW$!{G$g01c`S<^!v~%!s>+3S<_Q<EQ<_O1O2Q!sF/7!sF&`!sF$`O1!t>/!#MM81hp!#MM6Q<4O3!#Od%!t%$8!t%&a!um&1[!uE-!|V$!/&D%<]O3Q3K!#5i$p+02=!#5l+<T!$oU$p+02?!#5U$f!sa&c!#5X+!#6`$!/[''5O!#]8&!/['2p+02!/gs+p+02!/gv%S<b!/[4E!t626!t6@2!t60C!/\AK!vA/1i!-~N-6!~V+!sE'I!-fs0p+021!uL%!yu$C!-f|&!#MG&m!$K23p!#ZI&Cf8p+02!$nG0!xz4!w~$E!#_t02DQ2}f9!xw+!sV?I!sV5O3i2W3U1!uu%Wi2X3T14!s3$Xi2Y3S12!s3$Yi2Z3HMr!s3$Zi2[3Hrd!s3$[i2\6Hapart!s6$\i2]3Hnw!s3$]i2^4Hlen!s4$^i2_3R!sx&_i2`3!s@$012`!zY0!/3/%<AO3Q!#9+%!x5$!#L[$!#=H+!-]C&[!s6&!sK$>!s6&f!sp&!zh<!sN$O2S<c!y\<F!y\0A!y\NBQ!s}>1Q!{WJ!z'-h!v2-!s>/H!zC50!t{$Q1[p+02B!zD3l!zD8!zw%!sZ&C!zE/2F!zE3C!y]&!ym'H!s;$Q2}Q1!/55+!#:f$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_p!#_X+3!uB'!#n4$lp!#nN&gp+01Jfxf\O?i2a1e!sa$af0O1Q<EQ<aO1Q3UQ1q!#@P%!tv'?p!#6I$}!t3$O1O4S<d!sM+!|}5;p!#]r$!|f4!s?%!t#,@!s;$!t#&:!|i/b1l!tk$b!ve6:!s\%<d!vN%!#81+i!tv4g01d@!u<-1i!sD,!sS%!{U%<!{U$S<e!%+b%f!#Db%3IQ3L!#]P%p+023!#O;0g01ee!|P,:Q47!tL-1S<fO2S<gQ<e!|w/:g01fPS<h!yL&9O2S<iO2S<j!sP$g01fm!#HP&ZQ1Bf0!v&$P!s4%!#Oc$gRQ1Z!#TO$O!#@}$O!sK&<gQ<jg01h!#I?-!s%+`!sv0!s19`!sS&2F!t:%hV!tE+i9!#Iw$0O2O4O2i2c1m!s]$c!s+$:!wf+:!sd%!s1$O2Q<fQ<ig01i]S<kQ44!t`,47Q47!tX:44!#B]%!%>w&!s>&!w&+Q<iQ<k!sH$!sy'2}!sh07Q1BQ!w1$f0!sf'g01j!th$9!s'$!tx,9O2O<O<OBQ<eQ<e!tK&<eO2O<g01jo!wx,Q3[Q1Y!#Hg$!s9'1C!sU$!zE$9!#k<'Z!t3%!#6[$!sH&Q1[!z{&!xt+:O2Q1Bp-0!#N@0!#UX%Q<K!#U80kO2Q<NO3Q!#T~8!#Ts%<Rf1!#T~/4O2f3!#Li&O4!#TjD!%@Y:!#U%O6!#U%I2!#Sz'lQ<I!s<'4O2S<!%@y+!#NgW<m!#Ng0!tw:7O6!#VGF!#\jV<mQ!#\e0!#VEC!#V\VEQ2:Q!vK+!t1,!#XHG<mO3Q2!,hj&<SQ29O3S<n!u%'8!#XHf!tj[l!tj%!t\-!#X?F!s+$R!s+$Si2d4__x!s@%d!s+$=i2e4__p!~w%e!}46!~E$f4!}p%f1f3!~6,f3!~3$!#I/&!sG$4!~8$!#aR'!#Xd-5!#8R&f3f6O2Q1ff5!#BD1ZQ1[!sB%!sN$4!sZ%ff6!sN0!#Y0K!#E>$=!s+$ef0Q<J!#4^+<!#Uu$<p!#s3$p!#L/$!$wk$op+023O:!#Vf&f3z2!,N,$fi2g3H!s3&gO4!%NV~!yeH!,pU+!zi$o!#Z#G<o!,pJ/!%MLN!#Z5%ff1!#>p%pO2Q1]Q<!%LF$!#E^/!#g4%>p+0!#Ex$!#g4,;O6i2h3Hn!,bS$hf0O1i2i1sn200112i01021112a1112!wP%iQ<\g01kQ!#Tv41mp+028O5O6Q<9fYO6Q<6Q<;Q<<Q3Y!-|y$f0g01m8O!-~k-Hf1!s60J!s613\!s62_!s62b!s62e!s62h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!/$R,!s$7Q!#Ij'd!03V$!#Ms$f2O2!#V'&!v[%!%C{$n_S<q!s8%!s+$!sc'ff0!sc+B!#^=$i2j2r!/~9$j!#Z>&Dp!&K?$HO2S<r!s9$!#Yz%!sa&!sA$!#LX&S<s!s_0c!s_&tQ!s?12A!s?&uQ<s!#Gk%<uO2Q<!%5K$!t{$!//L$<rftQ1HQ!/-Z&Dfe!//[$4!//[,~!//51;x!/'[%f3f0O6!tk$Qf0O1!yd02!yd2!s61_!s62b!s62e!s62h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!ydC!v//3!v/2!s61_!s62b!s62e!s62h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!v/@Q!|--4!|--4!|k1Jf4O3Q!|f&JQ!|f/h!|f-D!|f%!|`1L!#}4%?O2S<v!|`5D!/3k%!|`%g01o;!|F,C!$t}$<vp+029O4Q1Dfg!/6>$[O6f5!{T;3\!u$$!x;/!s61b!s62e!s62h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!x;A!uu/5!uu2!s61b!s62e!s62h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!uu>Q!zP-6!zP-6!{003\f6!{0+3\Q!{0/j!{0-F!{07D!#7R$3\O2S<w!{05!sA%!#8j+x!s_0g!s_&yQ!s?12E!s?&zQ<x!#8j&zO2Q<yp!&&p$\Q!/>`-3\O3S<{!x[/!s:&|!x_/!s:&}!xc/!s:$!xd/!s73h!s73j!s73l!s73o!s73q!s73r!s73u!s73v!s73w!s73x!s7&!/D~&<~!xr7S=0O2Q3XQ<|Q=0!/@Q%!v{$=1O!/@T+3\!/E/$!#<^$wfx!w%&!vs/!w>$O3S=!|d$!vy%<}Q<~O2S=3O2S=4O2Q41Q=2Q=4!tB'3Q=1O3S=5!t<1!/Aj,Dfi!t`$f8!tC,=4Q=5!sV/!#=e+7!#57;_!{/$!xK-!s62e!s62h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!~0?!uc/7!uc2!s61e!s62h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!uc<Q!#43,8!#43,8!#4k0_f8!#4k+_Q!#4k-l!#4k,H!#4k;HQ3_O2S=6!#4k4!sA%!#4k'=7!s_0i!s_&8Q!s?12G!s?&9Q=7!#4k%=9O2Q=8p!'#v$_!#4k0_O3S=:!v9-\!s:&;!x]/!s:&<!xa/!s:$!xb/!s73h!s73j!s73l!s73o!s73q!s73r!s73u!s73v!s73w!s73x!s7&!#4k&==!xp5S=>O2S=?!#3[%;Q=?Q3XQ=<Q=>!#4w&!w/$@O3!#3c-_!#4y,=6fz!w7&!w%/1J!vm&AQ3[Q!w/%=<Q==O2S=BO2S=C!tD&AQ=C!tM'B!tM'=Q!tB%S=D!tG1!#5+/k!tm$f:!tN,=CQ=D!sV/!#5++9!#5+;bf!#Rq/3e!s62h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!~7=!uQ/9!uQ2!s61h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!uQ:Q!#4$,:!#4$,:!#4`0bf:!#4`+bQ!#4`-n!#4`,J!#4`-f]f;!y7<e!sw$!vT/!s61j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!vT;!u?/;!u?2!s61j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!u?8Q!x3-<!x3-<!xk1ef<!xk,eQ!xk/p!xk-L!xk0[f=!xk<h!sw$!vB/!s61l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!vB9!u,/=!u,2!s61l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!u,6Q!wg->!wg->!xG1hf>!xG,hQ!xG/r!xG-N!xG0Yf?!xG<j!sw$!v0/!s61o!s62q!s62r!s62u!s62v!s62w!s62x!s6%y!x5@jf?!ts2!s61o!s62q!s62r!s62u!s62v!s62w!s62x!s6%y!w{=rf@!wC-@!w{1jf@!w{,jQ!w{/t!w{-P!w{0WfA!w{<l!sw$!uv/!s61q!s62r!s62u!s62v!s62w!s62x!s6%y!wi>lfA!ta2!s61q!s62r!s62u!s62v!s62w!s62x!s6%y!wW;tfB!vw-B!wW1lfB!wW,lQ!wW/v!wW-R!wW0UfC!wW<o!sw$!ud/!s61r!s62u!s62v!s62w!s62x!s6%y!wE<ofC!tO2!s61r!s62u!s62v!s62w!s62x!s6%y!w39vfD!vS-D!w31ofD!w3,oQ!w3/x!w3-T!w30SfE!w3<q!sw$!uR/!s61u!s62v!s62w!s62x!s6%y!vy:qfE!t=2!s61u!s62v!s62w!s62x!s6%y!vg7xfF!v/-F!vg1qfF!vg,q!vg0z!vg-V!vg0QfG!vg<r!sw$!u@/!s61v!s62w!s62x!s6%y!vU8rfG!t'2!s61v!s62w!s62x!s6%y!vC5zfH!uc-H!vC1rfH!vC,r!vC0|!vC-X!vC0OfI!vC<ufH!u-2!s61w!s62x!s6%y!v16ufI!sq2!s61w!s62x!s6%y!uw3|fJ!u?-J!uw1ufJ!uw,u!uw0~!uw-Z!uw0MfK!uw<vf!/zp1!s62xf!/zn-!s_0K!s_2!s61x!s6%y!uS1~fL!ts-L!uS1vfL!uS,v!uS/p+01A!uV-\f!#Z$:\Q3vO2S=E!s9$C!#Z$-!sA%!#Z$+F!#Yg/=!s_&GQ!s?2[!s?&HQ=F!#Z$&HO2Q=Gp!%O'$v!#Z$0vO3S=I!v$-\!s:&J!s:-_!s:&K!s:-b!s:&L!s:-e!s:&M!s:-h!s:&N!s:-j!s:&O!s:-l!s:&P!s:-o!s:&Q!s:-q!s:&R!s:-r!s:&S!s:-u!s:&T!xt/!s:&U!xx/!s:$!xy/!s7&!xz$S=VO2S=WO2S=XO2S=YO2S=ZO2S=[O2S=\O2S=]O2S=^O2S=_O2S=`O2S=a!#YC%JQ=a!s/$KQ=`!s/$LQ=!#Xk$MQ=^!s/$NQ=]!s/$OQ=\!s/$PQ=[!s/$QQ=Z!s/$RQ=Y!s/$SQ=X!s/$TQ=WQ3XQ=UQ=V!#[c&!'`A$=b!#[e$!s$5!#Y~&v!#[w-Ep!,_l$!y1$!x{/1J!vO&cQ3[Q!y%%=KQ!v,%dO2S=e!u]&cQ=e!uf'd!uf'WQ!tW%S=f!tJ1!#[z-p!,KH$vO2fN!tQ,=eQ=f!sY/!#[}+M!~|<w!}H$!x8-!s6%y!~j2wfM!sM2M!sM&Q!}x1N!}x-N!~[1wfN!~[,wQ!~[2C!~[-^!~[<^Q3wO2S=g!~[5!sA%!~[,h!~B0?!s_&iQ!s?2]!s?&jQ=h!~['jO2Q=ip+01bQ3wQ!~[0wO3S=k!v%-\!s:&l!s:-_!s:&m!s:-b!s:&n!s:-e!s:&o!s:-h!s:&p!s:-j!s:&q!s:-l!s:&r!s:-o!s:&s!s:-q!s:&t!s:-r!s:&u!s:-u!s:&v!s:-v!s:&w!xy/!s:&x!x}/!s:$!x~$S=!s'$zO2S={O2S=|O2S=}O2S=~O2S>0O2S>1O2S>2O2S>3O2S>4O2S>5O2S>6!|&&lQ>6!s/$mQ>5!s/$nQ>4!s/$oQ>3!s/$pQ>!sS%qQ>1!s/$rQ>0!s/$sQ=~!s/$tQ=}!s/$uQ=|!s/$vQ={!s/$wQ=z!~j$xQ=y!~j'!yX$O3S>7!~lCw!~l/gp!&/V$!yB$!y4/1J!vL%>8Q3[Q!y:%=mQ!v8$>9O2S>:!uh%>8Q>:!uq'9!uq&={Q!tW%S>;!tJ1!~l3B!u1$fP!tQ,>:Q>;!sY/!~l,O!~l<x!}Y$!~5$!s;/O!s;$Q!}e1P!}e-P!~H1xfP!~H,xQ!~H2E!~H-`!~H<`Q3xO2S><!~H5!sA%!~H+>=!$8?1!s_%>Q!s?2_!s?&?Q>=!~H&>?O2Q>>p!%]D$xQ!~H0xO3S>@!v#-\!s:&A!s:-_!s:&B!s:-b!s:&C!s:-e!s:&D!s:-h!s:&E!s:-j!s:&F!s:-l!s:&G!s:-o!s:&H!s:-q!s:&!#@%-r!s:&!#@%-u!s:&!#@%-v!s:&!#@%-w!s:&!#@%-x!s:&N!~K%>OO2S>PO2S>QO2S>RO2S>SO2S>TO2S>UO2S>VO2S>WO2S>XO2S>YO2S>ZO2S>[!{a&AQ>[!s/$BQ>Z!s/$CQ>Y!s/$DQ>X!s/$EQ>W!s/$FQ>V!s/$GQ>U!s/$HQ>T!s/$IQ>S!s/$JQ>R!s/$KQ>Q!s/$LQ>P!s/$MQ>OQ3XQ!u7$!~T'!yd$!|v%\!~VCx!~V->!&'o$!yP&!yB/1J!vF&]Q3[Q!yH%>BQ!vC%^O2S>_!us&]Q>_!u|'^!u|'QQ!tW%S>`!tJ1!~V3D!u3$fR!tQ,>_Q>`!sY/!~V,Q!~V3y!}$1f!tl$a!}#6fR!|~/b!|~1!s]%cQ!s>2_!s>%dQ>!$cC&>dO2Q>c!||$fQg01oWS>!$an$[p+02!y'$f!&e}$2ZQ2@O2S>g!vs-HfQO3S>h!zN-\!s9%i!s9-_!s9%j!s9-bfQ!#@M/e!s62h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!#NR%S>k!#QD&!s$3Q!vN+!%%M$S>lQ!vq&cp+02]O2S>m!sI&]!sI&n!vq0SO3S>!#?g-\!s9%!#?f-_!s9%!#?e-bfS!vq2!s61h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!vq+r!vq=!vN'^!vN&sg0204S>t!vV0UO3S>!#Aw-\!s9%!#Av-_!s9%!#Au-bfU!vV2!s61h!s62j!s62l!s62o!s62q!s62r!s62u!s62v!s62w!s62x!s6%!vV+x!vV;f4O2i2k2H!$\3$ki2l2H!$kY$lp+02OO5i2m2H!$ha$!$jL$Qp+02QO5!#4\$fQ!#6Z-ap+01SfQQ>eQ>fQ!~g%!~Z/1J!|D'!~]%>jQ!|7%S>!#L,$>fQ!{u%>mQ!{[%!{N/1J!y8'!{Q%>qQ!y'%S>z!se%mQ>sQ!xd%!xW/1J!vA'!xZ%>wQ!v4%S>{!v#'!uy%!us0!um?!#7}3fQO2fR!us5>y!uN;>z!u%5>{!t\X!#9$'i2n3Hi!$|P$nf0O1!%3<,211000!s'$!sFP1!sF~!sF~!sF~!sF~!sFo!s+$jQ<;ep+01cO4!s$'i2o2K!#>[$oi2p3U!$ae%p!$uv$n21!y&%1012!t'&!sF$Qi2q3U2!s`%q!sS+1!sS;r3U2!{1%r!sSEs3U2!#4'$s!sSEt3U2!s3%t!sSEu3U19!s3$u!sSEv3U18!s3$v!sSEw2U!t#%w!sR'0!sR<x2U!s~%x!sREy2U!vV%y!sRC!s+$W!txEz2M!w}%z!sRE{2r!sR%{!tL712P!sR$212ai2|3E2!%>=$|i2}3E!$hM%}i2~3E!$h`%~i303E21pB2130i313E2!sg$31i323E19!s3$2i333E18!s3$3i342E!s?%4i352E!s>%5i362T!s~$36i372T!s}%7i382K!vS$38i393T1!u:$39!u:+0!v`>X!v4D3:2M!t,%:!sRE;2r!sR%;!v`D3<2K!{]$3<i3=3S!u,&=!t3+!u,?Y!yaD3>3S1!t-%>!sSE?3S1!s3$3?!sSE@3S14!sS$@!sSEA2S!v0%A!v\EB2M!u$%B!sREC2r!sR%C!w0ED3Hfm!yD$!'PN$Zi3E3HMi!s9$Ei3F1M!s1$F!t'$[i3G4Himg!t,$G!s:$\i3H4Hstk!s:$Hi3I4Husp!s4$I!sH$!%4I%i3J4Hadr!s@$Ji3K2Hc!s2$K!sF$_i3L3R!w^&Li3M3R!w>&Mi3N2R!vI%Ni3O4Hret!s4$Oi3P2R!sY%P!sl$`i3Q3!t3'Qi3R1!t2%Ri3S3!te'Si3T4retw!s4$Ti3U3rom!s3$U!sl$ci3V4regs!s:$Vg020!%H<$O1eo").
Qed.


Theorem s0_crc32 : S0_crc32_stmt.
Proof.
  unfold S0_crc32_stmt.
  intros regs m rom retw usp c adr v len R1 Hret R2 R10 R11 R12 Hv Hvl Hc Hadr Hnw Husp Hstk Hapart Himg Hrd.
  pose proof (mod32_range v) as Hl. change (2 ^ 32) with two32 in Hvl. rewrite Hvl in Hl.
  assert (PRE : exists r, msteps RSEGS (mkst regs (0x1d584 : word) m rom) (mkst r (0x1cf20 : word) m rom)
           /\ (getr r 1 = retw /\ getr r 2 = Z_to_bv 64 usp /\ getr r 10 = Z_to_bv 64 c
               /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len /\ keeps_cs regs r)).
  { eexists. split.
    - stepz F_1d19c D_1d19c. stepz F_1d1a0 D_1d1a0. rewrite Hvl.
      stepz F_1d1a4 D_1d1a4.
      apply mst_refl.
    - repeat split; gres; rwR; try reflexivity. apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps. }
  destruct PRE as (r1 & M1 & S1 & S2 & S10 & S11 & S12 & K1).
  destruct (s0_crc32_z r1 m rom retw usp c adr len S1 Hret S2 S10 S11 S12 Hc Hadr ltac:(lia) Hnw Husp Hstk Hapart Himg Hrd)
    as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split; [| exact F2].
  eapply keeps_cs_trans; [exact K1 | exact K2].
Qed.

Theorem s0_crc32_null : S0_crc32_null_stmt.
Proof.
  unfold S0_crc32_null_stmt.
  intros regs m rom retw R1 Hret R11.
  eexists. split; [|split].
  - stepi F_1d19c D_1d19c. stepi F_1d1a0 D_1d1a0.
    stepj F_1d1a4 D_1d1a4.
    stepb_tk F_1cb38 D_1cb38 ltac:(rwR; rewrite zc_eq by lia; reflexivity).
    stepz F_1cde0 D_1cde0.
    stepret F_1cde4 D_1cde4 retw ltac:(rwR; reflexivity).
    apply mst_refl.
  - gres. reflexivity.
  - apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps.
Qed.
End GFX.
