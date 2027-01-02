(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress_fuzzer_repro.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW Require Import S9AdlerBase S9Adler_code S9AdlerIface. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import FuzzAdlerLib. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW Require Import S9AdlerA S9AdlerB.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S9Adler () := KReplay.lz_vm "##oFC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only8PropExec4getrK!tpD!v,>1Z!u~/!u6-4True01C!t'@4BvWf!sIA7Z_to_bvC56Stdlib6ZArith6BinInt1Z6eq_dec!vc26Specif7sumbool!w'/!u960C!u973not!wb:x!w|49Datatypes6option!xF:3and00I!xGy6CatSim6msteps00C:!t5x5WorldVSrcO_!sp$!su9_repro1M?loaded_segments!{<~!{<%mkstC9!t3x3cks7CkModel?adler32_z_model!uNz7FuzzMem8bytes_at!{q=to_nat!tVz<RefMemcpyLib8keeps_c!x;{5Frame9frame_modK!||;4list02!}D<4prod00K!sFA1!vr<3sub!tKB1!#3D78eq_ind_r!t%<2le!#6W?!tc=2l!xs=3addI!u#A!#9N~!}8$3rdn!vS<3nat!#9'3!sE21K!#6\B1!~?z4UnpW8S9AdlerA6a1_run!#7p7!#;$$0I4!wO&9micromega:ZM!s1';!wd%!tn$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKin!yX>uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!#A372eq01!va=!#?x$K!sFA1!tZA=!tZ0C!yQ<4find!#:8~Mem7byte_at!v&:x!~,4!#AA,1!#97~e>!#97'_refl!#AFy4UnpW7!#3:%3FXG2M1!t9~!t906M1_img!#5d~;!t=&Base6img_ok!uT~!uT0;M1_readable!tB~!tB08M1_bytes!#7T?2!#76E8!sJF5!#5UD2!#5UH5!#;zC2!#3,5;ZifyClasses;rew_iff_re!#N-=of_n!#E[=3max!t6B5mkrel!#Al8!tM%fl!siB6mkapp!uGC3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#@@?0!t6?@!vR%_!#Hn$_eq!v\<8max_sp!#R-3!#6J%or!#<i7!#?W:!yPE5Psatz06!sOK2!tLN1!|O@3!|'F6!sJF3!|+I1!sqF7!}BE3!sIE4!x%85False00C;!#4t~!#4t+3RUN7pro_run!#Rj~!#Rj%4lo16!t6~!t6+hi16!#@]~Lib6lkeeps!#9f~!#9f-4LPRO!#L<~!#L<&B8body!y#~!t<12KP!#8177and_i!#G`:or!#Fx,5Lists4List2In!sW<2!wq~!wq2EPI!}x~!}x49epi_short!tD~!tD48epi_longC!#c,~m<!#c,$_trans!#]K~!#]K&<callee_saved!zZ86!#ZS$!#EA~!#EA2frame".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler32_z_model lo16 hi16 byte_at.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
Definition W8 (v : word) : list byte := word_to_le_bytes 8 v.
Definition M1 (m : word -> option byte) (usp : Z) (s0v s1v s2v : word) : word -> option byte :=
  wbytes (wbytes (wbytes m (Z_to_bv 64 (usp - 8)) (W8 s0v)) (Z_to_bv 64 (usp - 16)) (W8 s1v))
         (Z_to_bv 64 (usp - 24)) (W8 s2v).

Lemma lenW8' : forall v, length (W8 v) = 8%nat.
Proof. intros. apply lenW8. Qed.

Section FRAME.
  Variables (m : word -> option byte) (usp : Z) (s0v s1v s2v : word).
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok RSEGS m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Himg : img_ok m.

  #[local] Abbreviation MM := (M1 m usp s0v s1v s2v).

  Lemma stk_slot : forall m' z, mem_grows m m' -> usp - 32 <= z -> z + 8 <= usp ->
    store_ok RSEGS m' (Z_to_bv 64 z) 8 = true.
  Proof.
    intros m' z Hg Hlo Hhi. eapply store_ok_mono; [exact Hg|].
    eapply (store_ok_sub RSEGS m (Z_to_bv 64 (usp - 32)) _ 32 8);
      [ rewrite u64_lit by lia; change (Z.of_nat 32) with 32; lia | exact Hstk
      | rewrite !u64_lit by lia; lia | rewrite !u64_lit by lia; change (Z.of_nat 8) with 8; change (Z.of_nat 32) with 32; lia ].
  Qed.

  Lemma grows_w : forall m0 (a : word) bs, mem_grows m m0 -> mem_grows m (wbytes m0 a bs).
  Proof. intros. eapply mem_grows_trans; [eassumption | apply wbytes_grows]. Qed.

  Lemma frame_off_ro32 : RO_HI <= usp - 32 \/ usp <= RO_LO.
  Proof.
    destruct (store_ok_off_ro m (usp - 32) 32 Hstk ltac:(lia) ltac:(change (Z.of_nat 32) with 32; lia)
                ltac:(change (Z.of_nat 32) with 32; lia) Himg); change (Z.of_nat 32) with 32 in *; lia.
  Qed.

  Lemma M1_img : img_ok MM.
  Proof.
    pose proof frame_off_ro32 as Hro. unfold M1.
    repeat (apply img_ok_wbytes; [| rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; unfold RO_LO, RO_HI in *; lia
                                  | rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; lia ]).
    exact Himg.
  Qed.

  Lemma M1_frame : frame_mod m MM [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof.
    unfold M1.
    assert (G : forall m0 z v, frame_mod m m0 [(Z_to_bv 64 (usp - 32), 32%Z)] -> usp - 32 <= z -> z + 8 <= usp ->
                 frame_mod m (wbytes m0 (Z_to_bv 64 z) (W8 v)) [(Z_to_bv 64 (usp - 32), 32%Z)]).
    { intros m0 z v Hf Hlo Hhi. eapply frame_mod_trans_same; [exact Hf|].
      eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; lia].
      intros a [Ha _]. split; [|exact I]. rewrite lenW8'. change (Z.of_nat 8) with 8.
      intros Hin. apply Ha. unfold in_rng in *. rewrite !u64_lit in * by lia. lia. }
    apply G; [apply G; [apply G; [apply frame_mod_refl| lia | lia] | lia | lia] | lia | lia].
  Qed.

  (* [comment removed for export] *)
  Lemma M1_bytes : forall adr n, 0 <= adr -> adr + Z.of_nat n <= usp - 32 ->
    bytes_at RSEGS MM adr n = bytes_at RSEGS m adr n.
  Proof.
    intros adr n Ha Hn. unfold M1.
    rewrite !bytes_at_wbytes; rewrite ?lenW8', ?u64_lit by lia; try (change (Z.of_nat 8) with 8); try lia.
    reflexivity.
  Qed.

  Lemma M1_readable : forall adr len,
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS MM (Z_to_bv 64 (adr + i)) 1 = Some [b]).
  Proof.
    intros adr len H i Hi. destruct (H i Hi) as [b Hb]. unfold M1.
    edestruct (rdn1_wbytes RSEGS) as [b1 Hb1]; [exact Hb|].
    edestruct (rdn1_wbytes RSEGS) as [b2 Hb2]; [exact Hb1|].
    edestruct (rdn1_wbytes RSEGS) as [b3 Hb3]; [exact Hb2|].
    exists b3. exact Hb3.
  Qed.

  (* [comment removed for export] *)
  Lemma M1_rd_s0 : rdn RSEGS MM (Z_to_bv 64 (usp - 8)) 8 = Some (W8 s0v).
  Proof.
    unfold M1. rewrite !rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s1 : rdn RSEGS MM (Z_to_bv 64 (usp - 16)) 8 = Some (W8 s1v).
  Proof.
    unfold M1. rewrite rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s2 : rdn RSEGS MM (Z_to_bv 64 (usp - 24)) 8 = Some (W8 s2v).
  Proof. unfold M1. apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia. Qed.
End FRAME.

(* [comment removed for export] *)
Definition LPRO : list reg := [1; 3; 4; 5; 6; 7; 8; 9; 11; 12; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LEPI : list reg := [1; 3; 4; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Section RUN.
  Variables (m rom : word -> option byte) (retw : word) (usp a adr len : Z).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Ha : 0 <= a < two64.
  Hypothesis Hadr : 1 <= adr.
  Hypothesis Hlen : 0 <= len.
  Hypothesis Hnw : adr + len < two64.
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok RSEGS m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Hbelow : 1 <= len -> adr + len <= usp - 32.
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b].

  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps ].
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  (* [comment removed for export] *)
  Ltac sd_z F D az oktac :=
    chain_step;
    [ reflexivity
    | eapply step_sd_at with (a := Z_to_bv 64 az);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
      | gres; rwR; reflexivity
      | oktac ]
    | step_simpl ].

  (* [comment removed for export] *)
  Ltac ld_z F D vv az R :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with az by lia end; exact R
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  (* [comment removed for export] *)
  Lemma pro_run : forall regs,
    getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len -> len <> 1 ->
    exists r, msteps RSEGS (mkst regs (0x1725c : word) m rom)
                           (mkst r (0x172d4 : word) (M1 m usp (getr regs 8) (getr regs 9) (getr regs 18)) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 32) /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a)
      /\ lkeeps LPRO regs r.
  Proof.
    intros regs R2 R10 R11 R12 H1.
    eexists. split.
    - stepz F_17170 D_17170. rewrite (hi16_machine a) by lia.
      stepz F_17174 D_17174.
      stepz F_17178 D_17178.
      stepi F_1717c D_1717c; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_17180 D_17180 ltac:(condZ).
      stepb_ft F_171d4 D_171d4 ltac:(condZ).
      stepz F_171d8 D_171d8.
      sd_z F_171dc D_171dc (usp - 8) ltac:(apply (stk_slot m usp Husp Hstk); [apply mem_grows_refl | lia | lia]).
      sd_z F_171e0 D_171e0 (usp - 16) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, mem_grows_refl | lia | lia]).
      sd_z F_171e4 D_171e4 (usp - 24) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, grows_w, mem_grows_refl | lia | lia]).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma epi_short : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs (0x1734c : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_17260 D_17260 s0v (usp - 8) E0.
      ld_z F_17264 D_17264 s1v (usp - 16) E1.
      ld_z F_17268 D_17268 s2v (usp - 24) E2.
      stepz F_1726c D_1726c.
      stepret F_17270 D_17270 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  Lemma epi_long : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs (0x1760c : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_17520 D_17520 s0v (usp - 8) E0.
      ld_z F_17524 D_17524 s1v (usp - 16) E1.
      ld_z F_17528 D_17528 s2v (usp - 24) E2.
      stepz F_1752c D_1752c.
      stepret F_17530 D_17530 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Theorem adler32_z_run : forall regs,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    exists r m',
      msteps RSEGS (mkst regs (0x1725c : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at RSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_S9Adler ()) [] "#,M1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g005KS1AQ!t8$5nS1B!s{$g006LS1Cg006hS1DQ15Q!sA&O2dO3S1EO2p,4retwO3Q!s|$Q1@f1Q!sr$!sR$!tm,FQ1CQ!sk&F!sf&GO2g007KS1HQ1<p,3uspO2S1I!su/2!su1!v1$JO1S1K!sx-K!sx&LO2Q!ss&1aO2!sn/3!sn-1!sn&MO1S1N!sn-N!sn&O!sn,3adrO2S1P!ss/4!tc12!sy$!u`&QO1S1RO1S1S!t$-S!t$&T!t$-lenO2S1UO3g0081S1V!s;%!w,,g008QS1WQ1?g0091S1X!sI23S1Yg009OS1ZQ1YO1S1[O2Q1WQ1YQ1[g009hS1\Q1>!s%$\!xi%:BS1]Q!yi&8!u-%^O1S1_pB1000S1`Q1`g00:dS1ag00;?S1bg00<fS1cg00?<S1dp,2fxf9!v&$<!v&1!s%%2!s+'!s/2!w>$eO1S1f!tJ%gO1S1hO1!s$3S1iQ1CO3S1jp,1mp,3romO5Q!tJ'1!z>&f0!sA'S1kO3Q1a!zN6K!sq&lO2S1m!wL%g00@aS1np,!u]$BTS1oQ1c!t;&adrg00D<S1p!wu&1O4S1qO2O2S1rO3S1sQ!s_$D\S1tf9f!wz%FIS1up,1m!|l$H0S1vg00HP!t`$XO2S1wg00I0!s6%!tX+IPS1x!{m%!vl$!}z$yO2S1zO2S1{Q1yO4g00ImS1|Q1w!xm%}O3S1~O2O2O2i202m'pB0120O2i211r!s3$1O2f0Q!y@$JMS20!tD$!yX%Q1Xg00JkS21g00KGS22f0O2S23g00KeS24g00LAS25!v/%f1O2!xZ-!s%~!s%p;!ys5!s$~!s$+S26O2S27Q21!w7'f2O2Q21Q!vo+3O2Q1zO2!}1&28!wd$aQ23Q24f0f4O2O2!}q$^!s%$?Q1]g00L^S29Q!}m$2:O1S2;g00M>S2<!{#&!yn%!t6,!y8$S2=g00NbS2>g00OAS2?O1!yl$O`Q2:Q1vQ1^f0Q1|!t%$O3O2S2@O3i221b!yb$!sk$A!t{%i231ipB1123S2B!}&,=!}&'S!}&%2CO2S2D!t`%f4O2S2EO3Q!#4F/`!s%$aQ1bQ1c!~@+@Q!~Y1S2FQ1kO3S2G!~D-!ub'!~#%Q!}z2Q1pf7!}q$2H!|6$!#3#$tf@!{3%~O2S2IO2O2!|H'!|C'i243R12!uX$4i253Hrd!s3$5i266Hbelow!s6$6i273Hn!s3%7i284Hlen!s4$8i293!s3$0129!xh$2!#80+Q24!wh+!s<,S2JQ26!y>%!}^+!sC,K!sl$J!yL-!yI1!sR,O2Q!wr'!wm%!wj,<Q!w\%L!vZ'!sZ+3g00PB!wF$!wA,!tq1f1f=!#6z%p,1ap,4Hretf<f:f9f0p,2HaQ1Cg00QnS2MQ1|g00RJS2NO1Q29Q2NO1g00S6S2OQ1X!s3%TS2P!s3'T2S2Qg00TVS2R!s;'UAS2Sg00U`S2TQ2Tg00V@S2Ug00V`S2V!#4y$WKS2W!#57,O2S2!s>$nS2YQ2X!{S$XUS2ZO7g00Y5Q!t0&Q2UO2S2[g00YWf0f2g00ZIS2\g00ZcS2]g00[CS2^O2Q1?Q!s6%cf0!~/%^O3dg00\OQ1XQ22f1O3O4S2_i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q2Kf0i2=7__arith!s<$=i2>7liafas!sM%>O@!|K-!|B3>!#=$&i!#?g&<Q1iO2dO3Q1=eS2`!#<;70!x?,!|}-a!#<=10Q!#BD+!|~+v!wA%\n!}-0O3Q1|!vy$O3!#4&$bO3Q1tf>f0!#:N$!|v'!uC>?!~_2Q!t`7lO2Q2bO3S2cQ1tf?!t-1!#3nFA!#3n3dQ!#?11!#3kC!z0+1O4!uf%eO3S2f!#3t%A!#3t'!#3q6f0!uu02d!u_+!uJ%A!uJ'!u25BQ!#AUA!sC/!uI2!wY'Bf1!#9]'!vIBE!t=4!vF&!u`+E!u`D!sw0D!wB4g!sB+3!u9C@f4!xn$S2h!uC+E!#;z&!sL-5!sL&i!sL+Ff5!ugII!ugDI!ugD!tU'7!zk,!s_%8O2g00^US2j!tWDL!tW7S2k!tZ0L!#:s,l!t]5f9Q2j!t/;K!y`;:!#H73!wK2:!uN&e!s>&tfKf:!v24p,1mg00^oS2m!tI2J!tI;9!xpE9!xJ&n!tN$S2o!tQ&Jf9O2S2pQ!#H\$p,1mQ1}O3S2qO2S2rO2f5Q2mQ2oQ2rQ20Q1=Q2b!s{$?Q1=f0!sv$!#A+$Q2\!s?$!~a?2>Q!#B,$!}`&2nf1O6!t0$pQ2qf0g00_J!tU'2O4!s$'i2?1K!t6$?i2@1V!s1$@f1f0O2n210100001012!s/$00i2A1H!sK$Ai2B1M!s1$B!sV+1!sV3!sQ%!xo&!sL$i2C1xn20!sQ-12C!t%$D1epB212D!sV$4!s+$5!s+$6!s+$7!s+$8!#M$$f0p,!#@z$,3Hnwp,!#AL&,3Hrdf3O;i2E2H1!sZ$Ef0O1!#QL$a6S2s!vY&uspQ1@f8!#S[,8O1S2t!#SF+2t!#SF$2uO2!sR31Q17O1S2vO1S2w!sZ-w!sZ&x!sZ52Q2v!#Hn$y!sW-y!sW&zO2O5!#R_$ba!ts19Q2uO2S2{!s3&xO2S2|!s3&zO2S2}p,4Huspp,4Hstkp,4HimgO8g00dPQ!uk02{Q2|Q2}O5O1g00f?!t:1:Q!ue':Q!u;':!t4$!z-%!wH%!w0%O!#JT1!#V]&O!#JX02;Q2<Q1cQ!wC3=!t:+=!t:+=!t:$O5S2~Q2=!{D,Q2@!{|'!#EV&!#E3&!#Wh&2!tG$W!|V$X!s:,3S30Q1ZQ30O1S31!sJ%30Q31!tk$9!#Bf$!|e$f4!#<F'!#T&+Q1qO3f0Q30!}d$XQ22!s+$3Q27Q28Q!#KJ-CQ2CO2Q!#K/$Z!tX%f!#]Y+3S32O1!#N%17!vOMH!yd&!zd$O3S33!vS%!s>+w!s>&4!s>2y!s>&5!y{$!vvJ!v;3=!#LH1Q2HO3i2F4HrdM!s[$F!s+$E!#L%$!#Kz$!#Kp$!#Ki$!#Ka$!t;$!#KZ&!wz$!#KU-22O2S36!#KP3!sO%1Q36!#KH<2!#P|$37!#KF;B!wf%!#Q[%!#NU%!wn&!#M9-!#WJ$Q37!w^IGQ!wP'GQ!wB'GQ!w4P2\!w41!#80,1pQ22!#80$!sa$F!#5-$!#6$e9f6f3O=!sX$Df0O1Q31g00h3!uU1>!uU$S38!s3&4O2S39!s3&5O2S3:Q1CQ2M!wV$|Q!#N01idS3;Q1Xf1O2S3<Q!#N0+jBS3=!#Ly+SQ2T!s%$Ug00jfS3>!sB7Q2Q!s=9V!x3$!#NE$yO2S3?Q2Yg00kJS3@!s<$!u<$AO4Q2ZO7!snA3Ag00km!sv&26O2!s]&O7S3Bg00lTS3CQ2TO1Q3BO8Q2[Q2_!#N/$!#M{$!#Mr$i2G4__x!#:&$G!zo'1Q1yf0!{a$f0!t+%2!s?,!#TQ$f1!s?&!y>-Gf0!w]%!#8>%O2!#Nj&H;!#Nj%_de!#OL$H!#4z3!wk<Q!w\,Q!wW9!w;BXQ2YQ!vx,!v7'!wpF!~N%D!sf0!vl=!vd,!#]r,0!#]r%2f1!vK6adrp,4Hadr!vK'!v<%S3Eg00m6!#^U-g00maS3F!#8N-1S3GO2S3HQ1z!#_'0g00nAS3IQ22!#jw'3JO2S3K!sR$g00n^!w4$!t}%Xf!#AJ$C!s4%!#Qu$oCQ!#AU&O1i2I1y!sJ$I!sP&3HQ3Kg00oa!so&!s%/25!s{/!s19!sJ$!sS$\!t?$10G!tJ'10jQ25!tJ&4O2i2J1m!s]$Ji2K1!#\'$K!#>5'adr!sk%!#So%2Q3GQ3Jg011NS3Lg0123S3M!tm,3FQ3F!te:3M!sr%Q3Ff0O1!#50%C!zk/3JQ3L!sI$!sz+p!si0F!sC$IQ!#gc$!s<%g012R!#@2'len!u%+!#@$$<O<OBQ1zQ1z!tO&1zO2O<g013?!x7-g013aS3N!}K$4!xP0O!#8}%3J!s:&3!}r'!#?n/!sJ&Q22!#W/$Q3JQ1Xp-0p-0Q!x70vQ2Ng014;g014gS3P!wd%5PS3QQ1XQ2>!s%1?!zT%R!#fn%2Q!sX$Q!sS%3RO2!s1&2?O2O3O3g0169O2!~S'O3!#7B+16eS3S!s^$;Q1Xf2O2f1Q!s8/4O2f3Q!#^p%O4O4!#3/Ag017C!~T8!#7t8g017gS3T!sB7f6O6!#7LA!#7~$!#xA%2S3Ug018KS3V!sA'4O2S3W!#7b'Q!#9JV3WQ2YQ3D!#55'!t|97O6!t1%!#8e&!v?;92S3X!tUX3V!tU,O6!t8BQ!t3]2X!t3M!#8~\W!#8~Ng019VS3Y!ts$AQ3WO3Q2Yg01:9!xx-!#{Y%2Q3?O3S3Z!#9H+!u=B!v3AD!t~UQ!ty,U!ty$Q!t\-!s$'!#;-@i2L4__x!#51$Li2M4__x!#Dm$Mi2N4__x!#D-$Ni2O4__p!#?L$Oi2P4__p!s^%P!#3y53NQ1af4!#Kf%1f3!#4r+f3Q22O2f5O!#4t'f4Q22O3g01:\S3[!#HI%32Q!s2+!#<{,!#I,%25f4f7O2Q1xf6Q1y!#@V+!#=A%7!sN+5!sZ$1xf7!sN0!s+>12G!s+$L!s+$!#KA$N!s+$O!s+$P!#^;%Xf1!u0$Q3O!#8a'uspf1!#:`$f2f3f9!#G:,4HlenO;!#B1&Q3z13!s3$Qi2R3H!s3&RO4O:i2S2Hz!w#$Sf0O1i2T1sn200112T00021112D1112K!s[$T!#Me42!#Pz:g01;9!#o=%8f7f4O6!#hz==Q!#jy:!$%Z6!s+/1Q!$%573\!#l0+3\!#l0+3]Q2~!#^K90Q1GO2S3^Q1{!sA5OO2Q!$-J$!s>1TO2Q1U!s>5!$-e-1!$-e,3_O1S3`O1S3a!#Y8+3a!tr$!#O=&g01<mp,1a!#8_$b!t,>1Q1QO1S3cO1S3d!sx-d!sx3>U!sx,e!wh$@=S3fg01AcS3gf=f0!#=|$!s$'!y0$!#m{@>!#b[:!x#'!wO$O3S3h!#Q#038Q39Q3:O5!wT=!uZ%F!sg&iO2S3j!wb$S3k!sR9N!sR&l!ws&S3m!sO2!#SA$UO3S3n!sj8!w\$O3S3oO2Q3bO3S3p!sO9d!sO&qO2Q3eO3S3rQ3fQ3gf>!vh9!#jQ8!#|~%sQ!#|88!#oE2F!w%-!vs31@f@!#Tt'@!#Tt'@!#R?%s!w33!ve%!vB%!v,%!ub%!u?+@!u?3!tW-d!#p<+!tW7A!tW+A!tW+A!tW&t!xd<1Q!xV%u!}:51Q!xE+!s>2!xB+!sV3!x1'!s>3!wx'!u\&Af1!u\/!#o@>2g!#u3+s!s+$tfD!#qkPC!|A;3!ve7C!ve+C!ve+C!ve&v!ve<4!ve&w!ve54!ve:4!ve:4!ve:4!ve4Df4!ve1!sT-5!t_&x!t_55!t_:5!t_:5!t_:5!t_4Ef5!t_,!#t^FH!#t^:!xZ+H!#t^M!uh%y!uh58!uh:8!uh:8!uh:8!uh4Hf8!uh/!sR-9!tB:9!tB:9!tB:9!tB4If9!tB'!#579!#7S$sQ!#vT6!vS1;!tt72L!tm5<!tm:<!tm4Lf<!tm,!sy+D!sy5=!sy:=!sy4Mf=!#Rm%!yjFP!yjDP!yjL?!ws:@!u1:@!u14Pf@!u1'!sN-A!sf:A!sf4QfA!#?:$!uoET!uoDT!uoLC!to:D!to4TfD!#I~&!sL+E!sL4Uf!$;LIX!u;DX!u;LG!tU4XfHO3g01CP!yB&!t5%!#tS-fOfN!#in$Q3E!#IT%fIp,1af=f9f5f1fQOA!uA1=!s%$!$$143]fR!#9l31f0!s<,!uR%3N!u'%f!#HL71!#HX3g!#HO4O1S3z!#HQ,z!#HQ'O3!t'H2!s;1f!t17!t5%{!t5-{!t5-!xs21!$6=6oQ1c!ut$!#L22!x<$3Q3fg01E>S3|fK!#>c+i2U3pc!$Id$U!#GM7!wK<LQ3hfS!wK8S!wKB!vn$O3S3}!va4!uz$O3S3~O3O2S40!up-!$6;6!t:$!ui<Q3|fL!ud,!u]1!|CG]!|CD]!$78F!vc<NQ3hfU!vc8U!vc1!v$EU!v$CN!v$5!ti>OQ3hfV!ti42f0!s<,!ti6@f2!$1}$!tp6V!tpCOf2!tp1!wjGa!wjDa!wjD!uv6QQ3hfX!uv44f0!s<,!uv52h!uo7X!uoCQ!#EG+!tX5RQ3hfY!tX45f1!s<,!|x21Q!|j-1Q!|\%!tt-i!tt7Y!ttCR!#E\&!w]Ge!w]De!#K4PTQ3hf[!u}47f3!s<,!u}24!u}/4!u}4!$2/$!zk:\!v+CU!#Ex&!tA05!tA/5!w@5n!t:7]!t:CV!#Ep$!w>Gi!w>Di!w>C!uC+7!uC/7!v^7<!v^<`!uJCY!#FM$!su0=!su<a!suCZf=O!#A?Gm!v?Dm!#FEM!t~;c!t~C]f@O3!$>o%1@f^!#^G,3O1!#;L$41O2S42!sI$!wJ$!$Mv&!$-4&S4!si-nQ41O2Q43fmQ42fEQ41g01FfS44!#fd$p,1aO2S45Q24!ty$26O2S46!x_'6Q15O1S47Q41Q41O3S48!sB&47!#`703O1!ts+9!sR&:!sR77!sM+;!sM&<!sM74!sM+=!sM&>!sM7Q!sM+?!sM&@!sM63_!sM+A!sM&B!sM,33!s:$!s7-4!s73l!s\&C!s:,2C!s:&D!v093_O1S4E!tG+F!sU&G!sU79!sM+H!sM&I!w-:8!w--J!sR&K!tx-5!u12!sc/!$@,$!sc&L!sc&M!sR72Q1J!sR-N!sR&O!tc:!sR/P!sR&Q!s~:M!sR-R!sR&S!sR7e!sM+T!sM&U!sy:R!sy-V!sR&W!ty:!sR/X!sR&Y!s~93c!sR-Z!sR&[!x\:!sR/\!sR&]!s~:`!sR-^!wv>!sO0_!sO<2Q4E!sO-`!sx>!sO0a!sO&[!#5,$!s$7S4b!sC?cO2S4dQ45Q46Q!#3[$1y!$vr'4eQ24!$El&6O2S4fQ4dQ4eQ4f!#6j$!#4k&1Q1_g01GCS4gQ48Q4cQ2\Q47Q!#5F$hO3i2V2H!#r>$Vi2W2H!#6|$W!s+$E!$6+&5i2X2H!$,W$X!s+$Ap,2HaO5g01G]S4i!s{%Q3gO3eS4jO2O6!#Ud$4!#7o$41Q44!uG&3NQ!#5E-3i!vw+!#50$!#4g$!|O%!|%%!{[%!{5%!zl%!zF%!yx%!yR%4]!w8>S4kO2S4l!vq,!vL$Q4l!vU;Q!vP&kQ4hO!v?&!v98!v36Q!v-,|!v-$m!v-%!#:k&AQ!$|}0!#9O'_Q3iO!#9|-Q1{!#9x&fWQ1@fB!sH$f1!vT$!vo-!vi%41Q3iO3S4n!v}0!s:%o!sN-9!s:$!s7-;!s73L!s73N!s73P!s73R!s73T!s73V!s73X!s73Z!s73\!s7&!xI:S4!{x$qO2S4r!xL4r!{{>H4S4sQ4nQ4q!xZ$oQ4p!|+&3i!$2_$!xdX3i!xd%!xa1BQ1GO2!#fV$!uS%1=f?!#C|-?Q3~!#B6/!#B,2EfAfi!#Hd3!#@7&!sA,O!#^-,3jQ1IO3S4t!#D+/0!$Eo$4uQ1@fr!s3$O3!sH34O2S4v!sH&4!sH75O2S4w!sH&5!#XL+HNS4xfE!#rg0i2Y2r!{2%YS4yO2f7!up&@!u}%!{l%3}!t-$!up0cQ3hfj!uq4Ff0!s<,!vY@Hf2fl!vY=l!#Pu1!vK-!vA%u!vN&z!uz/!v:%u!vG&!#kw/!v3%u!v@&|!v6$Q4xfH!v11!v'%O2i2Z2M!$tg$Z!s:$US4}!u92bQ3h!xR,S4~!y-,Q3}!xl/g01J;fFQ1@fs!$XO$50!s3&xO2S51!s3&zO2S52f4f3O!$Lp$ZfAf0f=O!$Lx$A!$[F$!wh'~!wh,~Q!tl+!tU1~!tU2L1fFQ50Q51Q!t7C!$^G,2!s/$!s'$!xA>Df@fh!xA=h!{t8^!{t$!{,2!$YB&q!s0$!sE5x!sE+x!sE7z!sE+z!#K;&4xfD!xX9!uG&4y!#MVFt!#MVCt!#^RF!s}3GfCfk!vX=k!{sCt!#363!{p%t!#3+3!{m%t!~z,Q4xfG!v81!tn5HfD!}c61!}c:!xH&u!xH51!#{M$!}k1!s>%4O2Q4!#~k55O2Q!}e0!#}{,!wxGx!wxDx!#Z%PJfFfn!v&4!$pv&!sA,!v&0w!v&54!#~Q'x!#8<64!#~f'x!#8964!v8%!sE%!x:/K!#}U-!tP-x!tP55!tP+y!tP75!tP+y!tP75!tP+y!tP1L!#}F+!wgG|!wgD|!#W9H3y!uY58!uY+|!uY78!uY+|!uY78!uY+|!uY1O!#}7+!sW09!t=+}!t=79!t=+}!t=79!t=+}!t=1P!#}2&!vnFp+01A!vqC!sK$!#[/K;!uL'p+01@!uO7<!uO'!tL%!uR6<!uR'!sH&!uU/S!#}r&!sX0=!sz/B!sz7=!sz/B!sz1T!#}s$!vOJE!vOGE!#^XM!u1-D!u143s!sA&E!u&1W!#}l$!sO-t!sO&F!sO1XfAO3!uQJI!uQG!$|nI3v!t^&H!t^1[fDO3Q!$|oDp+01L!t^GL!t^>fE!$|o<p+01!$|r;F!$|rBF!#cW%r!s>&!tY$KfF!tY4!{&%!$|q2p+01!$|t2S53!tN+E!$|w&+01A!sG,4!tT2E!$|{$55!tW$S56!tZ,JfEO2S57!$|~&!~I%}O3S58O2S59O2g01MfS5:Q1cQ!tJ-y!$9K5!t~%33O2S5;!s6,4O2S5<!s6,5O2S5=!$9Z+S5>Q54fuQ!t3&>!t3+\fX!uR0Q54fTfAO6!$}Z$56Q59!#S_+\!u^&!un%?!#Sb%r!#f\'5@!sR'!$~q4!t4&!#h22S5AO2O2Q!sa%!$Ki'q!s1,?!sw3!%24$!tF$i2[1l!tK$[!%$;&rO2Q5Af}O6Q5?fLO6Q55f0Q1l!#U?81lO3S5B!#U'/!s:%C!#U-/!s:%!#d{,4=!s:&E!s:-?!s:&F!s:-A!s:&!#e0-l!s:&H!s:,3!s:%!s7,2C!s723q!s73o!s724F!s73H!s73J!s73L!s73N!s73P!s73R!s73T!s73V!s73X!s73Z!s73\!s73^!s73_!s73`!s73a!s7&!#ai=!s$1S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5P!#X_25P!#^,<sQ5BQ5O!s/$CQ5N!s/$DQ5M!s/$EQ5L!s/$FQ5K!s/$GQ5JQ4gQ5HQ5I!#Y/%1lO2O3!s$/!#Y9W1lQ4x!#Y9&2mQ57Q58!vF$iQ47f0g01OQ!v^01f!#mn0i!s6149!s62;!sV23!s624!s625!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!yEBQ!#86'Hf2!#>b'Mf2O2O3!#<W$!v[%!$]<$QBS5Q!s8%Q47!sc,Jf0!sc+Of0O2!#65%C!#6^+`!#gx$5R!#6^/!sX%!sA$!#6h+S!s\,}!s\&TQ!s<-p+01N!s?&U!s?$\Q1=Q5UO2Q5Tfd!tl$!#h/$5RfO!s5$!#e6%@fI!#h>$4!#h>8!#h,/>!s+$@!s+$!#6D,1l!#h\+C!s+$!#69,3q!#lr13o!sT,G!s+$I!s+$KQ!#lO?5VO2S5W!}U4W!#h\A5V!#h\_!|c+f3f0!#Z&%!#[,$!uG,if2!z$09!s62;!s6133!s624!s625!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!|HC!v//3!v/2!s61;!s6133!s624!s625!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!v/@Q!~j-!#K3+Of4!#3O/3if4O3Q!#3J$3!#7p$!s^'L!#3J,Q!#3J6I!#3@4Q!#kO%!#3@$!sO5Q1If0!%C92I!t5+P!se$p+01N!~{%K!s7$fCO6f5!{f;49!u:$!xM/4!xM2!s614!s625!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!xMA!uu/5!uu25!uu2!s614!s625!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!uu>Q!zb-6!zb-6!#;k09f6!{B+49Q!{B/N!{B-S!#;f8dQ49O2S5X!{L5S!sA$!#;f+Y!#;P/B!s_&ZQ!s?2R!s?&[!s?$!#;i$[O2Q5Zfh!to$!#JR649O3S5\!x^/!s:&!$&1,4;!s:&^!s:-=!s:&_!s:-?!s:&`!s:-A!s:&a!y&-3!s:$!s7-4!s73l!s\&b!s:,2C!s:&c!t+-F!s:&d!s:-H!s:&e!s:-J!s:&f!t2-5!tC24L!sK&g!s:-N!s:&h!s:-P!s:&i!s:-R!s:&j!s:-T!s:&k!s:-V!s:&l!s:-X!s:&m!s:-Z!s:&!#}N,4\!s:&!#}N-^!u;3_!s73`!s73a!s7&!$,d>5p!sA=qO2S5rO2S5s!#@>3s!#Jm?\Q5rQ4gQ5]Q5q!$,O&!zs$t!#J9[49!$,:$!#D-$XfS!{R3!{D/3i!va&u!s@$!{J$!{<%!xc%!xU%!xG%!x9%!x'%!wu%!wg%!wY%5o!v_:S5vO2S5wO2S5xO2S5y!vC4y!vCCx!s/$uQ5w!vL'vQ!vA%!vC^!$#i+@fM!w=$f8!vJ9!v60!~>$!~0%!}z/1l!ym+!}[%!}M/3q!z223o!sT,!}a$!}S%5fQ!z#?zO2S5{O2S5|!vb4|!vbC{!vY'zQ!yta!#GJ+7!#>b;;f6!ue03!s624!s625!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!#;[>!uc/7!uc2!s614!s625!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!uc<Q!#=^,8!#=^,8!#>>0;f8!#>>+;Q!#>>-P!#>>,U!#>>8fQ4;O2S5}!#>>4U!sA$!#>>+~!#=}/D!s_%60Q!s?2T!s?&1!s?$\Q1=Q61O2Q60fj!to$!#>>7;O3S6!#Cv/!s:&!vP/;!s:&4!s:-=!s:&5!s:-?!s:&!t2/A!s:&7!y$-3!s:$!s7-4!s73l!s\&!$=l,2C!s:&9!t+-F!s:&!$L/,4H!s:&;!s:-J!s:&!$L0,35!tC24L!sK&=!s:-N!s:&!$LB,4P!s:&?!s:-R!s:&!$LC,4T!s:&A!s:-V!s:&!#e}-X!s:&!#e}-Z!s:&!#e}-\!s:&!#e}-^!u;3_!s73`!s73a!s7&!#>>>6F!s?;GO2S6HO2S6IO2S6J!#7@26J!#7@>62Q6I!s/$3Q6HQ4gQ64Q6G!#>J&!{#$K!#;/^;!#>L-}fU!{`3!{R/3i!vo&L!s@$!vB$!{J%!xq%!xc%!xU%!xG%!x9%!x'%!wu%!wg%6E!vm8S6MO2S6NO2S6OO2S6PO2S6Q!vQ4Q!vQCP!s/$LQ6O!vZ'N!vZ'MQ!vO'!vQ^!#>Z-O!wM$f:!vX9!vD0!~Z$!~L%!~>/1l!z1+!}w%!}i/3q!zN23o!sT,!}}$!}o%6<Q!zC=RO2S6SO2S6TO2S6U!vp4U!vpCT!vg'S!vg'RQ!z8c!#>h+9!#_4;3f8!#5P0!s625!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!#;s<!uQ/!#O;1!s625!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\f!#Lu>Q!#=d,:!#=d,:!#]x03f:!#]x+3Q!#>D-R!#>D,W!#>D-fEf;!y7<4!sw$!vT/:!vT2!s61N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!vT;!u?/!~E15!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\f!#;L<Q!x3-<!x3-<!xk14f<!xk,4Q!xk/T!xk-Y!xk0Cf=!xk<5!sw$!vB/!s61N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!vB9!u,/=!u,2!s61N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!u,6Q!wg->!wg->!xG15f>!xG,5Q!xG/V!xG-[!xG0Af?!#P/;L!sw$!v0/!s61P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%[!x5?4Lf?!ts2!s61P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%[!w{=Vf@!wC-@!#NO0Lf@!#NO+LQ!w{/X!w{-]!#NO8nQ4LO2S6V!#NO4]!sA$!#NO'6W!#N6/L!s_&XQ!s?2\!s?&Y!s?$!#NO$YO2Q6Xfr!to$!#NO7LO3S6Z!s:-9!s:&!$iF,4;!s:&!#f7-=!s:&!#f7-?!s:&!#f7-A!s:&!#f7,33!s:&!#f7,34!s:&!#f7-l!s:&!#em1!s:$!#em1!s:$!#em1!s:$!#em1!s:$!#em1!s:$!#e\-L!s:&!#e\-N!s:&!#e\-P!s:&!#e\-R!s:&!#e\-T!s:&!#e\-V!s:&!#e\-X!s:&!#e\-Z!s:&!#e\-\!s:&p!s:-^!s:$!s7-_!s73`!s73a!s7&!#BL;S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71!#G\271!#G\?ZQ70!s/$[Q6~!s/$\Q6}!s/$]Q6|!s/$^Q6{!s/$_Q6z!s/$`Q6y!s/$aQ6x!s/$bQ6w!s/$cQ6v!s/$dQ6u!s/$eQ6t!s/$fQ6s!s/$gQ6rQ4gQ6hQ6!#gY'LO2S72O3S7!$2y/!s$3!#I>XL!#PP,6Vf]!}a3!}S/3i!xg%7!#L~$!}Y$!}K%!zi%!z[%!zM%!z?%!z1%!y{%!ym%!y_%6p!xe6S75O2S76O2S77O2S78O2S79O2S7:!x'4:!x'C9Q4sQ74Q78!x4&77!x4&76!w%&75Q72!v_f!#P^-W!wv$fB!vf9!vR0]!s+$^!s+$!#4M,1!#3}%7!#P#$b!s+$!#h=1!sF$!#Z|-o!s:&!#Tx$d!s+$e!s+$fQ!|O$7>O2S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7K!wJ4K!wJCJ!wA'I!wA'H!s/$]Q7G!s/$^Q7F!s/$_Q7E!ww$;Q7D!s8$bQ7C!s/$cQ7B!sA$<Q7A!s/$=Q7@!sA$dQ7?!s/$eQ7>Q!|X&rQ!|6y!#RN+A!#A/;Nf@!#?&1!s61R!s62T!s62V!s62X!s62Z!s62\!s6%!#?&4!ta/A!ta2!s61R!s62T!s62V!s62X!s62Z!s62\!s6%!ta2Q!#@',B!#@',B!#@c0NfB!#@c+NQ!#@c-Z!#@c,_!#@c8pQ4NO2S7L!#@c4_!sA$!#@c'7M!$;v2!s_$NQ!s?2^!s?&O!s?$\Q1=Q7OO2Q7Nft!to$!#@c7NO3S7P!s:-9!s:&!%,R,4;!s:&R!s:-=!s:&!%,N,4?!s:&T!s:-A!s:&!%,O,33!s:&V!s:-4!s:&!%,K,3l!s:&X!s:,2C!s:&!%,G,4F!s:&!#B{-H!s:&!#B{-J!s:&!#yn-5!s:&!#B{-L!s:&!#B{-N!s:&!$&4-P!s:&!$&4-R!s:&!#B{,4T!s:&!#B{,4V!s:&!#B{-X!s:&!#B{-Z!s:&!#B{-\!s:&!#B{,4!xm$!{C/_!s73`!s73a!s7&!#@c9S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7w!#7=3w!#7=>7PQ7v!s/$QQ7u!s/$RQ7t!s/$SQ7s!s/$TQ7r!s/$UQ7q!s/$VQ7p!s/$WQ7o!s/$XQ7n!s/$YQ7m!s/$ZQ7l!s/$[Q7k!s/$\Q7j!s/$]Q7i!s/$^Q7hQ4gQ7_Q7g!#@o&!|q$xO3O3S7y!#7atN!#@q,7Lf_!}o3!}a/3i!xu&z!s@$!}g$!}Y%!zw%!zi%!z[%!zM%!z?%!z1%!y{%!ym%7f!xs4S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82!x9382!x9B81!s/$zQ80!xB'~!xB'}!w7'|!w7'{Q!w+%!vmd!#A#-Y!x-$fD!vt9!v`0S!s+$T!s+$!%;:-!#4A%8!|V$!#4G$!#49-3q!sF&!#w7,3o!s:&5!sT$Z!s+$[!s+$\Q!|h$86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8C!wU4C!wUC!#@7$QQ8!#@7$RQ8@!s/$SQ8?!s/$TQ8>!s/$UQ8=Q4sQ83Q8<!s8$XQ8;!s/$YQ8:!sA$4Q89!s/$5Q88!sA$ZQ87!s/$[Q86!s/$\Q7iQ!|Dy!#A#+C!#A#;PfB!#?41!s61T!s62V!s62X!s62Z!s62\!s6%!#?42!tO/C!tO2!s61T!s62V!s62X!s62Z!s62\!s6%!tO0Q!#?{,D!#?{,D!#@[0PfD!#@[+PQ!#@[-\!#@[,a!#@[8rQ4PO2S8D!#@[4a!sA$!#@['8E!#@B/P!s_&FQ!s?2`!s?&G!s?$\Q1=Q8GO2Q8Ffv!to$!#@[7PO3S8!$c5,49!s:&!%I@,4;!s:&J!s:-=!s:&!%I<,4?!s:&L!s:-A!s:&!%I#,33!s:&N!s:-4!s:&!%H{,3l!s:&!#7h,2C!s:&!#BK-F!s:&!#BK-H!s:&!#BK-J!s:&!#BK,35!s:&!#4`,4L!s:&!#BK,4N!s:&!#BK,4P!s:&!#BK,4R!s:&!#BK-T!s:&!#BK-V!s:&!#BK-X!s:&!#^H-Z!s:&!#BK-\!s:&!#BK-^!s:$!s7-_!s73`!s73a!s7&!#@[7S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2S8gO2S8hO2S8iO2S8jO2S8kO2S8lO2S8mO2S8nO2S8oO2S8p!#6t3p!#6t>8HQ8o!s/$IQ8n!s/$JQ8m!s/$KQ8l!s/$LQ8k!s/$MQ8j!s/$NQ8i!s/$OQ8h!s/$PQ8g!s/$QQ8f!s/$RQ8e!s/$SQ8d!s/$TQ8c!s/$UQ8b!s/$VQ8a!s/$WQ8`Q4gQ8XQ8_!#@g&!|}$q!#7+$S8r!#7KtP!#@i,8Dfa!}}3!}o/3i!y'&s!s@$!}u$!}g%!{,%!zw%!zi%!z[%!zM%!z?%!z1%!y{%8^!y%2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{!xG4{!xGCz!s/$sQ8y!s/$IQ8x!s/$JQ8w!wE'v!wE'u!wE'tQ!w:'!v{d!#@w-[!x>$fF!w&9!vn0K!s+$L!s+$!%W--!#4]&|!s@$P!s+$!#4U,3q!sF&}!s:-o!s:&~!sT$R!s+$S!s+$TQ!}%$90O2S91O2S92O2S93O2S94O2S95O2S96O2S97O2S98O2S99O2S9:O2S9;O2S9<O2S9=!w`39=!w`B9<!wW&9;!wW&9!#@A$KQ9!#@A$LQ98!s/$MQ97!s/$|Q96!s/$PQ95!s/$QQ94!s/$}Q93!s/$~Q92!s/$RQ91!s/$SQ90!s/$TQ8bQ!|Ry!#@w+E!#@w;RfD!#?>1!s61V!s62X!s62Z!s62\!s6%!#?>0!t=/E!t=2!s61V!s62X!s62Z!s62\!s6%!t=-Q!#?s,F!#?s,F!#@S0RfF!#@S+RQ!#@S-^!#@S,c!#@S8tQ4RO2S9>!#@S4c!sA$!#@S'9?!$Z=2!s_$@Q!s?2b!s?&A!s?$\Q1=Q9AO2Q9@fx!to$!#@S7RO3S9!$~&0!s:%!$~&0!s:%!$~&0!s:%!$~&0!s:%!$~&0!s:%!$~&,33!s:&!#7&-4!s:&!#As,3l!s:&!#As,2C!s:&!#As-F!s:&!#As-H!s:&!#3l,4J!s:&!#As-5!s:&!#As,4L!s:&!#]@-N!s:&!#As-P!s:&!#As-R!s:&!#As-T!s:&!#]@-V!s:&!#As-X!s:&!#As-Z!s:&!#As-\!s:&!#As-^!s:$!s7-_!s73`!s73a!s7&!#@S5S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9k!#6S3k!#6S>9BQ9j!s/$CQ9i!s/$DQ9h!s/$EQ9g!s/$FQ9f!s/$GQ9e!s/$HQ9d!s/$IQ9c!s/$JQ9b!s/$KQ9a!s/$LQ9`!s/$MQ9!t:%NQ9^!s/$OQ9]!s/$PQ9\!s/$QQ9[!s/$RQ9ZQ4gQ9SQ9Y!#@_&!}1$l!#6n&S9m!#75tR!#@a,9>fc!~33!}}/3i!y9&n!s@$!~'$!}u%!{;%!{,%!zw%!zi%!z[%!zM%!z?%!z1%9X!y70S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2S9!#_e39w!xUCv!s/$nQ9u!s/$CQ9t!s/$DQ9s!wS'r!wS'q!wS'p!wS'oQ!wH,!w1d!#@o-]!xN$fH!w89!v|0E!s+$F!s+$!%4M0!wV%x!s@$J!s+$!%q|-q!sF&y!s:-o!s:&z!sT$L!s+$M!s+$NQ!}B%{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9!wk3:9!wkB:8!wb&:7!wb&:6!s/$EQ:5!s/$FQ:4!s/$GQ:3!s/$xQ:2!s/$JQ:1!s/$KQ:0!s/$yQ9~!s/$zQ9}!s/$LQ9|!s/$MQ9{!s/$NQ9]Q!|`y!#@o+G!#@o;TfF!#?H1!s61X!s62Z!s62\!s6%!#?H-!t'/G!t'2!s61X!s62Z!s62\!s6%!t'+Q!#?k,H!#?k,H!#@K0TfH!#@K+TQ!#@K-`!#@K,e!#@K8vQ4TO2S::!#@K4e!sA$!#@K':;!$\J2!s_$<Q!s?2d!s?&=!s?$\Q1=Q:=O2Q:<fz!to$!#@K7TO3S:!$YH-9!s:&!$YH-;!s:&!$YH-=!s:&!$YH-?!s:&!#AC-A!s:&!#AC,33!s:&!%14-4!s:&!#AC,3l!s:&!#AC,2C!s:&!~x-4F!s:&!#\8-H!s:&!#\8-J!s:&!#AC,35!s:&!#AC-L!s:&!#AC-N!s:&!#AC-P!s:&!#AC,4R!s:&!#AC-T!s:&!#AC-V!s:&!#AC-X!s:&!#AC-Z!s:&!#AC-\!s:&!#AC-^!s:$!s7-_!s73`!s73a!s7&!$/S4:UO2S:VO2S:WO2S:XO2S:YO2S:ZO2S:[O2S:\O2S:]O2S:^O2S:_O2S:`O2S:aO2S:bO2S:cO2S:dO2S:eO2S:fO2S:gO2S:h!#623h!#62>:>Q:g!s/$?Q:f!s/$@Q:e!s/$AQ:d!s/$BQ:c!s/$CQ:b!s/$DQ:a!s/$EQ:`!s/$FQ:!sw%GQ:^!s/$HQ:]!s/$IQ:\!s/$JQ:[!s/$KQ:Z!s/$LQ:Y!s/$MQ:X!s/$NQ:W!s/$OQ:VQ4gQ:PQ:U!#@W&!}=$i!#6X+S:jO!#6wsT!#@Y,::fe!~A3!~3/3i!yG&k!s@$!~9$!~'%!{I%!{;%!{,%!zw%!zi%!z[%!zM%!z?%:T!yE-S:lO2S:mO2S:nO2S:oO2S:pO2S:qO2S:rO2S:sO2S:tO2S:u!xc4u!xcCt!s/$kQ:s!s/$?Q:r!s/$@Q:q!wa'p!wa'o!wa'n!wa'm!wa'lQ!wV/!w?d!#@g-!|u$2fJ!wF9!w20A!s+$B!s+$!#5e,1!#5=&v!s@$F!s+$!#OR-q!sF&w!s:-o!s:&x!sT$H!s+$I!s+$JQ!}[%yO2S:zO2S:{O2S:|O2S:}O2S:~O2S;0O2S;1O2S;2O2S;3O2S;4O2S;5O2S;6O2S;7!wv3;7!wvB;6!wm&;5!wm&;4!s/$AQ;3!s/$BQ;2!s/$CQ;1!s/$vQ;0!s/$FQ:~!s/$GQ:}!s/$wQ:|!s/$xQ:{!s/$HQ:z!s/$IQ:y!s/$JQ:ZQ!|ny!#@g+I!#@g;VfH!#?R1!s61Z!s62\!s6%[!#@U5VfI!sq2!s61Z!s62\!s6%[!#@C2`fJ!#?c,J!#@C0VfJ!#@C+VQ!#@C-b!#@C,g!#@C8xQ4VO2S;8!#@C4g!sA$!#@C';9!#@&/V!s_&:Q!s?2f!s?&;!s?$\Q1=Q;;O2Q;:f|!to$!#@C7VO3S;!$?H,49!s:&!$s5-;!s:&!#@k-=!s:&!#@k-?!s:&!#@k-A!s:&!#@k,33!s:&!#P1-4!s:&!#@k-l!s:&!#@k,2C!s:&!#[0-F!s:&!#[0-H!s:&!#@k-J!s:&!#[0-5!s:&!#@k-L!s:&!#u}-N!s:&!#@k-P!s:&!#@k-R!s:&!#@k-T!s:&!#@k-V!s:&!#@k-X!s:&!#@k-Z!s:&!#@k-\!s:&!#@k-^!s:$!s7-_!s73`!s73a!s7&!$-}2;SO2S;TO2S;UO2S;!ym$WO2S;XO2S;YO2S;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;fO2S;g!#5i3g!#5i>;<Q;f!s/$=Q;e!s/$>Q;d!s/$?Q;c!s/$@Q;b!s/$AQ;a!s/$BQ;`!s/$CQ;!sn%DQ;^!s/$EQ;]!s/$FQ;\!s/$GQ;[!s/$HQ;Z!s/$IQ;Y!s/$JQ;X!s/$KQ;W!s/$LQ;V!s/$MQ;U!s/$NQ;TQ4gQ;OQ;S!#@O&!vZ$h!#6B-S;iO!#6asV!#@Q,;8fg!~O3!~A/3i!yU&j!s@$!~G$!~9%!{W%!{I%!{;%!{,%!zw%!zi%!z[%!zM%;R!yS+S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;!#@T3;u!xqCt!s/$jQ;s!s/$=Q;r!s/$>Q;q!wo'p!wo'o!wo'n!wo'm!wo'l!wo'kQ!wd1!wMd!#@_-!|o$2fL!wT9!w@0?!s+$@!s+$!#6%,1!#5Y&v!s@$D!s+$!#O>-q!sF&!#@_1!s:$x!sT$F!s+$G!s+$HQ!}t%yO2S;zO2S;{O2S;|O2S;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<!#@_3<7!x%B<6!wx&<5!wx&<4!s/$?Q<3!s/$@Q<2!s/$AQ<1!s/$vQ<0!s/$DQ;~!s/$EQ;}!s/$wQ;|!s/$xQ;{!s/$FQ;z!s/$GQ;y!s/$HQ;YQ!||y!#@_+K!#@_;XfJ!#?\1!s61\!s6%[!#@M3XfK!s_2!s61\!s6%[!#@;0bfL!#?[,L!#@;0XfL!#@;+XQ!#@;-d!#@;,i!#@;8zQ4XO2S<!#@;5i!sA$!#@;'<!#?z0X!s_&:Q!s?2h!s?&;!s?$\Q1=Q<;O2Q<:f~!to$!#@;7XO3S<!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1X!#@;2X!#@;2X!#@;2X!#@;3S<SO2S<TO2S<UO2S<VO2S<WO2S<!yu$YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`O2S<aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<gO2S<!#Y^3<!#Y^?<<Q<g!s/$=Q<f!s/$>Q<e!s/$?Q<d!s/$@Q<c!s/$AQ<b!s/$BQ<a!s/$CQ<`!s/$DQ<!sw%EQ<^!s/$FQ<]!s/$GQ<\!s/$HQ<[!s/$IQ<Z!s/$JQ<Y!s/$KQ<X!s/$LQ<W!s/$MQ<V!s/$NQ<U!s/$OQ<TQ4gQ<PQ<!#@G'!v^$!#6:1S<!#P+uX!#@I,<8fi!~]3<!#@I1!yc$k!s@$!~U$!~G%!{e%!{W%!{I%!{;%!{,%!zw%!zi%!z[%<!#@I&S<lO2S<mO2S<nO2S<oO2S<pO2S<qO2S<rO2S<sO2S<tO2S<uO2S<vO2S<!#sX3<w!y#Cv!s/$kQ<u!s/$=Q<t!s/$>Q<s!w}'r!w}'q!w}'p!w}'o!w}'n!w}'m!w}'lQ<i!w[r!#@W-c!x~$fN!wb9!wN0?!s+$@!s+$!#@W1!x$$x!s@$D!s+$!#@W1!sF$!#sy1!s:$z!sT$F!s+$G!s+$HQ!~5%{O2S<|O2S<}O2S<~O2S=0O2S=1O2S=2O2S=3O2S=4O2S=5O2S=6O2S=7O2S=8O2S=!#sy3=9!x4B=8!x'&=7!x'&=6!s/$?Q=5!s/$@Q=4!s/$AQ=3!s/$xQ=2!s/$DQ=1!s/$EQ=0!s/$yQ<~!s/$zQ<}!s/$FQ<|!s/$GQ<{!s/$HQ<ZQ!}2y!#@W+M!#@W;Zf!$ww0\f!$wv+!sM0M!sM2M!sM&Q!#?S,N!#?S,N!#@30ZfN!#@3+ZQ!#@3-f!#@3,k!#@38|Q4ZO2S=!#re5k!sA$!#@3'=!#rL0Z!s_&<Q!s?2j!s?&=!s?$\Q1=Q==O2Q=<p+01A!tr$!#@67ZO3S=!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1Z!#@62Z!#@62Z!#@62Z!#@61S=UO2S=VO2S=WO2S=XO2S=YO2S=!yv$[O2S=\O2S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2S=eO2S=fO2S=gO2S=hO2S=iO2S=jO2S=!$4A3=!$4A?=>Q=j!s/$?Q=i!s/$@Q=h!s/$AQ=g!s/$BQ=f!s/$CQ=e!s/$DQ=d!s/$EQ=c!s/$FQ=b!s/$GQ=a!s/$HQ=`!s/$IQ=!t:%JQ=^!s/$KQ=]!s/$LQ=\!s/$MQ=[!s/$NQ=Z!s/$OQ=Y!s/$PQ=X!s/$QQ=W!s/$RQ=VQ4gQ=SQ=!#s4'!vl$!$0C3S=!$'3uZ!#@D,=:fk!~k3=!#s:1!yq$n!s@$!~c$!~U%!{s%!{e%!{W%!{I%!{;%!{,%!zw%!zi%=!#s:$S=oO2S=pO2S=qO2S=rO2S=sO2S=tO2S=uO2S=vO2S=wO2S=xO2S=yO2S=zO2S=!$N_3={!y5Cz!s/$nQ=y!s/$?Q=x!s/$@Q=w!x3'v!x3'u!x3't!x3's!x3'r!x3'q!x3'p!x3'oQ!x$5!wid!#@R-e!y6$fP!wp9!w\0A!s+$B!s+$!#sd1!x6$|!s@$F!s+$!#sd1!sF$!$O>1!s:$~!sT$H!s+$I!s+$JQ!~N$>0O2S>1O2S>2O2S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><O2S>!$O>3>=!x?B><!x6&>;!x6&>:!s/$AQ>9!s/$BQ>8!s/$CQ>7!s/$|Q>6!s/$FQ>5!s/$GQ>4!s/$}Q>3!s/$~Q>2!s/$HQ>1!s/$IQ>0!s/$JQ=]Q!}@y!#@R+O!#@R;\f!$wU&!s;0O!s;$Q!#?N,P!#?N,P!#@-0\fP!#@-+!&Bg$!s^'h!#@-,m!#@-8~Q4\O2S>!$M:5m!sA$!#@-'>!$Ly0\!s_&@Q!s?2l!s?&A!s?$\Q1=Q>AO2Q>!sD$C!tr$!#@-7\O3S>!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1\!#@-2\!#@-2\!#@-2\!#@-/S>YO2S>ZO2S>[O2S>!yj$]O2S>^O2S>_O2S>`O2S>aO2S>bO2S>cO2S>dO2S>eO2S>fO2S>gO2S>hO2S>iO2S>jO2S>kO2S>lO2S>mO2S>nO2S>oO2S>!$f|3>!$f|?>BQ>o!s/$CQ>n!s/$DQ>m!s/$EQ>l!s/$FQ>k!s/$GQ>j!s/$HQ>i!s/$IQ>h!s/$JQ>g!s/$KQ>f!s/$LQ>e!s/$MQ>d!s/$NQ>c!s/$OQ>b!s/$PQ>a!s/$QQ>`!s/$RQ>!tg%SQ>^!s/$TQ>]!s/$UQ>\!s/$VQ>[!s/$WQ>ZQ4gQ>XQ>!$My'!w+$q!#5[4S>!$^:u\!#@<,>>fm!~y3>!$N'1!z#$s!s@$!~q$!~c%!|%%!{s%!{e%!{W%!{I%!{;%!{,%!zw%>!$N'$S>tO2S>uO2S>vO2S>wO2S>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?!%H^3?1!y@B?0!s/$sQ>~!s/$CQ>}!s/$DQ>|!x>'{!x>'z!x>'y!x>'x!x>'w!x>'v!x>'u!x>'t!x>&3[Q!x37!wtd!#@G-g!yC$fR!w{9!wg0E!s+$F!s+$!$Nn1\O3S?2!s@$J!s+$!$Nn1!sF$!#3/,3o!s:&4!sT$L!s+$M!s+$NQ!~d$?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2S?<O2S?=O2S?>O2S??O2S?@O2S?AO2S?B!xJ4B!xJCA!xA&?@!xA&??!s/$EQ?>!s/$FQ?=!s/$GQ?<Q4sQ?2Q?;!s8$JQ?:!s/$KQ?9!sA$3Q?8!s/$4Q?7!sA$LQ?6!s/$MQ?5!s/$NQ>bQ!}Ky!#@G+Q!#@G2[!#?}/hfR!#?E,R!#?}$n!+cI$000i2\2Hx!se$\f0O1n20!sB'!''l%!+c7'!sF:1!sF31!sF~!sF~!sF~!sF~!sFo!s+$CQ57eg01Q^!&m4,5;Q5<Q5=!zZ'6!+jJ-]2K!#EU$]i2^3U1!+]]$^!+jM<!sF$Ai2_2U9!s2$_!sR'!tj&!sR6`2U!s~%`!sREa2U!&qP$a!sREb2M!u3%b!sRC!s+$Y!sL7!+kp&c3EPI!~/$ci2d2T!+S[$di2e2T1!s2$ei2f2K!tk%fi2g2V!s2%g!vKEh3Hpc!s3$h!+moGZ!sLHU!uF=!tG'i2r!ts%i!sR?212Di2j2K!+BG$ji2k3S1!vy%k!s_+!uT<l3S1!+C7$l!wzEm3S1!ta%m!sSEn3S1!tb%n!sSEo2S!t#%o!v\Ci2p3M1!'rL$p!sSEq2r!tS%q!vcEr2EB!s2$r!s+$Fi2s5HimgM!s5$si2t2M!s2%t!sy$E!#7>'12T!'<L$!+B?0!sL$4i2u3R!v%&ui2v3R1!tm%vi2w2R!un%wi2x2R!sK%xi2y4regs!s4$yo").
Qed.
End RUN.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Theorem s9_adler32_z_null : S9_adler32_z_null_stmt.
Proof.
  intros regs m rom retw R1 Hret R11 R12.
  eexists. split; [|split].
  - stepz F_17170 D_17170.
    stepz F_17174 D_17174.
    stepz F_17178 D_17178.
    stepi F_1717c D_1717c; znorm.
    stepb_tk F_17180 D_17180 ltac:(condZ).
    stepb_tk F_171d4 D_171d4 ltac:(condZ).
    stepret F_171d0 D_171d0 retw ltac:(rwR; reflexivity).
    apply mst_refl.
  - gres. reflexivity.
  - apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps.
Qed.

(* [comment removed for export] *)
Lemma wrap_run : forall regs m rom (v : Z),
  getr regs 12 = Z_to_bv 64 v -> 0 <= v < two64 ->
  exists r, msteps RSEGS (mkst regs (0x17620 : word) m rom) (mkst r (0x1725c : word) m rom)
    /\ getr r 12 = Z_to_bv 64 (v mod 2 ^ 32)
    /\ r = regupd (regupd regs 12 (Z_to_bv 64 (v * 2 ^ 32))) 12 (Z_to_bv 64 (v mod two32)).
Proof.
  intros regs m rom v R12 Hv.
  eexists. split; [|split].
  - stepz F_17534 D_17534. stepz F_17538 D_17538. stepz F_1753c D_1753c. apply mst_refl.
  - gres. change (2 ^ 32) with two32. reflexivity.
  - reflexivity.
Qed.

Theorem s9_adler32 : S9_adler32_stmt.
Proof.
  intros regs m rom retw usp a adr v len R1 Hret R2 R10 R11 R12 Hv Hvl Ha Hadr Hnw Husp Hstk Hbelow Himg Hrd.
  destruct (wrap_run regs m rom v R12 Hv) as (r0 & M0 & S12 & Er0).
  assert (Hlen : 0 <= len) by (subst len; apply Z.mod_pos_bound; lia).
  rewrite Hvl in S12.
  assert (G : forall x : reg, x <> 12%bv -> getr r0 x = getr regs x).
  { intros x Hx. subst r0. rewrite !getr_other by (exact Hx). reflexivity. }
  destruct (adler32_z_run m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd r0
              ltac:(rewrite G by (intros E; discriminate E); exact R1)
              ltac:(rewrite G by (intros E; discriminate E); exact R2)
              ltac:(rewrite G by (intros E; discriminate E); exact R10)
              ltac:(rewrite G by (intros E; discriminate E); exact R11) S12)
    as (r & m' & M & V & K & Fm).
  exists r, m'. split; [|split; [exact V | split; [|exact Fm]]].
  - eapply msteps_trans; [exact M0 | exact M].
  - intros x Hx. rewrite (K x Hx). apply G. intros ->. cbv in Hx. intuition discriminate.
Qed.

Theorem s9_adler32_null : S9_adler32_null_stmt.
Proof.
  intros regs m rom retw R1 Hret R11 R12.
  destruct (wrap_run regs m rom 0 R12 ltac:(lia)) as (r0 & M0 & S12 & Er0).
  assert (G : forall x : reg, x <> 12%bv -> getr r0 x = getr regs x).
  { intros x Hx. subst r0. rewrite !getr_other by (exact Hx). reflexivity. }
  destruct (s9_adler32_z_null r0 m rom retw ltac:(rewrite G by (intros E; discriminate E); exact R1) Hret
              ltac:(rewrite G by (intros E; discriminate E); exact R11) S12) as (r & M & V & K).
  exists r. split; [|split; [exact V|]].
  - eapply msteps_trans; [exact M0 | exact M].
  - intros x Hx. rewrite (K x Hx). apply G. intros ->. cbv in Hx. intuition discriminate.
Qed.
End FXG.
