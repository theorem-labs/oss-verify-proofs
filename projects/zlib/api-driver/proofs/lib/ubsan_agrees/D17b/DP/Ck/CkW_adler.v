(* mmap-port CkW_adler (CK_P): checksum_fuzzer's S0Fuzz_adler moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
(* reloc_lits: moved to the unpatched link (          ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzAdlerLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Ck Require Import CkWBase CkWCode CkWIface CkW_adlerA CkW_adlerB.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_CkW_adler () := KReplay.lz_vm "##dTC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!tMD!ub>1Z!u[/!tk-4True01C!t'@4BvWf!sIA7Z_to_bvC56Stdlib6ZArith6BinInt1Z6eq_dec!v@26Specif7sumbool!v`/!u960C!u973not!w?:x!wY49Datatypes6option!w{:3and00I!w|V6CatSim6msteps00C:!sjU5WorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!yyamkstC9!shU3cks7CkModel?adler32_z_model!t`W7FuzzMem8bytes_at!yh=to_nat!t3W<RefMemcpyLib8keeps_c!v_X5Frame9frame_modK!z,;4list02!zM<4prod00K!sFA1!v+<3sub!tKB1!|M88eq_ind_r!t%<2le!#3`?!tc=2l!x,=3addI!u#A!#64`3rdn!v0<3nat!#5i3!sE21K!#3BB1C;!toU4D17b2DP2Ck:CkW_!|C$A6a1_run!#4;7!#7K$0I4!vi&9micromega:ZM!s1';!v~%!tS$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKin!xr>uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!#=V72eq01!va=!#<C$K!sFA1!tZA=!tZ0C!yQ<4find!#8A^7byte_at!u_:x!}G4!#=A,1!#7c\>!#7c'_reflC<!~1`9!~1+3FXG2M1!svp6M1_img!#3}a7CkWBase6img_ok!tpp;M1_readable!t#p8M1_bytes!#51?2!#4kE8!sJF5!#32D2!#32H5!#9<C2!|b6;ZifyClasses;rew_iff_re!#H-=of_n!#Ad=3max!t6B5mkrel!#>c8!tM%fl!siB6mkapp!uGC3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#=Z?0!t6?@!vR%_!#Dw$_eq!v\<8max_sp!#L-3!#4J%or!#:F7!#=4:!yPE5Psatz06!sOK2!tLN1!|O@3!|'F6!sJF3!|+I1!sqF7!}BE3!sIE4!x%85False00C=!#4Ym3RUN7pro_run!#Mjb4lo16!skdhi16!#=1[Lib6lkeeps!#7wo4LPRO!#GgkB8body!w8$!syl2KP!#5d77and_i!#Bp:or!#B0,5Lists4List2In!sW<2!vxrEPI!{8t9epi_short!t%t8epi_longC!#Yg\<!#Yg$_trans!#Ukc<callee_saved!xs86!#S>$!#@rsframe".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler32_z_model lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : FPState}.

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

  Ltac sd_z F D az oktac :=
    chain_step;
    [ reflexivity
    | eapply step_sd_at with (a := Z_to_bv 64 az);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
      | gres; rwR; reflexivity
      | oktac ]
    | step_simpl ].

  Ltac ld_z F D vv az R :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with az by lia end; exact R
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  Lemma pro_run : forall regs,
    getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len -> len <> 1 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x0)%Z)) : word) m rom)
                           (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x78)%Z)) : word) (M1 m usp (getr regs 8) (getr regs 9) (getr regs 18)) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 32) /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a)
      /\ lkeeps LPRO regs r.
  Proof.
    intros regs R2 R10 R11 R12 H1.
    eexists. split.
    - stepz F_1d230 D_1d230. rewrite (hi16_machine a) by lia.
      stepz F_1d234 D_1d234.
      stepz F_1d238 D_1d238.
      stepi F_1d23c D_1d23c; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_1d240 D_1d240 ltac:(condZ).
      stepb_ft F_1d294 D_1d294 ltac:(condZ).
      stepz F_1d298 D_1d298.
      sd_z F_1d29c D_1d29c (usp - 8) ltac:(apply (stk_slot m usp Husp Hstk); [apply mem_grows_refl | lia | lia]).
      sd_z F_1d2a0 D_1d2a0 (usp - 16) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, mem_grows_refl | lia | lia]).
      sd_z F_1d2a4 D_1d2a4 (usp - 24) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, grows_w, mem_grows_refl | lia | lia]).
      apply mst_refl.
    - post.
  Qed.

  Lemma epi_short : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0xf0)%Z)) : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_1d320 D_1d320 s0v (usp - 8) E0.
      ld_z F_1d324 D_1d324 s1v (usp - 16) E1.
      ld_z F_1d328 D_1d328 s2v (usp - 24) E2.
      stepz F_1d32c D_1d32c.
      stepret F_1d330 D_1d330 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  Lemma epi_long : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x3b0)%Z)) : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_1d5e0 D_1d5e0 s0v (usp - 8) E0.
      ld_z F_1d5e4 D_1d5e4 s1v (usp - 16) E1.
      ld_z F_1d5e8 D_1d5e8 s2v (usp - 24) E2.
      stepz F_1d5ec D_1d5ec.
      stepret F_1d5f0 D_1d5f0 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  Theorem adler32_z_run : forall regs,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    exists r m',
      msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32_z + 0x0)%Z)) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at RSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_CkW_adler ()) [] "#,M+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004hS1AQ!t8$5KS1B!s{$g005iS1Cg006ES1DQ15Q!sA&O2dO3S1EO2p,4retwO3Q!s|$Q1@f1Q!sr$!sR$!tm,FQ1CQ!sk&F!sf&GO2g006hS1HQ1<p,3uspO2S1I!su/2!su1!v1$JO1S1K!sx-K!sx&LO2Q!ss&1aO2!sn/3!sn-1!sn&MO1S1N!sn-N!sn&O!sn,3adrO2S1P!ss/4!tc12!sy$!u`&QO1S1RO1S1S!t$-S!t$&T!t$-lenO2S1UO3g007NS1V!s;%!w,,g007nS1WQ1?g008NS1X!sI23S1Yg008lS1ZQ1YO1S1[O2Q1WQ1YQ1[g009ES1\Q1>!s%$\!xi%9_S1]Q!yi&8!u-%^O1S1_pB1000S1`Q1`g00:AS1ag00:\S1bg00;`S1cg00=IS1dp,2fxf9!v&$<!v&-!v0+1!s84!sD2!vQ&eO1S1fO1S1g!s7%hO1S1iO1S1jO1!s$3S1kQ1CO3S1lp,1mp,3romO5Q!t_'1!zS&f0!sA'S1mO3Q1a!zc6K!sq&!wP$o!wa%g00>KS1pp,!ur$?[S1qQ1c!t;&adrg00@`S1r!x2&1O4S1sO2O2S1tO3S1uQ!s_$A@S1vf9f!x7%BJS1wp,1m!}%$CNS1xg00Cn!t`$XO2S1yg00DN!s6%!tX+DnS1z!|&%!w%$!~7${O2S1|O2S1}Q1{O4g00EKS1~Q1y!y&$20O3S21O2O2O2i202m'pB0120O2i211r!s3$1O2f0Q!yU$EkS22!tD$!ym%Q1Xg00FIS23g00FeS24f0O2S25g00GCS26g00G_S27!v/%f1O2!xo4!s%~!s%j;!ys5!s$~!s$+S28O2S29Q23!w7'f2O2Q23Q!vo+3O2Q1|O2!}F&2:!wd$aQ25Q26f0f4O2O2!~-$^!s%$?Q1]g00H<S2;Q!~&$2<O1S2=g00H\S2>!{#&!yn%!t6,!y8$S2?g00I]S2@g00J<S2AO1!yl$J[Q2<Q1xQ1^f0Q1~!t%$O3O2S2BO3i221b!yb$!sk$C!t{%i231ipB1123S2D!}&,=!}&'S!}&%2EO2S2F!t`%f4O2S2GO3Q!#4[/`!s%$aQ1bQ1c!~@+@Q!~Y1S2HQ1mO3S2I!~D-!~+&Q!~#%Q!}z2Q1rf7!}q$2J!|6$!#3#$vf@!{3$21O2S2KO2O2!|H'!|C'i243R12!uX$4i253Hrd!s3$5i266Hbelow!s6$6i273Hn!s3%7i284Hlen!s4$8i293!s3$01!xw%24!#8E+Q26!wh+!s<,S2LQ28!y>%!}^+!sC,M!sl$L!yL-!yI1!sR,O2Q!wr'!wm%!wj,<Q!w\%N!vZ'!sZ+3g00K=!wF$!wA,!tq1f1f=!#6z%p,1ap,4Hretf<f:f9f0p,2HaQ1Cg00LNS2OQ1~g00LjS2PO1Q2;Q2PO1g00MVS2QQ1X!s3$N4S2R!s3+RS2Sg00O6S2T!s;'OaS2Ug00P@S2VQ2Vg00P`S2Wg00Q@S2X!#4y$QkS2Y!#57,O2S2Zg00RNS2[Q2Z!{S$S5S2\O7g00SUQ!t0&Q2WO2S2]g00T7f0f2g00TiS2^g00UCS2_g00UcS2`O2Q1?Q!s6$VCf0!~/%`O3dg00VoQ1XQ24f1O3O4S2ai2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<Q2Mf0i2=7__arith!s<$=i2>7liafas!sM%>O@!|K-!|B3>!#==&k!#?|&<Q1kO2dO3Q1=eS2b!#<;70!x?,!|}-c!#<=10Q!#BY+!|~+x!wA%WN!}-0O3Q1~!vy$O3!#4&$!tP$vf>f0!#:N$!|v'!uC>?!~_2Q!t`7nO2Q2dO3S2eQ1vf?!t-1!#3nFA!#3n3fQ!#?11!#3kC!z0+1O4!uf%gO3S2h!#3t%A!#3t'!#3q6f0!uu02f!u_+!uJ%A!uJ'!u25BQ!#AUA!sC/!uI2!wY'Bf1!#9]'!vIBE!t=4!vF&!u`+E!u`D!sw0D!wB4i!sB+3!u9C@f4!xn$S2j!uC+E!#;z&!sL-5!sL&k!sL+Ff5!ugII!ugDI!ugD!tU'7!zk,!s_%8O2g00XRS2l!tWDL!tW7S2m!tZ0L!#:s,n!t]5f9Q2l!t/;K!y`;:!#H73!wK2:!uN&g!s>&vfKf:!v24p,1mg00XlS2o!tI2J!tI;9!xpE9!xJ&p!tN$S2q!tQ&Jf9O2S2rQ!#H\$p,1mQ!#GV$sO2S2tO2f5Q2oQ2qQ2tQ22Q1=Q2d!s{$?Q1=f0!sv$!#A+$Q2^!s?$!~a?2@Q!#B,$!}`&2pf1O6!t0$rQ2sf0g00YG!tU'2O4!s$'i2?1K!t6$?i2@1V!s1$@f1f0O2n210100001012!s/$00i2A1H!sK$Ai2B1M!s1$B!sV+1!sV3!sQ%!xo&!sL$i2C1xn20!sQ-12C!t%$D1epB212D!sV$4!s+$5!s+$6!s+$7!s+$8!#M$$f0p,!#@z$,3Hnwp,!#AL&,3Hrdf3O;i2E2H1!sZ$Ef0O1!#Qa$ZPS2u!vY&uspQ1@f8!#Sp,8O1S2v!#S[+2v!#S[$2wO2!sR31Q17O1S2xO1S2y!sZ-y!sZ&z!sZ52Q2x!#Hn${!sW-{!sW&|O2O5!#Rt$[`!ts19Q2wO2S2}!s3&zO2S2~!s3&|O2S3!v/$uspp,4Hstkp,4HimgO8g00]4Q!uk02}Q2~Q30O5O1g00^B!t:1:Q!ue':Q!u;':!t4$!z-%!wH%!w0%O8!#D10!#Vr&!#JX12=Q2>Q1cQ!wC3=!t:+=!t:+=!t:$O5S31Q2?!{D,Q2B!{|'!#EV&!#E3&!#W}&24O!#W@$?Q!#Wn'24O3S32Q1ZQ32O1S33!sJ%32Q33!tk$;!#Bf$!|e$f4!#<F'!#T&+Q1sO3f0Q32!}d$XQ24!s+$5Q29Q2:Q!#KJ-CQ2EO2Q!#K/$Z!tX%f!#]n+3S34O1!#N%17!vOMH!yd&!zd$O3S35!vS%!s>+y!s>&6!s>2{!s>&7!y{$!vvJ!v;3=!#LH1Q2JO3i2F4HrdM!s[$F!s+$E!#L%$!#Kz$!#Kp$!#Ki$!#Ka$!t;$!#KZ&!wz$!#KU-24O2S38!#KP3!sO%3Q38!#KH<2!#A8$39!#KF;B!wf%!#Q[%4!#NU$!wn&!#M9-!#WJ$Q39!w^IGQ!wP'GQ!wB'GQ!w4P2^!w41!#80,1!v4$1O4!#:p%F!#5-$!#6$e9f6f3O=!sX$Df0O1Q33g00_[!uU1>!uU$S3:!s3&6O2S3;!s3&7O2S3<Q1CQ2O!wV$~Q!#N01a1S3=Q1Xf1O2S3>Q!#N0+aOS3?!#Ly+UQ2V!s%$Wg00b3S3@!sB7Q2S!s=9X!x3$!#NE${O2S3AQ2[g00bWS3B!s<$3O2S3CO4Q2\O7!snA3Cg00c:!sv&28O2!s]&O7S3Dg00caS3EQ2VO1Q3DO8Q2]Q2a!#N/$!#M{$!#Mr$i2G4__x!#:&$G!zo'3Q1{f0!{a$f0!t+%2!s?,!#TQ$f1!s?&!y>-Gf0!w]%!#8>%O2!#Nj&H;!#Nj%_de!#OL$H!#4z3!wk<Q!w\,Q!wW9!w;BZQ2[Q!vx,!v7'!wpF!~N%F!sf0!vl=!vd,!#]r,!vf$3!#R^$!vK5adrp,4Hadr!vK'!v<%S3Gg00dC!#^U-g00dnS3H!#8N-1S3IO2S3JQ1|O2!sT2eNS3KQ24!#k4'3LO2S3M!sR$g00ek!w4$!t}%Xf!#AJ$!tA$1!#V8%fPQ23!#AU$O1i2I1y!sJ$I!sP&3JQ3Mg00fn!so&!s%/27!s{/!s19!sJ$!sS$^!t?%gT!tJ+h7Q27!tJ&4O2i2J1m!s]$Ji2K1!#\'$K!#>5'adr!sk%!#So%2Q3IQ3Lg00h[S3Ng00i@S3O!tm,3HQ3H!te:3O!sr%Q3Hf0O1!#50%C!zk/3LQ3N!sI$!sz+r!si0H!sC$KQ!#gc$!s<%g00i_!#@2'len!u%+!#@$$<O<OBQ1|Q1|!tO&1|O2O<g00jL!x7-g00jnS3P!}K$6!xP0Q!#8}%3L!s:&3!}r'!#?n/!sJ&Q24!#W/$Q3LQ1Xp-0p-0Q!x70xQ2Pg00kHg00l4S3R!wd%l]S3SQ1XQ2@!s%1A!zT%T!#fn%2Q!sX$Q!sS%3TO2!s1&2AO2O3O3g00mFO2!~S'O3!#7B,n2S3U!s^$=Q1Xf2O2f1Q!s8/4O2f3Q!#^p%O4O4!#3/Ag00nP!~T8!#7t8g00o4S3V!sB7f6O6!#7LA!#7~$!#xV%2S3!sv$XS3!sA+4O2S3Y!#7b'Q!#9JV3YQ2[Q3F!#55'!t|97O6!t1%!#8e&!v?:10?S3Z!tUX3X!tU,O6!t8BQ!t3]2Z!t3M!#8~\Y!#8~Ng010cS3[!ts$CQ3YO3Q2[g011F!xx-!#xC%2Q3AO3S3\!#9H+!u=B!v3AF!t~UQ!ty,W!ty$Q!t\-!s$'!#;-@i2L4__x!#51$Li2M4__x!#Dm$Mi2N4__x!#D-$Ni2O4__p!#?L$Oi2P4__p!s^%P!#3y53PQ1af4!#Kf%1f3!#4r+f3Q24O2f5!#?y$!sG$4Q24O3g011iS3]!#HI%34Q!s2+!#<{,6!#;j&f4f7O2Q1zf6Q1{!#@V+!#=A%7!sN+5!sZ$1zf7!sN0!s+>12G!s+$L!s+$!#KA$N!s+$O!s+$P!#^;%Xf1!u0$Q3Q!#8a'uspf1!#:`$f2f3f9!#G:,4HlenO;!#B1&Q3z13!s3$Qi2R3H!s3&RO4O:i2S2Hz!w#$Sf0O1i2T1sn200112T00021112D1112K!s[$T!#Me42!#Pz:g012F!#o=%8f7f4O6!#hz==Q!#jy:!$%o61!s+1!$%563^!#l0+3^!#l0+3_Q31!#^K90Q1GO2S3`Q1}!sA5OO2Q!$-_$!s>1TO2Q1U!s>5!#Y$'fO1S3a!#X{+3a!t]$!#O$&g013_p,1a!#8J$b!sp>1Q1QO1S3cO1S3d!sx-d!sx34d!sx,e!wS$5iS3fg016lS3gf=f0!#=g$!s$'!xs$!#mf@>!#bF:!wj'!w:$O3S3h!#Pj03:Q3;Q3<O5!w?=!uZ%F!sg&iO2S3j!wM$S3k!sR9N!sR&l!w^&S3m!sO2!#S+$UO3S3n!sj8!w\$O3S3oO2Q3bO3S3p!sO9d!sO&qO2Q3eO3S3rQ3fQ3gf>!vh9!#j<8!#|i%uQ!#{{8!#o02H!w%-!vs31@f@!#T_'@!#T_'@!#R&%s!w33!ve%!vB%!v,%!ub%!u?+@!u?3!tW-f!#p#+!tW7A!tW+A!tW+A!tW&t!xd<1Q!xV%u!|}51Q!xE+!s>2!xB+!sV3!x1'!s>3!wx'!u\&Af1!u\/!#o'>2i!#tv+u!s+$vfD!#qVPC!|A;3!ve7C!ve+C!ve+C!ve&v!ve<4!ve&w!ve54!ve:4!ve:4!ve:4!ve4Df4!ve1!sT-5!t_&x!t_55!t_:5!t_:5!t_:5!t_4Ef5!t_,!#tIFH!#tI:!xZ+H!#tIM!uh%y!uh58!uh:8!uh:8!uh:8!uh4Hf8!uh/!sR-9!tB:9!tB:9!tB:9!tB4If9!tB'!#579!#7&$uQ!#v?6!vS1;!tt72N!tm5<!tm:<!tm4Lf<!tm,!sy+F!sy5=!sy:=!sy4Mf=!#RX%!yjFP!yjDP!yjL?!ws:@!u1:@!u14Pf@!u1'!sN-A!sf:A!sf4QfA!#?:$!uoET!uoDT!uoLC!to:D!to4TfD!#Ii&!sL+E!sL4UfEO!$;7GX!u;DX!u;LG!tU4XfHO3g018>!yB&!t5%!#t>-fOfN!#iY$Q3G!#I?%fIp,1af=f9f5f1fQOA!uA1=!s%$!$#t43_fR!#9l31f0!s<,!uR%3P!u'%f!#H77!#H=-!s/%i!#H:4O1S3z!#H<,z!#H<'O3!t'H!s%/h!t-7O1S3{!t0-{!t0-!xn21!$5{6qQ1c!uo$!#Kp2!x7$3Q3fg019QS3|fK!#>^+i2U3pc!$IJ$U!#GH7!wF<LQ3hfS!wF8S!wFB!vi$O3S3}!v\43!#uW&~O3O2S40!up-!$5y6!t:$!ui<Q3|fL!ud,!u]1!|>G]!|>D]!$6vF!vc<NQ3hfU!vc8U!vc1!v$EU!v$CN!v$5!ti>OQ3hfV!ti42f0!s<,!ti6@f2!$1c$!tp6V!tpCOf2!tp1!wjGa!wjDa!wjD!uv6QQ3hfX!uv44f0!s<,!uv52j!uo7X!uoCQ!#EB+!tX5RQ3hfY!tX45f1!s<,!|x21Q!|j-1Q!|\%!tt-k!tt7Y!ttCR!#EW&!w]Ge!w]De!#K/PTQ3hf[!u}47f3!s<,!u}24!u}/4!u}4!$1m$!zk:\!v+CU!#Es&!tA05!tA/5!w@5p!t:7]!t:CV!#Ek$!w>Gi!w>Di!w>C!uC+7!uC/7!v^7<!v^<`!uJCY!#FH$!su0=!su<a!suCZf=O!#A:Gm!v?Dm!#F@M!t~;c!t~C]f@O3!$>U%1@f^!#^B,3O1!#;L$41O2S4!sI%!wJ$!$M\&!$,r&S4!si-nQ41O2Q43fmQ42fEQ41g01:^S44!#fJ$p,1aO2S45Q26!ty$28O2S46!x_'6Q15O1S47Q41Q41O3S48!sB&47!#`203O1!ts+9!sR&:!sR77!sM+;!sM&<!sM74!sM+=!sM&>!sM7Q!sM+?!sM&@!sM7e!sM+A!sM&B!sM,35!s:$!s7-6!s73l!s\&C!s:,2E!s:&D!v0:eO1S4E!tG+F!sU&G!sU79!sM+H!sM&I!s|:8!w--J!sR&K!tx-7!u12!sc/!$?k$!sc&L!sc&M!sR72Q1J!sR-N!sR&O!tc:!sR/P!sR&Q!s~:M!sR-R!sR&S!s~:!sR/T!sR&U!s~:R!sR-V!sR&W!s~:!sR/X!sR&Y!s~93c!sR-Z!sR&[!s~9!sR0\!sR&]!sR7g!sM+^!wv>1f!sv-_!sO<2Q4E!sO-`!sx>!sO0a!sO&]!#5,$!s$7S4b!sC?cO2S4dQ45Q46Q!#3[$1{!$vm'4eQ26!$ER&8O2S4fQ4dQ4eQ4f!#6j$!#4k&1Q1_g01;;S4gQ48Q4cQ2^Q4!{2$2S4hO3i2V2H!#q|$Vi2W2H!#6|$W!s+$E!$5j&5i2X2H!$,=$X!s+$Ap,2HaO5g01;US4i!s{%Q3gO3eS4jO2O6!#U_$4!#7o$41Q44!uG&3PQ!#5E-3i!vw+!#50$!#4g$!|O%!|%%!{[%!{5%!zg%!zA%!ys%!yM%4]!w8>S4kO2S4l!vq,!vL$Q4l!vU;Q!vP&kQ4hO!v?&!v98!v36Q!v-,|!v-$m!v-%!#:k&AQ!$|x0!#9O'_Q3iO!#9|-Q1}!#9x&fWQ1@fB!sH$f1!vT$!vo-!vi%41Q3iO3S4n!v}0!s:%o!sN-9!s:$!s7-;!s73L!s73N!s73P!s73R!s73T!s73V!s73X!s73Z!s73\!s7&!xI:S4!{x$qO2S4r!xL4r!{{?lS4sQ4nQ4q!xZ$oQ4p!|+&3i!$2E$!xdX3i!xd%!xa1BQ1GO2!#fQ$!uS%1=f?!#C|-?Q3~!#B6/!#B,2EfAfi!#Hd3!#@7&!sA,O!#^%,3jQ1IO3S4t!#D+/0!$EU$4uQ1@fr!s3$O3!sH36O2S4v!sH&6!sH77O2S4w!sH&7!#XL+<FS4xfE!#rb0i2Y2r!{2%YS4yO2f7!up&@!u}%!{l%3}!t-$!up0cQ3hfj!uq4Ff0!s<,!vY@Hf2fl!vY=l!#Pu1!vK-!vA%u!vN&z!uz/!v:%u!vG&{!sA0w!sA&!v@$|!v6$Q4xfH!v11!v'%O2i2Z2M!$tM$Z!s:$US4}!u92bQ3h!xR,S4~!y-,Q3}!xl/g01=XfFQ1@fs!$X5$50!s3&zO2S51!s3&|O2S52f4f3O!$LV$ZfAf0f=O!$L^$A!$[+$!wh'~!wh,~Q!tl+!tU1~!tU2?3fFQ50Q51Q!t7C!$^,,2!s/$!s'$!xA>Df@fh!xA=h!{t8`!{t$!{,2!$Y$&q!s0$!sE5z!sE+z!sE7|!sE+|!#K;&4xfD!xX9!uG&4y!#MVFt!#MVCt!#^RF!s}3GfCfk!vX=k!{sCt!#363!{p%t!#3+3!{m%t!~z,Q4xfG!v81!tn5HfD!}c61!}c:!xH&u!xH51!#{H$!}k1!s>%6O2Q!}h1!s>%7O2Q!}e0!#}v,!wxGx!wxDx!#Z%PJfFfn!v&4!$p\&!sA,!v&0w!v&54!#~L'x!#8<64!#~a'x!#8964!v8%!sE%!x:/K!#}P-!tP-x!tP55!tP+y!tP75!tP+y!tP75!tP+y!tP1L!#}A+!wgG|!wgD|!#W9H3y!uY58!uY+|!uY78!uY+|!uY78!uY+|!uY1O!#}2+!sW09!t=+}!t=79!t=+}!t=79!t=+}!t=1P!#},&!vnFp+01A!vqC!sK$!#[/K;!uL'p+01@!uO7<!uO'!tL%!uR6<!uR'!sH&!uU/S!#}m&!sX0=!sz/B!sz7=!sz/B!sz1T!#}n$!vOJE!vOGE!#^XM!u1-D!u143s!sA&E!u&1W!#}g$!sO-t!sO&F!sO1XfAO3!uQJI!uQG!$|TI3v!t^&H!t^1[fDO3Q!$|UDp+01L!t^GL!t^>fE!$|U<p+01!$|X;F!$|XBF!#cW%t!s>&!tY$KfF!tY4!{&%!$|W2p+01!$|Z2S53!tN+E!$|]&+01A!sG,4!tT2E!$|a$55!tW$S56!tZ,JfEO2S57!$|d&!tU%0O3S58O2S59O2g01@MS5:Q1cQ!tJ-y!$9F5!t~%35O2S5;!s6,6O2S5<!s6,7O2S5=!$9U+S5>Q54fuQ!t3&>!t3+\fX!uR0Q54fTfAO6!$}@$56Q59!#S_+\!u^&!un%?!#Sb%t!#f\'5@!sR'!$~W4!t4&!#h22S5AO2O2Q!sa%!$KO's!s1,?!sw3!%1r$!tF$i2[1l!tK$[!%#y&tO2Q5Af}O6Q5?fLO6Q55f0Q1n!#U?81nO3S5B!#U'/!s:%C!#U-/!s:%!#d{,4=!s:&E!s:-?!s:&F!s:-A!s:&!#e0-n!s:&H!s:,3l!s:$!s7,2E!s723q!s73o!s724F!s73H!s73J!s73L!s73N!s73P!s73R!s73T!s73V!s73X!s73Z!s73\!s73^!s73_!s73`!s73a!s7&!#ai=!s$1S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5P!#X_25P!#^,<sQ5BQ5O!s/$CQ5N!s/$DQ5M!s/$EQ5L!s/$FQ5K!s/$GQ5JQ4gQ5HQ5I!#Y/%1nO2O3!s$/!#Y9W1nQ4x!#Y9&2oQ57Q58!vF$iQ47f0g01AU!v^01f!#mn0i!s6149!s62;!sV25!s626!s627!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!yEBQ!#86'Hf2!#>b'Mf2O2O3!#<W$!v[%2O3g01BcS5Q!s8%Q47!sc,Jf0!sc+Of0O2!#65%C!#6^+`!#gx$5R!#6^/!sX%!sA$!#6h+S!s\,}!s\&TQ!s<-p+01N!s?&U!s?$^Q1=Q5UO2Q5Tfd!tl$!#h/$5RfO!s5$!#e6%@fI!#h>$4!#h>8!#h,/>!s+$@!s+$!#6D,1n!#h\+C!s+$!#69,3q!#lr13o!sT,G!s+$I!s+$KQ!#lO?5VO2S5W!}U4W!#h\A5V!#h\_!|c+f3f0!#Z&%!#[,$!uG,if2!z$09!s62;!s6135!s626!s627!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!|HC!v//3!v/2!s61;!s6135!s626!s627!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!v/@Q!~j-4!~j-4!#3O/3if4O3Q!#3J$3!#7p$!s^'L!#3J,Q!#3J6I!#3@4Q!#kO%!#3@$!sO5Q1If0!%Bw2I!t5+P!se$p+01N!~{%K!s7$fCO6f5!{f;49!u:$!xM/4!xM2!s616!s627!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!xMA!uu/5!uu25!uu2!s616!s627!sf2L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!uu>Q!zb-!#SO+Qf6!#;k09f6!{B+49Q!{B/N!{B-S!#;f8dQ49O2S5X!{L5S!sA$!#;f+Y!#;P/B!s_&ZQ!s?2R!s?&[!s?$!#;i$[O2Q5Zfh!to$!#JR649O3S5\!x^/!s:&!$&+,4;!s:&^!s:-=!s:&_!s:-?!s:&`!s:-A!s:&a!y&-5!s:$!s7-6!s73l!s\&b!s:,2E!s:&c!t+-F!s:&d!s:-H!s:&e!s:-J!s:&f!t2-7!tC24L!sK&g!s:-N!s:&h!s:-P!s:&i!s:-R!s:&j!s:-T!s:&k!s:-V!s:&l!s:-X!s:&m!s:-Z!s:&!#}N,4\!s:&!#}N-^!u;3_!s73`!s73a!s7&!$,d>5p!sA=qO2S5rO2S5s!#@>3s!#Jm?\Q5rQ4gQ5]Q5q!$,O&!zs$t!#J9[49!$,:$!#D-$XfS!{R3!{D/3i!va&u!s@$!{J$!{<%!xc%!xU%!xG%!x9%!x'%!wu%!wg%!wY%5o!v_:S5vO2S5wO2S5xO2S5y!vC4y!vCCx!s/$uQ5w!vL'vQ!vA%!vC^!$#i+@fM!w=$f8!vJ9!v60!~>$!~0%!}z/1n!ym+!}[%!}M/3q!z223o!sT,!}a$!}S%5fQ!z#?zO2S5{O2S5|!vb4|!vbC{!vY'zQ!yta!#GJ+7!#>b;;f6!ue05!s626!s627!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!#;[>!uc/7!uc2!s616!s627!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!uc<Q!#=^,8!#=^,8!#>>0;f8!#>>+;Q!#>>-P!#>>,U!#>>8fQ4;O2S5}!#>>4U!sA$!#>>+~!#=}/D!s_%60Q!s?2T!s?&1!s?$^Q1=Q61O2Q60fj!to$!#>>7;O3S6!#Cv/!s:&!vP/;!s:&4!s:-=!s:&5!s:-?!s:&!t2/A!s:&7!y$-5!s:$!s7-6!s73l!s\&!$=l,2E!s:&9!t+-F!s:&!$L/,4H!s:&;!s:-J!s:&!$L0,37!tC24L!sK&=!s:-N!s:&!$LB,4P!s:&?!s:-R!s:&!$LC,4T!s:&A!s:-V!s:&!#e}-X!s:&!#e}-Z!s:&!#e}-\!s:&!#e}-^!u;3_!s73`!s73a!s7&!#>>>6F!s?;GO2S6HO2S6IO2S6J!#7@26J!#7@>62Q6I!s/$3Q6HQ4gQ64Q6G!#>J&!{#$K!#;/^;!#>L-}fU!{`3!{R/3i!vo&L!s@$!vB$!{J%!xq%!xc%!xU%!xG%!x9%!x'%!wu%!wg%6E!vm8S6MO2S6NO2S6OO2S6PO2S6Q!vQ4Q!vQCP!s/$LQ6O!vZ'N!vZ'MQ!vO'!vQ^!#>Z-O!wM$f:!vX9!vD0!~Z$!~L%!~>/1n!z1+!}w%!}i/3q!zN23o!sT,!}}$!}o%6<Q!zC=RO2S6SO2S6TO2S6U!vp4U!vpCT!vg'S!vg'RQ!z8c!#>h+9!#_4;5f8!#5P0!s627!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!#;s<!uQ/!#O;1!s627!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\f!#Lu>Q!#=d,:!#=d,:!#]x05f:!#]x+5Q!#>D-R!#>D,W!#>D-fEf;!y7<6!sw$!vT/:!vT2!s61N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!vT;!u?/!~E17!s614L!s62N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\f!#;L<Q!x3-<!x3-<!xk16f<!xk,6Q!xk/T!xk-Y!xk0Cf=!xk<7!sw$!vB/!s61N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!vB9!u,/=!u,2!s61N!s62P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%!u,6Q!wg->!wg->!xG17f>!xG,7Q!xG/V!xG-[!xG0Af?!#P/;L!sw$!v0/!s61P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%]!x5?4Lf?!ts2!s61P!s62R!s62T!s62V!s62X!s62Z!s62\!s6%]!w{=Vf@!wC-@!#NO0Lf@!#NO+LQ!w{/X!w{-]!#NO8nQ4LO2S6V!#NO4]!sA$!#NO'6W!#N6/L!s_&XQ!s?2\!s?&Y!s?$!#NO$YO2Q6Xfr!to$!#NO7LO3S6Z!s:-9!s:&!$iA,4;!s:&!#f7-=!s:&!#f7-?!s:&!#f7-A!s:&!#f7,35!s:&!#f7,36!s:&!#f7-l!s:&!#em1!s:$!#em1!s:$!#em1!s:$!#em1!s:$!#em1!s:$!#e\-L!s:&!#e\-N!s:&!#e\-P!s:&!#e\-R!s:&!#e\-T!s:&!#e\-V!s:&!#e\-X!s:&!#e\-Z!s:&!#e\-\!s:&p!s:-^!s:$!s7-_!s73`!s73a!s7&!#BL;S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71!#G\271!#G\?ZQ70!s/$[Q6~!s/$\Q6}!s/$]Q6|!s/$^Q6{!s/$_Q6z!s/$`Q6y!s/$aQ6x!s/$bQ6w!s/$cQ6v!s/$dQ6u!s/$eQ6t!s/$fQ6s!s/$gQ6rQ4gQ6hQ6!#gY'LO2S72O3S7!$2y/!s$3!#I>XL!#PP,6Vf]!}a3!}S/3i!xg%7!#L~$!}Y$!}K%!zi%!z[%!zM%!z?%!z1%!y{%!ym%!y_%6p!xe6S75O2S76O2S77O2S78O2S79O2S7:!x'4:!x'C9Q4sQ74Q78!x4&77!x4&76!w%&75Q72!v_f!#P^-W!wv$fB!vf9!vR0]!s+$^!s+$!#4M,1n!w+&!#P#$b!s+$!#h=1!sF$!#Z|-o!s:&!#Tx$d!s+$e!s+$fQ!|O$7>O2S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7K!wJ4K!wJCJ!wA'I!wA'H!s/$]Q7G!s/$^Q7F!s/$_Q7E!ww$;Q7D!s8$bQ7C!s/$cQ7B!sA$<Q7A!s/$=Q7@!sA$dQ7?!s/$eQ7>Q!|X&rQ!|6y!#RN+A!#A/;Nf@!#?&1!s61R!s62T!s62V!s62X!s62Z!s62\!s6%!#?&4!ta/A!ta2!s61R!s62T!s62V!s62X!s62Z!s62\!s6%!ta2Q!#@',B!#@',B!#@c0NfB!#@c+NQ!#@c-Z!#@c,_!#@c8pQ4NO2S7L!#@c4_!sA$!#@c'7M!$;v2!s_$NQ!s?2^!s?&O!s?$^Q1=Q7OO2Q7Nft!to$!#@c7NO3S7P!s:-9!s:&!%,R,4;!s:&R!s:-=!s:&!%,N,4?!s:&T!s:-A!s:&!%,J,35!s:&V!s:-6!s:&!%,F,3l!s:&X!s:,2E!s:&!%,B,4F!s:&!#B{-H!s:&!#B{-J!s:&!#yn-7!s:&!#B{-L!s:&!#B{-N!s:&!$&4-P!s:&!$&4-R!s:&!#B{,4T!s:&!#B{,4V!s:&!#B{-X!s:&!#B{-Z!s:&!#B{-\!s:&!#B{,4!xm$!{C/_!s73`!s73a!s7&!#@c9S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7w!#7=3w!#7=>7PQ7v!s/$QQ7u!s/$RQ7t!s/$SQ7s!s/$TQ7r!s/$UQ7q!s/$VQ7p!s/$WQ7o!s/$XQ7n!s/$YQ7m!s/$ZQ7l!s/$[Q7k!s/$\Q7j!s/$]Q7i!s/$^Q7hQ4gQ7_Q7g!#@o&!|q$xO3O3S7y!#7atN!#@q,7Lf_!}o3!}a/3i!xu&z!s@$!}g$!}Y%!zw%!zi%!z[%!zM%!z?%!z1%!y{%!ym%7f!xs4S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82!x9382!x9B81!s/$zQ80!xB'~!xB'}!w7'|!w7'{Q!w+%!vmd!#A#-Y!x-$fD!vt9!v`0S!s+$T!s+$!%;5-n!w:%8!|V$!#4G$!#49-3q!sF&!#w7,3o!s:&5!sT$Z!s+$[!s+$\Q!|h$86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8C!wU4C!wUC!#@7$QQ8!#@7$RQ8@!s/$SQ8?!s/$TQ8>!s/$UQ8=Q4sQ83Q8<!s8$XQ8;!s/$YQ8:!sA$4Q89!s/$5Q88!sA$ZQ87!s/$[Q86!s/$\Q7iQ!|Dy!#A#+C!#A#;PfB!#?41!s61T!s62V!s62X!s62Z!s62\!s6%!#?42!tO/C!tO2!s61T!s62V!s62X!s62Z!s62\!s6%!tO0Q!#?{,D!#?{,D!#@[0PfD!#@[+PQ!#@[-\!#@[,a!#@[8rQ4PO2S8D!#@[4a!sA$!#@['8E!#@B/P!s_&FQ!s?2`!s?&G!s?$^Q1=Q8GO2Q8Ffv!to$!#@[7PO3S8!$c5,49!s:&!%I@,4;!s:&J!s:-=!s:&!%I<,4?!s:&L!s:-A!s:&!%I#,35!s:&N!s:-6!s:&!%H{,3l!s:&!#7h,2E!s:&!#BK-F!s:&!#BK-H!s:&!#BK-J!s:&!#BK,37!s:&!#4`,4L!s:&!#BK,4N!s:&!#BK,4P!s:&!#BK,4R!s:&!#BK-T!s:&!#BK-V!s:&!#BK-X!s:&!#^H-Z!s:&!#BK-\!s:&!#BK-^!s:$!s7-_!s73`!s73a!s7&!#@[7S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2S8gO2S8hO2S8iO2S8jO2S8kO2S8lO2S8mO2S8nO2S8oO2S8p!#6t3p!#6t>8HQ8o!s/$IQ8n!s/$JQ8m!s/$KQ8l!s/$LQ8k!s/$MQ8j!s/$NQ8i!s/$OQ8h!s/$PQ8g!s/$QQ8f!s/$RQ8e!s/$SQ8d!s/$TQ8c!s/$UQ8b!s/$VQ8a!s/$WQ8`Q4gQ8XQ8_!#@g&!|}$q!#7+$S8r!#7KtP!#@i,8Dfa!}}3!}o/3i!y'&s!s@$!}u$!}g%!{,%!zw%!zi%!z[%!zM%!z?%!z1%!y{%8^!y%2S8tO2S8uO2S8vO2S8wO2S8xO2S8yO2S8zO2S8{!xG4{!xGCz!s/$sQ8y!s/$IQ8x!s/$JQ8w!wE'v!wE'u!wE'tQ!w:'!v{d!#@w-[!x>$fF!w&9!vn0K!s+$L!s+$!%W--n!wH&|!s@$P!s+$!#4U,3q!sF&}!s:-o!s:&~!sT$R!s+$S!s+$TQ!}%$90O2S91O2S92O2S93O2S94O2S95O2S96O2S97O2S98O2S99O2S9:O2S9;O2S9<O2S9=!w`39=!w`B9<!wW&9;!wW&9!#@A$KQ9!#@A$LQ98!s/$MQ97!s/$|Q96!s/$PQ95!s/$QQ94!s/$}Q93!s/$~Q92!s/$RQ91!s/$SQ90!s/$TQ8bQ!|Ry!#@w+E!#@w;RfD!#?>1!s61V!s62X!s62Z!s62\!s6%!#?>0!t=/E!t=2!s61V!s62X!s62Z!s62\!s6%!t=-Q!#?s,F!#?s,F!#@S0RfF!#@S+RQ!#@S-^!#@S,c!#@S8tQ4RO2S9>!#@S4c!sA$!#@S'9?!$Z=2!s_$@Q!s?2b!s?&A!s?$^Q1=Q9AO2Q9@fx!to$!#@S7RO3S9!$~&0!s:%!$~&0!s:%!$~&0!s:%!$~&0!s:%!$~&0!s:%!$~&,35!s:&!#7&-6!s:&!#As,3l!s:&!#As,2E!s:&!#As-F!s:&!#As-H!s:&!#3l,4J!s:&!#As-7!s:&!#As,4L!s:&!#]@-N!s:&!#As-P!s:&!#As-R!s:&!#As-T!s:&!#]@-V!s:&!#As-X!s:&!#As-Z!s:&!#As-\!s:&!#As-^!s:$!s7-_!s73`!s73a!s7&!#@S5S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9k!#6S3k!#6S>9BQ9j!s/$CQ9i!s/$DQ9h!s/$EQ9g!s/$FQ9f!s/$GQ9e!s/$HQ9d!s/$IQ9c!s/$JQ9b!s/$KQ9a!s/$LQ9`!s/$MQ9!t:%NQ9^!s/$OQ9]!s/$PQ9\!s/$QQ9[!s/$RQ9ZQ4gQ9SQ9Y!#@_&!}1$l!#6n&S9m!#75tR!#@a,9>fc!~33!}}/3i!y9&n!s@$!~'$!}u%!{;%!{,%!zw%!zi%!z[%!zM%!z?%!z1%9X!y70S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2S9!#_e39w!xUCv!s/$nQ9u!s/$CQ9t!s/$DQ9s!wS'r!wS'q!wS'p!wS'oQ!wH,!w1d!#@o-]!xN$fH!w89!v|0E!s+$F!s+$!%4M0!wV%x!s@$J!s+$!%q|-q!sF&y!s:-o!s:&z!sT$L!s+$M!s+$NQ!}B%{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9!wk3:9!wkB:8!wb&:7!wb&:6!s/$EQ:5!s/$FQ:4!s/$GQ:3!s/$xQ:2!s/$JQ:1!s/$KQ:0!s/$yQ9~!s/$zQ9}!s/$LQ9|!s/$MQ9{!s/$NQ9]Q!|`y!#@o+G!#@o;TfF!#?H1!s61X!s62Z!s62\!s6%!#?H-!t'/G!t'2!s61X!s62Z!s62\!s6%!t'+Q!#?k,H!#?k,H!#@K0TfH!#@K+TQ!#@K-`!#@K,e!#@K8vQ4TO2S::!#@K4e!sA$!#@K':;!$\J2!s_$<Q!s?2d!s?&=!s?$^Q1=Q:=O2Q:<fz!to$!#@K7TO3S:!$YH-9!s:&!$YH-;!s:&!$YH-=!s:&!$YH-?!s:&!#AC-A!s:&!#AC,35!s:&!%14-6!s:&!#AC,3l!s:&!#AC,2E!s:&!~x-4F!s:&!#\8-H!s:&!#\8-J!s:&!#AC,37!s:&!#AC-L!s:&!#AC-N!s:&!#AC-P!s:&!#AC,4R!s:&!#AC-T!s:&!#AC-V!s:&!#AC-X!s:&!#AC-Z!s:&!#AC-\!s:&!#AC-^!s:$!s7-_!s73`!s73a!s7&!$/S4:UO2S:VO2S:WO2S:XO2S:YO2S:ZO2S:[O2S:\O2S:]O2S:^O2S:_O2S:`O2S:aO2S:bO2S:cO2S:dO2S:eO2S:fO2S:gO2S:h!#623h!#62>:>Q:g!s/$?Q:f!s/$@Q:e!s/$AQ:d!s/$BQ:c!s/$CQ:b!s/$DQ:a!s/$EQ:`!s/$FQ:!sw%GQ:^!s/$HQ:]!s/$IQ:\!s/$JQ:[!s/$KQ:Z!s/$LQ:Y!s/$MQ:X!s/$NQ:W!s/$OQ:VQ4gQ:PQ:U!#@W&!}=$i!#6X+S:jO!#6wsT!#@Y,::fe!~A3!~3/3i!yG&k!s@$!~9$!~'%!{I%!{;%!{,%!zw%!zi%!z[%!zM%!z?%:T!yE-S:lO2S:mO2S:nO2S:oO2S:pO2S:qO2S:rO2S:sO2S:tO2S:u!xc4u!xcCt!s/$kQ:s!s/$?Q:r!s/$@Q:q!wa'p!wa'o!wa'n!wa'm!wa'lQ!wV/!w?d!#@g-!|u$2fJ!wF9!w20A!s+$B!s+$!#5e,1n!wd&v!s@$F!s+$!#OR-q!sF&w!s:-o!s:&x!sT$H!s+$I!s+$JQ!}[%yO2S:zO2S:{O2S:|O2S:}O2S:~O2S;0O2S;1O2S;2O2S;3O2S;4O2S;5O2S;6O2S;7!wv3;7!wvB;6!wm&;5!wm&;4!s/$AQ;3!s/$BQ;2!s/$CQ;1!s/$vQ;0!s/$FQ:~!s/$GQ:}!s/$wQ:|!s/$xQ:{!s/$HQ:z!s/$IQ:y!s/$JQ:ZQ!|ny!#@g+I!#@g;VfH!#?R1!s61Z!s62\!s6%]!#@U5VfI!sq2!s61Z!s62\!s6%]!#@C2`fJ!#?c,J!#@C0VfJ!#@C+VQ!#@C-b!#@C,g!#@C8xQ4VO2S;8!#@C4g!sA$!#@C';9!#@&/V!s_&:Q!s?2f!s?&;!s?$^Q1=Q;;O2Q;:f|!to$!#@C7VO3S;!$?H,49!s:&!$s5-;!s:&!#@k-=!s:&!#@k-?!s:&!#@k-A!s:&!#@k,35!s:&!#P1-6!s:&!#@k-l!s:&!#@k,2E!s:&!#[0-F!s:&!#[0-H!s:&!#@k-J!s:&!#[0-7!s:&!#@k-L!s:&!#u}-N!s:&!#@k-P!s:&!#@k-R!s:&!#@k-T!s:&!#@k-V!s:&!#@k-X!s:&!#@k-Z!s:&!#@k-\!s:&!#@k-^!s:$!s7-_!s73`!s73a!s7&!$-}2;SO2S;TO2S;UO2S;!ym$WO2S;XO2S;YO2S;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;fO2S;g!#5i3g!#5i>;<Q;f!s/$=Q;e!s/$>Q;d!s/$?Q;c!s/$@Q;b!s/$AQ;a!s/$BQ;`!s/$CQ;!sn%DQ;^!s/$EQ;]!s/$FQ;\!s/$GQ;[!s/$HQ;Z!s/$IQ;Y!s/$JQ;X!s/$KQ;W!s/$LQ;V!s/$MQ;U!s/$NQ;TQ4gQ;OQ;S!#@O&!vZ$h!#6B-S;iO!#6asV!#@Q,;8fg!~O3!~A/3i!yU&j!s@$!~G$!~9%!{W%!{I%!{;%!{,%!zw%!zi%!z[%!zM%;R!yS+S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;!#@T3;u!xqCt!s/$jQ;s!s/$=Q;r!s/$>Q;q!wo'p!wo'o!wo'n!wo'm!wo'l!wo'kQ!wd1!wMd!#@_-!|o$2fL!wT9!w@0?!s+$@!s+$!#6%,1n!wr&v!s@$D!s+$!#O>-q!sF&!#@_1!s:$x!sT$F!s+$G!s+$HQ!}t%yO2S;zO2S;{O2S;|O2S;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<!#@_3<7!x%B<6!wx&<5!wx&<4!s/$?Q<3!s/$@Q<2!s/$AQ<1!s/$vQ<0!s/$DQ;~!s/$EQ;}!s/$wQ;|!s/$xQ;{!s/$FQ;z!s/$GQ;y!s/$HQ;YQ!||y!#@_+K!#@_;XfJ!#?\1!s61\!s6%]!#@M3XfK!s_2!s61\!s6%]!#@;0bfL!#?[,L!#@;0XfL!#@;+XQ!#@;-d!#@;,i!#@;8zQ4XO2S<!#@;5i!sA$!#@;'<!#?z0X!s_&:Q!s?2h!s?&;!s?$^Q1=Q<;O2Q<:f~!to$!#@;7XO3S<!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1!s:$!#@;1X!#@;2X!#@;2X!#@;2X!#@;3S<SO2S<TO2S<UO2S<VO2S<WO2S<!yu$YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`O2S<aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<gO2S<!#Y^3<!#Y^?<<Q<g!s/$=Q<f!s/$>Q<e!s/$?Q<d!s/$@Q<c!s/$AQ<b!s/$BQ<a!s/$CQ<`!s/$DQ<!sw%EQ<^!s/$FQ<]!s/$GQ<\!s/$HQ<[!s/$IQ<Z!s/$JQ<Y!s/$KQ<X!s/$LQ<W!s/$MQ<V!s/$NQ<U!s/$OQ<TQ4gQ<PQ<!#@G'!v^$!#6:1S<!#P+uX!#@I,<8fi!~]3<!#@I1!yc$k!s@$!~U$!~G%!{e%!{W%!{I%!{;%!{,%!zw%!zi%!z[%<!#@I&S<lO2S<mO2S<nO2S<oO2S<pO2S<qO2S<rO2S<sO2S<tO2S<uO2S<vO2S<!#sX3<w!y#Cv!s/$kQ<u!s/$=Q<t!s/$>Q<s!w}'r!w}'q!w}'p!w}'o!w}'n!w}'m!w}'lQ<i!w[r!#@W-c!x~$fN!wb9!wN0?!s+$@!s+$!#@W1!x$$x!s@$D!s+$!#@W1!sF$!#sy1!s:$z!sT$F!s+$G!s+$HQ!~5%{O2S<|O2S<}O2S<~O2S=0O2S=1O2S=2O2S=3O2S=4O2S=5O2S=6O2S=7O2S=8O2S=!#sy3=9!x4B=8!x'&=7!x'&=6!s/$?Q=5!s/$@Q=4!s/$AQ=3!s/$xQ=2!s/$DQ=1!s/$EQ=0!s/$yQ<~!s/$zQ<}!s/$FQ<|!s/$GQ<{!s/$HQ<ZQ!}2y!#@W+M!#@W;Zf!$ww0\f!$wv+!sM0M!sM2M!sM&Q!#?S,N!#?S,N!#@30ZfN!#@3+ZQ!#@3-f!#@3,k!#@38|Q4ZO2S=!#re5k!sA$!#@3'=!#rL0Z!s_&<Q!s?2j!s?&=!s?$^Q1=Q==O2Q=<p+01A!tr$!#@67ZO3S=!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1!s:$!#rh1Z!#@62Z!#@62Z!#@62Z!#@61S=UO2S=VO2S=WO2S=XO2S=YO2S=!yv$[O2S=\O2S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2S=eO2S=fO2S=gO2S=hO2S=iO2S=jO2S=!$4A3=!$4A?=>Q=j!s/$?Q=i!s/$@Q=h!s/$AQ=g!s/$BQ=f!s/$CQ=e!s/$DQ=d!s/$EQ=c!s/$FQ=b!s/$GQ=a!s/$HQ=`!s/$IQ=!t:%JQ=^!s/$KQ=]!s/$LQ=\!s/$MQ=[!s/$NQ=Z!s/$OQ=Y!s/$PQ=X!s/$QQ=W!s/$RQ=VQ4gQ=SQ=!#s4'!vl$!$0C3S=!$'3uZ!#@D,=:fk!~k3=!#s:1!yq$n!s@$!~c$!~U%!{s%!{e%!{W%!{I%!{;%!{,%!zw%!zi%=!#s:$S=oO2S=pO2S=qO2S=rO2S=sO2S=tO2S=uO2S=vO2S=wO2S=xO2S=yO2S=zO2S=!$N_3={!y5Cz!s/$nQ=y!s/$?Q=x!s/$@Q=w!x3'v!x3'u!x3't!x3's!x3'r!x3'q!x3'p!x3'oQ!x$5!wid!#@R-e!y6$fP!wp9!w\0A!s+$B!s+$!#sd1!x6$|!s@$F!s+$!#sd1!sF$!$O>1!s:$~!sT$H!s+$I!s+$JQ!~N$>0O2S>1O2S>2O2S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><O2S>!$O>3>=!x?B><!x6&>;!x6&>:!s/$AQ>9!s/$BQ>8!s/$CQ>7!s/$|Q>6!s/$FQ>5!s/$GQ>4!s/$}Q>3!s/$~Q>2!s/$HQ>1!s/$IQ>0!s/$JQ=]Q!}@y!#@R+O!#@R;\f!$wU&!s;0O!s;$Q!#?N,P!#?N,P!#@-0\fP!#@-+\Q!#@--h!#@-,m!#@-8~Q4\O2S>!$M:5m!sA$!#@-'>!$Ly0\!s_&@Q!s?2l!s?&A!s?$^Q1=Q>AO2Q>!sD$C!tr$!#@-7\O3S>!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1!s:$!$M=1\!#@-2\!#@-2\!#@-2\!#@-/S>YO2S>ZO2S>[O2S>!yj$]O2S>^O2S>_O2S>`O2S>aO2S>bO2S>cO2S>dO2S>eO2S>fO2S>gO2S>hO2S>iO2S>jO2S>kO2S>lO2S>mO2S>nO2S>oO2S>!$f|3>!$f|?>BQ>o!s/$CQ>n!s/$DQ>m!s/$EQ>l!s/$FQ>k!s/$GQ>j!s/$HQ>i!s/$IQ>h!s/$JQ>g!s/$KQ>f!s/$LQ>e!s/$MQ>d!s/$NQ>c!s/$OQ>b!s/$PQ>a!s/$QQ>`!s/$RQ>!tg%SQ>^!s/$TQ>]!s/$UQ>\!s/$VQ>[!s/$WQ>ZQ4gQ>XQ>!$My'!w+$q!#5[4S>!$^:u\!#@<,>>fm!~y3>!$N'1!z#$s!s@$!~q$!~c%!|%%!{s%!{e%!{W%!{I%!{;%!{,%!zw%>!$N'$S>tO2S>uO2S>vO2S>wO2S>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?!%H^3?1!y@B?0!s/$sQ>~!s/$CQ>}!s/$DQ>|!x>'{!x>'z!x>'y!x>'x!x>'w!x>'v!x>'u!x>'t!x>&3]Q!x37!wtd!#@G-g!yC$fR!w{9!wg0E!s+$F!s+$!$Nn1\O3S?2!s@$J!s+$!$Nn1!sF$!#3/,3o!s:&4!sT$L!s+$M!s+$NQ!~d$?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2S?<O2S?=O2S?>O2S??O2S?@O2S?AO2S?B!xJ4B!xJCA!xA&?@!xA&??!s/$EQ?>!s/$FQ?=!s/$GQ?<Q4sQ?2Q?;!s8$JQ?:!s/$KQ?9!sA$3Q?8!s/$4Q?7!sA$LQ?6!s/$MQ?5!s/$NQ>bQ!}Ky!#@G+Q!#@G2]!#?}/hfR!#?E,R!#?}$n!+c/$000i2\2Hx!se$\f0O1n20!sB'!''l%!+bu'!sF:1!sF31!sF~!sF~!sF~!sF~!sFo!s+$CQ57eg01C?!&m4,5;Q5<Q5=!zZ'6!+j0-]2K!#EU$]i2^3U1!+]C$^!+j3<!sF$Ai2_2U9!s2$_!sR'!tj&!sR6`2U!s~%`!sREa2U!&qP$a!sREb2M!u3%b!sRC!s+$Y!sL7!+kV&c3EPI!~/$ci2d2T!+SA$di2e2T1!s2$ei2f2K!tk%fi2g2V!s2%g!vKEh3Hpc!s3$h!+mUGZ!sLHU!uF=!tG'i2r!ts%i!sR?212Di2j2K!+B,$ji2k3S1!vy%k!s_+!uT<l3S1!+Bu$l!wzEm3S1!ta%m!sSEn3S1!tb%n!sSEo2S!t#%o!v\Ci2p3M1!'rL$p!sSEq2r!tS%q!vcEr2EB!s2$r!s+$Fi2s5HimgM!s5$si2t2M!s2%t!sy$E!#7>'12T!'<L$!+A}0!sL$4i2u3R!v%&ui2v3R1!tm%vi2w2R!un%wi2x2R!sK%xi2y4regs!s4$yo").
Qed.
End RUN.

Theorem s0_adler32_z : S0_adler32_z_stmt.
Proof.
  intros regs m rom retw usp a adr len R1 Hret R2 R10 R11 R12 Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd.
  exact (adler32_z_run m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd regs R1 R2 R10 R11 R12).
Qed.

Theorem s0_adler32_z_null : S0_adler32_z_null_stmt.
Proof.
  intros regs m rom retw R1 Hret R11 R12.
  eexists. split; [|split].
  - stepz F_1d230 D_1d230.
    stepz F_1d234 D_1d234.
    stepz F_1d238 D_1d238.
    stepi F_1d23c D_1d23c; znorm.
    stepb_tk F_1d240 D_1d240 ltac:(condZ).
    stepb_tk F_1d294 D_1d294 ltac:(condZ).
    stepret F_1d290 D_1d290 retw ltac:(rwR; reflexivity).
    apply mst_refl.
  - gres. reflexivity.
  - apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps.
Qed.

Lemma wrap_run : forall regs m rom (v : Z),
  getr regs 12 = Z_to_bv 64 v -> 0 <= v < two64 ->
  exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_adler32 + 0x0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_adler32_z + 0x0)%Z)) : word) m rom)
    /\ getr r 12 = Z_to_bv 64 (v mod 2 ^ 32)
    /\ r = regupd (regupd regs 12 (Z_to_bv 64 (v * 2 ^ 32))) 12 (Z_to_bv 64 (v mod two32)).
Proof.
  intros regs m rom v R12 Hv.
  eexists. split; [|split].
  - stepz F_1d5f4 D_1d5f4. stepz F_1d5f8 D_1d5f8. stepz F_1d5fc D_1d5fc. apply mst_refl.
  - gres. change (2 ^ 32) with two32. reflexivity.
  - reflexivity.
Qed.

Theorem s0_adler32 : S0_adler32_stmt.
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

Theorem s0_adler32_null : S0_adler32_null_stmt.
Proof.
  intros regs m rom retw R1 Hret R11 R12.
  destruct (wrap_run regs m rom 0 R12 ltac:(lia)) as (r0 & M0 & S12 & Er0).
  assert (G : forall x : reg, x <> 12%bv -> getr r0 x = getr regs x).
  { intros x Hx. subst r0. rewrite !getr_other by (exact Hx). reflexivity. }
  destruct (s0_adler32_z_null r0 m rom retw ltac:(rewrite G by (intros E; discriminate E); exact R1) Hret
              ltac:(rewrite G by (intros E; discriminate E); exact R11) S12) as (r & M & V & K).
  exists r. split; [|split; [exact V|]].
  - eapply msteps_trans; [exact M0 | exact M].
  - intros x Hx. rewrite (K x Hx). apply G. intros ->. cbv in Hx. intuition discriminate.
Qed.
End FXG.
