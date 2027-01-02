(* reloc14 fc941acc6917d96048a37f3554646877 *)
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
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzAdlerLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U0Fuzz_adlerA () := KReplay.lz_vm "#%$KC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!tkD!v$>1Z!uy/!tk-4True01C!t'@4BvWf!sIA7Z_to_bv!ux83and00C56Stdlib6ZArith6BinInt1Z2le!u0@1!s`>tC=!vwU4D17b2DU2Ck=U0Fuzz_adlerA3FXG4UADL3rd1I!vN=0!vj29Datatypes4list01I4!u$&9micromega:ZM!s1';!u=%!t|$!yK4!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp22K!urA1!sF<6option!xV8!ut35!t~I5!t~E3!x9<8B!t<&!sH6!{f-CZ!sT$Checker_soundK!#69:1!y0=bool!}B?!sF$1!tZA=!tZ0C!{x<4find!#47;3add!#8K9x!~@>!x-'!#8m`3rdnC:!sgU5WorldMTgt_checksum_fuzzer_dsl_!sQ$1M?loaded_segments!w5<3nat!{2>!sE$!{1E1!#6YA2!#9~@;bv_unsigned!vsW7FuzzMem7byte_atI!sjV6CatSim6msteps!#>:bmkstC9!shU3cks7CkModel?adler32_z_model!v8\Lib6lkeepsC<!#<fq3ULH!#=cx8BA_range!ve[6CkWalk7lo16_le!wTc4lo16!tZchi!tZihi16!#6z9x01!zy`6regup!#63=mul!sC=pow!sC=ltb!sC=sub!v5dcsu!t0>lor!vR83and01K!#3:d2!#MZH6bv_eqb!wl`7v_srliw!xYav_addi!sj`:step!tZ&;!~f`;!~f&code?W_!#5S+x38!t%oF!t%2!wz:?!s<2>!x2$!sE+8is_ecall!tioD!ti1!#Qm=N00!#<A@5!y{$C!{V76eq_ind!sB88!sB%_r!|U<6shift!sF>modulo!zWcsll!zWa9!zW%lli!zV}c!zV}c!yn}c!yPA9bv_!#Bi\!wF2add!wF}40!wF|!t%qD!t%2!|&cr!|&ir!|&~44!wb}4!wb}4!#H3WWalkTac>!vu$bne_ft_pc!vz}!#;V|48!#TGA2!wB}8!#N1`c_eq!#D'<eq!#DH<6eqb_eq!#YaH!#H+W5FuzzZ<mod_small_64!sm]9zc_eq_mod!zk_@getr_!#Ic$s_hit!#ZP<prod!#ZP>!sF$1!t[_A!t[0miss!}>feq!}>~!}>$!#>>|4!#>>|4c!#D$73not!|0<7eqb_n!|18!#c827!#_875False!#g77!#k%:2!}FD5Psatz06!sOK2!tLN!{5YSeqExec9!{5$zer!#G,`8!{-$lbu!{$|5!#Ax|5!#Ax|50!#6;\7z!#RSe5v_lui!#M9Al!xjgu!#C$|5!#C$|5!#C$|!t%q!v/1!#B5|!t%q!v/18!#|u?3!zD`7!|;%!#\U`:!#Op'!#[i|5!#<y|5!#<y|5c!#4w\4sx32!vn|6!#8g|6!#8g|60!#7}badd!#7]eadd!w`}!#7]|6!#7]|!#L^X!#aG0tu!sj`!#aG&t!#B,|6!#98|6!#98|68!|Dcsub!|Dfsub!w`}!#8n|6!#8n|6c!#4~cn!#4~gn!#4~|7!#9`|7!#9`|7!$@g<4l!vM~x7!#8M|7!#8M|7!#I+|7!#6r|7!#6r|!t%q!v/1!#5A|7!#5A|7!#5AW<FuzzAdlerLib;csub_nonneg!#]?E3!wH|8!#5%|8!#5%|!t%q!v/1!#4c|8!#4c|8!#4c|8!#4c|8!#4c|8!#4c|8!#4c|8!#4c|8!#mr|9!#3J|9!#3J|9!#3J|9!#3J|9!#3J|9!#RV`4v_or!#`P`step_or!w^}!#4y|9!#4y|9!$#Sabtgt!sh`;!w^$jal_x!|B~!#6T|9!#6T|9c!$Gre!$',]5z!}+[!#Ee/>csub16_machine!t^]6z!#bv[!t_0<land_negflag!t]b!#VUX!#w%+!$B}Z!tQ,!#\bY!tQ/!#b/X!vr1csub!xQilu!v0^8z!#q`]!$3d%!si'!vy[!z'2o!{bg;z!$@=$!$4\Z!tb1hi!tbg8!tb&w!$ZlaA!yR$sltu_shift!$[ec9!sw+!sob!$ap$_len1_path!vJW!$ap&:!$ap$_upd!sm_;!sm&ref!$&7W<RefMemcpyLib?not_in_regs_dec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold csub lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : FPState}.

(** kept by the DO16 tail loop body + checks (writes a1 a2 a3 a4 s6 s7 s8 s9) *)
Definition ULD : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 15; 16; 17; 18; 19; 20; 21; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the block DO16 loop body + checks (writes ra a3 a4 s5 s6 s9 s10 s11) *)
Definition ULB : list reg := [2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 15; 16; 17; 18; 19; 20; 23; 24; 28; 29; 30; 31]%bv.
(** kept by the short byte loop (writes a1 a3 a4 a5 a6) *)
Definition ULS : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the tail byte loop (writes a1 a2 a3 a4 a5) *)
Definition ULT : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the short-path reduction (writes a0 a1 a2 a3 a4 a5) *)
Definition ULM : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the tail reduction + combine (writes a0 a1 a2 a3 a4) *)
Definition ULR : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the block-end reduction (writes a3 a4 s5 s6 s9) *)
Definition ULE : list reg := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 15; 16; 17; 18; 19; 20; 23; 24; 26; 27; 28; 29; 30; 31]%bv.
(** kept by the halves/tests and the len==1 path (writes a0 a1 a2 a3 a4) *)
Definition ULH : list reg := ULR.

(** 2^64 - k literals *)
Definition NEG (k : Z) : Z := 18446744073709551616 - k.

(** the sixteen pointer-overflow constants of the DO16 loops:
    a0 = -1, a5 = -3, a6 = -4, a7 = -5, t0 = -6, t1 = -7, t2 = -8, t3 = -9, t4 = -10,
    t5 = -11, t6 = -12, s0 = -13, s1 = -14, s2 = -15, s3 = -16, s4 = -17 *)
Definition CK16 (regs : bvmap 5 word) : Prop :=
  getr regs 10 = Z_to_bv 64 (NEG 1) /\ getr regs 15 = Z_to_bv 64 (NEG 3) /\ getr regs 16 = Z_to_bv 64 (NEG 4)
  /\ getr regs 17 = Z_to_bv 64 (NEG 5) /\ getr regs 5 = Z_to_bv 64 (NEG 6) /\ getr regs 6 = Z_to_bv 64 (NEG 7)
  /\ getr regs 7 = Z_to_bv 64 (NEG 8) /\ getr regs 28 = Z_to_bv 64 (NEG 9) /\ getr regs 29 = Z_to_bv 64 (NEG 10)
  /\ getr regs 30 = Z_to_bv 64 (NEG 11) /\ getr regs 31 = Z_to_bv 64 (NEG 12) /\ getr regs 8 = Z_to_bv 64 (NEG 13)
  /\ getr regs 9 = Z_to_bv 64 (NEG 14) /\ getr regs 18 = Z_to_bv 64 (NEG 15) /\ getr regs 19 = Z_to_bv 64 (NEG 16)
  /\ getr regs 20 = Z_to_bv 64 (NEG 17).

Definition CKR : list reg := [10; 15; 16; 17; 5; 6; 7; 28; 29; 30; 31; 8; 9; 18; 19; 20]%bv.

Lemma CK16_kept : forall l r1 r2, CK16 r1 -> lkeeps l r1 r2 -> incl CKR l -> CK16 r2.
Proof.
  intros l r1 r2 H K Hi. unfold CK16 in *.
  repeat match goal with |- _ /\ _ => split end;
  (rewrite (K _) by (apply Hi; cbv; (first [solve [liafast_keep_section; tauto] | tauto]))); (first [solve [liafast_keep_section; tauto] | tauto]).
Qed.

(** the block loop counter: [li s11,-347] then [addiw s11,s11,1] until zero *)
Lemma ucnt_S : forall k : nat, (1 <= k <= 400)%nat ->
  sx32 ((two64 - Z.of_nat (S k) + 1) mod two32) = two64 - Z.of_nat k.
Proof.
  intros k Hk. unfold sx32.
  replace (two64 - Z.of_nat (S k) + 1) with ((two32 - Z.of_nat k) + 4294967295 * two32) by lia.
  rewrite Z_mod_plus_full, Z.mod_small by lia.
  destruct (Z.ltb_spec (two32 - Z.of_nat k) 2147483648); lia.
Qed.
Lemma ucnt_O : sx32 ((two64 - Z.of_nat 1 + 1) mod two32) = 0.
Proof. reflexivity. Qed.

Section UADL.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at USEGS m).
  #[local] Abbreviation BS := (bytes_at USEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn USEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v USEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  Lemma rd_amagic : rdn USEGS m (Z_to_bv 64 AMAG) 8 = Some amag_bs.
  Proof. apply rd_amag. exact Himg. Qed.

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG; lia) end;
        exact rd_amagic
      | exact amag_bs_v ]
    | step_simpl; gres ].

  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.

  (** a just-written negative literal respelled as [2^64 - k] *)
  Ltac negz :=
    match goal with |- context [regupd _ _ (Z_to_bv 64 (Zneg ?p))] =>
      let v := eval cbv in (18446744073709551616 - Zpos p) in
      replace (Z_to_bv 64 (Zneg p) : word) with (Z_to_bv 64 v : word) by (apply zv_eq; reflexivity) end.

  Lemma AMAGIC_range : 0 <= AMAGIC < two64.
  Proof. rewrite AMAGIC_val. lia. Qed.

  Ltac srli_z F D x := stepi F D; znorm; rewrite (zv_srli x) by first [assumption | lia
      | apply amag_u_range; assumption | apply amag_v_range; assumption].
  Ltac mulhu_z F D x := stepi F D; znorm;
      first [ rewrite (zv_mulhu x 4223091239536077) by first [assumption | rewrite <- AMAGIC_val; apply AMAGIC_range]
            | rewrite (zv_mulhu x AMAGIC) by first [assumption | apply AMAGIC_range] ];
      first [ change (x * 4223091239536077 / two64) with (amag_t x) | change (x * AMAGIC / two64) with (amag_t x) ].

  (* ===================================================================== *)
  (** ** errmsgstr+0x758: halves and entry tests                                      *)
  (* ===================================================================== *)

  (** [len == 1]: to the epilogue with the value *)
  Lemma ua1_run : forall regs (a : Z),
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 1 ->
    0 <= a < two64 -> 1 <= len0 -> 1 <= adr0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x38)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a [BA adr0])
      /\ lkeeps ULH regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U0Fuzz_adlerA ()) [] "#-3Sp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>g003jS1?Q1<g004DS1@f1g005FS1AQ!t=$5iS1B!t'$!tP$CO1S1Dg006GS1Eg006cS1FQ15Q1DO2dO3S1GO2g007FS1HQ1;f0O2S1IO3Q!t5$Q1@f2Q!t'$Q1BQ11!s~&JO1S1KQ1EQ!st&K!st&LO2Q!so$p,4adr!st$M!st/3!st-!u|%1!v#+NO1S1OO1S1P!t%-P!t%&Q!t%'!sb$3O1O2S1RO3g007lS1Sg008GS1Tg008cS1Uf3!uP$9AS1Vf3!t?-!s%~!s%p:!v4%WO1!s$1S1X!s93!sI5Y!sIC!s$ES1ZO2O2S1[Q1T!w;'p,4len0O2!s:1!xZ%g009]!s4&Q!z-$;7S1\Q1>Q!z|$;SS1]g00<3S1^O1g00<_S1_Q!s3&=?S1`!sP%=]S1aQ1>f2O2!{J$>;S1bQ1>O1O4S1cg00>YS1d!s8$g00?7S1eg00?[S1f!s;'@FS1gg00@eS1hQ1hg00AES1ig00AeS1jQ!sQ&Q1gQ!sG$Q!sB$BIS1k!tU%C4S1l!u5$!z1,mg00CWS1ng00D>S1o!sF$2!sF+pO4g00DaS1qO7S1rg00EAS1sQ1h!td$EcS1t!tI7Q!t`9Q!t[$Q!t6&3O2S1uQ1nQ1uO4Q1qO7!s^Bug00FGS1vg00FnS1w!s<%Q1pO3S1x!sk&O7O8g00GQ!sq,iO2S1yg00H3f0f2g00HeS1zg00I?S1{g00I_S1|O2S1}!~?${g00J?f0f2O2Q1|O3dg00J!tT%Uf1O3O4S1~i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4!yo%!zH-f1O2S20Q1SQ1Tf!s5$Q1V!yW$KJS21f1f2O!s$$pB1000pB1123!s+$4f0!{B&!{#&f3O3i257__arith!t\$5i26;liafast_de!u$%6!{_$KgS22Q!#8:%8O1S23O1S24Q24!t]$?g00LAS25Q1_Q24O1S26O1S27g00LcS28g00MdS29p,1mQ1Mg00ONS2:g00OmS2;!{_$2<g00PLS2=Q26g00PnS2>Q24f0Q1]!s|&?O3O2!#6q+HQ1;g00QNS2@Q23f0O2!#6G&g00R8Q!t@%!}z'3S2AO2S2BO3O2S2Ci271b!w4$7S2DO2Q22Q24Q2DQ22Q1=!s%$Sg00S<S2EQ29g00T@S2Fp,2fxf:Q1A!#7X&!#5-'1!s%$!s/>NO1S2GO1S2H!#48%2I!s/'J!s/'K!#4U'2LQ1EO3S2M!u?%3romO5Q!tR'0!tR72!t@'!tC+!tO'!tB'!s$7S2N!t9&O!t9/S2PO3!xS%!#;+%0!#;+&D!sV&QO2S2R!w=+UBS2Sf9Q2!z~$2AQ1]!#52$3S2T!z_$3g00VRS2Ug00WUS2Vf:f0!xH$2i281r!wY$8O2f0!wU$C!tM&27Q2<Q!y5$Q!y0%1Q!y$7Q!x{%1!x{$2BO3!x=/Q!x8$!v_+>Q!vx3!ue0!uM'Q2Sf=Q!u5'Q2UQ2Vf>!u''!t~-!tu83!tu?4!tu+g00Xj!zj'1!~F%Q1UQ!zs%WQ1V!vl$BQ1WO1S2XO2S2Y!}V$ZIf@!sX-g00[PS2Zf@O1!#:k$!s2%!#@u&!s%M!#@K$2[O1S2\!y@,]!s1,^!s1,_O1S2`O2!ta$\UfA!ta1]\S2afA!ta+!s2$Q!sW+^a!wj;D!wjMC!wj&S2b!wm+D!wm1g00_;S2cQ!s%dfC!#Cv+!~1%d!{x&e!t`'afBO1O2S2fO3S2g!#DN/2[!vU%h!s[&i!|P+`?S2jfBg00`\S2k!~<'!wS&l!~L-O!wB'mO2S2n!uq%oO3S2pQ2QQ1RO3S2qQ!t&'Q2Z!t_'rO3S2sQ2Q!z9$S2t!tj'K!t]&u!#Eg,XO1S2vO2S2wO3S2x!sR'P!sR&y!sR-2!s%R1!s%~11Q2_O1!s$IS2z!sKE!s$1S2{!s3/|O2S2}O3S2~Q!v^0!uf-!|?'S30!s,%1O2S32O3S33Q!vg0!u;/!t5/34O2S35O3S36!xS$!xH%1!xK&!#35$37O2S38O3S39!xm,1{!#D%$a9S3:Q31Q!sM%!#K<'Q1Un010!s#$20000S3<O2S3=O3S3>Q!za-aVS3?Q1UQ3<!z3$3@O3S3A!u8-{Q1>Q3;Q34Q1Ui291cn01129!t%$100O2S3BO3S3C!tn-B!yJU!sVF!xGU!s$'S3DO1S3EO2S3FO3S3G!w8+g00b3S3HQ37O1S3IO2S3JO3S3KQ!~^,1Q3I!~d,3LO2S3MO3S3N!y7-!vH%!wV%!sH$O!wV>PO2S3QO3S3R!t6-jQ3LQ2kQ!~{&9O1S3SO2S3TO2S3UO2S3VO3S3W!tE,!x,&P!x,%XO3S3Y!wP<3D!v2/ZO2S3[O3S3\!u=4OQ3Z!u,%!xZ2]O3S3^!sV,2jQ3HQ3LO1Q!tt%_O2S3`O3S3a!w'/c8S3bQ3_Q3I!ty%cO3S3dg00cUS3e!#8z1C!#8z1S3f!sB'Q3dQ!#@j13g!#@j0!sI$QO2S3h!tt'SfBQ2!tn$iO!}\$j!#9M%CQ3dO3S3kO2g00d0S3lQ29Q!t>-1{Q1=g00e4S3mQ15!#64%2d!#UW+2d!#UW$3n!#6Q&U!#Ut,U!sC&oO3S3pfC!#9j$3ng00eaS3qQ1@fCQ1GO2Q2@!t/,3S!sj,3S!sj&r!#@I$!ye01g00ffS3s!#Dt%2L!s_';Q2L!s_&t!xz$!{J$uO2S3v!#<y/3gQ1zQ25Q1<O1S3wQ1s!s1$O2S3xg00gj!v&%29fCQ3t!sb,g00i2S3yQ3nQ1GQ3rg00jMQ1z!#N%$khS3zQ3yO1!v}$lhO=g00nCS3{Q16f0O1Q16f1!#?H%?Q16f2O1f1f0!#BC%>Q2@f3f2!v:$f!#D<$3S3|!#M2$!sI,2f1!sI%2f0!#C$'6f3O1!sA$3!sV%S3}Q3|!sB&4O1!t$$!sB&g00naf2!tJ%f0n20!w&'1!}j$000i2:2b!#?f$:i2;2b!#OX$;i2<1n!s1$<S3~Q!uR43}pB112:!s+$;!s+$<S40f0!}#$!#Ip11Q!#JV,41!#=1$42Q3sQ2MQ!x'$43!w#$>Q41O2!uz+Q1;Q4!vG%!s1$3O2O3dO4i2=1HpB212=!|0'!tA$!t&$!y=&41!y=%44Q3vO3g00oES45Q1<Q42Q1<!}U1Q2cfEQ2eQ!zz%E!|{%46!z}5!#C8$O3f0!#Lf6!#C3U!s%5!tX%!~E&afD!zs$47O3S48!#Ah,jfDQ!#B8%49O3S4:!#B8&!#B5/!se$O3!#B/&Q2uQ2wO3Q2yQ2}!s6%3!sF$yQ35!sN%!#8r'!se%!#=O$4;!sm%i!#8l54;O2S4<!#8l<4=!sc1!#82$!s<$!tJ&!s{/4<!#=3$!#7R2!sh%3F!tt/3HQ4;O1S4>!sF%!#;$,4>!v]-?!sE%!#:z64?O2S4@!u4>A!t&2jQ4?Q3!#N3'!#:X0!sT$!tz'[!tC54@!#:$8!sP/!#9z$4?!#9z&4B!x2'!t8&bQ4BQ!uj$!s>$!#9404CO3!#V<$g00oaS4D!#OB'fCO2S4E!{g?f0Q3S!s}$42!{J0!s},Q!sx-g010?S4Fg010_S4GfC!vg$YO1S4HO2!sr$S4IO!}'=f0!t:D!x8$CO1!s0$!u-81I!sk9i2>1z!sp$>Q!#;O$!s`-D!|w0C!|8%S4J!so3!#<#/Q!#;z/h!#;z,h!#3y%KQ3oO3S4LQ4JQ2cQ4JQ4Kg011?S4MQ1@Q4J!#;c+0!#Yq$4NQ1AQ4NQ2m!sx&!s2$!sx&OO2S4PO!#;n3Q3sQ44!#6B%Q!#4@y4J!#3|/C!#3|%!zN&!#3v2C!#3v`C!#3v'RO!#3v<RO2S4S!}h>TO!#3v6T!#3v9S!#3vPRO1S4UO!#3v3U!y\+S4VO!#3v<VO2S4W!u4>XO!#3v3V!#3v<X!#3vAW!#3vKV!#3v'YO!#3v3YQ!uj$2S4ZO!#3y2Q3xg012CS4[!#B5&!{\$4!#B6-13JS4\Q4KQ1GQ4Og014e!#B6$Q3zQ4\!#B1$16@O=Q3~Q!#?5:2!#?>,JO1S4]O1S4^O1S4!#SY'S4`!#?M%a!|1$2!|1&b!#?M&`!#?M2a!#?M+bO!#?M$!#?H6`!#?H,`!}S&cQ4QO3Q!#?C%a!#5>6Q2cfF!#3s/E!y=%!sg$eQ2iQ!~x&eQ2Q!tY%!~p1O3O2S4fO!#?a~!tW%!~G+E!#?E'gO3S4h!#ZW'4i!~P0E!~PaE!~P+j!~P>jO2S4k!|B>l!~P8l!~P:k!~PQjO1S4m!~P5m!x9-n!~P>nO2S4o!u4>p!~P5n!~P=p!~PBo!~PLn!~P+q!~P5qQ!uj$!s>$!#?H1r!#>I146!{]8!{A'f0Q!zz%Q4a!#=90r!#?:6fDO2S4s!syC2m!syH49!so=!#?b$!sg<!#>p04:!sQ3!#>W7G!#>=%tQ4:!t7$:!s:$s!~>$:Q3oO2g017[S4uQ10Q1OO1S4v!~K$v!y9,!#>B$!s7+!#3r%wO!#S421!#>D%c!#59%x!#A91!#7A$8C!#7>+:Q4c!#7>/9JS4y!u-%Q4wg01:!#7>-!#RI%1<!#7>A1Q!#6~-z!#6~%{!tk$a!tk&|!#6~&z!#6~2{!#6~+|O!#6~<z!#6~,z!v2&}Q4x!#6~+{!#6~9Q2cfG!#7%/F!}n%~!#3=-2jfFQ2nO2S50O2S51O3S52Q2Q!x-&52!#X^-O3S53O2Q4uQ!x/6O3O2S54O!#7Y{!tg%1RO3S55!#79/!uQ%56O3S57!#7?ZF!#7?&58O!#7?;58O2S59!#51<5:O!#7?5!s<$!#7?559!#7?O58O1S5;!#6;11Q5!xO-5<O!#7?;5<O2S5=!u4>!#Pe2jQ5<!#7?;5>!#7?@5=!#7?J5<!#7?&5!#Qp%!#7?,5?Q!uj$!#7?55@!#6N2@fFQ5!zH$A!|$8!{D'f0Q!zj%Q4{!zk0!sy,S5B!#7L-Q1UO2S5CQ!s=221!|+$!#4f&!#O`8!tF%!#6}$!t>;!#6}2i!sQ3!#6}04LQ4iQ2c!sO$Kg01=[S5DQ1@!s7%O2Q!#MY3!#6;&}!#4N$5E!#8W1!#6;$>_!#6;+iQ4}!#6;/?fS5FQ4K!s%$Og01AA!#6;+5F!#6;%B\!#FSC1Q4^O1S5G!#6C'5H!#3j%I!ts${!ts&J!#6C%5H!#6C15I!#6C'5J!#6C<!s}$!#6C%5HO2dO3Q5E!#6@'5I!#6@<Q2cfH!#6C/G!#D'&!#6@,G!#P03S5KQ2iQ!wT%!s2$O2Q!#FL{!t;%!t]&Z!tq'S5L!#5`&S5M!#5cRG!#5c'NO!#5c<NO2S5!#p4=5PO!#5c6P!#5c9O!#5cPNO1S5QO!#5c3Q!wo+S5RO!#5c<RO2S5!#S\=5TO!#5c3R!#5c<T!#5cAS!#5cKR!#5c'UO!#5c3UQ!uj$!#5c6V!#5c151!#498!z[&!#E|+5I!#4A0V!#E|6Q4FQ4GQ50Q1ZO2Q2mO2S5W!#5E:K!#ED&!t&A>!#<h&!#^$5!{?'I!sl>!#]|257!sQ3!s@-!#CI4!#4+-X!#3,,X!#BJ$5Y!#7Q1!#5w$D7!#5w'!t>2g01EBQ1QQ1G!t<$0!$,g$5Z!#5R0J!tD,[!tD&5ZQ5[!#4K%Yg01F]!#q:&1H8S5\O2S5]g01HX!#;0+GQ2yO2S5^!s6$!$@k$1J3S5_f0Q1@Q!~`$O!$@w&!x@1R!sZ+Q5_Q1@fH!ss$f0!sTEf0Q1R!sM5{g01K5S5`Q4G!|c,ZO2S5aQ5aO2!{o$?Q1{f0!sb3!$F;'!s1$!t6%`f0!t\1!$A~$>!#sp&!sI$1f0O2S5b!sL$!#8l$!#s6$S5c!#si-!#rt$S5d!sa,2f1O2S5e!t/&1!~Q$fQ5c!sI,3f2O2S5g!sI-g01KR!tE%!#sj:?1m!t~$?!s+$<!u+&5fpB1!s;$112<f0!uh,!#Lq,\Q1]Q1^O1Q!$K8%Q!$Jo%Q!$Je%!$GnAmg01L2S5hQ1m!$HH'yQ1~!$FG$!$F;$!$F2$!#<9%!tT2O3f0!$Dt&@7!$Dt%!s7$@O3!#<K%5ag01LYS5i!u2S!$JqV!$LI$UO2S5jQ1n!uO/!v%AQ1v!sd'!zC$k!$Jd'!v1=!$=A&!#CT'Q1V!{20O2!v>'!v3&2O6!|O$R!{z$g01M`S5l!vu4!sM$^fCO6!}O$7!}O$g01NdS5mfGQ2>g01P1Q16Q15O1S5nQ1<O2S5og01PQS5pQ!s9$Q2iQ56O4Q2>Q5oQ!s=,QQ1RO4S5q!s@4iQ51!sW6eQ4~O4Q1]Q5oO1S5rO3O3O3S5sO3S5t!sx%Q5]Q1zQ3wQ2=!~g%O2O2O6!u=,y!u=$Q1S5ufGQ5tQ2yQ3xO4O6!#D--3sQ5I!#CV%v!#Bv&X!#Cu%w!#Cg&X!#Cg2v!#Cg+wO!#Cg-O@!#8F5w!#8FJ!#EW']O1S5xO1S5y!#78+!#Sz,5!#Sz%5{!#8V7R?!#8V/w!#8V/SJQ1LQ3oQ1AQ!#8N2!tO'!s%&7!tK'!s$,S5|!#8g,|!#8g%{g01TeQ5]g01V@!#8W/!vy$}!#7M2@Q5LQ53O2O2Q5\!#MB4G!#MB%~!#8\5u!#8\%!s^,S60!#?@&CQ!s2+1M!tD25C!t<5{Q5`Q4G!$Yn'ZO2S61Q4G!||$!s4$2!#8p0!sg2>!sa+!#8o-Q6!uP0>!#9C&U!sM/!$S2&!uC0!#9C4b!sC$g01W[S63Q5cO1S64!#9;%63Q5dO1!sR'e!so&1000S65Q64!s@'g!s@-g01X4!#8z@A1y!t]$Ai2B1x!s1$B!th&65pB112A!s+$Bf!$UI&!$3a&!$]H$!#6p2aQ1>f1O2S66!#6u+e!#6uUm!$Z]1!$[a&1XU!stVuQ5hQ5j!#7$&6O8!#7&:!uy$3!s[$!$Y$+0!~w'f1Q1U!wk$Y9!$Xl'!$Xr'!vB+fCO2!#7L,6!#:Y'62Q5i!v`-!#:Ou!#:D$!ub+!sSEvQ!#:9PU!#:4%U!#:/<61Q5i!$cj+!yC'>Q2>Q1^g01YVS67g01ZBS68Q1>g01ZkS69!sJ$:!s%';O1O1S6:O1S6;O2S6<Q!sT$Q!sO,;O1O2!s6'!sJ$=O3S6>!wj$[TS6?O2!w,'O3S6@!w2,c!z_Dr!z5'!{%X!#>m%!{%'S6A!su`1x!wq0S6B!su,!y=96A!{|D!xk1O8O8!|$C!s+$!$b3&20!y'%!~P%CQ1VQ21f2f3O2S6D!#6V%EQ1[!|:2!$b4BCp,3Ha0p,3HnwO5!|Y0!#A#&M!#86%l!#4F+!sB%}fDO6Q5~g01\@S6FfGO1!#>n'53O2Q!#>i&53!#>i&!#?3%uO2S6G!sF+2u!sF$S6H!#?44w!#?4$6I!#?4&!#kH%6!#[u'!#k:26!#[u+6J!#?4C6J!#_a=!#o`'53O3!u0$cQ57Q1G!#Tv&@Q23f<!#n{:6J!u3&K!#?=7]F!#?=-!tW/g01^L!t5$L!#kE&U!#pI,!$E>$f<g01_g!#>d$a!#c2&!#>Z'27Q2!$e#&!#d6$!#l=/U!$=K'!~>+4!$^C/=!$^C%S6L!#?62M!t1<1U!sv0!sa5!#Z[%!yb/S6M!#V[$!sx2f0!sp9!#;[;!#;Q-!#:DD!$n:'5jO3!#MZA!#:K,?Q1>f0Q21!ud&O3!#:21O1!|U/!sW%!ue'6M!#bm%!#@t1!vg01I!wX:>!$bu'!#@h$f9Q6Mf0O6!{D%Q3s!wa$UO2g01b]S6N!}i96GQ6HO6O?!#uM@!#GR,6O!}'&PQ6K!}-&6O!}-3P!}-,KO!#e};!sr$!#HF%6O!#HF$6QQ6K!#f$'6PQ!#f$>Q2cfI!#f'/H!#f'5H!$75@!sY&S6R!#d@,!~+$!#oR%!#f>r!t7%!#t^-S6S!#e|JH!#e|&6!$7g1!#cn-6TO2S6!#R2'!#cn46VO!#e|5!s<$!#e|56U!#e|O6TO1S6WO!#e|26W!wh+S6!$7g%!#e|66XO2S6Y!u4>Z!t&2jQ6X!#e|;!sT$!#e|=6Y!#e|J6X!#e|&6[O!#e|26[Q!uj$!#e|56!#NE22B!{=8!y/$f0O3Q6P!z10!sg-!#:T1M!sQ3!#:T7L!$'6$6]Q5MQ2cQ5MQ1Lg01c_S6^g01dbS6_Q!$'3%2Q1C!~I%`Q1AQ6`!$W<+!s2$!}^&aO2Q1PO2O1!#;67Q!#;6%b!#;60V!#;6$eBS6c!#;9+MQ6Q!#;9/fHS6dQ1LQ6ag01gc!#sv+6d!#sv%i>O<!#svC5xO1S6e!#4l+f!#4l%g!ts$P!ts&h!#4w&f!#4w2g!#4w+hO!#4w<f!#4w,f!v?&iQ6b!#4w+g!#4wBQ2cfJ!#4z/I!#4z5I!#4z@!sY+!#rd%6jQ2uQ6^Q!xM%!x@1O3!x1-!#5;o!tE%!#t'-S6k!#50BI!#50'l!#50=lO2S6m!~z>n!#507n!#509m!#50PlO1S6o!#504o!wv+S6p!#50=pO2S6q!u4>r!#504p!#50<r!#50Aq!#50Kp!#50's!#504sQ!uj$!#506t!#C\74GQ6_!y{$PO2S6u!#Qm%!#5K8jQ2u!#5K$g!#5K0t!#5K96S!sQ3!#5K7Q!#5K%vQ6S!t7$SQ1Q!{r6!#`51!$s|-S6w!#5P+6w!~7&x!#5P@i!#3[%y!#7i1Q3xQ!#5K,6SQ6i!#5K/jYS6z!tr$xg01l4!#5K,z!#5K%mO!#5K@1Q!#5C-{!#5C%|!tf$g!tf&}!#5C&{!#5C2|!#5C+}!#5C={!#5C,{!v2&~Q6y!#5C+|!#5CEQ2cf!$p~-afJ!|N$70O!#5I0J!$H3&71O!#5L8!s_&!#5O,!#B7'7!~Q$!xc5!xG$!#5Wy7!#5L+74!#5L&S75!#5O:J!#5O&76!#5O<76O2S77!#3A<78!#5O6!s<$!#5O577!#5OO76O1S79!#5O379!x#-:!#5O<7:O2S7!$zK=7<!#5O37:!#5O;7<!#5O@7;!#5OJ7:!#5O&7=!#5O37=Q!uj$!#5O57>!#5O<g01njS7?!$ws$7@!#5\$7A!#5\>!yJ$!#5\$|!zF0!t7-!#5\1k!sQ3!#5\06]Q6kQ2cQ6k!#Cs$oHS7BQ1@!s7%!$Br5!#5[-]!#5[,7C!#Vo+7C!~O%7DO!#X8:~!#3n$7!$8x06tQ3xg020MS7!#X;+6kQ6~!#5[-21US7!#X;$LQ7Dg0230!#5^+7G!#5^$24K!$XPI!#D:,!%<['7HO1S7IO1S7JO1S7!$q1+7!%<a%7M!u@$|!u@&N!#60%7L!#6017M!#60'7N!#60<7!$wC,7!$wC%7OQ7!$9H+7M!#60HQ2cfL!#63/K!}2%PO!#630K!#63'QO!#638!s_&!s=$!$F|8S7SQ2uQ!yK%!s2$!yK2!y/$O3O2S7TO!#S/l!tE%!#63$U!#63&S7V!#662K!#66'W!#66=WO2S7X!#4$=Y!#667Y!#669X!#66PWO1S7Z!#664Z!x&-[!#66=[O2S7\!u4>]!#664[!#66<]!#66A\!#66K[!#66'^!#664^Q7Z!#669_!#Ri2w!#5f8!z9&f0Q!yr%Q7!%>G0!so4!tL$g025fS7`Q4GQ3?Q2vQ3SO2Q4HO2O1!#6y:S!#EW&!t1=!#6y075!sQ3!#6y1vQ75!t%$5Q1Q!|O'5Q1Q!#6t42\O1S7a!#6`,a!#3#%b!#6`:7O!#4F%c!#8x1Q3xQ!#6[,75Q7O!#6[/6eS7dQ1Q!td$bg028@!#6[,!#S`%29[!$WmB!#61-e!#61%f!ti$!%$<%7g!#61&e!#612f!#61+g!#61=e!#61,e!v0&hQ7c!#61+f!#61KQ2cfM!#64/L!}0%iO!#640L!#64'jO!#648!s_&kO!#64;!#4j+lQ2y!xk'lQ2y!#6<2a!#6<'m!#6<j!tB%!#6-$n!#6-2L!#6-'oO2S7pO3S7q!#649!sH$r!#3~=s!#647s!#649r!#64PoO1S7t!#644t!x&-u!#64=!zA$v!u4>w!#644u!#64<w!#64Av!#64Ku!#64'x!#644xQ!uj$!#646y!#642}!#4y8!z1&f0Q!yj%Q7f!#3&0y!#F57!#6/$21Q2|Q7a!#6/Cl!#F&&!t+=!#6/1V!sQ3!#6/04tQ7V!t%$VQ1Gg02;6S7z!|G$V!$W>$!s1%1G!#5j;h!#4#%!$6u07_!#EL$<9S7|!#5o+VQ7h!#5o/=?S7}Q1G!$vy$g02>Z!#5o,}!#5o%@5!$WIE!#E&$~!#5w'80!#5w$8!tv%f!tv%82!#5w%80!#5w181!#5w'82!#5w<!s}$!#5w%80!#5w$83Q7{!#5w'81!#5wNQ2cfN!#5z/M!|v$84O!#5z0M!#5z&8!#R%&!#5z2!s_&6O!#5zC!#4['87Q2QQ!xa%87!$XK$!s1&QO2S88!#5wg!t4%!#5i-M!#5i&89O2S8:O3S8;!#5i8!sH%!%7$=8=O2S8>O3S8?!#5o28!%7-98!%7-P89O1S8@!#5o38@!ww-A!#5o<8!ua$B!u:>C!#5o38A!#5o;!sT$!#5o=8B!#5oJ8A!#5o&8D!#5o38DQ!uj$!#5o58E!#4~17k!{[8!yv'f0Q!yb%Q81!yc0!so4!#qY9!zg+86!%Dc%!soC7p!so=f0!sg@!#6C1q!sQ3!#6C1LQ7qQ2cQ7qQ4Kg02APS8FQ1@Q7q!#UG$!s1&!#6C;83!#4K%G!#7}1!#6C$BTS8H!#6C+qQ83!#6C/C[S8IQ4KQ1L!#6C$E6!#6C+8I!#6C%FQ!#E4C!#6;,J!#6;%K!tn$1!tn&L!#6;&J!#6;2K!#6;+L!#6;=J!#6;,J!#6;%MQ8G!#6;+K!#6;QQ2cfO!#6>/N!}E%NO!#6>0N!#6>'OO!#6>8!s_&PO!#6>K!#5,2N!#5,'QO2S8RO3S8SQ2iQ!x~%8!#Tz%!s1&!sJ$!#Toe!t1%!#3|5!t/$!$#t=8VO2S8WO3S8X!#683V!vK%YO3S8Z!#6>3!$$$P8QO1S8[!#6>4[!ww-\!#6>=\O2S8]!u@>^!#6>4\!#6><^!#6>A]!#6>K\!#6>'_!#6>4_Q!uj$!#6>6`!#4\13!#Cy8!yT'f0Q!y@%Q8!$:#0!so48:!so@Q32f0O2S8a!srG>!sr=!#6A$!sg<!#6A08?!sQ3!#6A38?!t%$?!#6A$GlS8b!|6$?Q3o!|A&?Q4K!#6A;!#R_%8!#TJ08E!#6A$HoS8d!#6A'8?Q8M!#6A/J5S8eQ4KQ3o!tO%KP!#6A,e!#6A%Lk!#d+F1Q7IO1S8fO1S8g!#6Q+!%n3%8i!t~$K!t~&j!#6Q&h!#6Q2i!#6Q+j!#6Q=h!#6Q,!%Hu%8kQ8!#T_+8i!#6QTQ2cfP!#6T/O!}[%lO!#6T0O!#6T'mO!#6T8!s_&nO!#6T[O!#6T'oO2S8p!t//!#3+/!sE$!#}|=8rO2S8sO3S8t!{u$!yy%t!$Fi$!s1%2iO2S8u!#7<a!t-%!#3z/!tJ$vO2S8wO3S8x!#6Q3q!#6Q6S8yO2O3S8z!#6W8oO1S8{!#6W4{!wz-|!#6W=|O2S8}!vQ>~!#6W4|!#6W<~!#6WA}!#6WK|!#6W&90!#6W390Q!uj$!#6W591!#So2@fO!$^x$9!#6a9!xy&f0Q!xe%Q8i!xf0!sy48W!so@Q1@fP!tA$!#F$&!svB5C!tgDs!tgIY!so=!#7V$!sg<!#7V1Z!sQ3!#7V06vQ8Z!t%$ZQ1Qg02NFS93!|P$Z!#V6'!sB$!#7V;k!#5V$94!#981!#7V$OIS95!#7V+ZQ8k!#7V/POS96Q1QQ4K!tO%Qj!#7V+96!#7V%SE!#FqB!#7F,97!#7F$98!tn$!$+|%99!#7F%97!#7F198!#7F'99!#7F<!s}$!#7F%97!#7F$9:Q94!#7F'98!#7FWQ2cfQ!#7I/PO!$9n4P!$9n@!sY+!#7@XP!#7@&9!%dq=9;O2S9!#To=9!%dq7!s<$2S9>O3S9?Q2yQ!yx%9?!#WM'!s=$O2S9@O!#7U]!t'%!u-/9!#UtCS9A!#7-/9;O1S9!%cQ%!#7-,9B!w_+S9C!#5?0!vB0CO2S9D!vB>E!t&2jQ9C!#7-;!sT$!t}'!#7-59D!#7-J9C!#7-'F!y\+!#7-'FQ!uj$!s>$!#7-1G!#4J2!#sv8!xH'f0Q!x4%Q98!#4R0!so335!so@Q9>!#6u%!soC!u=$g02T`S9HQ8vQ3!&7~$!t+<f0!s|D>Q8yQ1>!tm;1I!sh>!%/F28z!sQ3!#G[4zQ2cQ8zQ4K!$;g9!&'=R!&9$'!s$=S9I!$<K+9I!#5%%JO!$<K>9:!#6M%!#I|091!$<K18zQ9:!#88/U>S9LQ4KQ9Jg02VY!#85,L!#85%X4!$JpE8fO1S9M!u;,!&Aq%9O!tn$8!tn&P!#8=&N!#8=2O!#8=+PO!#8=<N!#8=,N!v:&QQ9!$Xi+9O!#8=ZQ2cf!&,X-afQ!#3_$!#7|0jfQ!#Hc&9SO!#8F8!s_&TO!#8I[Q!#8I'UO2S9VO!#8L:!sE$!%g9=9XO2S9YO!#8O4X!u:%ZO!#f=39W!#GR79[O2S9\O3S9]Q2i!{y6!zy$!$>}d!t,%!#8W$^!#8W0UO1S9_O2S9`O3S9a!#8]0_!w|-b!#8]=bO2S9c!vS>d!#8]4b!#8]<d!#8]Ac!#8]Kb!#8]'e!#8]4eQ9_!#8]9f!#6{6!$K6%7?Q11Q30O1S9gO1!$<e$9h!$<e>!wG$!#76$!%kt0!t7-!#6L09A!sQ3!#6L1tQ9A!t%$AQ1G!#oy%!s2$!#?R%A!#FL=9!$Y+%9!#H-1GQ3xQ!#uW,9AQ9!$Y#/2YOS9jQ1G!s%$Qg02Z!#FG-j!#58%\!#FGC!#50-k!#50%l!ti$!$-3%9m!#50&k!#502l!#50+m!#50=k!#50,k!#50%nQ9i!#50+l!#50]Q2cfS!#53/R!|5%oO!#530R!#53'pO!#538!s_&qO!#53[R!#53'rO2S9sO!#53:!sE$t!}^>!wA$vO!#534u!u:%!tc&!}D0t!#ET8S9xO!#EW,yQ!#w`'!s2$!ze&y!#G9%zO!#G9W!s}%!#4}+rO1S9{O2S9|O3S9}!#4}0{!wn-~O2S:0O!#5$:!sE$1!vH=:2!#5$4~!#5$;!sT$!#5$=:1!#5$K~!#5$&:3!#5$3:3Q9!#Vg9:4!#5$19V!#4X8!wn&f0Q!wZ%Q9l!w[0!so5\!so@Q9s!#F_&!soB!wn,UQ9[!#6J<y!#uh&!sw<S:5!tk'`Q:5!#6Y2a!s`3!#6Y03pQ9a!t8$aQ3n!zr'a!#6Y+aQ3n!#6Y;n!#4n$:6!#861!#6Y2aQ9n!#6Y/]`S:7!&@:&ng02_;!#6Y+:7!#6Y%`V!%}&K7HO1S:8O1S:9O1S::!#6q':;!#6q$:<!u%$l!u%&=!#6q%:;!#6q1:<!#6q':=!#6q<!s}$!#6q%:;!#6q$:>Q:6!#6q':<!#6q`Q2cfT!#6t/S!#VC5S!#VC@S!#VC`S!#6k&:?!tH1!#3F-:?O2S:!&:$=:A!sc1!#3-%!&9h'!#6b0:@!#tnO:?O1S:BO2S:CO3S:DQ2e!{-&:D!#6z'!s=$O2S:EO!#6zT:!&6p-1Q:B!wS+S:FO2O3S:G!#6Y8:FO2S:H!v9>IO!#6Y2:F!#6Y<I!#6YAH!#6YJ:F!#6Y'JO!#6Y3JQ:!#V:9:K!#5h2!$bv8!wM'f0Q!w9%Q:<!#4o0!so4o!so@Q:C!#6Y%!soC:0!so=f0!sg?g02b1Q9r!~8$\p-0p-!%+q$!%=H%Q67!%<h/6:O2S:LQ6>O3S:MQ!%<T0!%<QN!%:X:g02c>S:N!sE7f4O6!%DA+!t%R!%=IFp!%<R&:OQ!tQ:5!tQ1!s{F!&y;&S:P!%<TJi2C4__p!&OK$Ci2D4__p!sH%DS:Q!wn0!%B~&f0O2S:R!&yU$!s:'2O2S:Sf4O!'#x$UQ6DO2S:T!%=#:!s+$C!s+$DS:Uf0Q2Y!&lm%TO!&k2$Q2A!s5&fCfD!%2J%!%=:'!%D]+9{!tC%9{Q9rO2O2!#=>1:G!zU3!#=>06]Q:G!{,$GQ1L!$-2%!s2$!#56%G!#=>=:>!#;;%V!{_2Q3xQ!$4,,:GQ:>!#=>/cbS:W!$ap%3ng02e=!#=>,W!#=>%fX!#LqB!#<~-!%Vn%:Y!ti$<!ti&Z!#<~&!%V|2:Y!#<~+ZO!#<~<!%g^,:!%g^%:[Q:V!#<~+Y!#<~cQ2cfV!#=%/U!#8T$\O!#=+0U!#Lw&:]O!#=/8!s_&^O!#=2[U!#=2'_O2S:`O!#=5:!sE$a!#9z=bO2S:cO!#=84b!u:%dO!#=;4a!#Lw9:eO!#=>9_O1S:fO2S:gO!#kP0:f!vi-hO2S:iO3S:jQ2u!{P'j!$6\':j!#=`%k!#=`R!sw%!v?6!tA$l!v?>mO2S:nO3S:o!#=A0h!#=A%S:pO3S:q!#=G3m!#=GAl!#=GKh!#=G'r!#=G4rQ:f!#=G9s!#kj2!#K08!w4'f0Q!vx%Q:!%q+0!so4!x,+3H!zP&T!zP+tO1S:uQ2afT!xD%vO2S:w!tH?a!tAL!x&0!t#$x!x&>yO2S:z!tH=!#>Q$!tG<!#7M0!~|C!s%5fU!#36/!v,&{O!#360T!#36'|O!#368!s_&!~v$!#36R:tO2S:!&9$/!vb0tO2S;0!vb=;1O2S;2O!#3#3;1!u'$;3O!#3#3;0!#3#9;!$R[%!#3#0:uO2S;!u+$eQ:wO3S;6Q2uQ:zO3S;7!wg3!#Q{3;7Q2cQ;7Q3n!&KZ%!s2$!#91$!&KZ'!%;{'!s2$!#8s$;8!#;};[!#::$;9!#3jI;7!~|1v!#I?<y!~vBx!~vLv!~v';:!~v4;:!vw$!~v6Q3xQ!&RT,;7Q:[!#>8/h3S;;Q3nQ3nQ;8g02iN!#>8+;;!#>8%ji!$Z\E:9O1S;<!#>@';=!#>@$;>!w+$Y!w+&?!#>@%;=!#>@1;>!#>@';?!#>@<!s}$!#>@%;=!xK&@Q;9!#>@';>!#>@fQ2cfW!~30V!}R$;AO!~31V!~3';BO!~39!s_&CO!#>C[V!#6q&;DO2S;EO!~B:!sE%F!~B>GO2S;HO!~B5G!u:%IO!~B5F!~B;JO!#>C8;DO1S;KO2S;LO!#>C0;K!vi-MO2S;NO3!#=G8!sE%!&4_=;PO2S;QO3S;RQ2e!~p'RQ2e!~p7O3O2S;S!#?6O;!&~n0;M!#>H&;TO3S;U!~P3;!&~X$;VO3S;W!~V;;O!~VK;M!~V+X!~V5XQ;K!#>N8;Y!#S52!$Dq8!vW'f0Q!v8%Q;>!v90!so5p!so=f0!sg@!#Lz1q!sQ3!#Lz4qQ2cQ:qQ1L!$Cp%:q!$Jk'!s=$!#7{:;@!#3u%Z!#>01Q3xQ!$Jf,:qQ;@!#5h/lDS;[!%yC&Lg02m_!#5h,[!#5h%o:!#LzB!#5`-\!#5`%]!ti$!#Ne%;^!#5`&\!#5`2]!#5`+^!#5`=\!#5`,\!#5`%_Q;Z!#5`+]!#5`iQ2cfX!#5c/W!}x%!#KU/2jfW!#5c'aO!#5c8!s_&bO!#5c[W!#5c'cO2S;dO!#5c:!sE$e!#3F=fO2S;gO!#5c4f!u:%hO!#5c4e!#5c:!${X%!#5c4cO1S;jO2S;kO!#5c1j!vi-lO2S;mO!#5c:!sE$n!uC>oO2S;p!t00jQ;l!#4_'qO3S;rQ2u!|Y&;r!$MK'!s=$O2S;s!#5sL!sq%!vT0o!t7%tO3S;u!#5R&S;v!#5U3n!#5UKl!#5U'w!#5U4wQ;j!#5U9x!#Jq2@fW!$Jb$;y!#4n8!v8&f0Q!u|%Q;]!#4v0!sy3;Q!so@Q1@fX!$Jb-!svC!$Jb9!tg/p!tgIV!so=!#7H$!sg<!#7H0;W!sQ3!#7H04LQ;W!t%$WQ4K!#<m&W!$J]$!#<m/u!#H_,u!#4X%z!#7b;_!#5w%!$z/0;Y!#FL2WQ;_!#7b-30US;|!&RM%;zg032!%@P,;|!#7b$33!%@PG1Q:8O1S;}O1S;!$ju+<!$z2%<!ty%]!ty%<!$z2&<!$z22<!$z2+<2!#7r<<!$z2,<!$z2%<3Q;!$z2+<1!#7rlQ2cfY!#7u/XO1O2S<!$zP2X!#7u&<!$zP:!s_&!$zPM!#7u2X!#7u&<7O2S<8O!#7u9!sE%!&`[=<:O2S<;O!#7u3<:!u:%<O!#7u3<!&`a9S<=O!#7u8<7O1S<>O2S<?O!#7u0<>!vi-@O2S<AO!#7u9!sE%!$yE=<CO2S<D!t00jQ<@!#7u&<EO!#P}3!sZ%FO2S<GO3S<HQ!&wa'!s2$!}L7O3O2S<I!#8FI!sy%3[O3S<J!uP3<!$zR7S<KO2O3S<L!#8'2<@!#8'&<M!#8'3<MQ<!'2`9<N!#^&2F!|%8!uv'f0Q!uW%Q<!$xS0!so4!tl,E!'IN%3!#S^$2!t/=f0!t#@!#6P1v!sQ3!#Fr3;vQ2cQ;vQ1L!$S5%!s2$!#=?%v!$j_=<!$yz%<!#UY0;xQ3xQ!$Z&,;vQ<!$yu/34fS<P!#ln%4Kg036!&a],<P!#66%7\!#FrC!#5~,Q!#5~%R!ti$!$yu%<S!#5~&Q!#5~2R!#5~+S!#5~=Q!#5~,Q!#5~%TQ<O!#5~+R!#5~oQ2cfZ!#6%/Y!~>%UO!#6%0Y!#6%'VO!#6%8!s_&WO!#6%[Y!#6%'XO2S<!$H@/!#3d/!sE$Z!#3d=[O2S<!#o5/!#3I%[!u:%]O!#6%4Z!#6%:^O!#6%9XO1S<_O2S<`O!#6%1_!vi-aO2S<bO!#6%:!sE$!$Gp=<dO2S<eO!#6%1a!#3b%fO2S<gO!#6+4d!ua%h!u4&[O3S<iQ2u!},&!s2$!},%<i!$mk$<j!#5~F!sk%!vY0!$Hl7S<kO2S<lO3S<m!#5s3a!#5s'nO2S<oO3S<p!#5y0nQ<!$H{9<q!#501<G!#4p8!uf&f0Q!uR%Q<R!#4x0!so33[!so@Q<h!#Fm%!soC!u=%9HQ<FQ3!$JE<!t#$!#6b$!sw@>Q<KQ!$ZU6!wT&I!sh>!$ZU2<L!sQ3!#7L3<L!t&$!%^j$z!y:$L!#hW$!s1%!#W@<<T!#5a%r!#9%1!$;T1<LQ<T!#7L/97S<s!#}9$Q1Lg03:R!#7L,s!#7L%;m!#f&E;}O1S<t!#7T+!#>I$S<v!tq$R!tq&!&UB&<u!#7T2!&UB+<w!#7T=u!#7T,!#In%<xQ<r!#7T+v!#7TrQ2cf[!#7W/Z!#3l$yO!#7W0Z!#7W'zO!#7W8!s_&{O!#7W[Z!#7W'|O2S<}O!#7W:!sE$~!#5:<=0O2S=1O!#7W3=0!u:$=!tS&!#3|/~!#7W9=3O!#7W9|O1S=4O2S=!#qZ%!uC+=4!vi,=6O2S=7O!#7W9!sE%8!uC>9O2S=:!t00jQ=6!#FZ&=;O!#7T3=9!sA%<O!#7T'!tL3=8!#VU8S==O3S=>Q2u!}b&=>!#gI$!s1&uO2S=?!#8%C!sh%!#7K-=6!#7K&=@O2S=AO3S=B!#7K/=@Q=4!u1%CO3S=D!#7Q2=!%@D2<!&--8!u6'f0Q!tz%Q<!'aK0!so5l!so@Q=;!#7Q&!soB!xs+<fQ<k!#7Q;!t#$!#7Q$!sw;S=F!tk'oQ=F!#6v2p!s`3!#6v04tQ<pQ2cQ<pQ1Gg03=HS=GQ1@!s7$!#GI%!sB$!#6{;x!#50$=H!#8X1Q3xg03>J!#6}+pQ<x!#6}/?OS=I!&IE&Gg03@!$[-,=!%BB%3B!$[-C!#6u,=!%BB%=K!tk$v!tk&!%BB&=!%BB2=!%BB+=!%BB==!%BB,=!%BB%=MQ=H!#6u'=K!#6uuQ2cf\!#6x/[O!$KP4[!$KP@!sY+!#6oX[!#6o&=!'%@==NO2S=!#s_==!'%@7=!'%@9=!'%@P=NO1S=!'%@4=Q!vQ+S=!'%@==RO2S=!'%@==T!t&2jQ=!'%@<=!s>+!#6T9!'%@K=!'%@'=UO2S=VO3S=WQ2QQ!}[%=W!#Gw'!s=$O2S=XO!#6t?!se%!#6K+UQ=!'&,9=!#tV2=!'8`8!t_'f0Q!tK%Q=!$u#0!so55!so@Q=V!#6E%!soDC!so=f0!sg@!#5~0=D!sQ3!s@,g03C`S=ZQ=M!&DD&1!&DD&=[Q1AQ=[!#4=/!s+08!#4I&!#4Q+!#sk&=[Q=!#sk%=]!#:o$^!#841!#6C$Db!#6C'=DQ=!%BD/3EkS=_Q=]g03GF!#6=,_!#6=%HaO;!#6=-2OQ=ZQ=KQ4uQ!u5+!tb$!&XE$S=`!#6'%2!$x=22!$x=+=`O!#6';2!$x=,2!$x=$Q=^!#6$'2O!#6$y]!#6$/\!#6$5\!#6$@\!#6$`\!#6$'a!tH1!#3r/aO2S=b!#3r=c!sc1!#3Z%c!#6$9b!#6$PaO1S=!$u~21Q=d!vQ+S=e!#490!u40eO2S=f!u4>g!t&2jQ=e!#6$<g!#6$Af!#6$Ke!#6$'h!xN+!#5;'hQ=!$x<%S=i!#5r9=i!#5W1!#31&g03J<!}2$YO2Q=`!&\H+O7Q=GQ=AQ=5!|y$K@!#Es'6Q1@Q=B!$^E$5mf[!'#f3uQ=A!'#}5uQ==!s=6!v>$4S=j!sW7<!'$m7=;!t,9:!sT97!'&37=5!t[9FO4S=k!s@4yQ=3!sW8=2!s=9!'&x6QQ<}!s=6!}'$4S=l!uK632O4S=m!sZ62}O4S=n!sZ62wO4S=o!tM62BO4S=p!t~6<{!tg,!',@6<z!v{8<yO4Q!',8&!s$IS=q!wF%!',Y2=5!{0$6!yy,u!yy'=q!ym%!sY4A!sY+=L!z}0!~_+<fQ!#_?3!~6'!}%%2g03L@Q<a!sF$EQ1\Q:QQ:Uf0!+FD%[!$Z8&1TQ=QQ=NO2!s='=Qf8fI!$ZC0!#9[%3?Q1ZQ2jQ1BQ9gO1S=r!}~&!%|m$4O6Q7zQ<gQ<l!tR$MPS=t!#MN'!u{$<m!u{+Z!xW6<l!w[+!|N8<h!w{9g!|N8<e!sT9b!{09`!tJ,!|=7<^!{~8<]!s=9\!t39Y!t3,!|+'!{s+!{b+!{Q+!{@9W!{@BV!um9U!{@RS=u!wZ%!zc3<l!{>/<m!#VN$!xA$=u!wV%!sY4g!sY+<w!{>09H!#9X%!{;&!#xe1!#9C&000O2Q3Z!yo$NQS=v!#vq$!yo$93Q<GQ3[!sC$O_S=w!#e/'!tq%J!#xO$5mfY!vx'!yu8G!vX9E!yu9D!sT9A!xh9?!yuB!#9B8<<!s=9;!t398!yuf6!yuB5!um94!yuPS=x!#;q$!y@33[!ys0J!#36'YQ=x!wk%!ys4G!ys,S!ys04MQ3FQ3u!y/$P`S=yQ3E!$0`&!'EXa!$ks%lQ1!$?z$!'E[CTQ1U!sP$!'/,13!ua%;u!zc+X!v~4uQ;t!w=8;q!zZ8;p!sT9m!yM8;k!zZA;i!zC8;h!s=9g!t39d!zZe;b!zZA;a!um9`!zZN!zU$F!zU4F!yz,2!yz08bQ5CQ;Q!yz$QbS=z!$L:'6Q;yQ6FfW!',,&;U!{5+W!tv7T!x;9Q!uL9N!w-9L!x;BJ!w|9I!s=9H!t39E!x;fC!x;BB!um9A!x;LS={!v^%!x<3;Q!#3k-;U!'1c'WQ={!'1c,;^!#3U2:i!&Hi$=yQ:h!$^k&!#3PnSO2S=|!#3SIS!#3S::o!#=''V!vb4uQ:n!vy8:!~F7QQ:g!yhA:!#BF6iQ:d!s=9c!t39`!yhe:^!yhA:]!um9\!yhJ!vB%!yc3:i!yc+;?!~y1FQ32Q:w!~y$RcS=}!$kV$!yKK!%#~\!yb%1O2S=~!'B}G=~!'B}S3!'V3%3!'V-8S>0!%+S5!%+Y=!'Bl'6;O1S>1O1S>!&CT$!sL/>1O2S>3Q6=!wX$6?O2!su9>2!s`,<Q:M!sU,!%,U'!%,W-`!ti$!s+%!wN%f2!'K'%3O2O4f1!sD24!sD&4O2O4O4!%->[!'ApDn!'7P&o!vE$[O2S>4!,#h&NO2S>5!'7f'!%-l[:O!tWBp!yo,2`O2S>6!tAd!%/W86O6!tYA>4Q1nQ!tN|7!tND5!'_W+2XO2S>7!tY6!tB:PQ6BO7S>8!'G%$!%1UJE4__x!s4%Ei2F4__x4!s4$F!s+$C!s+$D!|y61SQ:RQ1T!'=H$3!,&O&!s>$SQ1Tf2!+u#%Q1Sf6Q1Tf5!s7-8Q1Vf5!u\$O!~Y-21f4f5O2S>9!~b%>9!~b&!'HM7!%2R6E!s+$F!%2^-f0Q2W!t0'!$lh%!$l/+!$iq%Q;Kf3fDfEfFO:!#3v,6!'H+&;6!#;A'U!#8;6w!#@_85!#;&@;4!#AU8!#_&8;2!#;&8~!#;&e}!#;&A|!#;&8{!#;&GS>:!vC%!#;'3w!#Ah/6!#FF'UQ>:!#`f$!#GY3!z#$S>;!s\$:Z!#;a-i2G3Hc!{P%GQ7zQ9|Q9oO2Q=t!%S]-!t<%9}!x@+S!vt69|!x%A9x!wj89w!s=9v!x%89s!x%e9q!x%A9!#Ns89o!x%FS>!sR&!wL39o!x#/9}!#i^'SQ>!v]&!sY4|!sY+:=!#bc89!#ZN&!%hY,!#bc4SeQ9!&@x$!#bc/!%=x'S!%=x0SO1fBfC!#b[==!'2X$!#bH%9VQ9\!yJ&!%U9%!u[%^!&c<$5mfR!y/@\!xp9Z!s=9Y!y/9V!y/fT!y/BS!y/9R!y/DS>=!u`%!xR4\!y,0^!y,+RQ>=!uN%!sY4V!sY+9m!y,06^Q9hO1g03U3S>>!s3$O6Q9P!#`x>!&9`2!#`x14O2Q=v!&7}$!#`s&8wQ35O2Q=w!%zN'!u5$8x!x_+P!v]68!~H98s!x?88p!x?e8n!x?A8!#Y~6eQ8l!x?@S>?!#pj$!#6h3!#n#/8x!#\7'PQ>?!ux%!sY38!#7v+99!#Wv58WO2Q!#Wq$8V!wF%2Q6FfO!#Wq&8X!t4+O!uX7W!v{9R!v{fP!v{BO!v{9N!v{>S>@!u+%!vF4W!vy0X!#V$'OQ>@!#V$,8j!#O`58:O2Q!#O[$89Q>!'ho5!#K{+>3!s/&:L!#LJ/6@!%REh!#K,F!#Gye!#JdEvQ!#GV6>!'g8R!#FW-`!#FQ-Vf2!#F/,:TQ6E!#En3!'g7,!#9s%OO1f>f?!$/M%!#E&18;!#5v'N!{<7:!{<f!#k=A8!#k=88!#k=<S>A!tk%!{:4:!{:0;!#CR'NQ>A!#CR+!#C?%8!#y~07zQ7kQ2B!#<f$!&wE,!st%7n!vH+M!v1c7k!v1A7j!v187i!v1:S>BQ2QQ2B!v/32B!v//7n!#50'MQ>B!tX%!sY37k!sY+8!#g607BQ2}Q7aO2g03V4!&tJ&!t&&U!#:H'L!v4[R!v4B!#gT87P!v48!$&W$!v/4}!uT+7g!uT4wQ7@!uT$W7Q2vQ7@Q3!$hi&21!s5%!#C,'1@Q74!yw+K!uaR2!uaB!+1d870!ua6!$+v$!u_4!#;M+7N!#@b27AO1Q>>!s-$O6Q6}!sG36u!sG%6u!sG%h!#GS6@Q23f=O2O2f8O6Q6K!sK/O7O7Q5Wg03X>fF!#^n'Q1!'lJ@!#8JR!#X893!%b9/6A!#6~GCS>C!tq'SQ:Rf1O2Q6C!#6Y3CS>Df0Q1VfHQ1ZO2fHfDO3!#6\/2O6Q5DQ51Q2m!yg$YLQ5!+f<%!yQ$55!}A+GQ5sQ2iQ51!x2351!x2+5J!wH03sQ5C!#E<&O2Q6NQ!+V~/6Q5AQ6FfF!#@c&4h!#=v'F!z-64!#u06eQ4d!z-+!#>P,4|!#mR24s!uQ$Q=yfD!+}d&!#mQm!vU$!#mNG2m!#mN746!+<d&48!#7l%ufE!ug77!ug&Q2Q!ue+b!ue1Ig03ZRf!'Gj$\Q>CQ!x}'E!x}%EfA!x}63qQ4EQ3S!x}$[`fC!#prmvQ!#pgEV!#pg?f!%uE$fBO6Q43!z'1eQ3jQ3k!$lZ&cQ1!+8:$<f0Q2b!$L>+5Q1>Q3bQ3?Q2jQ21Q3?Q37!$B[&;Q=r!$BK3O2S>EQ!,G|'>!%tm$!$C6/>FO2Q=s!sa6Q>EO2S>G!}h$?Q1<Q4ZQ1I!$l-'!t_&I!sF1!$B0&!tt'f0Q!,$R'>H!tN6H!tN;f0!}V$!t=2_!t=8f0!,#2%!sU+1z!vl%O2!vF$!#PL&3O!t;9g03\cQ3L!~0$>Eg03^4Q37!~?%?!w_'!t<$>GO2O3eQ3ig03_=fBQ2A!#Hp,!#6}m!+/BE!#G9,S>I!#G<+I!+8NG!#G1$Vf0!#Fw,6CQ1Vf1!s8&!+8K0Q2Af4!+8G2O6Q3hQ5mfC!~Q4QQ3!#w\6uQ3`!s=9!#vg+!$6#73X!#6G73V!st9!#@`83M!s=6QQ3!$$n+!#[<73!$#=6iQ3@!s=9=!t39!$6#e2r!#@l@2o!um82f!$<vQO3!#7O%c!#V63c!#<$&g03`LS>J!,OM%a!sV&!s7+^!x[%!s7,\!xU%!s7,Y!vL$[!s7,W!xW%!s7,R!xQ%!s7,N!xK%!s7,K!xE%!s7,G!x?%!s7,C!t4$F!s7,A!xA%!s7,>!x;%!s7,9!x5%!s7,6!x/%!s7,!$U=%!s7+!,]b$32!s7,x!#GM%!s7+t!#D}%!s7+!,b6%!s7,q!xQ%!s7,!,b}%!s7,g!xS%!s7'fC!xL%g03aS!s8$O2g03b[S>!v6$2VQ1}O3S>LO7Q>K!sc$!s9'M!s9&Q!s9,NO7Q!s>%N!sC&u!sC,O!s9&y!s9,PO7Q!s>%P!s[+M!s'+P!st1L!sS+!s0,M!s0+O!sN&O4O4O4i2H3HhipB212Hi2I3Hlo!s3$Ii2J2Hb!s2$Ji2K3Eb0pB012Ki2L3H!s3&L!+J4$n211100001012!#8A%!sF$=i2M2!sR&M!sR'0!sR-12B000i2N1e!t9$Ni2O4Had!,q&$Oi2P2Hl!s2$Pi2Q2Ha!s2$Qi2R3R1!#6c$Ri2S3R1!&%T$Si2T3R1!t@%Ti2U1!sX%Ui2V4regs!s4$Vo").
Qed.

  (** [len <> 1], [buf <> 0]: halves, to the body dispatch at errmsgidx+0x1c *)
  Lemma uhalves_run : forall regs (a : Z),
    getr regs 10 = Z_to_bv 64 a -> getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    0 <= a < two64 -> 0 <= len0 -> len0 <> 1 -> 1 <= adr0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x38)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a) /\ getr r 10 = Z_to_bv 64 1
      /\ getr r 11 = Z_to_bv 64 adr0 /\ getr r 12 = Z_to_bv 64 len0
      /\ lkeeps ULH regs r.
  Proof.
    intros regs a R10 R11 R12 Ha Hl H1 Hadr.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    eexists. split.
    - stepz F_adler32_z_x38 D_adler32_z_x38. rewrite (hi16_machine a) by lia.
      stepz F_adler32_z_x3c D_adler32_z_x3c.
      stepz F_adler32_z_x40 D_adler32_z_x40.
      stepi F_adler32_z_x44 D_adler32_z_x44; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_adler32_z_x48 D_adler32_z_x48 ltac:(condZ).
      stepb_ft F_adler32_z_xa0 D_adler32_z_xa0 ltac:(condZ).
      apply mst_refl.
    - post.
  Qed.

  (* ===================================================================== *)
  (** ** the pointer-overflow check blocks                                   *)
  (* ===================================================================== *)

  Ltac ck16 H := pose proof H as CK; unfold CK16 in CK;
    destruct CK as (C10 & C15 & C16 & C17 & C5 & C6 & C7 & C28 & C29 & C30 & C31 & C8 & C9 & C18 & C19 & C20).

  (**         ->         (tail DO16 loop), cursor a1 *)
  Lemma ud16_chk : forall regs (p : Z),
    CK16 regs -> getr regs 11 = Z_to_bv 64 p -> 0 <= p -> p + 17 <= two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x3a8)) : word) m rom)
      /\ r = regs.
  Proof.
    intros regs p HCK R11 Hp0 Hp. ck16 HCK. unfold NEG in *.
    eexists. split; [|reflexivity].
    stepb_ft F_adler32_z_x368 D_adler32_z_x368 ltac:(condZ). stepb_ft F_adler32_z_x36c D_adler32_z_x36c ltac:(condZ).
    stepb_ft F_adler32_z_x370 D_adler32_z_x370 ltac:(condZ). stepb_ft F_adler32_z_x374 D_adler32_z_x374 ltac:(condZ).
    stepb_ft F_adler32_z_x378 D_adler32_z_x378 ltac:(condZ). stepb_ft F_adler32_z_x37c D_adler32_z_x37c ltac:(condZ).
    stepb_ft F_adler32_z_x380 D_adler32_z_x380 ltac:(condZ). stepb_ft F_adler32_z_x384 D_adler32_z_x384 ltac:(condZ).
    stepb_ft F_adler32_z_x388 D_adler32_z_x388 ltac:(condZ). stepb_ft F_adler32_z_x38c D_adler32_z_x38c ltac:(condZ).
    stepb_ft F_adler32_z_x390 D_adler32_z_x390 ltac:(condZ). stepb_ft F_adler32_z_x394 D_adler32_z_x394 ltac:(condZ).
    stepb_ft F_adler32_z_x398 D_adler32_z_x398 ltac:(condZ). stepb_ft F_adler32_z_x39c D_adler32_z_x39c ltac:(condZ).
    stepb_ft F_adler32_z_x3a0 D_adler32_z_x3a0 ltac:(condZ). stepb_ft F_adler32_z_x3a4 D_adler32_z_x3a4 ltac:(condZ).
    apply mst_refl.
  Qed.

  (**         ->         (block DO16 loop), cursor s10 *)
  Lemma ub16_chk : forall regs (p : Z),
    CK16 regs -> getr regs 26 = Z_to_bv 64 p -> 0 <= p -> p + 17 <= two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x208)) : word) m rom)
      /\ r = regs.
  Proof.
    intros regs p HCK R26 Hp0 Hp. ck16 HCK. unfold NEG in *.
    eexists. split; [|reflexivity].
    stepb_ft F_adler32_z_x1c8 D_adler32_z_x1c8 ltac:(condZ). stepb_ft F_adler32_z_x1cc D_adler32_z_x1cc ltac:(condZ).
    stepb_ft F_adler32_z_x1d0 D_adler32_z_x1d0 ltac:(condZ). stepb_ft F_adler32_z_x1d4 D_adler32_z_x1d4 ltac:(condZ).
    stepb_ft F_adler32_z_x1d8 D_adler32_z_x1d8 ltac:(condZ). stepb_ft F_adler32_z_x1dc D_adler32_z_x1dc ltac:(condZ).
    stepb_ft F_adler32_z_x1e0 D_adler32_z_x1e0 ltac:(condZ). stepb_ft F_adler32_z_x1e4 D_adler32_z_x1e4 ltac:(condZ).
    stepb_ft F_adler32_z_x1e8 D_adler32_z_x1e8 ltac:(condZ). stepb_ft F_adler32_z_x1ec D_adler32_z_x1ec ltac:(condZ).
    stepb_ft F_adler32_z_x1f0 D_adler32_z_x1f0 ltac:(condZ). stepb_ft F_adler32_z_x1f4 D_adler32_z_x1f4 ltac:(condZ).
    stepb_ft F_adler32_z_x1f8 D_adler32_z_x1f8 ltac:(condZ). stepb_ft F_adler32_z_x1fc D_adler32_z_x1fc ltac:(condZ).
    stepb_ft F_adler32_z_x200 D_adler32_z_x200 ltac:(condZ). stepb_ft F_adler32_z_x204 D_adler32_z_x204 ltac:(condZ).
    apply mst_refl.
  Qed.

  (* ===================================================================== *)
  (** ** the two DO16 loop bodies, in 4-byte-group segments (generated)       *)
  (* ===================================================================== *)

  Lemma ud16_seg0 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x3a8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x3e8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RN Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_adler32_z_x3a8 D_adler32_z_x3a8 Hb0 Eb0.
      lbu_pl F_adler32_z_x3ac D_adler32_z_x3ac Hb1 Eb1.
      lbu_pl F_adler32_z_x3b0 D_adler32_z_x3b0 Hb2 Eb2.
      lbu_pl F_adler32_z_x3b4 D_adler32_z_x3b4 Hb3 Eb3.
      stepz F_adler32_z_x3b8 D_adler32_z_x3b8.
      stepz F_adler32_z_x3bc D_adler32_z_x3bc.
      stepz F_adler32_z_x3c0 D_adler32_z_x3c0.
      stepz F_adler32_z_x3c4 D_adler32_z_x3c4.
      stepz F_adler32_z_x3c8 D_adler32_z_x3c8.
      stepz F_adler32_z_x3cc D_adler32_z_x3cc.
      stepz F_adler32_z_x3d0 D_adler32_z_x3d0.
      lbu_pl F_adler32_z_x3d4 D_adler32_z_x3d4 Hb4 Eb4.
      lbu_pl F_adler32_z_x3d8 D_adler32_z_x3d8 Hb5 Eb5.
      lbu_pl F_adler32_z_x3dc D_adler32_z_x3dc Hb6 Eb6.
      lbu_pl F_adler32_z_x3e0 D_adler32_z_x3e0 Hb7 Eb7.
      stepz F_adler32_z_x3e4 D_adler32_z_x3e4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg1 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x3e8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x418)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x3e8 D_adler32_z_x3e8.
      stepz F_adler32_z_x3ec D_adler32_z_x3ec.
      stepz F_adler32_z_x3f0 D_adler32_z_x3f0.
      stepz F_adler32_z_x3f4 D_adler32_z_x3f4.
      stepz F_adler32_z_x3f8 D_adler32_z_x3f8.
      stepz F_adler32_z_x3fc D_adler32_z_x3fc.
      stepz F_adler32_z_x400 D_adler32_z_x400.
      lbu_pl F_adler32_z_x404 D_adler32_z_x404 Hb8 Eb8.
      lbu_pl F_adler32_z_x408 D_adler32_z_x408 Hb9 Eb9.
      lbu_pl F_adler32_z_x40c D_adler32_z_x40c Hb10 Eb10.
      lbu_pl F_adler32_z_x410 D_adler32_z_x410 Hb11 Eb11.
      stepz F_adler32_z_x414 D_adler32_z_x414.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg2 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x418)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x448)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 23 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 24 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 11 = Z_to_bv 64 p
      /\ getr r 12 = Z_to_bv 64 c
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x418 D_adler32_z_x418.
      stepz F_adler32_z_x41c D_adler32_z_x41c.
      stepz F_adler32_z_x420 D_adler32_z_x420.
      stepz F_adler32_z_x424 D_adler32_z_x424.
      stepz F_adler32_z_x428 D_adler32_z_x428.
      stepz F_adler32_z_x42c D_adler32_z_x42c.
      stepz F_adler32_z_x430 D_adler32_z_x430.
      lbu_pl F_adler32_z_x434 D_adler32_z_x434 Hb12 Eb12.
      lbu_pl F_adler32_z_x438 D_adler32_z_x438 Hb13 Eb13.
      lbu_pl F_adler32_z_x43c D_adler32_z_x43c Hb14 Eb14.
      lbu_pl F_adler32_z_x440 D_adler32_z_x440 Hb15 Eb15.
      stepz F_adler32_z_x444 D_adler32_z_x444.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ud16_seg3 : forall regs (A B p c : Z),
    getr regs 11 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 22 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 23 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 24 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x448)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x474)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 11 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ getr r 22 = Z_to_bv 64 (p + 16)
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c RC R14 R13 RT22 RT23 RT24 RT25 RN Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x448 D_adler32_z_x448.
      stepz F_adler32_z_x44c D_adler32_z_x44c.
      stepz F_adler32_z_x450 D_adler32_z_x450.
      stepz F_adler32_z_x454 D_adler32_z_x454.
      stepz F_adler32_z_x458 D_adler32_z_x458.
      stepz F_adler32_z_x45c D_adler32_z_x45c.
      stepz F_adler32_z_x460 D_adler32_z_x460.
      stepz F_adler32_z_x464 D_adler32_z_x464.
      stepz F_adler32_z_x468 D_adler32_z_x468.
      stepz F_adler32_z_x46c D_adler32_z_x46c.
      stepz F_adler32_z_x470 D_adler32_z_x470.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg0 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x208)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x248)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA p; BA (p + 1); BA (p + 2); BA (p + 3)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 4))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 5))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 6))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 7))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RK Hp1 Hp2.
    destruct (rd1 (p + 0) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (p + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (p + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (p + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    destruct (rd1 (p + 4) ltac:(lia)) as (b4 & Hb4 & Eb4).
    destruct (rd1 (p + 5) ltac:(lia)) as (b5 & Hb5 & Eb5).
    destruct (rd1 (p + 6) ltac:(lia)) as (b6 & Hb6 & Eb6).
    destruct (rd1 (p + 7) ltac:(lia)) as (b7 & Hb7 & Eb7).
    replace (p + 0) with p in Hb0, Eb0 by lia.
    eexists. split.
    - lbu_pl F_adler32_z_x208 D_adler32_z_x208 Hb0 Eb0.
      lbu_pl F_adler32_z_x20c D_adler32_z_x20c Hb1 Eb1.
      lbu_pl F_adler32_z_x210 D_adler32_z_x210 Hb2 Eb2.
      lbu_pl F_adler32_z_x214 D_adler32_z_x214 Hb3 Eb3.
      stepz F_adler32_z_x218 D_adler32_z_x218.
      stepz F_adler32_z_x21c D_adler32_z_x21c.
      stepz F_adler32_z_x220 D_adler32_z_x220.
      stepz F_adler32_z_x224 D_adler32_z_x224.
      stepz F_adler32_z_x228 D_adler32_z_x228.
      stepz F_adler32_z_x22c D_adler32_z_x22c.
      stepz F_adler32_z_x230 D_adler32_z_x230.
      lbu_pl F_adler32_z_x234 D_adler32_z_x234 Hb4 Eb4.
      lbu_pl F_adler32_z_x238 D_adler32_z_x238 Hb5 Eb5.
      lbu_pl F_adler32_z_x23c D_adler32_z_x23c Hb6 Eb6.
      lbu_pl F_adler32_z_x240 D_adler32_z_x240 Hb7 Eb7.
      stepz F_adler32_z_x244 D_adler32_z_x244.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg1 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 4)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 5)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 6)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 7)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x248)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x278)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 4); BA (p + 5); BA (p + 6); BA (p + 7)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 8))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 9))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 10))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 11))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    destruct (rd1 (p + 8) ltac:(lia)) as (b8 & Hb8 & Eb8).
    destruct (rd1 (p + 9) ltac:(lia)) as (b9 & Hb9 & Eb9).
    destruct (rd1 (p + 10) ltac:(lia)) as (b10 & Hb10 & Eb10).
    destruct (rd1 (p + 11) ltac:(lia)) as (b11 & Hb11 & Eb11).
    eexists. split.
    - stepz F_adler32_z_x248 D_adler32_z_x248.
      stepz F_adler32_z_x24c D_adler32_z_x24c.
      stepz F_adler32_z_x250 D_adler32_z_x250.
      stepz F_adler32_z_x254 D_adler32_z_x254.
      stepz F_adler32_z_x258 D_adler32_z_x258.
      stepz F_adler32_z_x25c D_adler32_z_x25c.
      stepz F_adler32_z_x260 D_adler32_z_x260.
      lbu_pl F_adler32_z_x264 D_adler32_z_x264 Hb8 Eb8.
      lbu_pl F_adler32_z_x268 D_adler32_z_x268 Hb9 Eb9.
      lbu_pl F_adler32_z_x26c D_adler32_z_x26c Hb10 Eb10.
      lbu_pl F_adler32_z_x270 D_adler32_z_x270 Hb11 Eb11.
      stepz F_adler32_z_x274 D_adler32_z_x274.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg2 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 8)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 9)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 10)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 11)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x278)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2a8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 8); BA (p + 9); BA (p + 10); BA (p + 11)]))
      /\ getr r 21 = Z_to_bv 64 (BA (p + 12))
      /\ getr r 22 = Z_to_bv 64 (BA (p + 13))
      /\ getr r 25 = Z_to_bv 64 (BA (p + 14))
      /\ getr r 1 = Z_to_bv 64 (BA (p + 15))
      /\ getr r 26 = Z_to_bv 64 p
      /\ getr r 27 = Z_to_bv 64 cnt
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    destruct (rd1 (p + 12) ltac:(lia)) as (b12 & Hb12 & Eb12).
    destruct (rd1 (p + 13) ltac:(lia)) as (b13 & Hb13 & Eb13).
    destruct (rd1 (p + 14) ltac:(lia)) as (b14 & Hb14 & Eb14).
    destruct (rd1 (p + 15) ltac:(lia)) as (b15 & Hb15 & Eb15).
    eexists. split.
    - stepz F_adler32_z_x278 D_adler32_z_x278.
      stepz F_adler32_z_x27c D_adler32_z_x27c.
      stepz F_adler32_z_x280 D_adler32_z_x280.
      stepz F_adler32_z_x284 D_adler32_z_x284.
      stepz F_adler32_z_x288 D_adler32_z_x288.
      stepz F_adler32_z_x28c D_adler32_z_x28c.
      stepz F_adler32_z_x290 D_adler32_z_x290.
      lbu_pl F_adler32_z_x294 D_adler32_z_x294 Hb12 Eb12.
      lbu_pl F_adler32_z_x298 D_adler32_z_x298 Hb13 Eb13.
      lbu_pl F_adler32_z_x29c D_adler32_z_x29c Hb14 Eb14.
      lbu_pl F_adler32_z_x2a0 D_adler32_z_x2a0 Hb15 Eb15.
      stepz F_adler32_z_x2a4 D_adler32_z_x2a4.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.

  Lemma ub16_seg3 : forall regs (A B p cnt : Z),
    getr regs 26 = Z_to_bv 64 p ->
    getr regs 14 = Z_to_bv 64 A ->
    getr regs 13 = Z_to_bv 64 B ->
    getr regs 21 = Z_to_bv 64 (BA (p + 12)) ->
    getr regs 22 = Z_to_bv 64 (BA (p + 13)) ->
    getr regs 25 = Z_to_bv 64 (BA (p + 14)) ->
    getr regs 1 = Z_to_bv 64 (BA (p + 15)) ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x2a8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2d0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) [BA (p + 12); BA (p + 13); BA (p + 14); BA (p + 15)]))
      /\ getr r 26 = Z_to_bv 64 (p + 16)
      /\ getr r 27 = Z_to_bv 64 (sx32 ((cnt + 1) mod two32))
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt RC R14 R13 RT21 RT22 RT25 RT1 RK Hp1 Hp2.
    eexists. split.
    - stepz F_adler32_z_x2a8 D_adler32_z_x2a8.
      stepz F_adler32_z_x2ac D_adler32_z_x2ac.
      stepz F_adler32_z_x2b0 D_adler32_z_x2b0.
      stepz F_adler32_z_x2b4 D_adler32_z_x2b4.
      stepz F_adler32_z_x2b8 D_adler32_z_x2b8.
      stepz F_adler32_z_x2bc D_adler32_z_x2bc.
      stepz F_adler32_z_x2c0 D_adler32_z_x2c0.
      stepz F_adler32_z_x2c4 D_adler32_z_x2c4.
      stepz F_adler32_z_x2c8 D_adler32_z_x2c8.
      stepz F_adler32_z_x2cc D_adler32_z_x2cc.
      apply mst_refl.
    - rewrite adler_fold_4. cbn [fst snd]. post.
  Qed.



  (* ===================================================================== *)
  (** ** the DO16 bodies assembled (checks + four groups), and the two loops *)
  (* ===================================================================== *)

  Lemma CKR_ULD : incl CKR ULD. Proof. incl_dec. Qed.
  Lemma CKR_ULB : incl CKR ULB. Proof. incl_dec. Qed.

  (** tail DO16 body:         ->         (before the [bltu s5,a2] latch) *)
  Lemma ud16_body : forall regs (A B p c : Z),
    CK16 regs ->
    getr regs 11 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 12 = Z_to_bv 64 c ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x474)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 11 = Z_to_bv 64 (p + 16)
      /\ getr r 12 = Z_to_bv 64 (c - 16)
      /\ getr r 22 = Z_to_bv 64 (p + 16)
      /\ lkeeps ULD regs r.
  Proof.
    intros regs A B p c HCK RC R14 R13 RN Hp1 Hp2.
    destruct (ud16_chk regs p HCK RC ltac:(lia) ltac:(lia)) as (r0 & M0 & E0). subst r0.
    destruct (ud16_seg0 regs A B p c RC R14 R13 RN Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (ud16_seg1 r1 _ _ p c C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (ud16_seg2 r2 _ _ p c C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (ud16_seg3 r3 _ _ p c C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & S4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M0|]. eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (** block DO16 body:         ->         (before the [bnez s11] latch) *)
  Lemma ub16_body : forall regs (A B p cnt : Z),
    CK16 regs ->
    getr regs 26 = Z_to_bv 64 p -> getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 27 = Z_to_bv 64 cnt ->
    adr0 <= p -> p + 16 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2d0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold (A, B) (BS p 16)))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold (A, B) (BS p 16)))
      /\ getr r 26 = Z_to_bv 64 (p + 16)
      /\ getr r 27 = Z_to_bv 64 (sx32 ((cnt + 1) mod two32))
      /\ lkeeps ULB regs r.
  Proof.
    intros regs A B p cnt HCK RC R14 R13 RK Hp1 Hp2.
    destruct (ub16_chk regs p HCK RC ltac:(lia) ltac:(lia)) as (r0 & M0 & E0). subst r0.
    destruct (ub16_seg0 regs A B p cnt RC R14 R13 RK Hp1 Hp2) as (r1 & M1 & A1 & B1 & T1 & T2 & T3 & T4 & C1 & N1 & K1).
    destruct (ub16_seg1 r1 _ _ p cnt C1 A1 B1 T1 T2 T3 T4 N1 Hp1 Hp2) as (r2 & M2 & A2 & B2 & U1 & U2 & U3 & U4 & C2 & N2 & K2).
    destruct (ub16_seg2 r2 _ _ p cnt C2 A2 B2 U1 U2 U3 U4 N2 Hp1 Hp2) as (r3 & M3 & A3 & B3 & V1 & V2 & V3 & V4 & C3 & N3 & K3).
    destruct (ub16_seg3 r3 _ _ p cnt C3 A3 B3 V1 V2 V3 V4 N3 Hp1 Hp2) as (r4 & M4 & A4 & B4 & C4 & N4 & K4).
    exists r4. split.
    - eapply msteps_trans; [exact M0|]. eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
      eapply msteps_trans; [exact M3 | exact M4].
    - rewrite bytes_at_16_list, adler_fold_16_groups. rewrite <- !adler_fold_pair_eta in A4, B4.
      repeat split; try assumption.
      eapply lkeeps_trans; [exact K1|]. eapply lkeeps_trans; [exact K2|]. eapply lkeeps_trans; [exact K3 | exact K4].
  Qed.

  (** the tail DO16 loop from its head: [c = 16 * S k + rest] bytes to go, [rest < 16];
      exits through the latch [bltu s5(=15),a2] to         with a2 = rest, a1 = s6 = cursor *)
  Lemma ud16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    CK16 regs ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rest) ->
    getr regs 21 = Z_to_bv 64 15 ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) + rest <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x478)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 22 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ getr r 12 = Z_to_bv 64 rest
      /\ getr r 21 = Z_to_bv 64 15
      /\ lkeeps ULD regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n rest HCK RC R14 R13 RN R21 Hrest Hq Hfit.
    - destruct (ud16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & S1 & K1).
      assert (E21 : getr r1 21 = Z_to_bv 64 15) by (rewrite (K1 21%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R21).
      eexists. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x474 D_adler32_z_x474 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + gres. rewrite S1. zbv.
      + gres. rewrite N1. zbv.
      + gres. exact E21.
      + solve_ka.
    - destruct (ud16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RN ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & S1 & K1).
      assert (E21 : getr r1 21 = Z_to_bv 64 15) by (rewrite (K1 21%bv) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact R21).
      pose proof (CK16_kept ULD regs r1 HCK K1 CKR_ULD) as HCK1.
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      replace (16 * Z.of_nat (S (S k)) + rest - 16) with (16 * Z.of_nat (S k) + rest) in N1 by lia.
      destruct (IH r1 ab q (n + 16)%nat rest HCK1 C1 A1 B1 N1 E21 Hrest Hq ltac:(lia))
        as (r2 & M2 & A2 & B2 & C2 & S2 & N2 & E2 & K2).
      eexists. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x474 D_adler32_z_x474 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + rewrite S2. zbv.
      + exact N2.
      + exact E2.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (** the block DO16 loop: s11 = -(remaining groups) as a 64-bit pattern, s10 = cursor *)
  Lemma ub16_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    CK16 regs ->
    getr regs 26 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    getr regs 27 = Z_to_bv 64 (two64 - Z.of_nat (S k)) ->
    (S k <= 347)%nat ->
    adr0 <= q -> q + Z.of_nat n + 16 * Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x2d4)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + 16 * S k))))
      /\ getr r 26 = Z_to_bv 64 (q + Z.of_nat n + 16 * Z.of_nat (S k))
      /\ lkeeps ULB regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n HCK RC R14 R13 RK Hk Hq Hfit.
    - destruct (ub16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RK ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      rewrite ucnt_O in N1.
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_adler32_z_x2d0 D_adler32_z_x2d0 ltac:(condZ).
        apply mst_refl.
      + gres. rewrite A1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite B1, <- adler_fold_pair_eta, <- adler_fold_bytes_add. zbv || (f_equal; f_equal; f_equal; lia).
      + gres. rewrite C1. zbv.
      + solve_ka.
    - destruct (ub16_body regs _ _ (q + Z.of_nat n) _ HCK RC R14 R13 RK ltac:(lia) ltac:(lia))
        as (r1 & M1 & A1 & B1 & C1 & N1 & K1).
      rewrite (ucnt_S (S k)) in N1 by lia.
      pose proof (CK16_kept ULB regs r1 HCK K1 CKR_ULB) as HCK1.
      rewrite <- adler_fold_pair_eta, <- adler_fold_bytes_add in A1, B1.
      replace (q + Z.of_nat n + 16) with (q + Z.of_nat (n + 16)) in C1 by lia.
      destruct (IH r1 ab q (n + 16)%nat HCK1 C1 A1 B1 N1 ltac:(lia) Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & K2).
      eexists. split; [|split; [|split; [|split]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_adler32_z_x2d0 D_adler32_z_x2d0 ltac:(condZ).
        exact M2.
      + rewrite A2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite B2. zbv || (f_equal; f_equal; f_equal; f_equal; lia).
      + rewrite C2. zbv.
      + eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* ===================================================================== *)
  (** ** the two byte loops (each iteration first checks [cursor != -1])      *)
  (* ===================================================================== *)

  (** errmsgidx+0x44: short path byte loop; a1 = cursor, a0 = end pointer, a2 = -1 *)
  Lemma usb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 12 = Z_to_bv 64 (NEG 1) ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 10 = Z_to_bv 64 (q + Z.of_nat n + Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xcc)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0xe8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps ULS regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R12 R11 R10 R14 R13 Hq Hfit; unfold NEG in R12.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + stepb_ft F_adler32_z_xcc D_adler32_z_xcc ltac:(condZ).
        lbu_pl F_adler32_z_xd0 D_adler32_z_xd0 Hb0 Eb0.
        stepz F_adler32_z_xd4 D_adler32_z_xd4. stepz F_adler32_z_xd8 D_adler32_z_xd8. stepz F_adler32_z_xdc D_adler32_z_xdc. stepz F_adler32_z_xe0 D_adler32_z_xe0.
        stepb_ft F_adler32_z_xe4 D_adler32_z_xe4 ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0xcc)) : word) m rom)
               (fun r => getr r 12 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 10 = Z_to_bv 64 (q + Z.of_nat (S n) + Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps ULS regs r)).
      { eexists. split.
        - stepb_ft F_adler32_z_xcc D_adler32_z_xcc ltac:(condZ).
          lbu_pl F_adler32_z_xd0 D_adler32_z_xd0 Hb0 Eb0.
          stepz F_adler32_z_xd4 D_adler32_z_xd4. stepz F_adler32_z_xd8 D_adler32_z_xd8. stepz F_adler32_z_xdc D_adler32_z_xdc. stepz F_adler32_z_xe0 D_adler32_z_xe0.
          stepb_tk F_adler32_z_xe4 D_adler32_z_xe4 ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. unfold NEG. post. }
      cbv beta. intros r1 (S12 & S11 & S10 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S12 S11 S10 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (**        : tail byte loop; a1 = cursor, a2 = remaining count, a0 = -1; exit to         *)
  Lemma utb_loop : forall (k : nat) regs (ab : Z * Z) (q : Z) (n : nat),
    getr regs 10 = Z_to_bv 64 (NEG 1) ->
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) ->
    getr regs 12 = Z_to_bv 64 (Z.of_nat (S k)) ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    adr0 <= q -> q + Z.of_nat n + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x484)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4a0)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (n + S k))))
      /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (n + S k))))
      /\ lkeeps ULT regs r.
  Proof.
    induction k as [|k IH]; intros regs ab q n R10 R11 R12 R14 R13 Hq Hfit; unfold NEG in R10.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eexists. split; [|split; [|split]].
      + stepb_ft F_adler32_z_x484 D_adler32_z_x484 ltac:(condZ).
        lbu_pl F_adler32_z_x488 D_adler32_z_x488 Hb0 Eb0.
        stepz F_adler32_z_x48c D_adler32_z_x48c. stepz F_adler32_z_x490 D_adler32_z_x490. stepz F_adler32_z_x494 D_adler32_z_x494. stepz F_adler32_z_x498 D_adler32_z_x498.
        stepb_ft F_adler32_z_x49c D_adler32_z_x49c ltac:(condZ).
        apply mst_refl.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + gres. replace (n + 1)%nat with (S n) by lia. rewrite adler_fold_bytes_S. cbn [fst snd]. zbv.
      + solve_ka.
    - destruct (rd1 (q + Z.of_nat n) ltac:(lia)) as (b0 & Hb0 & Eb0).
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x484)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat (S n))
                         /\ getr r 12 = Z_to_bv 64 (Z.of_nat (S k))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q (S n))))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q (S n))))
                         /\ lkeeps ULT regs r)).
      { eexists. split.
        - stepb_ft F_adler32_z_x484 D_adler32_z_x484 ltac:(condZ).
          lbu_pl F_adler32_z_x488 D_adler32_z_x488 Hb0 Eb0.
          stepz F_adler32_z_x48c D_adler32_z_x48c. stepz F_adler32_z_x490 D_adler32_z_x490. stepz F_adler32_z_x494 D_adler32_z_x494. stepz F_adler32_z_x498 D_adler32_z_x498.
          stepb_tk F_adler32_z_x49c D_adler32_z_x49c ltac:(condZ).
          apply mst_refl.
        - rewrite adler_fold_bytes_S. cbn [fst snd]. unfold NEG. post. }
      cbv beta. intros r1 (S10 & S11 & S12 & S14 & S13 & K1).
      destruct (IH r1 ab q (S n) S10 S11 S12 S14 S13 Hq ltac:(lia)) as (r2 & M2 & A2 & B2 & K2).
      exists r2. split; [exact M2|].
      replace (n + S (S k))%nat with (S n + S k)%nat by lia.
      repeat split; try assumption. eapply lkeeps_trans; [exact K1 | exact K2].
  Qed.

  (* ===================================================================== *)
  (** ** the three [% BASE] sites and the final combine                      *)
  (* ===================================================================== *)

  (** errmsgidx+0x60 ->        : short path end: [if (adler >= BASE) adler -= BASE; sum2 %= BASE;
      return adler | sum2 << 16] (the [j] to the epilogue included) *)
  Lemma usmod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xe8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((B mod BASE) * 2 ^ 16) (csub A))
      /\ lkeeps ULM regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range B HB) as Ht. pose proof (amag_q_range B HB) as Hq.
    eexists. split; [|split].
    - stepz F_adler32_z_xe8 D_adler32_z_xe8. stepz F_adler32_z_xec D_adler32_z_xec. step_auipc F_adler32_z_xf0 D_adler32_z_xf0. stepz F_adler32_z_xf4 D_adler32_z_xf4.
      stepz F_adler32_z_xf8 D_adler32_z_xf8.
      ld_amag F_adler32_z_xfc D_adler32_z_xfc.
      stepi F_adler32_z_x100 D_adler32_z_x100; znorm. rewrite (zv_sltu 65520 A) by lia.
      stepz F_adler32_z_x104 D_adler32_z_x104.
      stepz F_adler32_z_x108 D_adler32_z_x108. rewrite land_negflag.
      stepz F_adler32_z_x10c D_adler32_z_x10c. rewrite (csub_machine A) by (lia || reflexivity).
      mulhu_z F_adler32_z_x110 D_adler32_z_x110 B.
      stepz F_adler32_z_x114 D_adler32_z_x114.
      srli_z F_adler32_z_x118 D_adler32_z_x118 (B - amag_t B).
      stepz F_adler32_z_x11c D_adler32_z_x11c.
      srli_z F_adler32_z_x120 D_adler32_z_x120 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x124 D_adler32_z_x124.
      stepz F_adler32_z_x128 D_adler32_z_x128.
      stepz F_adler32_z_x12c D_adler32_z_x12c. rewrite (amag_mod B HB).
      stepz F_adler32_z_x130 D_adler32_z_x130.
      stepz F_adler32_z_x134 D_adler32_z_x134.
      stepz F_adler32_z_x138 D_adler32_z_x138.
      apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (**         ->        : tail end: both sums [%= BASE] *)
  Lemma utmod_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    0 <= A < two64 -> 0 <= B < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x4a0)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4e8)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ lkeeps ULR regs r.
  Proof.
    intros regs A B R14 R13 HA HB.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split]].
    - step_auipc F_adler32_z_x4a0 D_adler32_z_x4a0.
      ld_amag F_adler32_z_x4a4 D_adler32_z_x4a4.
      mulhu_z F_adler32_z_x4a8 D_adler32_z_x4a8 A.
      mulhu_z F_adler32_z_x4ac D_adler32_z_x4ac B.
      stepz F_adler32_z_x4b0 D_adler32_z_x4b0.
      srli_z F_adler32_z_x4b4 D_adler32_z_x4b4 (A - amag_t A).
      stepz F_adler32_z_x4b8 D_adler32_z_x4b8.
      stepz F_adler32_z_x4bc D_adler32_z_x4bc.
      srli_z F_adler32_z_x4c0 D_adler32_z_x4c0 (B - amag_t B).
      stepz F_adler32_z_x4c4 D_adler32_z_x4c4.
      stepz F_adler32_z_x4c8 D_adler32_z_x4c8. stepz F_adler32_z_x4cc D_adler32_z_x4cc.
      srli_z F_adler32_z_x4d0 D_adler32_z_x4d0 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      srli_z F_adler32_z_x4d4 D_adler32_z_x4d4 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x4d8 D_adler32_z_x4d8. stepz F_adler32_z_x4dc D_adler32_z_x4dc.
      stepz F_adler32_z_x4e0 D_adler32_z_x4e0. rewrite (amag_mod A HA).
      stepz F_adler32_z_x4e4 D_adler32_z_x4e4. rewrite (amag_mod B HB).
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (**         ->        : [return adler | (sum2 << 16)] *)
  Lemma ucomb_run : forall regs (A B : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x4e8)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor (B * 2 ^ 16) A)
      /\ lkeeps ULR regs r.
  Proof.
    intros regs A B R14 R13.
    eexists. split; [|split].
    - stepz F_adler32_z_x4e8 D_adler32_z_x4e8. stepz F_adler32_z_x4ec D_adler32_z_x4ec. apply mst_refl.
    - gres. reflexivity.
    - solve_ka.
  Qed.

  (**         ->        : end of an NMAX block: both sums [%= BASE],
      s5 = remaining >> 4 and s6 = 346 for the latch *)
  Lemma ubmod_run : forall regs (A B rem : Z),
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    getr regs 23 = Z_to_bv 64 4223091239536077 -> getr regs 24 = Z_to_bv 64 65521 ->
    getr regs 12 = Z_to_bv 64 rem ->
    0 <= A < two64 -> 0 <= B < two64 -> 0 <= rem < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x2d4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x314)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (A mod BASE)
      /\ getr r 13 = Z_to_bv 64 (B mod BASE)
      /\ getr r 21 = Z_to_bv 64 (Z.shiftr rem 4)
      /\ getr r 22 = Z_to_bv 64 346
      /\ lkeeps ULE regs r.
  Proof.
    intros regs A B rem R14 R13 R23 R24 R12 HA HB Hrem.
    pose proof (amag_t_range A HA) as HtA. pose proof (amag_q_range A HA) as HqA.
    pose proof (amag_t_range B HB) as HtB. pose proof (amag_q_range B HB) as HqB.
    eexists. split; [|split; [|split; [|split; [|split]]]].
    - mulhu_z F_adler32_z_x2d4 D_adler32_z_x2d4 A.
      mulhu_z F_adler32_z_x2d8 D_adler32_z_x2d8 B.
      stepz F_adler32_z_x2dc D_adler32_z_x2dc.
      srli_z F_adler32_z_x2e0 D_adler32_z_x2e0 (A - amag_t A).
      stepz F_adler32_z_x2e4 D_adler32_z_x2e4.
      stepz F_adler32_z_x2e8 D_adler32_z_x2e8.
      srli_z F_adler32_z_x2ec D_adler32_z_x2ec (B - amag_t B).
      stepz F_adler32_z_x2f0 D_adler32_z_x2f0.
      srli_z F_adler32_z_x2f4 D_adler32_z_x2f4 (Z.shiftr (A - amag_t A) 1 + amag_t A).
      change (Z.shiftr (Z.shiftr (A - amag_t A) 1 + amag_t A) 15) with (amag_q A).
      stepz F_adler32_z_x2f8 D_adler32_z_x2f8.
      stepz F_adler32_z_x2fc D_adler32_z_x2fc. rewrite (amag_mod A HA).
      srli_z F_adler32_z_x300 D_adler32_z_x300 rem.
      srli_z F_adler32_z_x304 D_adler32_z_x304 (Z.shiftr (B - amag_t B) 1 + amag_t B).
      change (Z.shiftr (Z.shiftr (B - amag_t B) 1 + amag_t B) 15) with (amag_q B).
      stepz F_adler32_z_x308 D_adler32_z_x308.
      stepz F_adler32_z_x30c D_adler32_z_x30c. rewrite (amag_mod B HB).
      stepz F_adler32_z_x310 D_adler32_z_x310.
      apply mst_refl.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - gres. reflexivity.
    - solve_ka.
  Qed.
End UADL.
End FXG.
