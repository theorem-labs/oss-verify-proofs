(* mmap-port CkW_crcA (CK_P): checksum_fuzzer's S0Fuzz_crcA moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
(* reloc_lits: moved to the unpatched link (          ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Ck Require Import CkWBase CkWCode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_CkW_crcA () := KReplay.lz_vm "#$fsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!tkD!v$>1Z!uy/!tk-4True01C!t'@4BvWf!sIA7Z_to_bvC;!u^U4D17b2DP2Ck7CkWBase4CTAB!vl83and00C56Stdlib6ZArith6BinInt1Z2le!u|@1!s`>t!sB<3addC=!uP`8CkW_crcA3FXG3CRC3rd1I!wY=0!wu29Datatypes4list01I4!t{&9micromega:ZM!s1';!u8%!tv$!zV4!sr30K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!sI22!sIE1!tbD3Op203K!v=A1!sF<6option!tZ8!v?35!t[I5!x9<8B!sq&!sH6!{H-CZ!sT$Checker_soundK!#6~:1!y0=bool!||?!sF$1!tZA=!tZ0C!{x<4f!zc5!ts'x!}]>!wF'!#9=`3rdnC:!sgU5WorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!vo<3nat!#:'3!sE2!zHE1!#5uA2!#:M@;bv_unsigned!vrW7FuzzMem7byte_atI!sjV6CatSim6msteps!#>abmkstC9!shU3cks7CkModel8crc_byte!v1\Lib6lkeepsC<!#;ul2KB!~8:x01!vU`6regupd!#>7;4lxor!sD>an!sb=3mul!sC=pow!wu[8CkTables4ctab!t1<6shiftr!vX83and01K!zte2!#IcH6bv_eqb!wrav_addi!sj`8step_lbu!#E~eCode7W_1de84!sukF!su%!#:+A2!t=kD!u4&!y978eq_ind_r!#=fH1!sk86!sk%!wzW5FuzzZ7z!xd%!#N6=N00!#8;@5!z;$!x`q8!x`q8!x@q8!v/A9bv_!#;B]WalkTacAgetr_!#6?$s_miss!#BC<prod!#BC>!sF$1!wiqc!wiqc!wiqc!ucp90!ucp!sumD!su&!#7[^5v_xor!#8Fexor!w<q!#8Fp94!#<;:?!s<2>Riscv!sE+8is_ecall!w|q4!#=Ecn!#=Ea9!w}$!sm$!w~p!#7dp9!#7dp98!w>csll!w>g!sm$!w>p!#79p9!#79p9c!#4Tbadd!#4Teadd!w<pa!#8jpa!#8jpa0!#IGfw!#IGpa!#8#fBase7ctab_bs!wHq4!wHq4!#b@D5!sIE7!vQkrd_ctab!#JR\>land_255_range!#Fb^@!#Fb/hit!u[j9!y-&_v!#8:cr!#8:hr!#8:qa!#<Rpa!#<Rp!sum!uc%!#:wpa!#:wpa!#K2pb!#9Fpb!#9Fp!sum!uc%!#IYpb!#7ap!sum!uc%!}jqb!}jqb!}jqb!}jqb!}jqb!}jqc!}jqc!}jqc!}jqc!}jqc!}jqc!}jqc!}jqc!}jqc!}jqc!}jqc!}jqc!}jqd!}jqd!}jqd!}jqd!}jqd!}jqd!}jqd!}jqd!}jqd!}jqd!}jqd!}jqd!}jqe!}jqe!}jqe!}jqe!}jqe!}jqe!}jqe!}jqe!}jqe!}jqe!}jqe!}jqe!}jqf!}jqf!}jqf!}jqf!}jqf!}jqf!}jqf!}jqf!}jqf!}jqf!}jqf!}jqf!}jpf0!}jp!sunD!su%!$;`e1!#iw\6z!$%h[!$64+srli!$WZr8rng32_6!$#@W:FuzzCrcLib>!$E?&!#lP\!vH,!#w\Y!vH-lli!$X2?1!t-a!$%}Z!$Gx&:!$Gx$_upd!sm_;!sm&refl!snW<RefMemcpyLib?not_in_regs_dec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

Definition KB : list reg := [1; 2; 3; 4; 25; 26; 27]%bv.

Section CRC.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at RSEGS m).

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn RSEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb | apply (rdn_byte_at_v RSEGS), Hb].
  Qed.

  Lemma BA_range : forall a, 0 <= BA a < 256.
  Proof. intros. apply byte_at_range. Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].

  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Lemma rng32_64 : forall x, 0 <= x < two32 -> 0 <= x < two64.
  Proof. intros. lia. Qed.
  Ltac crc_rng := first [ assumption | apply crc_byte_range; crc_rng | apply crc_bytes_range; crc_rng
                         | apply rng32_64; crc_rng | lia ].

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

  Ltac srli8 F D cv := stepi F D; znorm; rewrite (zv_srli cv 8) by crc_rng.

  Ltac fold_crc :=
    match goal with |- context [Z_to_bv 64 (Z.lxor (Z.shiftr ?c 8) (ctab (Z.land (Z.lxor ?b ?c) 255)))] =>
      change (Z.lxor (Z.shiftr c 8) (ctab (Z.land (Z.lxor b c) 255))) with (crc_byte c b) end.

  Lemma t1_body : forall regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a < adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x608)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x630)%Z)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 1) /\ getr r 16 = Z_to_bv 64 (a + 1)
      /\ getr r 14 = Z_to_bv 64 (crc_byte c (BA a))
      /\ getr r 12 = getr regs 12 /\ getr r 13 = getr regs 13
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a R10 R11 R14 Hc Ha.
    destruct (rd1 a Ha) as (b & Hb & Eb).
    eexists. split.
    - lbu_pl F_1df9c D_1df9c Hb Eb.
      stepz F_1dfa0 D_1dfa0.
      stepz F_1dfa4 D_1dfa4.
      stepz F_1dfa8 D_1dfa8.
      stepz F_1dfac D_1dfac.
      lwu_ctab F_1dfb0 D_1dfb0 (Z.land (Z.lxor (BA a) c) 255).
      srli8 F_1dfb4 D_1dfb4 c.
      stepz F_1dfb8 D_1dfb8.
      stepz F_1dfbc D_1dfbc. fold_crc.
      stepz F_1dfc0 D_1dfc0.
      apply mst_refl.
    - post.
  Qed.

  Lemma t1_loop : forall (k : nat) regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 (a + Z.of_nat (S k)) ->
    0 <= c < two32 -> adr0 <= a -> a + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x608)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x634)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (S k)))
      /\ getr r 13 = getr regs 13
      /\ lkeeps KB regs r.
  Proof.
    induction k as [|k IH]; intros regs c a R10 R11 R14 R12 Hc Ha Hk.
    - destruct (t1_body regs c a R10 R11 R14 Hc ltac:(lia)) as (r1 & M1 & S10 & S11 & S16 & S14 & S12 & S13 & K1).
      rewrite R12 in S12.
      eexists. split; [|split; [|split]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_1dfc4 D_1dfc4 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_eq; lia).
        apply mst_refl.
      + gres. rewrite S14. reflexivity.
      + gres. exact S13.
      + solve_kb.
    - destruct (t1_body regs c a R10 R11 R14 Hc ltac:(lia)) as (r1 & M1 & S10 & S11 & S16 & S14 & S12 & S13 & K1).
      rewrite R12 in S12.
      assert (S12' : getr r1 12 = Z_to_bv 64 (a + 1 + Z.of_nat (S k))) by (rewrite S12; f_equal; lia).
      destruct (IH r1 (crc_byte c (BA a)) (a + 1) S10 S11 S14 S12' ltac:(crc_rng) ltac:(lia) ltac:(lia))
        as (r2 & M2 & T14 & T13 & K2).
      exists r2. split; [|split; [|split]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_1dfc4 D_1dfc4 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
        exact M2.
      + exact T14.
      + rewrite T13. exact S13.
      + solve_kb.
  Qed.

  Lemma t8_h1 : forall regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x4f0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x570)%Z)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a
      /\ getr r 14 = Z_to_bv 64 (crc_byte (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2))) (BA (a + 3)))
      /\ getr r 12 = getr regs 12 /\ getr r 13 = getr regs 13 /\ getr r 15 = getr regs 15
      /\ lkeeps KB regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_CkW_crcA ()) [] "#1oTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q1>g003jS1?Q1<g004DS1@f2g005FS1AQ!t@$5iS1B!t-$4!su%Cg006GS1Dg006cS1EQ15Q1CO2dO3S1FO2g007FS1GQ1;g007lS1HO2S1IO3Q!t8$Q1@f3Q!t-$Q1BQ11!t%+JQ1DQ!sw&J!sw&KO2Q!sr$f1O2!si/4!si-2!sl$1!uz+LO1S1MO1S1N!sy-N!sy&O!sy+3O2O3g0098S1Pg009SS1Qg009oS1Rf4!uB$:MS1Sf4!t6'!s%n:O1!s$X2O2Q1Qp,4adr0f4!s4$g00:iS1Tf!v/%!xn$UO2Q1T!sN&p,4len0O2!uK$;FS1Vf6Q!x4$<ZS1WQ!y#$!y&%=6S1Xg00=VS1YO1g00>BS1ZQ!s3'b!sM%?@S1[Q1>f2O2f1Q!s2%3O2O4S1\g00?^S1]Q1>!s[$@<S1^g00@`S1_!s;'AKS1`g00AjS1aQ1ag00BJS1bg00BjS1cQ!sQ&Q1`Q!sG$Q!sB$CNS1d!tR%D9S1e!s1&\S1f!u:$!{s&2S1gg00E?S1h!s>$U!x]&EbS1iQ!s^$Q!sY&3O2S1j!s4'!y`&2O3S1kO4g00FIS1lO7S1mg00FiS1nQ1aO1Q1^!tr7Q!u19Q!u+$Q1jQ1iQ1gO4Q!sz%oQ!su&g00GKS1p!sc9o!s}Bgg00GoS1qQ1k!t&&O7O8O8g00HV!s`,bO2S1rg00I8f0!~N$IjS1sg00JDS1tg00JdS1uO2S1v!|~$tg00KDf0f!z8$uO3dg00L0!tC$Rf1O3O4S1wi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5!zY+Q1QQ1Tf1Q!{A&!t`%O2S1xQ1Qf1f!s2$yQ1PQ1Qf2f3O2Q1Sf3Q1Tf2f4O2S1zO2O2pB1000!s++123!s+$4!s+$5f!|:'f8!|r'2f3O5i267__arith!u8$6i27;liafast_de!u\%7!|m$LOS1{Q!#7P%!}B$|O1S1}Q1}!tk$?g00LiS1~Q1ZQ1}O1S20O1S21g00MKS22g00NLS23p,1m!#4Z%!t$%P5S24g00PTS25O1!zZ$Q3S26Q20g00QUS27Q1}f0Q1X!t$&8O3O2S29!#6;+!#7A%R5S2:Q1|f!~t$S2;!s@,_S2<Q!tM%f7O3O2O3O2i281b!wY$8O2Q1{Q!uG-Q21Q22Q!u$08O2Q24Q!tv%Q!tO-!t8'Q!t3,8!t3'!t-%!t+$=!s%$Pg00ScS2=Q23g00TgS2>p,2fxf;Q1AQ1;!#7@,!#8S$!s/+!s%22Q1M!#6K2S2?!s5/Q1DO3S2@p,1mp,3romO5Q!t>'0!t>C!#8-11!t>2S2AO1S2B!s2%CO1S2D!sB,E!tJ&F!tJ/S2GO3!w$&!#;=$0!#;=&C!sV&HO2Q1IO3S2I!sO9J!sO&JO2S2K!wb&9!#<;$!sV7N!sV&LO2S2M!y&+UiS2NQ!s%'f:!x'-9O3O2!s6,Q1Tf9!vD$!#6C%!sC9!#@A'2O!sK=!#=j'2P!sK%!u-=!w\/!sZ&QO1S2R!xE+SO2S2TQ1@f;Q2S!sp@1Q2Q!y#-UO2S2V!s`&U!s`B1LO1S2W!sc+XO2S2Y!sc&X!#9z%W2S2Zg00X5S2[f;f0!uS&!s$+i291r!{t$9O2f0!|x@:!|xN:!|x'!su=;!su16Q20Q!#3]$1Q!#3U&\!#3U0Q!#3P$1!#3P$]!tD4;!tD%!~6/Q!~1$!|l+?Q!},3!{a&!{>/!z~+=O2S2^!wM/!zi'Q!zd/>!tQ-=!yz5=!zd?=Q!zW9=Q!zJ9!yp%?!yp4!yN%?!yN4!y%%?!y%&Q2ZQ2[f?!xw5!xr/!wu22^!wn:3!wn+_!wn84!wn%`!wn4>!wn'VQ1Tf?!v>,Q1DQ!#DT,Q1XQ1YO1Q!#DE%Q1\Q!#Cs%!#AJ;mQ!#AlB!#A?'Q!#A::!#B6E!#C]$gQ!#C{%!u7'S2aO3S2b!#AP%!sqA2bQ!#A}4Q1rQ1w!#@m$!#@a$!#@X$!#@P$!#@H$!#@@3xQ!#?w+Q1Tf3!t`/cO2Q1SQ2cQ!#@#PA!#@#&;f<O5!#?t$!#?e&!#=/DQ1Tf@!tU/d!#3ELQ2dO!#=@/!t?KA!t?/e!t?OeO!#>Y;!#3I1D!#3IOB!}E2!#3F6C!|%-B!~i5B!#3F>B!#3F9B!#3F?D!#3F9D!#3F9D!#3F0D!#3F@!wjAC!wj/f!wjOfO!#9KBQ1TfD!t-/g!t-1!#9F+!#944Q2gO!#95BH!xjPF!xjFG!xj-F!x55F!uC/h!sF7!xm9F!xm@H!xm:H!xm:H!xm1H!#95O!uj&h!wP1!#9$+!#8n4Q1TfG!{[1O!#8{&H!ug$!#8v~!#8v~2OO2S2iO3S2j!#8qHj!#8q|!t[%k!#8l%k!#8lQJ!#8l&DfE!#8lXI!tP&l!~bOlO!#8gWJ!t:&m!t:OmO!#8bJM!~vPK!~vFL!~v-K!~>5K!#8b>K!~s:K!~s@M!~s:M!~s:M!~s1M!#8b^L!we&n!weOnO!#8]FM!t%&o!#8XNoO!#8XBQ!x`PO!x`FP!x`-O!x'5O!x`?O!u[&p!sA8!xc>Q!xc:Q!xc:Q!xc1Q!#8XVp!#8XPP!{4+O!#8S&Q!uJ$!#8S~!#8S~2PO2S2qO3S2r!#8SHr!#8S}!t[$s!#8S%s!#8SQS!#8S&MfN!#8SXR!tP&t!~XOtO!#8SWS!t:&u!t:OuO!#8SJV!~qPT!~qFU!~q-T!~95T!~q?T!#8S9T!~n@V!~n:V!~n:V!~n1V!#8S^U!we&v!weOvO!#8SFV!t%&w!#8SNwO!#8SBZ!x`PX!x`FY!x`-X!x'5X!x`?X!x`:X!us&x!xc;Z!xc:Z!xc:Z!xc1Z!#8SVx!#8SPY!zt,3g00YD!wY;]!wYP[O2S2y!w\D\!w\-[O3S2zO2S2{!tq1[!#Ni-|O3S2}O2S2~!sL3!wk%S30O2S31!sD4!u]$S3!ve$S33!wt5]!wt$S34!ww5]!ww$S35!wz5]!wz$S36!w}+]!w};g00Y^S37Q!s%~7f\!#iD,9O1S38!#i?$39!xn3fZO3S3:O2S3;O3S3<!#i~08O1S3=O1S3>!sh&?!yX7Z!|I/S3@O2S3AO3S3B!su-4O1S3!#oZ%3D!sm9!x-'EO2S3FO3S3G!sh,2QO1S3H!sh&I!sh:!xR&JO2S3KO3S3LQ!um'g00ZbS3MQ3:!z\$3NO2S3OO3S3P!sK/[@S3QQ3N!u|'!s%'2W!#ri,3RO2S3!yD$TO3S3U!sh0^S3VQ3Sg00\;Q2!#Dq%3WO2S3!yA$YO3S3Z!sY+Q1TQ1HQ3X!zX%[O3S3\!sw/\XS3]Q3S!{h$3^O3S3_Q2L!sF+]^S3`f[!$%X$2S3aO3S3b!sH+Q2Nf[Q!xV%cO2S3dO3S3e!tN,3MQ3@Q!sB%fO2S3gO3S3h!sG-QQ3fQ!uk%iO2S3jO3S3k!sG-VQ3iQ!uY%lO2S3mO3S3n!uY4l!to%oO3S3p!se-]Q3i!uT%qO3S3r!u2,3`Q3c!uP+sO3S3t!uP/Q3cQ!z2%uO2S3vO3S3w!uQ1EQ!sB%xO2S3yO3S3z!uQ1x!uQ&{O2S3|O3S3}!uQ1{!uQ&~O2S40O3S41!uQ4~!tp$42O3S43!uQ1{!uQ$44O3S45!uQ1u!uQ'46O3S47!uQ1uQ!{s$48O2S49O3S4:!uQ1JQ!sB%;O2S4<O3S4=!uQ04;!uQ%4>O2S4?O3S4@!uQ04>!uQ%4AO2S4BO3S4C!uQ34A!tp%DO3S4E!uQ04>!uQ%FO3S4G!uQ048!uQ+HO3S4I!uQ048Q3J!sD%JO3S4Kg00^>S4L!#9l1\!#9l1S4M!sB'Q4KQ!#|]14N!#7F-1@!sI$HO2S4O!#|S$4P!sE4JO2S4Q!th%fZO2S4RO3S4S!sO4LO2S4TQ!t~%U!sE4SO2S4VQ1@f\!s3&WO3S4X!sO4UO2S4Y!sO&!s3$ZO3S4[!sO4XO2S4\!sO&!s3$]O3S4^!#9]%\Q4KO3S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2g00^YS4eQ23Q!vX-1tQ1=g00_]S4fQ15!#6e%38!$;u+38!$;u$4g!#7&&R!#6z$4hO3S4if\!#9b$4g!xC':Q1|fPO2O2O3n010!s#$20001g00`JS4jQ2!#nv$7O1S4kO2S4l!#?8/4NQ1sQ1~Q1<O1S4!#PR$<!yx%ng00aNS4o!u8%23!y12g00bT!t\$K!u#$0Q2RO1S4p!u/%Q1EQ!s2$!uL&qfPg00cc!t?$tg00e!zJ$rg00eRg00faS4sQ1<Q4R!wX$!#BJ14jf0!ss$!#wg9Q!#wg&4tO!#PA$8Q!sv%!|g'fZ!sf$S4uO2!t06f0!t$,S4vQ!sn-!#TK+!#TE2[Q1>f!vL$w!#TO+!#SL@g00g?S4x!#SQ&j!#vv&!tj$yO3!#SN'!#Rs>!sX$?Q1>f0Q1T!v9&O!#R9$3f0f\O1!#Qy-!sR&ZQ4uO3g00gfS4zQ1>f[!so&!#FV4f0O2S4{!w5:R!w5&O3i2:1z!tc$:fM!#Dk%RO2f0O6i2;1H!tO$;Q4j!xG$R!|0$hBS4|!wV&O6!|~&!~u$}fXO6O?g00iDS4~Q16f0O1Q16f1O1!}f'6f2O1f1f0!#H8%>Q2:f3f2O2!s/%!#AN$5!#UK%!sI,2f1!sI%2f0!#J'$!ss$3O1!sA$3!sV%S51Q5!s\%6f4O1!t$$!sB&g00ibf2!tJ%f0n20!},'12!s-%0i2<2b!wl%<i2=2b!$<_$=i2>1n!s1$>S52Q!uR451!x'$<!s+$=!s+$>S53f0!z|$!$5^1!$1-&2?O1S54O1S55!#Aa'56!#3>$57Q4l!|}$>Q56O2!v#+Q1;Q57!v%$Q1;Q4lO2O3dO4!wq&!#5i%!tA$!sr$Q1E!s2%!~%$Q4lO3Q4zQ1<Q57Q1<!#970Q37f^!#:Q+!#4S$R!#4S$f0p!$865!#HAU!s%P!t]0!#HX'\O3S58O2S59O3Q!#H78\!#H7/5:O2S5;O3S5<Q!#Gy8\!#EP$5=O3S5>!yz$!#G`8\!#G`&5?!sL%!#?J,58f]O2S5@!s@2QQ5@!#?C$5A!sA2VQ5A!#?=$5B!sA1!#?7$!s<$!sY1]Q5A!uO%!#?'-f]!#?&%!s=/2Nf]Q!vJ%C!t|5:Q5CO2S5D!t}5D!t}&E!t}5E!t}&F!t}8F!t}7E!t}5Q5C!t~8Q5CQ!wu%G!u#5>Q5GO2S5H!u#5H!u#&I!u#5I!u#&J!u#8J!u#7I!u#7G!u#:GQ5>O2S5K!u#5?Q5KO2S5L!u#5L!u#&M!u#5M!u#&N!u#8N!u#7M!u#7K!u#:KQ!zz$!s>$!#DC05O!#<q72zO2S5P!#38;f0O3Q57!#3%/!sq/e!sZ2]Q39Q5PO3S5Q!s^3!#BV/Q!#BQ/>!#BQ,>!#@'$5RQ4hO3Q5QQ37Q5QQ5R!u&':Q1|fH!#BB6Q4jQ57Q4kO2S5S!#5/~!#5/85Q!#4d,}!x;%!#4C&3!#:~$!#4&'3!x[3MQ2zf\O2S5T!yk5T!yk&U!yk5U!yk&V!yk8V!yk7U!#3l5\!yj7{!tr5}!s<$S5W!ts5W!ts&X!ts5X!ts&Y!ts8Y!ts7X!{`62{!tt7~!tt430!s<$S5Z!tt5Z!tt&[!tt5[!tt&\!tt8\!tt7[!tt7~!tt631!tt52!s<$S5]!tt5]!tt&^!tt5^!tt&_!tt8_!tt7^!tt631!tt033!#3<3Q4nQ!#K2+Q!~12g00jF!}M$KQ1AQ4p!#=0&!#K0,!#=A&dO3fHg00kUQ4rg00ld!#45&@f]!#E>$5`!#K&:g00n3S5a!sx$!t72!#bB$!#G89I!#KG&5b!#5T12y!#L?<!u&'!s{-!sf4!z7&|!#K}-4v!sN/!#Kg;!#K]K!#KR&2aO3S5cQ4xQ5c!#KPP!#KN%!#g_'5dQ5d!#KY,]!#KY6Q2|Q2|O3fE!#JF+2y!v6-4|!#h\-O6Q5`fYO6Q1@Q5Q!x;$g00n[S5ef]Q27g00oiQ16Q15O1S5fQ1<O2S5gg010IS5hQ!s9$Q!#9/$4Q1XQ5gO1S5iO3Q2JQ4nO4O6O?Q52Q!#HJ:1Q!#H:-j!#H:%kQ5S!#H:&j!#H:2k!#H:'5SO!#H:<j!#H:,j!#H:$5S!#H:+k!#<$6Q37f_!}6,!#F^+]O3S5lO2S5mO3S5n!#8{,:Q1|f!#@@%!#Ha~!#Ha:!t[0!#G<-]!#H>0oO2S5pO3!#H;9]!#i6&5qO2S5rO3S5s!#H>9]!#s?$5tO3S5u!#5s35lf^O2S5v!#5r4v!#5r%w!#5r4w!#5r%x!#5r7x!#5r6w!#;S5^!#HA8^Q!x,%y!t|5oQ5yO2S5z!t}5z!t}&{!t}5!#e&%5|!t}8|!t}7{!#D?6y!#D?9yQ!wx%}!u#5qQ5}O2S5~!u#5~!u#%60!u#460!u#%61!u#7!s<$!u#360!u#7}!u#:}Q!yP$6!#AS45uQ62O2S63!u#463!u#&4!u#54!u#&5!u#85!u#74!u#662!u#962Q!zz$2!#<'3S66!#9'15;!#347!}1$!#H7$k!~W0!sg/!#H7/5<!sQ3!#H&=C!#H&,!$z@%67!#H&%<!tN$<Q67!uH':Q1|f@!uG%!#H&,1!#H&%k!#H&$68!#J01!#>h2!to1g010i!t3$!#>h&2O!#>c+2O!#>^$@g!ua%rg013G!#>^+^!#>^$69!#=I;!#>Y-!t$$!#>T?A!#>T&6:!#=l6f\O2S6;!t;<2O!t$0!sk9Q5=!#>Y1!sN-!#>YmiO3S6<Q4xQ6<!#>YV2OO2S6=Q6=!#>T,^!#>T75=Q5=O3f=!#>T+6;!v+%4|!#Y\%O6Q69fZ!#>J%<!x#$Q5ef^Q27Q5gQ!#>'+?Q5;O4!s=49Q59O4Q5iO3!#><L!#>?$4O1S6>!#>D'6?!#>D$6@Q68!#>D%6?!#>D16@!#>D'68O!#>D;!sr$!#>D%6?!#>D$68!#>D'6@!#>D9Q37f`!#3b+!#>G+^O3S6!#[w%!#<d7^!#<d/6B!s,%C!#<d,!}_$B!#>o~!#>o=!tX0!u-1!#>>%6!#\i%I!sL:!#_P$6EO2S6FO3S6G!#8;/6Af_O2S6!#[V46!#[V%6!#[V46!#[V%6!#[V76!#[V66!#[V5f_!#>;8_Q6AO2S6!#[T46BQ6KO2S6!#[T46!#[T%6!#[T46!#[T%6!#[T76!#[T66!#[T66!#[T96KQ6BO2S6O!u#5DQ6!~X$P!u#5P!u#&Q!u#5Q!u#&R!u#8R!u#7Q!u#7O!u#:OQ6DO2S6S!u#5EQ6SO2S6!#Xi46!#Xi%6!#Xi46!#Xi%6!#Xi76!#Xi66!#Xi5Q6S!u#:SQ6E!#>;9W!#>;2r!#3'7!|X$f0O3Q6!$8g0!sg/!#>;0s!sQ3!#>;=H!#>;,H!#>;%X!#>;%sQ37!st$X!uH':Q1|f8!#>;:6@!#>;%Y!#@41!#>;2!to1g014V!t3$!#>;'P!#>;,P!#>;$8g015e!#>;$74!#>;+_!#>;%Z!#>;HP!#>;B9!#>;'[!#>;7]O2S6\!#>;<P!#>;0!sk8Q5t!#>;2[!#>;vqO3S6]Q4xQ6]!#>;WPO2S6^Q6^!#>;,_!#>;8tQ5tO3f5!#>;,!#p>$Q4|!#O0%O6Q6Zf[!#>;%s!#>;'_!#=|3DQ5r!#>;5?Q5p!#>R8m!#>R'!#>TL1Q!#>L-_!#>L%`Q6Y!#>L&_!#>L2`!#>L+YO!#>L<_!#>L,_!|c&aQ6Y!#>O+`!#>O<Q37fa!#3y+!#>R+_O3S6bO2S6cO!#>U:_!#>U0dO2S6eO!#T;:_!#<{'fO2S6gO3S6h!#=%,!~M$:!#?%~!#?%:!tU0!u%2!#>X%iO2S6jO3S6k!#8X0bf`O2S6lO2S6mO3S6n!#8]0l!#8]%o!#8]4o!#8]%p!#8]7p!#8]6o!#>^5`!#>^8`Q!x,%qO!#:\3dQ6qO2S6rO!#:\3r!t}&s!t}5s!t}&t!t}8t!t}7s!#:\6q!#:\9qQ!yX%!#Yr46fQ6uO2S6!#Ys46!#Ys%6!#Ys46!#Ys%6!#Ys76!#Ys66!#Ys5Q6u!u#:uQ!{0%!#Yu46iQ6yO2S6!#Yu46!#Yu%6!#Yu46!#Yu%6!#Yu76!#Yu66!#Yu66!#Yu96yQ6i!#>^9}!#9016F!#>^8hQ3I!#>^$`!#<e0}!#>^96G!sQ3!#>^6!$:00!%OD&!$8#%6~O3S70Q6G!tQ$GQ4gg018CS71Q1@!s7%O2!s1&1O!#>o;a!#>o$72!#@h1Q4ng019FS73!#>t'6GQ6a!#>t/:LS74Q4g!tz$Og01;[!$9_&1<jS75Q74O1O2g01=jO=!#P0A!s%-2AO1S76O1S77O1S78O1S79!#8z'7:!#8z$7!#;,$`!u;&<!#9,%7:!#9,17;!#9,'7<O!#9,;!s}$!#9,%7:!w/%7=Q72!#9,'7;!#9,?Q37fb!zK,!#90+`O3S7>O2S7?O!#90:`!#90/7@O2S7AO!#90:`!#90&7BO2S7CO!#O0:`!#7V&7DO2S7EO3S7FQ39Q!y@%!s2$!y@%7F!$D'$7GO!#9e~!#9e4!t^%!#30'7>faO2S7HO2S7IO3S7J!#35/7!#Pn%7KO2S7LO3S7M!#3;/7K!#3;$7!#Nu77!#Nu67K!#9<5a!#9<8aQ!x9%!#Ns47@Q7OO2S7!#Ns47!#Ns%7!#Ns47!#Ns%7!#Ns77!#Ns67!#Ns67!#Ns97OQ!yd%!#Ns47BQ7SO2S7!#Ns47!#Ns%7!#Ns47!#Ns%7!#Ns77!#Ns67!#Ns67!#Ns97SQ!{<%W!u#5DQ7!tI$X!u#5X!u#&Y!u#5Y!u#&Z!u#8Z!u#7Y!u#7W!u#:WQ7D!#9<87!#KF26c!#3I7!}J'f0Q!}6%Q7;!}70!so41@fa!}g&\!sy@Q7?!$BX%!sy<S7]!#Mz/`O2S7^Q!s<+6m!t0=f0!t{A!#;A0n!sQ3!#;A070Q6nQ37Q6n!#:q$?9S7_Q1@!s7%O2!#P[/3!$La,3!#;`%7!u2$aO!#;677=!#8y%b!#=@1!#;6$@=S7c!#;6+nQ7=!#;6/ADS7d!#;6%7`g01B!#z\$tQ75Q7d!#;1%Cb!#;1@1Q!#:i-e!#:i%f!tn$;!tn&g!#:i&e!#:i2f!#:i+gO!#:i<e!#:i,e!v8&hQ7b!#:i+f!#:iBQ37fc!{{,!#:l+aO3S7iO2S7jO!#:l:a!#:l0!uK$lO!#:l:a!#:l'mO2S7nO!#:l:a!#:l'oO2S7p!~}3ifbO2S7qO2S7rO3S7s!{j$!yX$!s2$!yX7O3O2S7tO!#;<~!#;<1!tf%!#4j+q!#4j%uO2S7vO3S7w!#4p0u!#4p%xO2S7yO3S7z!#4v3!#I567u!#:w5b!#:w8bQ!xD%!$8a47kQ7{O2S7!#HU13QQ7|!u1&!#z_2VQ7}!u'&!#z_1!t}&~!t}7}!#6u6{!#6u9{Q!yo$80!u#5mQ80O2S81!u#481!u#%8!tL3VQ82!u#%83!u#783!u#682!u#680!u#980Q!{G$84!u#5oQ84O2S85!u#55!u#&6!u#56!u#&7!u#87!u#76!u#74!u#:4Q7o!#:w888!#:-17I!#8r8!}8&f0Q7tO2S89O3Q7f!|u0!sr5L!sr=!#9f$!sg=!#9f/7M!sQ3!#9f37M!t%$M!#9f$E1S8:Q1@!s7%!#6j%0!$qM$8;Q1AQ8;!#{b+!s2$!#6\$8<O2S8=O!#9n8h!#7~$8>!#;m1!#9n$F5S8?!#9n'7MQ7h!#9n/G<S8@!#9n%8<g01HK!#9n+8@!#9n%IZ!#MyC1Q78O1S8A!#9v'8B!#9v$8C!tv$f!tv&D!#9v%8B!#9v18C!#9v'8DO!#9v;!s}$!#9v%8B!v@&EQ8>!#9v'8C!#9vEQ37fd!z},!#9y+bO3S8FO2S8GO!#9y:b!#9y/8HO2S8IO!#9y:b!#9y&8JO2S8KO!#9y:b!#9y&8LO2S8M!~#28FfcO2S8NO2S8O!~%3N!~%&PO2S8QO3S8RQ39Q!z1%!s2$!v}%!z%1O3O2S8SO!#:?~!#:?-!tc%!#3l+P!#3l%TO2S8UO3S8V!#3r3!sB$!sL$XO3S8Y!#3{0PO1O2S8Z!#:#1c!#:#8cQ!xJ%!$I62MQ8HQ8[O2S8\!#5}4\!vz&]!#5}4]!u7&^!#5}7^!#5}6]!#5}6[!#5}9[Q!yu%_!u#5JQ8_O2S8`!u#5`!u#&a!u#5a!u#&b!u#8b!u#7a!u#7!#{o8Q8_Q!{M%c!u#5LQ8!{#$d!u#5d!u#&e!u#5e!u#&f!u#8f!u#7e!u#7!y$9Q8cQ8L!#:#9g!#932v!#3`7!|x'f0Q8SO2S8hO3Q8C!#9>0!sr4y!sr=f0!sgA!#:#0z!sQ3!#:#4zQ37Q7z!#:#$JiS8iQ1@Q7zQ1F!#Z@%zQ4g!u|%!#9Z48E!#7b%j!#;a1!#9Z$KlS8k!#9Z+zQ8E!#9Z/M2S8lQ4gQ1F!tO%NA!#9Z,l!#9Z%OP!#LJB!#9R-m!#9R%n!tn$C!tn&o!#9R&m!#9R2n!#9R+oO!#9R<m!#9R,m!$1b$8j!#9O+n!#9OHQ37f!%+K,!#9R+cO3S8!#n?%!#9O7c!#9O0!#md%!#9L7c!#9L'!#mo%I!sL:!#9I%s!}F5pfdO2S8t!}E5t!}E&u!}E5!#JM%8vO2S8wO3S8x!{d$!yh$8xQ!%|>$!s1$39O2S8yO!#9S~!#9S'!tU%!~z0!tq$z!~}5!#L#%S8{!#9%/d!#9%8dQ8pO2S8|!v_5qQ8|O2S8}!v`5}!v`&~!v`5~!v`%9!#Jz1!u'%!s<$!u$4~!#5#6|!#5#9|Q8qO2S91!u#5rQ91O2S9!t13QQ92!u#%9!$GH2VQ93!u#&4!u#84!u#693!u#691!u#991Q8rO2S95!u#5sQ95O2S96!u#56!u#&7!u#57!u#&8!u#88!u#77!u#75!u#:5Q!|]$2!#9%499!#_24d!%/h$9:!#8?8!|M&f0Q!|9%Q8n!|:0!sy48U!so@Q1@fe!tA$!#`&%!svC1I!tgDw!tgIX!so=!#:q$!sg=!#:q/8Y!sQ3!#:q04iQ8Y!t%$YQ4gQ8Z!#:T7n!#8d$9!#aL08g!#:T$P_S9<!#:T'!t@2g01Qe!#M,%4qg01S4S9=Q8PO1Q8Zg01TC!$3u$UR!ur0!$3kC!%1z%O!$3k&!s%+!$\q+9>O4S9?!$4$%9=!#4^%S9@!w~3!{;'8W!%,D$9A!%/0:!sz%BQ!sj-!$3Rj!%~c'!#vf-!&7>93=!u\'!s$5S9CO2S9Dg01VaS9E!t',4kO2Q1jO3O3Q!%06+!s+$9DQ!sP&jg01WDQ1>Q2i!&N^&3!t$$!$2W$!%0XKS9FQ!$5A,Q9CQ3VQ4k!&=;$Q1T!s;+f!$Wv$O2!%0{/S9Gf0Q3QQ3M!#>8,dO3S9HfeO2S9I!#4g%J!$6+7!#4S$!tA$Q8P!t,$9AO3S9KeQ9KQ4z!sK4u!tR%!%1n44{!xg&L!yc,9J!#5?$!uc$:g01WgS9M!sU$8up,4Himgg01Y6S9NQ8tO1O4!yy$z!%1|'!$7l+8X!%7$$4|!zA'!$7f$8YQ39O2g01Z?S9Ofd!$7=58X!$7T78U!s=9Q!s=9O!s=6IQ8M!s=6DQ8K!$9-78I!t&9G!$9-,!s$'S9P!#9/$8XQ4rQ1sQ4mQ26!~_%O2O2O6O6g01[LS9QQ8PQ9NQ8N!w8$A!$$2D1Q77O1S9RO1S9S!|#,T!#Fk$9UQ9;!#F`%9T!#F`19U!#F`'9;O!#F`;!sr$!#F`%9T!#Y4$9VQ9;!#Fc'9!#9T8!s%:ff!#<5+9HO2S9WO!#F[:d!#F[/9XO2S9YO!#F^:d!#F^&9ZO2S9[O!#Fa:d!#Fa&9\O2S9]!#=p-9IO2S9^!s90JO2S9_!#>q2J!#>q%`O2S9a!#>t5`O2O2S9b!#>w2!|^$S9cO3S9d!#Fe~9d!#F+/e!#@&%S9eO3S9f!#F2/e!wS&g!#@w1MQ9XQ9gO2S9hO!#B03h!#4G%iO!#B03!%Pi%9jO!#B06j!#B06i!#B06g!#B09gQ!x~%k!u#5ZQ9kO2S9l!u#5!$=E%9m!u#5m!u#&n!u#8n!u#7m!u#7k!u#:kQ!zV%o!u#5\Q9oO2S9p!u#5!#yC$S9q!u#5q!u#&r!u#8r!u#7q!u#7o!u#:oQ9\!#F29s!#Be:{Q9U!#Be>!$P<$OQ6~O3S9tQ8{Q37Q8{!$6q$\]S9uQ1@!s7%!#b\11U!#i_+1U!#47%vO2S9wO!#W'79V!#CU%x!#Dr1!#CU$]aS9y!#CU+{Q9V!#CU/^hS9zQ1OQ1OQ9vg01`7!#W'+9z!#W'%aF!#W'B!#7>-{!#7>%|!tn$U!tn&}!#7I&{!#7I2|!#7I+}O!#7I<{!#7I,{!v8&~Q9x!#7I+|!#7INQ37fg!yO,!#?z+eO3S:0O2S:1O!#7Z:e!#7Z/:2O2S:3O!#7Z:e!#7Z&:4O2S:5O!#7Z:e!#7Z&:6O2S:7!|Q2:0ffO2S:8O2S:9!|S2:8!|S%::O2S:;!|V2::!|V%:<O2S:=!|Y5:<O!u<$>!|\2::O1S:?O2S:@O3S:AQ2LQ!z~%!s2$!z~7O3O2S:BO!#X/~37!tN%!~A+ff!|?$S:CO2S:DO3S:E!#8K/fQ!xD%F!w$%!$dK0:2Q:FO2S:!$dL4:!$:\%:!$dL4:!$dL%:!$dL7:!$dL6:!%@|6:F!#4L8:FQ!yr%!$dN4:4Q:KO2S:!$dN4:!$dN%:!$dN4:!$dN%:!$<W7:!$<W6:!$dN6:!$dN9:KQ!{J%!$<Y4:6Q:OO2S:!$<Y4:!$<Y%:!$<Y4:!$<Y%:!$<Y7:!$<Y6:!$<Y6:!$<Y9:OQ:6!#8N8:S!#WZ4f!$7f$:T!#3p7!|''f0Q:BO2S:UO3Q9|!{h0!s|5GQ1;feO2S:V!s|C!u9$!syE9e!so=f0!sgA!#;0/9f!sQ3!#;009tQ9fQ37Q9fQ1O!$Ew%!s2$!#cs$9f!#j]=9~!#8h$:W!#:X0sQ4nQ!$L4,9fQ9~!#:S/bUS:X!#:S%4gg01cd!#:S+:X!#:S%e3!#}4E9RO1S:Y!#:[':Z!#:[$:[!tq$|!tq&\!#:[%:Z!#:[1:[!#:[':\O!#:[;!s}$!#:[%:Z!#:[$:]Q:W!#:[':[!#:[QQ37f!%op,!#:^+fO3S:^O2S:_O!#:^:f!#:^0`O2S:aO!#:^:f!#:^'bO2S:cO!#:^:f!#:^'dO2S:e!~a3^fgO2S:fO2S:g!~c3!%q~%:hO2S:i!~f3h!~f&jO2S:k!~i6j!#:^$l!~l3hO1O2S:m!~o1f!#H@&S:nO3S:oQ2L!z~&!s2$!z~%:o!#ks$:pO!#:j~!tL%!#4B&fgQ!x,%qO2S:rO3S:s!ve1`Q!sB%tO2S:uO3S:v!vi1!#nf%:!$\>4:!$\>%:!$\>7:!$:/6:!$\>6:!$^?9:qQ!yd%!$\>4:bQ:yO2S:!$\>4:!$\>%:!$\>4:!$\>%:!$\>7:!$\>6:!$\>6:!$\>9:yQ!{<%!%754:dQ:}O2S:!%754:!%75%;!%754;!%75%;1!u#7!s<$!u#3;!%756:!%759:}Q:d!#:P8;2!#8W1:D!#8W8!{T&f0Q!{@%Q:[!{A0!so5@!so@Q:n!#js%!soC!v{,CQ:?O2!#ep$!t#9f0!swA!#:I/:G!sQ3!#:I070Q:G!t%$GQ4g!~I'GQ5R!~I&!$_\>:]!#8V$;3!#;~1!#:I1:GQ:]!#:I/fBS;4Q4gQ5R!#Od$gQ!#:I+;!$_R&h`!#MvB!#:A,;5!#:A$;6!ti$[!ti&!#Nv$>Q;5!#:A1;6!#:A';7O!#:A;!s}$!#:A%;5!#:A$;8Q;3!#:A';6!#:ATQ37fi!{S,!#:D+gO3S;9O2S;:O!#:D:g!#:D/;;O2S;<O!#:D:g!#:D&;=O2S;>O!#:D:g!#:D&;?O2S;@!~U2;9fhO2S;AO2S;B!~W2;A!~W&CO2S;D!~Z3C!~Z&EO2S;F!~]6EO2O2S;G!~`3CO1O2S;H!#:D1h!#:D&;I!~e1fhQ!v\%JO2S;KO3S;LQ!$aZ';LQ3?!{>%;L!#F1$;MO!#:a{;L!v_1;Q!te%NO2S;OO3S;P!vc1!$<C%;QO2S;RO3S;S!vf1!#Il%;T!#6B7T!#6B6!#Il6;J!#6B8;JQ!yd%U!sn2MQ;=Q;UO2S;!$^i13QQ;V!u,&!$]|2VQ;W!u#&X!u#8X!u#7W!u#7U!u#:UQ!{<%Y!u#5?Q;YO2S;!%_=4;!%_=%;!%_=4;!%_=%;!%_=7;!%_=6;!%_=6;Y!u#:YQ;!%im9;]!#9S2a!#3^7!{7'f0Q!z{%Q;6!#8Z0!so4r!so@Q;<!#:D%!soDu!so=f0!sgA!#:40v!sQ3!#:44vQ37Q:vQ4g!$XE%!s2$O2Q!$^R:;8!#8A%^!#;a1Q4nQ!$^M,:vQ;8!#:+/ioS;_!$^M-k>!#:+,_!#:+%lM!$rXI1Q76O1S;`O1S;aO1S;b!#:D+c!#:D%d!u%$6!u%&e!#:D&c!#:D2d!#:D+eO!#:D<c!#:D,c!#:D%fQ;^!#:D+d!#:DWQ37fj!{V,!#:G+hO3S;gO2S;hO!#:G:h!#:G0iO2S;jO!#:G:h!#:G'!v1$lO!#:G:h!#:G'mO2S;n!~X3gf!t8$oO2S;p!~Z3o!~Z&qO2S;r!~]3!#ju%;sO2S;t!~`6s!#9m$u!~c3q!#:G$v!#:G1i!#:G'w!#:G1iQ!v\%xO2S;y!u93iQ!s?%zO2S;{O3S;|Q!$a6'!s2$O2Q!$`x{!t;%!vR,!#KM%;}O2S;~O3S<0!vU1!$^^%<1O2S<2O3S<!vX4<!#IX7!$^d6;x!#6:9xQ!yY$<!$\c4;kQ<4O2S<!$\c4<!$\c%<!$\c4<!$\c%<!$\c7<!$\c6<!$\c6<!$\c9<4Q!{1$<8!u#5mQ<8O2S<9!u#59!u#&:!u#5!#h|%<;!u#8;!u#7:!u#78!u#:8Q;m!#:<8<<!#8Z1;O!#8Z8!yQ$89O3Q;d!zW0!sh5R!sh=!#9D$!sg=!#9D/;S!sQ3!#9D3;S!t%$SQ4g!$WJ%!s2$O2Q!$^$:;!$\0%<=!#:q1Q4nQ!$]{,;SQ;f!#9D/m\S<>!$]{-nk!#9D+<>!#9D$20:!#LJB!#9+,<!%Ux%<@!ti$d!ti&!$LG$>Q<!%V'2<!%V'+<AO!#9+;<!%V',<!%V'$S<BQ<=!#9+'<@!#9+ZQ37f!%;U,!#9/+iO3S<CO2S<DO!#9/:i!#9//<EO2S<FO!#9/:i!#9/&<GO2S<HO!#9/:i!#9/&<IO2S<J!}K2<CfjO2S<KO2S<L!}M3K!}M&MO2S<N!}P3!#mW%<OO2S<P!}S6OO2O2S<Q!}V3MO1O2S<R!#9/1j!#9/&<S!#9/1jQ!v\%TO2S<U!u93EQ!s?%VO2S<W!u:3!#Hx%<XO2S<YO3S<ZQ!$`D'!s2$O2Q!$`-x<Z!vO1!&&D%<[O2S<\O3S<]!vR4!sB$^O2S<_O3S<`!vX1X!vX%a!#532T!#539TQ!y_%b!#743<GQ<bO2S<c!#744c!vQ&d!#744d!u9&e!#747e!#746d!#746!$tt8Q<bQ!{7%f!u#5IQ<fO2S<g!u#5g!u#&h!u#5!#gS%<i!u#8i!u#7h!u#7f!u#:fQ<I!#959j!#8K2~!#3_7!zN&hO3Q<!%V80!sh4<2!sh=f0!sgA!#95/<!sQ4!#953<3!t%$3Q4g!$Vy%<3!$]c'!s=$!um%!#9=4<B!#7R%!%ok0<<Q4nQ!$]^,<3Q<B!#9=-21IS<!$]^-22X!#9=,!$]^%23g!#r+E;aO1S<m!#9E+n!#9E%o!tq$!%X{%<p!#9E&n!#9E2o!#9E+pO!#9E<n!#9E,n!$]f$<k!#9B+o!#9B]Q37fl!zY,!#9E+jO3S<!$57%!#9B7j!#9B0!$5G%!#9?7j!#9?'!$]U%I!sL:!#9<%t!}O5qf!vi$u!}N5u!}N&v!}N5v!}N&w!}N8w!}N7v!}N5f!$938fkQ<qO2S<x!t|5rQ<xO2S<y!t}5y!t}&z!t}5z!t}&{O2S<|O3S<}Q!$_z'<}!$_z'!s=$O2S<~O!#9Gr<}!vE4{O2S=0!vH5z!xh&=1!#4s0!#K+9<xQ<rO2S=2!vM5sQ=2O2S=!%}m4=!%}m%=!%}m4=!%}m%=!%}m7=!%}m6=!%}m6=!%}m9=2Q<sO2S=6!u#5tQ=6O2S=7!u#57!u#&8!u#58!u#&9!u#89!u#78!u#76!u#:6Q<t!#8u8=!%z@3@fk!$]f$=!%K88!z9'f0Q!y}%Q<o!y~0!sy4<\!so@Q1@fl!$]f-!svC!$]f9!tg/|!tgI_!so=!#:o$!sg=!#:o0`!sQ3!#:o04iQ<`!t%$`Q4gQ<a!#:W7o!#8d$=<!#<41Q4nQ!$]a,!t;2g0256!$]a'Q9=Q<XO1Q<ag026EQ4rg027T!uh0!$VF$!$\q-!}j%S==!w13!zF'<^!$\q$=>O!$\q,9BQ!sY-!$\`$9FQ!$Xp6Q1Tfk!#8g/=?Q2Nfl!#9P,kO3S=@O2S=AO2S=B!|?&C!$Y>C<XO2O2Q=>O3S=DeQ=D!$Y>5<zO!$Y>/!$Y+-=C!tc%!u@$:Q!$Y#%<z!$Y#%Q9NQ<y!$Xz&=0!$Xz5<_!$Xz'!vJ&!$Xz$<`!#IZ$9Ofk!$W+5<_!$WC7<\!s=9Y!s=9W!s=52LQ<U!s=9S!sk9R!s=9!$Z88<P!s=9N!s=9L!$Zf7<J!$Zf7<H!$Zf7<F!t&9D!$Zf5!$Zt1=E!#6=$<_!$Zt2<!&L@$6O6Q9QQ<X!xX$V!x{$!$Zo?1Q!#Cd,=F!#Cd$=GQ=!%[P&=F!#CY1=G!#CY'=!%[P=!sr$!#CY%=F!#Ux$=HQ=<!#C\'=GQ!#C\_Q37fm!#9C+!}#%IO!#CT,=?O2S=JO!#C<:k!#C<&=KO2S=LO!#C?:k!#C?&=MO2S=!#Tr0MQ=@flO2S=OO2S=P!#;v2O!~]&QO2S=R!#;y2!#w?%=SO2S=T!#;|5SO2O2S=U!#<#2Q!#5@$V!#CQ1l!#UU&=W!s@/!#48$X!sk/=BO2S=Y!s90CO2S=Z!tr3!#|s%=[O2S=\!tr6[!t@%]!tr3!#|s$=^O3S=_!#CMi=_!#>j0A!ug+`O3S=a!#>p0A!xs&!#Ti4=KQ=bO2S=!#Ti4=!#Ti%=!#Ti4=!#Ti%=!#Ti7=!#Ti6=!#Ti6=!#Ti9=bQ!zK%!#Ti4=MQ=fO2S=!#Ti4=!#Ti%=!#Ti4=!#Ti%=!#Ti7=!#Ti6=!#Ti6=!#Ti9=fQ=M!#Br9!#S>:=1Q=G!#?M=9tQ=1!xZ$1Q1O!$R;%!s2$O2Q!$Yn:=H!#?]%!#S60=:Q4nQ!$Yi,=1Q=H!#?]/8cS=l!$Yi,2:2!#S6+=!#S6&;A!#wkF1Q;`O1S=mO1S=n!#6X+o!#6X%p!ty$G!ty&q!#6c&o!#6c2p!#6c+qO!#6c<o!#6c,o!#6c%rQ=!#SA+=p!#6ccQ37f!%yu,!#@u+lO3S=sO2S=tO!#SJ:l!#Aa0uO2S=vO!#77:l!#77'wO2S=xO!#77:l!#77'yO2S=z!|93sfmO2S={O2S=|!|;3{!|;&}O2S=~!|>3!#t@%>0O2S>1!|A5>!+4s$>!|D4}O1O2S>3!#771m!#4N&>4!#Se1mQ!v\$>5O2S>6!u93uQ!s?%7O2S>8!u:2>!#NC%>9O2S>:!u:2>9!u:&;O2S><!u:6;!t`%=!u:2>9O1S>>O2S>?O3S>@Q!$\J'!s2$O2Q!$\4o!t/%!vI'Q>!%-F$S>AO2S>BO3S>C!#3s/>5Q!yY$>D!xk$>E!vQ1wQ>DO2S>F!#5w3>F!vN&!&vU2VQ>G!vK&H!#5w6>H!#5w5>G!#5w5>D!#5w8>DQ!{4$>!$]D2MQ=yQ>IO2S>J!u#5J!u#&K!u#5!%qR%>L!u#8L!u#7!%qR5Q>I!u#:IQ=y!#7x8>M!#Mn1=!%/p8!xF%:UO3Q=p!y@0!sh5`!sh=f0!sgA!#9K0a!sQ3!#9K4aQ37Q=a!$Xi+!s2$!#\b$=a!#ec==r!#7X$>N!#9S0j!$EF1=aQ=r!#9S/<PS>O!$Xi,2=_!#9S+>O!#9S%>n!#wzB!#9C,>!&=W$S>Q!ti$p!ti&R!#9C%>P!#9C1>Q!#9C'>RO!#9C;>P!#9C+>!&?X$S>SQ>N!#9C'>Q!#9CfQ37fo!z],!#9F+mO3S>TO2S>UO!#9F:m!#9F/>VO2S>WO!#9F:m!#9F&>XO2S>YO!#9F:m!#9F&>ZO2S>[!}_2>TfnO2S>\O2S>]!}a3!%S<%>^O2S>!$}G2>!&t7%>`O2S>!$}G5>!$}G$>!$}G2>^!#9F$c!#9F1n!#9F'd!#9F1nQ!v\%eO2S>f!u93VQ!s?%gO2S>h!u:3!#Do%>iO2S>j!u:3!$|D%>!y~$l!u:6k!t`%m!u:3!'N%$>n!#4%2!$~S'>oO3S>pQ!$[3'!s2$!}H%>p!#g+$>qO!#9ii!t7%!vO'Q>eQ!yX%rO2S>sO3S>t!vS1XQ!sB%uO2S>vO3S>w!vV1!#kb%>x!#7M4x!vS&y!#7M7y!#7M6x!#7M6r!#7M9rQ!{<%!#k-2MQ>ZQ>zO2S>!$Z\2QQ>!#A3%>|!u#5|!u#&}!u#8}!u#7|!u#7z!u#:zQ>Z!#9N9~!#8d1>B!#8d8!y?&f0Q!y'%Q>Q!#8l0!so4?!so@Q>o!#f'%!soC!v{,AQ>>O!$Xv:!t#$f0!swA!#:V/>E!sQ3!#:V070Q>E!t%$E!$Xv+>EQ67!|4&E!$Xv=>S!#8k$?!|K1>M!#:V1>EQ>S!#:V/@=S?1Q4gQ67Q1Og02AL!#:V+?1!#:V%B[!#y;E=mO1S?2!#:^'?3!#:^$?4!tq$Q!tq&5!#:^%?3!#:^1?4!#:^'?5O!#:^;!s}$!#:^%?3!#:^$?6Q?0!#:^'?4!#:^iQ37f!'\C,!#:a+nO3S?7O2S?8O!#:a:n!#:a/?9O2S?:O!#:a:n!#:a&?;O2S?<O!#:a:n!#:a&?=O2S?!$~u0MQ?7foO2S??O2S?!$YX0QQ??!~t%?AO2S?!$YY0VQ?!'BA%?CO2S?D!~z5?CO2O2S?E!~}2?AO1O2S?F!#:a1!%1q&S?G!#:a1oQ!v\%HO2S?I!u939Q!s?%JO2S?K!u:3!#GX%?LO2S?M!u:3L!u:&NO2S?O!u:6N!t`%P!u:3L!u:%Q!#5<1?H!u;+R!#5?1?HQ!xD%SO2S?TO3S?UQ!$[Q'?UQ3D!}q%?U!$[Q$?VO!#;#f?U!vM1;Q!tP%!un$XO3S?Y!vP1!'9A%?ZO2S?[O3S?\!vS1Z!vS&]!#8`6!s<$!#8`2?Z!#8`5?!&9\9?SQ!{<%!'6~2MQ?=Q?^O2S?!%l~2QQ?_!u,&!%l~2VQ?`!u#&a!u#8a!u#7`!u#7!'$i8Q?^Q?=!#:a8?!'4l2>Y!#3s7!xy'f0Q!xe%Q?4!xf0!so5s!so@Q?!$Y;&!soDv!so=f0!sgA!#:Q0w!sQ3!#:Q4wQ37Q>w!$Y;+!s2$!$Y;=?!$W8%?c!#;~1!$Y;1>wQ?6!#:I/CjS?!&8b-2E9!#:I,!&8b%2FH!#MyB!#:A-!&8b%?f!ti$4!ti&!&8b&?!&8b2?!&8b+?!&8b=?!&8b,?!&8b%?hQ?c!#:A+f!#:AlQ37fq!{S,!#:D+oO3S?iO2S?!&94<o!#:D0!uu$!&94<o!#:D'mO2S?!&94<o!#:D'oO2S?!&942?ifpO2S?qO2S?r!~W3!&7I%?sO2S?t!~Z3!&[P%?uO2S?v!~]6u!#7U$w!~`3s!#80$x!#:D1p!#8/'y!#:D1pQ!v\%zO2S?{!u93kQ!s?%|O2S?}!u:3!&7R%?~O2S@0!u:3!%jQ%@1O2S@!#4q5@1!t`$@3!u:3~!u:$@4!#4w2!#HZ&S@5!#4z2zQ!xD$@6O2S@!%@$2?mQ!s?%8O2S@9O3S@:Q!$[N'!s2$!$[Ni@!'so-QQ@!%A+%@;O2S@<O3S@!'so-VQ@;!vB&>O2S@?O3S@@!vE4>!#885@;!#885@!$319@6Q!{1$@!'\`2MQ?oQ@AO2S@!'\`13QQ@!$'q%@!'[u2VQ@!#vC%@!'[u1!u#&D!u#7C!u#7A!u#:AQ?!&8v9@E!#8W1?!#`D8!wP%89O3Q?!&7X0!sh5[!sh=!#9A$!sg=!#9A/?\!sQ3!#9A3?\Q37Q?\!$Y8+!s2$!$Y8=?!&8:%@F!#:n1!$Y81?\Q?!&85/2GWS@G!$Y8,2Hf!#9A+@G!#9A%J5!&_0K2BO1S@HO1S@IO1S@J!#9Y'@K!#9Y$@L!u%$!$[;%@M!#9Y%@K!#9Y1@L!#9Y'@MO!#9Y;!s}$!#9Y%@K!#9Y$@NQ@F!#9Y'@L!#9YoQ37fr!zv,!#9\+pO3S@OO2S@PO!#9\:p!#9\/@QO2S@RO!#9\:p!#9\&@SO2S@TO!#9\:p!#9\&@UO2S@V!}x2@OfqO2S@!}F$X!}z3!#G<%@YO2S@!$%B2@!&Wn%@[O2S@!$%B5@!$%B$@!$%B2@Y!#7H$^!#9\1!%6u&S@_!#9\1qQ!v\%`O2S@a!u93QQ!s?%bO2S@c!u:3b!u:&dO2S@e!u:3!$$R%@fO2S@g!u:6f!t`%h!u:3d!u:%i!#4B2!&rK&S@j!#4E2`Q!xD%!{C$l!u<3SQ!s?%mO2S@n!u<3m!u<&oO2S@!ye$qQ!$[{'!s2$!$[{f@q!v<1!&uW%@rO2S@sO3S@t!v?4!sB$uO2S@vO3S@w!vE1o!vE%!#?71Q@!%_J9@kQ!{7%!%<Q4@UQ@yO2S@!%<Q4@!$p&%@!%<Q4@!%<Q%@!%<Q7@!%<Q6@!%<Q6@!%<Q9@yQ@U!#9b9!&qi2@<!#8x8!x8%hO3Q@L!#8y0!sh4?!sh=f0!sgA!#9b/@@!sQ3!#9b3@@!t%$@!$Ye+@@!$Ye'!s=$O!#_P9@N!#7g%~!#;?1!$Ye1@@Q@N!#9j/KDSA0!$Ye-L!&]i,A0!#9j%M!&]iC!#9R,A!,+@%A2!ti$L!ti%A3!#9R%A1!#9R1A2!#9R'A3!#9R<A1!#9R+A!'bO$Q@~!#9O'A2!#9OrQ37f!%GQ,!#9R+qO3SA!$RP%!#9O7q!#9O/A!$R`%!#9L7q!#9L&A!$Q~%I!sL:!#9I$A!$R12MQA4frO2SA!$R02QQA!#FL%A!$vl2VQA!$''%A:!}[7A:!}[6A9!}[5f!#m58frQA4O2SA;!t|55QA;O2SA<!t}5<!t}&=!t}5=!t}&>!t}8!#H?6A=!#3Z5A;!#3Z8A;QA5O2SA!'~V4A6QA?O2SA!'~W4A!'~W%A!'~W4A!#c<%ABO2SACO3SADQ!$[s'AD!$[s'!s=$O2SAEO!#9?]!t'%!v20!tG$F!v55!+#e%SA!+?m0A?!v8:?QA6O2SAH!v857QAHO2SAI!v85!&&\%AJ!v85!%xR%AK!x98K!x97J!x97H!u#:HQA7!#8m8AL!#pe2@fr!$Y]$AM!#3D7!w{'f0Q!wg%QA!'%`0!sy4@s!so@Q1@fs!$Y]-!svC!$Y]9!tg/C!tgIv!so=f0!sgA!#:g0w!sQ3!#:g04iQ@wQ37Q@wQ4gQ@x!#:O6A2!#8d%!$-Q0@}!$Y]1!t;2g02O1!$Y]/@oO1Q@xg02P@!$Y]$QO!uh0!$Y]4!{i%SA!+%f81TQ@u!$Y]$AP!$Y]1!sY-!$Y]Cr!#8#'QQ!+Zc$s!#99,rO3SA!t2$S!s]3!#91/TO2SAUO2SA!$zb%AW!$Y~C@oO2O2QAPO3SAXeQAX!$Y~5AAO!$Y~;A!%Dz%!ua$!$Y~'AA!$Y~,A@!$Y~&AF!$Y~5@v!$Y~'!vk&!$Y~$@w!$Y~'r!$VD5@v!$V[7@s!s=9!'Dy8@n!$Yg7@l!s=9j!sk9i!s=9h!s=9g!s=9e!s=9c!tX9a!s=9!$]28@^!s=9]!s=9!$]`8@Z!s=9!&8D6IQ@V!s=6DQ@T!s=6?Q@!$]`8@P!$[oC!s$1SA!$U;%@v!$[}2@vO2!$[}+@oQ9NQ@!&,6$!&7nB1Q@IO1SAZ!#F4+[!#F4%\QAN!#F%&[!#F%2\!#F%+NO!#F%<[!#F%,[!#XU$A]QA!$:'+A!$kT8!s%df!#P<,!#3f$^O!#E|,!#3V$_O!#Ed,AQO2SA`O!#EQ:r!#EQ'aO2SAb!#>C2RfsO2SAcO2SAd!#>E2!$W1%AeO2SAf!#>H2!&aj%AgO2SAh!#>K5gO2O2SAi!#>N2e!#7g$j!#Ec1s!#U_&Ak!s@/ASO2SA!#UT2AT!s?&mO2SA!#UT2A!#UT%AoO2SAp!u03!#TT%AqO2SAr!u06q!tV%s!u03!#TK$At!#@[2!#zB&SAu!u10UO2SA!#me/AVO2SA!#m]/A!tZ$x!ts3!%VC%AyO2SAz!ts6y!t@%{!ts3W!ts%|O3SA}!#EiTA}!uR1!%W'&SA~O3SB0!#C50U!z@%B1!#E64aQB1O2SB!#D@2QQB!&XV%B!&XV4B!&XV%B!&XV7B!&XV6B3!#E65B!&XV9B1QAa!#E68B5!#Ai9AGQA\!#Ai=9tQAG!vY$G!$[y+!s2$!$[y=A!%gl%B!%Uh0AL!$[y1AGQA!%gl/2R^SB7!$[y-Sm!#UJ+B7!#UJ%U<!#UJB!#6<,B!+pK%B9!ti$\!ti&:!#6G%B8!#6G1B9!#6G'B:!#6G<B!+_P';!sj$dO3SB;QB6!#6G'B9!#6GxQ37fu!y<,!#C@+sO3SB<O2SB=O!#UV:s!#CK/B>O2SB?O!#UY:s!#DX&B@O2SBAO!#71:s!#71&BBO2SBC!|>2B<ftO2SBDO2SBE!|@3!+O<%BFO2SBG!|C3F!|C&HO2SBI!|F6H!}x$BJ!|I3FO!}Y$K!#711t!~R'BL!#Uq1tQ!v\%MO2SB!$nJ2B>Q!s?%OO2SB!$nK2B!$nK%BQO2SB!$nK2B!$nK%BSO2SB!$nK5B!$nK$B!$nK2B!$nK$B!$nK1QBM!u;+W!~c3MQ!xD%XO2SBY!u<3@Q!s?%ZO2SB[!u<3!%du%B\O2SB]!u<3\!u<&^O2SB_!u<6^!ta%`!u<3\O1SBaO2SBbO3SBcQ!$^<'!s2$!$^<]!sr%!v6,X!v6$SBdO2SBeO3SB!&LF/QBXQ!{1%g!zl%h!v<1BQBgO2SBi!#7}4i!v9&j!#7}4j!v6&k!#7}7k!#7}6j!#7}6!&LJ9BgQBB!#7}9l!#P71A!#SQ8!vE%:UO3QB9!w&0!sh5~!sh=f0!sgA!#9P/B0!sQ3!#9P3B0!t%$0!$[~+!s2$!#\m$B0!#g|=B!'D|%Bm!t[15!$HN1B0QB;!#9X/VKSBn!$[~-WZ!#9X,n!#9X%Xi!$nSH@HO1SBoO1SBp!#9h+q!#9h%r!ty$9!ty&s!#9h&q!#9h2r!#9h+s!#9h=q!#9h,q!#9h%tQBm!#9h+r!#9h{Q37f!&0J,!#9k+tO3SBuO2SBvO!#9k:t!#9k0wO2SBxO!#9k:t!#9k'yO2SBzO!#9k:t!#9k'{O2SB|!#5B2uf!tf$}O2SB~!~-3!&v^%C0O2SC1!~12C!&-Y%C2O2SC3!~45C2O!sA$4!~72C0O1O2SC5!#9k1!+~c'C6!#9k1uQ!v\$C7O2SC8!u93wQ!s?%9O2SC!$nM0QQC!%b6%C;O2SC<!u:3!$2-%C=O2SC>!u:6=!t`%?!u:3;!u:%@!#4N1C7!u;+A!#4Q1C7Q!xD$CBO2SC!#><3yQ!s?%DO2SC!#>=2C!#>=%CFO2SC!#>=2C!#>=%CHO2SC!#>=5C!#>=$C!#>=2C!#>=$C!#>=1QCB!u<+LO3SCMQ!$^a'!s2$!#4'$CM!#ir$CN!#:6U!sz%!v;,BQ!{0$COO2SCPO3SCQ!v>1{Q!sB%!u}$SO3SCT!vA1R!vA&U!#9s3C!']G%C!']G7C!']G6C!']G6C!&Im9COQB{!#9s8C!+,<2B!&Gt8!w%'f0Q!vm%QBr!vn0!so5b!so@QCL!#hq%!soC!w%,dQBaO!$\K:!t#$!#:{$!sw=!#:{0h!sQ3!#:{070QBhQ37QBh!$\K+BhQ6X!#:{%h!$\K=Bt!#9$$CX!#<X1!#:{2hQBt!#:{/Z8SCYQ4gQ6X!$\K$[G!#:{+CY!#:{%\V!#MUB!#:k,C!&I^%C[!ti$!$qf%C!&I^&C!&I^2C!&I^+C!&I^=C!&I^,C!&I^%C]QCX!#:k'C[!#:k~Q37f!$,t,!#:n+uO3SC^O2SC!&J3<u!#:n/C`O2SC!&J3<u!#:n&CbO2SC!&J3<u!#:n&CdO2SC!&J32C^fvO2SCfO2SC!&J32C!&J3%ChO2SC!&J32C!%3s%CjO2SC!&J35C!&J3$C!&J32C!&J3$C!&J32v!#6C'n!#:n1vQ!v\%oO2SC!$KM2C`Q!s?%qO2SC!$KN2C!$KN%CsO2SC!$KN2C!$KN%CuO2SC!$KN5C!$KN$C!$KN2C!$KN$C!$3=2C!$^m'C!$KO1QCoQ!xD%zO2SC!$KP2CbQ!s?%|O2SC!$KP2C!$KP%C~O2SD!$KP2C!$KP%D1O2SD!#7Y5D1!ta$D!$KP2C!$KP$D!$KP2C!$KP'D!$KP2CzQ!z1$D6O2SD7O3SD8Q!$^n'D8Q3I!#4<$D8!$^n$D9!#;4R!sw%!v8,dQ!t;%:O2SD;O3SD<!v;0D:!v;%D=O2SD>O3SD?!v>0D!$&,%D@!#:n6D@!#:n5D!$&,6D!$KF9D6QC!&J39DA!#9}2!&jE8!vc'f0Q!vO%QC!&Gv0!so4CP!so@QCe!#:n%!soDS!so=f0!sgA!#:^/CT!sQ3!#:^3CTQ37QCT!$\X+!s2$!$\X=C!#a,%DB!#<31!$\X1CTQC!#a,0]eSDC!$\X-_4!#:V+DC!#:V%`C!$o{EBoO1SD!-B5+D!-B5%DF!tq$!&I{%D!#;^$>QDE!#:^1DF!#:^'DG!#:^<!s}$!#:^%DE!#:^$DHQDB!#:^'DF!#:^~!s%%f!'EJ,!#:a+vO3SDIO2SDJO!#:a:v!#:a/DKO2SDLO!#:a:v!#:a&DMO2SDNO!#:a:v!#:a&DOO2SD!#^e0MQDIfwO2SDQO2SD!#^d0QQDQ!~z&SO2SDT!#671DS!~w&UO2SDV!~z6!#5\%W!~}3!,S;$DX!#:a1w!#66'Y!#:a1wQ!v\%ZO2SD!%-12DKQ!s?%\O2SD!%-22D!%-2%D^O2SD!%-22D!%-2%D`O2SD!%-25D!%-2$D!%-22D!%-2$D!%-21QDZ!u;+!%-31QDZQ!xD%eO2SD!%-42DMQ!s?%gO2SD!%-42D!%-4%DiO2SD!%-42D!%-4%D!|W$!%-45D!%-4$D!%-42D!%-4$D!%-42D!%-4'Do!u<3eQ!z1%pO2SDq!u<3OQ!s?%rO2SDsO3SDtQ!$_3'!s2$!$_3TDt!v&1!+@r%DuO2SD!|i$!'tn0D!'QG%DxO2SDyO3SD!'tn3D!&ae6D!'tn5QDp!#:V9pQDO!#:V9{!#8t1D!%jw8!uO%89O3QD!$Z_0!sh5>!sh=f0!sgA!#9^/D?!sQ3!#9^3D?!t%$?!$\u+!s2$!$\u=D!%P`%D!&q$0DA!$\u1D?QD!%P`0aRSD}!$\u-ba!#9^,}!#9^%d0!#M6B!#9V-~!#9V$E0!ti$F!ti%E1!#9V&~!#9V1E0!#9V'E1!#9V=~!#9V,~!#9V$E2QD|!#9V'E0!#9V~!#9V$Q37fy!zs,!#9Y+wO3SE3O2SE4O!#9Y:w!#9Y/E5O2SE6O!#9Y:w!#9Y&E7O2SE8O!#9Y:w!#9Y&E9O2SE!#^S0MQE3fxO2SE;O2SE!#^R0QQE!,^K%E=O2SE!%'Q0VQE!#ER%E?O2SE@!#5/4E?O2O2SEA!~$2E=O1O2SEB!#9Y1!%z/&SEC!#9Y1xQ!v\%DO2SEE!u935Q!s?%FO2SEG!u:3!%MI%EHO2SEI!u:3H!u:&JO2SEK!u:6!,_Z$EL!u:3H!u:%M!#4?1E!%MU&SEN!#4B1EDQ!xD%OO2SE!#>&2E7Q!s?%QO2SE!#>'2E!#>'%ESO2SE!#>'2E!#>'%EUO2SE!#>'5E!ta&!#>'2E!#>'$E!#>'1QE!#]u&SE!#>+1QEOQ!z1%ZO2SE!#>,2E9Q!s?%\O2SE!#>,2E!#>,%E^O2SE_O3SE`Q!$_0'E`!$_0TE`!v#1!#>p%EaO2SEbO3SEc!v&4!sB$dO2SEeO3SEf!v01!#>y$Eg!v03Z!#9_8EZQE9!#9_8Eh!#8u2!#st8!uz&hO3QE!uk1!sh5y!sh=f0!sgA!#9_0z!sQ3!#9_4zQ37QDz!$\r+D!'n>+D!'n>>E!$II%Ei!#;<1!$\r1DzQE!$II0e?SEj!$\r-fN!#9g+Ej!#9g%g]!#stE2CO1SEk!#9o'El!#9o%m!tq$0!tq&n!#9o%El!#9o2m!#9o+n!#9o<!s}$!#9o%El!$\z$Ei!#9l+m!#9l~!#9l'Q37f!#A|,!#9o+xO3SE!'Fr%!#9l7x!#9l0!'G&%!#9i7x!#9i'!&8|%I!sL:!#9f%!+^?2MQEofyO2SE!'oB2QQEs!~x&!&8`2VQEt!~2&!&8a1!~+&u!#DY5Et!#DY4f!$gk8fyQEoO2SEv!t|5pQEvO2SEw!t}5w!t}&!%MF4E!%MF%E!%MF7E!%MF6E!%MF6Ev!#3w9vQEpO2SE!%MF4EqQEzO2SE!%MF4E!%MF%E!%MF4E!%MF%E!%MF7E!%MF6E!%MF6E!%MF9EzQEqO2SE!,N84ErQE~O2SF!&9l2QQF0!u#%F1!u#4F1!u#%F2O2SF3O3SF4Q!$_8'F4!$_8'!s=$O2SF5O!#9GH!sn%!uu/!t2%!&8g2]QF1!|@&F7!u{1~!u{:~QEr!#8u8F!+:Q21@fy!$\z$F!$:q8!ue'f0Q!uQ%QE!$'^0!sy4Eb!so@Q1@fz!$\z-!svC!$\z9!tg/3!tgIe!so=!#:o$!sg=!#:o/Ef!sQ3!#:o04iQEfQ37QEfQ4gQEg!#:W7m!#8d$F:!#<41!$\z1!t;2g02hl!$\z/E^O1QEgg02j;!$\z$kJ!uh0!$\z4!yh%SF;!w13!zL'Ed!$\z$F<!$\z1!sY-!$\zCy!#7D&F=Q!-8b'z!#9#,yO3SF>O2SF?!s`3!#8w-F@O2SFA!t'4!#8o$FBO2SFCO2SF!$$<%FE!$]CCE^O2O2QF<O3SFFeQFF!$]C5!~m$!$]C9F!,h/%!v&$!$]C'F1!$]C,F0!$]C&F6!$]C5Ee!$]C'!w4&!$]C$Ef!$]C'y!$Wp5E!$Z|8Eb!s=9!$Ze8E]!$[;7E[!s=9!&908E!'kl8EW!s=9V!s=9T!s=9R!tX9P!s=9!&908EM!s=9L!s=9K!s=9!'lp8EG!tX9E!s=9C!sk9B!s=9A!s=9@!s=9>!s=9<!s=6IQE:!s=6DQE8!s=6?QE6!t&94!$_4Q!s$1SF!#S>%Ee!$_B2E!&2'$!$_B%E^Q9NQE\!|y$!&<AA!#HL,F!-?-%FIQF!$Oq&FH!#HA1FI!#HA'F!$Oq=F!,4W';!sj$dO3SFJQF:!#HD'F!#:=8!s%yf{Q!#>X'!#68$KO!#H<,!#6$$!#mB/!#5u$MO!#Gi,F=O2SF!$Ls2F>fzO2SFOO2SF!$Lr2F!$Lr%FQO2SF!$Lr2F!$Lr%FSO2SF!$Lr5F!$Lr$F!$Lr2F!$Lr$F!&<?2!#{~'F!$Lq/F?O2SFX!u/3@!s?&YO2SFZ!u03Y!u0&[O2SF\!u03!'2`%F]O2SF^!u06]!tV%_!u03[!u0%`!#Eo1F!$zo&SF!&ia/FAO2SF!$cM2FB!s?&cO2SF!$cN2F!$cN%FeO2SF!$cN2F!$cN%FgO2SF!$cN5F!$cN$F!$cN2F!$cN$F!$cN1QF!&=l'F!$cO/!#<J$!#mb/FDO2SF!#mZ/FEO2SFn!ts3!,}Q%FoO2SFp!ts6o!t@%q!ts3E!ts%rO3SFs!#Gu?Fs!u=1!,}|&SFtO3SFu!#GB/FC!{e$!#GB7v!#Cu9F7QFI!#Cu=9tQF!tX%7!$_-+!s2$!$_-=FJ!#D,%w!#EJ1!$_-1F7QFJ!#D,/lYSFx!$_--mh!#W^+Fx!#W^%o7!#W^B!/@-,Fy!#60%z!ti$I!ti&{!#6;&y!#6;2z!#6;+{!#6;=y!#6;,y!#6;%|QFw!#6;+z!#6;~!#6;1Q37f!'/R,!#E^+zO3SF}O2SF~O!#Wb:z!#Ei/G0O2SG1O!#We:z!#Et&G2O2SG3O!#Wh:z!#GJ&G4O2SG5!#3#2}f{O2SG6O2SG!%Vn0QQG!+@4%G8O2SG!'oq0VQG!&aO%G:O2SG;!}15G:!|4$G!#kO0]QG8!}1$G=!#7;1!+iE&SG>!#W}1{Q!v\$G?O2SG!'Jh2G0Q!s?%AO2SG!'Ji2G!'Ji%GCO2SG!'Ji2G!%UW%GEO2SG!'Ji5G!'Ji$G!'Ji2G!&Lt$G!'Ji1QG!#7E'G!'Jj1QG?Q!xD%JO2SGK!u<32Q!s?%LO2SGM!u<3!'n'%GNO2SGO!u<3N!u<&PO2SGQ!u<6P!ta%R!u<3N!u<%S!u<3!'IH&SGT!u<3JQ!z1%UO2SG!%O'2G4Q!s?%!t]$!%O+2G!%O+%GYO2SG!%O+2G!%O+%G[O2SG!%O+5G!%O+$G!%O+2GYO1SG^O2SG_O3SG`Q!$aY'!s2$!$aYH!s]%!uy,!$r=$SGaO2SGbO3SGc!v#1UQG4!#878Gd!#RU1Fl!#447!tA%:UO3QFz!ti0!sh5t!sh=f0!sgA!#9b0u!sQ3!#9b4uQ37QFu!$_@+!s2$!#\u%u!#jJ=F!'l8%Ge!#9j0v!$KC1FuQF!#}V,g030FSGf!$_@,31U!#9j+Gf!#9j$32d!#9j02F!tD$z!tD&!%lx&2!$7>22!$7>+G!%lx=2!$7>,2!$7>$QGe!#9B'2F!#9B~!#9B4Q37f!&u/,!#9E+{O3SG!&Ul%!#9B7{!#9B0!$h`%!#9?7{!#9?'!$hk%I!sL:!#9<%!+5:4Ghf|O2SG!+594G!+59%G!+594G!+59%G!+597G!+596G!+595f!+VE8f|QGhO2SG!+574GiQGoO2SG!+574G!+57%G!+574G!'I@%G!+577G!+576G!+576G!+579GoQGiO2SG!+^#4GjQGsO2SG!+^$4G!'n@%G!+^$4G!$3_%Gv!u#8v!u#7!$3Y6Gs!u#:sQGjO2SGw!u#5kQGwO2SGx!u#5!-dY%Gy!u#5y!u#&z!u#8z!u#7y!u#7!$=1'G!|5$|Q!$`1'!s2$!#4t$G!'Lb$SG}O!#8f?!se%!ul,wQGk!#8B9!&9R2G!#ht8!t_'f0Q!tK%!so2Q!so5_!so@QG{!#i^%!soC!wh,aQG!#b~$!t#<f0!sw?g0343Q23QGdO2!tR$bQG_O2g0357SH0!t0+6!w3$c!#bO'|!#]R5G!#b88G!#b88G!%=`8G!%=`8G!%=`8GX!#_+7GV!s=9!#ay8G!&tY8G!%=w8G!&tY8GO!s=9M!tX9K!s=9!#ay8GH!s=9G!s=9!&tp8GD!s=9B!tX9@!s=9!#ay8G=!s=9<!s=9!,{}8G9!s=97!s=6IQG5!s=6DQG3!s=6?QG1!t&8F~!#b}_!s$%SH1!tv$!&xD3G!&xD+!|K%2L!|K'H1!|?%!sY4b!sY+Gg!#lt+O7Q9uQF!&sD$g0368SH2!#Wf$g037:SH3QFCg038SSH4QFAQFBQH4QF?QF@QH4fzQF>fu!u$&2O3!ta%Fs!ta+{!v<7r!vS9q!s=9!%Kt8Fn!s=9m!yv8F!%L38Fk!sk9!%LJ8F!%LJ8F!%LJ8Ff!s=9d!tX9b!s=9a!sk9`!s=9!#5h8F!%La8F!#5h8FZ!tX9!#5h8F!#pz8F!#pz8F!+^>8F!#6>8F!#6#8F!''C6IQF!#q96DQF!#q96?QF!#q98FK!}od!z,%!}73Fl!}7+F{!}70F:!s508iQ1IQEb!}F$9aSH5Q!$<t%O6QF9fv!#wJ%!#;y+yQFGQ39QE!~T4Eb!#3/-Ec!$+Y$5e!sY%2H!,s3%QEn!tQ1:QD!$Z2$g03:bSH6QDu!,<j&W!+jp2g03;d!+jd%!+jwF4yQ1iQ2i!+h}AQ1QQ1R!tT$f!s?%6i2?7!0%G%!s7$?SH7!#3y&D!%Xo+x!xF6D!%Xo8Ds!{;8Dq!s=9o!sk9!#488Dm!s=9l!s=9!#3y8Dh!tX9f!s=9d!sk9c!s=9!#B58D!#3y8D!#3b8D!#}^8D!#}^8D!#}^8D!#}^8D!#3b8D!#3b8D!#3K8D!#3K6IQD!#3K6DQD!#3K6?QD!#348DJ!#34]!sg$!%Z93D!%Z9+E1!}L07_QD!$Po$g03<BSH8!$oV&!{h&<!{h+w!tz7;!wX97!s=95!ug94!s=93!s=92!s=90!s=8C}!tX8C{!s=9y!sk9x!s=9w!s=9!~t9Ct!s=9r!tX9p!s=9!~t9C!~t9C!~t9C!#@-8C!#?o8C!%d|6IQC!$0~6DQC!~t7?QC!~]9C_!{Q\!xb$;!{O4;!{O+DG!{O11QB|QCPO2QH0!%4,&!{J%CQ!#E/'v!w:7!$0k8C!}t9C!$0=8CJ!s=9!#MY8C!#MB8C!$0T8CC!s=9!$0=8C!$0=8C?!s=9!#MY8C!#MB8C:!tX98!s=9!$0T8C!#3+8C!#3+8C!#3+8C!#MY8B~!s=6IQB|!s=6DQBz!s=6?QB!~m9Bv!{3ZSH9!y~%!{43CP!#BH-CQ!%%3$!ze$H9!u-%!sY3B|!sY+C\!{g4eQBb!{g&!%8k%!t$$B!$<I+u!wn6B!$<I8B!#>$8B!#Jd8B!#>$8B!#YN8B!#>$8BY!s=9!#=i8B!#=i8B!#JM8B!#>$8B!#JM8B!~s9BN!s=9!#328B!#328B!#328B!#328B!#328B!#3253IQB!$<`6DQB!#326?QB!~s9B=!{PXSH:!yN%!zs4!#Jp/Bf!#75'uQH:!z@%!sY4!$;W+Bs!#Vy2A!$Te$QH2!%ie$QH3QAUQH4QASQATQH4fsQARfn!tf$!#V_'A}!tG+t!ul6A!#3'69QA{!s=9z!s=9!#3B8Aw!yN8Av!s=9u!sk9!#?H8A!%}F8A!#X~8A!#Xg8A!%}]8A!#XP8A!#?H8A!#KU8A!#?_8A!#XP8A!#XP8A!#Kl6IQA!#4S6DQA!#4S6?QA!#4S8A^!{VV!x-%!zv3A!#HX+B!#TQ0AN!#T`5@sO2Q!#T[$@rO2O6QAMfo!&'D%t!&'D,AYQ39Q@s!%}'3s!|i/@t!#T['!sY$!#T[+A3!#T[2@<Q2OO2QH6Q@;Q2OQ!#Ru+@=!tH+q!vM6@!#>[8@9!yB8@!#JJ8@!#>D8@!#>D8@!#>D8@!#JJ8@!#JJ8?!#JJ8?!#JJ8?!#JJ8?!~?9?!#JJ8?!#JJ8?!~$9?!}i7IQ?!}i7DQ?!#JJ6?Q?!#J38?j!{JP!xV%!z+4<!z++@M!#Pv2?!-1H$QH8!&x|&!yd%?Y!yd+p!tg7!#aY8?T!s=9!#=E8?!#om8?!'eH8?!#p+8?!$S>8?!#p+8?I!s=9!#=E8?!#om8?E!s=9!#p+8?!$S>8?!#Ih6IQ?!#IQ6DQ?!}t7?Q?:!t&98!yMN!x=%!yK3?!,CK'Q?g!#F12>YQ>s!#F1$!';G%!yK%>t!#=B'o!w+6>!#_i8>!#_R8>!#S\8>!#S\8>!|O9>!#:{8>!#_R8>!#_R8>!#_R8>!#_R8>!#HP8>!#Ss8>!#:{8>!#HP6IQ>!#HP53DQ>!#_R6?Q>!#HP8>U!y4LSH;!x#%!y53>!#:`/>t!'-p$!xf$H;!ta%!sY4Y!yh,5!yh4BQ>?!yh&!'<,%!t$%C!#45'n!w`7!|j9>!#GH8>!#yY8>!#;`8>!|j9>!#S=8>6!s=9!#;`8>!#;`8>!#;`8>!#S=8=~!s=9!#G86IQ=!#Fy6DQ=!#;`6?Q=!#;I8=t!yQJSH!wO&!xt4?!yO0C!#37'nQH!xA&!sY4B!sY+>R!#Jt2=X!#Jt'=A!#Jt%=AQH4flQ=@fg!#Ji-=_!t<+m!uS7!#v:8=!#Rk8=!#vQ8=!$,;8=!#S&8=!#<58=!}o9=!#SA8=!#SA8=!#SA8=!#<z8=!#vh8=!#vh8=L!yL9!#S&8=I!yLH!v/%!xl3=!#:#+=q!xl0=<!#Hj5<\!#Hj'<[O2O6Q=;fh!xn%<]!#3S'kQ=EQ39Q<\!t>3<\!z_/<]!#Hj'!sY$!#Hj+<p!#Hj2;~!#Hj';}!#Hj0<0!tH+j!v?6;!~$9;!#Fb8;y!s=9!#FK8;!~$9;!#Qd8;!#Fb8;!#QM8;!#Fb6IQ;!#=P6DQ;!#=96?Q;!#=98;h!yKB!vW%!x,3;~!x,+<A!#Fk2;O!#Fk'!+u#%!we%;P!we+i!tY7O!w79!#E98;!#[X8;!$6?8;!#EP8;!#EP8;!#E98;B!wN9@!wN9>!wN9!#;M8;:!wN@!v>%!wL4O!wL+;e!#>&2:aQ:r!#>&$!,5-%!wL%:!$2i+h!vv6:!#qJ8:!#DU8:!#DU8:!#DU8:!#Xi8:!#XR8:!#q38:!#q38:!#q38:!#D>8:!#q3>SH=!v$%!w63:r!#4c-:s!,#2$!vg$H=!t<%!sY4a!wi,7!wi4DQ:@!wi&!,1l%!t$%E!|7+g!wR7!z]9:!#oC8:!#o+8:!#C+8:!$=H8:9!wR97!wR95!wR9!#Bm8:1!wR<SH>!uP%!vu4@!wP0E!{9+gQH>!vB%!sY4D!sY+:\!#@n2:V!#@n&fe!#@m$fef`!#@b%:Tfa!t7%9d!t7%5eff!u@69!#Kq89!#Kq89!zY99!#Kq89!#Am6IQ9!#Am6DQ9!#L06?Q9!$+\89W!wH:Q2L!#<w&9}!vR1;!#>T58U!#>T'8T!{3$9:!vY'8V!{:+dQ9PQ39Q8U!wj38U!xE/8V!#>T'!sY$!#>T+8o!#>T27v!#>T'7u!#>T07!$47+c!us67!#=P87!#\^87!#\^87!#\^87!#5^87!#\^4!tX%!v-37!#d`+8D!#<U27I!#<U'!-lv%!uf&J!uf+b!tK7I!uO9E!uO9C!uO9!#|N87?!uO2!t?%!uM4I!uM+7!#XD36cQ7^!#5k$!/%u$O6Q7\f\!uS%6k!}8+a!u<66!#@t6DQ6!#9A6?Q6!#x'86c!u<0SH?!{n-!tR%!w#'aQH?!sY%!uZ36c!uZ,!#Gh0!$WA%:Q1|f9O2O2f4O6Q6Y!sK<A!sK$<O6Q68!sK<!vq$fDO6Q5S!sK<Q!sK$LO6Q4l!sK04LQ4PQ4!/hw,\!%CH$H@!s6$?Q1<f0Q1I!$VM&SHA!%B%+H!+t5$<Q1IO2QH@fYO6Q4OQ5ef\!v~32LQ4!#L-52LQ4!#CA84!#C&84!#;K84!#WQ84!#WQ84<!tX9!#kt84!$':84!#V{84!#Vd84!#kF83!#v_83!#KK83!#ur83!#uD83!$O,83!#aG83!#CY83!#J^83g!tX9!$Mj83!#;983!#Ui83[!s=9!#:c83!#T783!-'983!$#e6DQ3!z'7?Q3!#5E83;!$-tY!s$1SHB!#:z,4LQ4SQ4c!|m&4}Q!}7-2y!}7,C!sH'RQHC!}7&4RO2Q!09{$Q4Q!}7%HB!/?++!t+$UQ4b!sb'J!t+/33!%HW+!sE&O2Q4TQ9O!sn&LQ4J!#5@24J!#5@'4LQ4XQ4a!t+'W!t+04!t+3WO2Q4V!tt,S!tt/[Q4`!sn'Z!sn05!sn3ZO2Q4Y!sn,U!sn/^Q4_!sn']!sn06!sn3]O2Q4\!sn,X!sn&g03=DSHD!0Gj%I!u~&!s7+G!#4m$!s7,E!~H$F!s7,C!s7$D!s7,@!s7$B!s7,=!s7$?!s7,:!s7$<!s7,7!#4I$!s7,5!#4C$!s7,3!sY$4!s7,1!s7$2!s7+!0Q\$40!s7,z!{-$|!s7,w!s7$y!s7,t!#3w$!s7,r!#3q$!s7,p!sY$q!s7,n!s7$o!s7,k!s7$m!s7,h!s7$j!s7,e!s7$g!s7,b!#3M$!s7,_!#3G$!s7,\!sY$^!s7,Z!s7$[!s7,U!s7$Y!s7,P!s7$T!s7,L!s7$O!s7,G!~{%!s7,B!~u%!s7,!~o&!s7'f!tU%;g03>K!s8$O2g03?SSH!xt$2[Q1vO3SHFO7QHEQ3?!s9'!s6&D!s62I!s6/F!s';EQ2L!t&,GO7Q!s'%!sW<!sIqO4!s$1i2@3Eb!|]%@i2A3H!s3&Af1f0O2n211100001012!%#i%!sF$;i2B2!sR&B!sR%i2C1xn20!sW-12C000i2D1epB212Di2E3E!0E|%Ei2F3H!s3&F!t>C!s+$<!sL'!t35!t-'G3E!0Fx%Gi2H3H!s3&H!t-H=!t-EI3Eb!sY%Ii2J3H!s3&J!vNEK2!sR&K!t4EL3Ha8!sS$Li2M2Ha!s2$Mi2N2Hc!s2$Ni2O3R1!0z>$Oi2P3R1!ua%Pi2Q3R1!t:%Qi2R1!sd%Ri2S1!sc%Si2T4regs!s4$To").
Qed.

  Lemma t8_h2 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x570)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x5f8)%Z)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8) /\ getr r 12 = Z_to_bv 64 (n - 8)
      /\ getr r 14 = Z_to_bv 64 (crc_byte (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6))) (BA (a + 7)))
      /\ getr r 13 = getr regs 13 /\ getr r 15 = getr regs 15
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 Hc Ha Ha8.
    destruct (rd1 (a + 4) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (a + 5) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (a + 6) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (a + 7) ltac:(lia)) as (b3 & Hb3 & Eb3).
    eexists. split.
    - lbu_pl F_1df04 D_1df04 Hb0 Eb0.
      lbu_pl F_1df08 D_1df08 Hb1 Eb1.
      lbu_pl F_1df0c D_1df0c Hb2 Eb2.
      lbu_pl F_1df10 D_1df10 Hb3 Eb3.
      stepz F_1df14 D_1df14. stepz F_1df18 D_1df18. stepz F_1df1c D_1df1c. stepz F_1df20 D_1df20.
      lwu_ctab F_1df24 D_1df24 (Z.land (Z.lxor (BA (a + 4)) c) 255).
      srli8 F_1df28 D_1df28 c.
      stepz F_1df2c D_1df2c. fold_crc.
      stepz F_1df30 D_1df30. stepz F_1df34 D_1df34. stepz F_1df38 D_1df38. stepz F_1df3c D_1df3c.
      lwu_ctab F_1df40 D_1df40 (Z.land (Z.lxor (BA (a + 5)) (crc_byte c (BA (a + 4)))) 255).
      srli8 F_1df44 D_1df44 (crc_byte c (BA (a + 4))).
      stepz F_1df48 D_1df48. fold_crc.
      stepz F_1df4c D_1df4c. stepz F_1df50 D_1df50. stepz F_1df54 D_1df54. stepz F_1df58 D_1df58.
      lwu_ctab F_1df5c D_1df5c (Z.land (Z.lxor (BA (a + 6)) (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5)))) 255).
      srli8 F_1df60 D_1df60 (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))).
      stepz F_1df64 D_1df64. fold_crc.
      stepz F_1df68 D_1df68. stepz F_1df6c D_1df6c. stepz F_1df70 D_1df70. stepz F_1df74 D_1df74.
      lwu_ctab F_1df78 D_1df78 (Z.land (Z.lxor (BA (a + 7)) (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6)))) 255).
      stepz F_1df7c D_1df7c.
      srli8 F_1df80 D_1df80 (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6))).
      stepz F_1df84 D_1df84.
      stepz F_1df88 D_1df88. fold_crc.
      apply mst_refl.
    - post.
  Qed.

  Lemma bl8 : forall a, bl BA a 8 = [BA a; BA (a + 1); BA (a + 2); BA (a + 3); BA (a + 4); BA (a + 5); BA (a + 6); BA (a + 7)].
  Proof.
    intros a. cbn [bl].
    repeat match goal with
           | |- (_ :: _) = (_ :: _) => apply (f_equal2 (@cons Z))
           | |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at _ _ _ = OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.FuzzMem.byte_at _ _ _ => f_equal; lia
           | |- @nil _ = @nil _ => reflexivity
           end.
  Qed.

  Lemma t8_iter : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x4f0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x5f8)%Z)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8) /\ getr r 12 = Z_to_bv 64 (n - 8)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a 8))
      /\ getr r 13 = getr regs 13 /\ getr r 15 = getr regs 15
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 Hc Ha Ha8.
    destruct (t8_h1 regs c a R10 R11 R14 Hc Ha Ha8) as (r1 & M1 & S10 & S11 & S14 & S12 & S13 & S15 & K1).
    rewrite R12 in S12.
    destruct (t8_h2 r1 _ a n S10 S11 S14 S12 ltac:(crc_rng) Ha Ha8) as (r2 & M2 & T10 & T11 & T12 & T14 & T13 & T15 & K2).
    exists r2. split; [eapply msteps_trans; [exact M1 | exact M2]|].
    rewrite T13, T15, S13, S15. repeat split; try assumption.
    - rewrite T14, bl8, crc_bytes8. reflexivity.
    - solve_kb.
  Qed.

  Lemma t8_loop : forall (q : nat) regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 15 = Z_to_bv 64 7 ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 ->
    (1 <= q)%nat -> 8 * Z.of_nat q <= n < 8 * Z.of_nat q + 8 ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x4f0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x5fc)%Z)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8 * Z.of_nat q)
      /\ getr r 12 = Z_to_bv 64 (n - 8 * Z.of_nat q)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (8 * q)))
      /\ getr r 13 = getr regs 13
      /\ lkeeps KB regs r.
  Proof.
    induction q as [|q IH]; intros regs c a n R10 R11 R14 R12 R15 Hc Ha Han Hq Hn; [lia|].
    destruct (t8_iter regs c a n R10 R11 R14 R12 Hc Ha ltac:(lia)) as (r1 & M1 & S10 & S11 & S12 & S14 & S13 & S15 & K1).
    rewrite R15 in S15.
    destruct (Nat.eq_dec q 0) as [-> | Hq'].
    - eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_1df8c D_1df8c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
        apply mst_refl.
      + gres. exact S10.
      + gres. rewrite S11. zbv.
      + gres. rewrite S12. zbv.
      + gres. rewrite S14. change (8 * 1)%nat with 8%nat. reflexivity.
      + gres. exact S13.
      + solve_kb.
    - destruct (IH r1 (crc_bytes c (bl BA a 8)) (a + 8) (n - 8) S10 S11 S14 S12 S15 ltac:(crc_rng) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia)) as (r2 & M2 & T10 & T11 & T12 & T14 & T13 & K2).
      exists r2. split; [|split; [|split; [|split; [|split; [|split]]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_1df8c D_1df8c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
        exact M2.
      + exact T10.
      + rewrite T11. zbv.
      + rewrite T12. zbv.
      + rewrite T14. replace (8 * S q)%nat with (8 + 8 * q)%nat by lia.
        rewrite bl_app, crc_bytes_app. change (Z.of_nat 8) with 8. reflexivity.
      + rewrite T13. exact S13.
      + solve_kb.
  Qed.

  Lemma tailB_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 (-1) ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 0 <= n ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x5fc)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x634)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat n)))
      /\ getr r 13 = Z_to_bv 64 M32
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 R13 Hc Ha Han Hn.
    destruct (Z.eq_dec n 0) as [-> | Hnz].
    - eexists. split; [|split; [|split]].
      + stepi F_1df90 D_1df90; znorm.
        replace (v_srli (Z_to_bv 64 (-1)) 32) with (Z_to_bv 64 M32) by (apply bv_eq; vm_compute; reflexivity).
        stepb_tk F_1df94 D_1df94 ltac:(rwR; rewrite zc_eq by lia; reflexivity).
        apply mst_refl.
      + gres. rewrite R14. change (Z.to_nat 0) with 0%nat. rewrite crc_bytes_nil. reflexivity.
      + gres. reflexivity.
      + solve_kb.
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((symaddr ((SymR2P.s_crc32_z + 0x608)%Z)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 (a + Z.of_nat (S (Z.to_nat (n - 1)))) /\ getr r 13 = Z_to_bv 64 M32
                         /\ lkeeps KB regs r)).
      { eexists. split.
        - stepi F_1df90 D_1df90; znorm.
          replace (v_srli (Z_to_bv 64 (-1)) 32) with (Z_to_bv 64 M32) by (apply bv_eq; vm_compute; reflexivity).
          stepb_ft F_1df94 D_1df94 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
          stepz F_1df98 D_1df98.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & S13 & K1).
      destruct (t1_loop (Z.to_nat (n - 1)) r1 c a S10 S11 S14 S12 Hc Ha ltac:(lia)) as (r2 & M2 & T14 & T13 & K2).
      exists r2. split; [exact M2|]. split; [|split].
      + rewrite T14. replace (S (Z.to_nat (n - 1))) with (Z.to_nat n) by lia. reflexivity.
      + rewrite T13. exact S13.
      + solve_kb.
  Qed.

  Lemma tail_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 0 <= n ->
    exists r, msteps RSEGS (mkst regs ((symaddr ((SymR2P.s_crc32_z + 0x4e0)%Z)) : word) m rom) (mkst r ((symaddr ((SymR2P.s_crc32_z + 0x634)%Z)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat n)))
      /\ getr r 13 = Z_to_bv 64 M32
      /\ lkeeps KB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 Hc Ha Han Hn.
    destruct (Z.lt_ge_cases n 8) as [Hs | Hb].
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((symaddr ((SymR2P.s_crc32_z + 0x5fc)%Z)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 n /\ getr r 13 = Z_to_bv 64 (-1) /\ lkeeps KB regs r)).
      { eexists. split.
        - stepz F_1de74 D_1de74. stepz F_1de78 D_1de78.
          stepb_tk F_1de7c D_1de7c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & S13 & K1).
      destruct (tailB_run r1 c a n S10 S11 S14 S12 S13 Hc Ha Han Hn) as (r2 & M2 & T14 & T13 & K2).
      exists r2. split; [exact M2|]. split; [exact T14|]. split; [exact T13 | solve_kb].
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((symaddr ((SymR2P.s_crc32_z + 0x4f0)%Z)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 n /\ getr r 15 = Z_to_bv 64 7 /\ getr r 13 = Z_to_bv 64 (-1)
                         /\ lkeeps KB regs r)).
      { eexists. split.
        - stepz F_1de74 D_1de74. stepz F_1de78 D_1de78.
          stepb_ft F_1de7c D_1de7c ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          stepz F_1de80 D_1de80.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & S15 & S13 & K1).
      set (q := Z.to_nat (n / 8)).
      assert (Hq : 8 * Z.of_nat q <= n < 8 * Z.of_nat q + 8).
      { subst q. rewrite Z2Nat.id by (apply Z.div_pos; lia).
        pose proof (Z.div_mod n 8 ltac:(lia)). pose proof (Z.mod_pos_bound n 8 ltac:(lia)). lia. }
      destruct (t8_loop q r1 c a n S10 S11 S14 S12 S15 Hc Ha Han ltac:(subst q; pose proof (Z.div_le_lower_bound n 8 1 ltac:(lia) ltac:(lia)); lia) Hq)
        as (r2 & M2 & T10 & T11 & T12 & T14 & T13 & K2).
      rewrite S13 in T13.
      destruct (tailB_run r2 _ (a + 8 * Z.of_nat q) (n - 8 * Z.of_nat q) T10 T11 T14 T12 T13 ltac:(crc_rng) ltac:(lia) ltac:(lia) ltac:(lia))
        as (r3 & M3 & U14 & U13 & K3).
      exists r3. split; [eapply msteps_trans; [exact M2 | exact M3]|]. split; [|split; [exact U13 | solve_kb]].
      rewrite U14. replace (Z.to_nat n) with (8 * q + Z.to_nat (n - 8 * Z.of_nat q))%nat by lia.
      rewrite bl_app, crc_bytes_app. replace (Z.of_nat (8 * q)) with (8 * Z.of_nat q) by lia. reflexivity.
  Qed.
End CRC.
End FXG.
