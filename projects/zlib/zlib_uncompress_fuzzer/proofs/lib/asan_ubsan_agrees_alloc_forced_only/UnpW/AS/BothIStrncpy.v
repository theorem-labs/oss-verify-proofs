(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import SumsLib Sums2Both_code. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.AS Require Import BothIMemset.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_BothIStrncpy () := KReplay.lz_vm "#%2?C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS7SumsLib7code_atK47Corelib7Numbers7BinNums1Z01C:!tVx4UnpW2AS<BothIStrncpy>is!s/%_wordsI!tg+4Init5Logic3and00!sA82eq!s@49Datatypes6option00I45stdpp9bitvector;definitions2bv00!v1>N02!sD=8positive!sKI3C4ELinuxProcessSemantics?!s<2>Riscv!sE+:fetch!vC$!y=}5Hoare3at_K!vqC1!tT}>Sums2Both_code7W_701dcC56Stdlib6ZArith6BinInt1Z3add!{7@2!tz~!tz7e0!t?~!t?84!t?~!t?88!t?~!t?8c!t?~!t?7f!x2~!x28f!x2~!x28f!x2~!x28f!x2~!x2720!x2~!x2720!x2~!x2720!x2~!x2720!x2~!x281!x2~!x281!x2~!x281!x2~!x281!x2~!x282!x2~!x282!x2~!x282!x2~!x282!x2~!x283!x2~!x283!x2~!x283!x2~!x283!x2~!x284!x2~!x284!x2~!x2848!#P474True!#P6=3nat00!#NX:5Riscv7Prelude5bvmap!#OQF1I!#K[>!wR~!#O,$6ret_ok!t5}8PropExec4getrK!#SiC1K!wb=1!#OD;2le!sB>t!sB<6of_na!sF=3sub!#VQ9x00I!vT|6CatSim6msteps!xu~!wf-mkst!#Zs~!#Zs3asanreflect_fxC;!tI~!tI28ISTRNCPY2MZ!|p~!|p$:regs!sM%C4!y}&5Lists4List2In!w;~!w;4=!#_0'clob!ym~!ym'9u64_rangeC!~Z@;bv_unsigned!}E=powC!#7F:7nat_indK!#7g?!#3f82ex!#]C~!v++6regupd!tR83and01K!#3Z~!#3Z-!#^-}!#go&5msetk!t6~!t6&4memk!|T~!|T47sealed8!{9A7Z_to_bv!yn~!yn+v_addi!w1~Cat!t7$wbytes!|r<4list!#i[-!sF8!};;q!s@4!#gz4!zv~7MmapSim:step_sb_at!xPA4BvWf!#D_;4bool!#mJ-!sF8!#hF~!#hF1D!#Sn%!wC78eq_ind_r!uhA9bv_!#7K%3!sN%7tactics<f_equal_help!#;0'9micromega;ZifyClasses7rew_iff!sMB5mkrel!t}9iff_refl!siEapp!#9G;>pow_pos_nonneg!sN<:pow!sJ&I!t?5:ZM!tJ,!s_$!x5$!#Jj=!{m%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!slF2!tbD3Op2!#4@=!uq%1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!#@R=!#3:$1!sxA=!sx0C!y]<4fin!#xw~Hoare7at!#::~2AS7SeqExec9getr_zero!#?Y~!#?Y%wr_s!}u@1!yuI3!#Lf~!#Lf;6at8_nw!tJ~!tJ>MK8_ok!#Hu@2!#55E8!#8JA;!#9\%_rev!sQB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!xhI5!#\9H6bv_eq!#Ni~!#Ni'step!}b%!$,UX8is_ecall!#@a~!#@a64!v<~!v<';!v<$bne_ft!uV~!uV88!uV~!uV'4c_eq!#T$<eqb!#_+<eqb_eqK!#:3?!#AP/!#<jD5Psatz06!sOK4!#>/=3Pol!#=^-!#e?53!t6K2!u\N1!#8o?!#@TE!{>~7StepTac6u_Z2bv!#6mE5!sJF!uJF7!{2~!{2':getr_other!#j}=N00!#L[@5bv_eq!#KF76!#ME$!#gB75Fals!#m`/!#lm<!#NK89!sh$_ind!sE83not!#8^~!#8^&!vd$same!#4,~!#4,&btgt!#7m~!#7m/jal_x0!#7m~!#7m6c!#G&~!#G&$6v_jalr!t7~!t7&<!vf'r!vg~!vg:48!#dT~!#dT/1!#Ji~!#Ji$=msetk_extend!t>~!#NM$>!#nM+_!#hX:2or!#z6-!s@2!#z2~!tq$?!tq-ref!#D|}<RefMemcpyLib:runs_trans!#@x24Znat5Nat2Z8inj_succ!sJ>9i!#\?'!#5#~!#5#-bne_tk!#C$;7eqb_n!#C%7!#=Y27!xM~!xM$@!xM-!w4%!#l$~!#l$1D!#uU&!#l0$_bytes!wl~!wl2eq!#J\~!#J\71dc!t?~!t?7e!$$=~!$$=&8!#oX$_0!#4p;2!#X+~!#X+;5copy!#Nn~!#Nn'v_or!|I~W2AS;!uY$Memset7align15!#?A~!#?A$;!#W-&_a!|:~!|:8e!#VH~!#VH&5!zy$!#??~!#??$!|1%!vc~!}E/!wz$lbu!ww~!ww8!|y~!|y+3rdn!wu~!#|I%>rdn_!#|M$_out!#bjA8or_morph!#=iE6!#Ax~!#Ax,4at_u!#<;~!#<;3!$,4~!z-9!#<;~!#<;5!$[4~!$+m/subw!t8~!t8'!#h2$!t;~!vf<!#3/~!#3/&7!uT$or!uR~!uR8!#VW~!#VW%!#UF$andi!#=+~!#=+7!$`,~!{j0andi!#`|;sym!#ad@C!$7U%_!$?p-!#B~~!#B~09u_!#C$&!#Mf~!#Mf1<!tB&_4087!ud~!ud3=!tF'!$DI$!zN~!zN74!t?~!t?88!t?~!t?8!#3X}!#['4mono!#Nk~!#Nk;9fill_loo!$80<6to!$U8@max!#~R>@!$Ux$_!sm%!#va>8max_spec!v%~!v%=8MZ_final".
(* [comment removed for export] *)
Unset Lia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.   (* [comment removed for export] *)
Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Definition istrncpy_words : list (bv 32) :=
  [W_701dc; W_701e0; W_701e4; W_701e8; W_701ec; W_701f0; W_701f4; W_701f8;
   W_701fc; W_70200; W_70204; W_70208; W_7020c; W_70210; W_70214; W_70218;
   W_7021c; W_70220; W_70224; W_70228; W_7022c; W_70230; W_70234; W_70238;
   W_7023c; W_70240; W_70244; W_70248].

(* [comment removed for export] *)
Definition istrncpy_clob : list reg := [11; 12; 13; 14; 15].

(* [comment removed for export] *)
Definition sealed8 : list byte :=
  [Z_to_bv 8 0x3c; Z_to_bv 8 0x73; Z_to_bv 8 0x65; Z_to_bv 8 0x61; Z_to_bv 8 0x6c; Z_to_bv 8 0x65; Z_to_bv 8 0x64; Z_to_bv 8 0x3e].
Definition strncpy_sealed_bytes : list byte := sealed8 ++ zeros 4087.

Lemma length_strncpy_sealed_bytes : length strncpy_sealed_bytes = 4095%nat.
Proof. unfold strncpy_sealed_bytes. rewrite length_app, length_zeros. reflexivity. Qed.

Lemma sealed8_nz : forall j, (0 <= j < 8)%Z -> bv_unsigned (b_ sealed8 j) <> 0%Z.
Proof.
  intros j Hj.
  assert (E : (j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7)%Z) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst j; cbv; discriminate.
Qed.

(* [comment removed for export] *)
Lemma align15_4087 : forall d : word, align15 4087 d <> 0%Z.
Proof.
  intros d H. unfold align15 in H. rewrite Z.land_lor_distr_l in H.
  apply Z.lor_eq_0_iff in H as [H _]. cbv in H. discriminate.
Qed.

Section ISTRNCPY.
  Variable segs : list Segment.
  Variable base : word.
  Variable mem0 : word -> option byte.
  Variables dst src : word.
  Variable rom : word -> option byte.
  Hypothesis HCODE : code_at segs base 0 istrncpy_words.
  (* [comment removed for export] *)
  Hypothesis Hsrc : rdn segs mem0 src 8%nat = Some sealed8.
  Hypothesis Hnul : rdn segs mem0 (at_ src 8) 1%nat = Some [Z_to_bv 8 0].
  Hypothesis Hsnw : (bv_unsigned src + 9 < 2 ^ 64)%Z.
  (* [comment removed for export] *)
  Hypothesis Hok : store_ok segs mem0 dst 4095%nat = true.
  Hypothesis Hnw : (bv_unsigned dst + 4095 < 2 ^ 64)%Z.
  Hypothesis Hdisj : (bv_unsigned dst + 4095 <= bv_unsigned src \/ bv_unsigned src + 9 <= bv_unsigned dst)%Z.

  #[local] Abbreviation CL := (fun r => In r istrncpy_clob).

  (* [comment removed for export] *)
  Ltac condv :=
    rwH; rewrite ?at_addi; unfold at_, v_addi, v_add, c_eq, c_ltu, bv_eqb, bv_ltu; imm_norm; unorm;
    first [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.ltb_lt | apply Z.ltb_ge]; unorm; lia.

  (* [comment removed for export] *)
  Lemma HMC : cpyH segs mem0 dst src 8 sealed8.
  Proof.
    pose proof (u64_range dst). pose proof (u64_range src).
    apply CPYH.
    - lia.
    - reflexivity.
    - exact Hsrc.
    - cbn [length]. eapply (store_ok_sub segs mem0 dst dst 4095%nat 8%nat); [lia | exact Hok | lia | cbn; lia].
    - lia.
    - lia.
    - lia.
  Qed.

  #[local] Abbreviation MK := (memk mem0 dst sealed8).
  (* [comment removed for export] *)
  Definition MZ (k : Z) : word -> option byte := msetk (MK 8) (at_ dst 8) (Z_to_bv 8 0) k.

  Lemma MZ_0 : MZ 0 = MK 8.
  Proof. reflexivity. Qed.

  Lemma MZ_final : MZ 4087 = wbytes mem0 dst strncpy_sealed_bytes.
  Proof.
    unfold MZ, msetk, strncpy_sealed_bytes, zeros. rewrite (memk_n _ _ _ _ _ _ HMC).
    rewrite wbytes_app. reflexivity.
  Qed.

  Lemma MK8_ok : store_ok segs (MK 8) (at_ dst 8) (Z.to_nat 4087) = true.
  Proof.
    unfold memk. pose proof (u64_range dst).
    apply (store_ok_at segs mem0 dst 4095%nat); [lia | exact Hok | lia | cbn; lia].
  Qed.

  Lemma at8_nw : (bv_unsigned (at_ dst 8) + 4087 < 2 ^ 64)%Z.
  Proof. pose proof (u64_range dst). rewrite at_u by lia. lia. Qed.

  Ltac get_code :=
    let HC := fresh "HC" in
    pose proof HCODE as HC; cbn [code_at istrncpy_words Z.add Pos.add Pos.succ] in HC;
    destruct HC as (C0 & C4 & C8 & C12 & C16 & C20 & C24 & C28 & C32 & C36 & C40 & C44 & C48 & C52 & C56 & C60
                    & C64 & C68 & C72 & C76 & C80 & C84 & C88 & C92 & C96 & C100 & C104 & C108 & _).

  (* [comment removed for export] *)
  Ltac mlbu F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lbu _ _ _ _ _ _ HMC) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; first [reflexivity | f_equal; lia] | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vn.
  Ltac mk_at kk := match goal with |- msteps _ (mkst _ _ (memk _ _ _ ?a) _) _ =>
                     first [constr_eq a kk | replace (memk mem0 dst sealed8 a) with (memk mem0 dst sealed8 kk) by (f_equal; lia)] end.
  Ltac msb F D kk :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sb _ _ _ _ _ _ HMC) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; first [reflexivity | f_equal; lia] | imm_norm; lia
        | gres; rwH; reflexivity | apply sb_val_b | lia | lia]
      | step_simpl]; vn.

  (* [comment removed for export] *)
  Ltac mz_at kk := match goal with |- msteps _ (mkst _ _ (MZ ?a) _) _ =>
                     first [constr_eq a kk | replace (MZ a) with (MZ kk) by (f_equal; lia)] end.
  Ltac mzsb F D kk :=
    mz_at kk; unfold MZ;
    chain_step; [reflexivity
      | eapply MmapSim.step_sb_at with (a := at_ (at_ dst 8) kk) (v := Z_to_bv 64 0) (b := Z_to_bv 8 0);
        [exact F | reflexivity | exact D
        | gres; rwH; imm_norm; rewrite ?at_addi, ?at_at; first [reflexivity | f_equal; lia]
        | gres; rwH; reflexivity | reflexivity
        | apply (wr_s segs (MK 8) (at_ dst 8) 4087 (Z_to_bv 8 0) ltac:(lia) at8_nw MK8_ok); cbn; lia ]
      | step_simpl];
    rewrite (msetk_extend1 (MK 8) (at_ dst 8) (Z_to_bv 8 0) kk) by lia; fold (MZ (kk + 1)); vn.

  (* [comment removed for export] *)
  Lemma fill_loop : forall (i : nat) regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ dst (8 + k) -> getr regs 12 = at_ dst 4095 ->
    (0 <= k)%Z -> (8 + k < 4095)%Z -> (Z.of_nat i = 4095 - 8 - k - 1)%Z ->
    exists regs',
      msteps segs (mkst regs (at_ base 68) (MZ k) rom) (mkst regs' ret (MZ 4087) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_BothIStrncpy ()) [] "#&+sp%1p%2p%3p%4p%5p%6p%7p'2p'3p,5HCODEg0000p,4segsp,4baseg001ZS10g0028O4g0043S11g004NS12g004hS13g005JS14g005mS15g006KS16Q!s%-g0070S17O1O1S18O1S19!s2%:!s,%;O1S1<g007US1=!tV&g008WS1>!t^&Q10O2O2g00:;S1?Q1;g00:]O2O3S1@Q11Q12Q1<Q!sf+Q!sa+g00<NS1AQ!uD$<kS1BQ!tU%CO2S1DO2O2Q!sy'=I!sy%E!sy@Q1AQ1DQ!sg%F!sg0?:!sg%G!sgEF!sg&H!sg0@k!sg%I!sgEH!sg&J!sg0B\!sg%K!sgEJ!sg&L!sg0DM!sg%M!sgEL!sg&N!sg0F>!sg%O!sgEN!sg&P!sg0Go!sg%Q!sgEP!sg&R!sg0I`!sg%S!sgER!sg&T!sg0KQ!sg%U!sgET!sg&V!sg0MB!sg%W!sgEV!sg&X!sg0O3!sg%Y!sgEX!sg&Z!sg0Pd!sg%[!sgEZ!sg&\!sg0RU!sg%]!sgE\!sg&^!sg0TF!sg%_!sgE^!sg&`!sg0V7!sg%a!sgE`!sg&b!sg0Wh!sg%c!sgEb!sg&d!sg0YYS1e!sj%f!sjEd!sj&gO2S1h!sm-[JS1i!sm%j!smEg!sm&kO2S1l!sm-];S1m!sm%n!smEk!sm&oO2S1p!sm-^lS1q!sm%r!smEo!sm&s!v70`!#6z%t!sgEs!sg&u!sg0bN!sg%v!sgEu!sg&w!sg0d?!sg%x!sgEw!sg&y!sg0f0!sg%z!sgEy!sg&{!sg0ga!sg%|!sgE{!sg&}!sg0iR!sg%~!sgE}!sg$!sd0kCS2!u9%21g00m4S22O2S23O2S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2Mg00mPS2Ng00moQ15g00n[S2OQ16Q!#>H%2PO1S2QQ14Q15!s>$:O1S2RO1S2SO1S2TO2S2UQ2Tg00o@S2Vg00o^S2Wf1O!vL$2Tg011ES2Xf3g012mS2YQ2QQ1B!t2$g013PS2ZO3S2[O2S2\f!vJ$]!sb%Q2Xf4Q!sX+2OQ2P!tg%^Q!s[%_O2S2`!wN$3dst!wM$BQ19O1S2af!w1$b!wE%c!sy,5!sy,!#A7$2O!uh+dO1S2eO1S2f!t1&gO2!t--!tT%!s%@!sq'hO1S2iO1!s$%S2j!s,%k!s6'lO2S2mO3S2ng013lS2oQ10f!y+$pg014HS2qQ1AQ2af!y<$rQ!sZ%s!uA$Vg014dS2tf9!vg$5DS2uQ!s%&lQ2aO2S2vf6O2!w4'O2S2wO3g015aS2xQ2UQ2UQ11g016;S2y!{<&g017eS2zg019MS2{f:!{N/!vR/9!uS,|O2S2}g01;HS2~f8O1p,3romO5S30Q2zQ2{f0f9Q2~!vb016Q!v6%!sn&3!s'$2!sb,3!t~$=@S34Q14Q2QO1S35g01>kS36Q35f0g01?BO3i201rpB0120S37f:f0O3S38O2i215regs'!sC$1S39O2pB1000!s+Gi221kpB1122i233ret!s3$3i244regs!s4$4S3:i251i!s4$5S3;f0Q1@Q2!#B~$EQ2LQ!s:%!s1$11Q1GQ2K!s:&!s1$11Q1IQ2J!s:&!s1$11Q1KQ2I!s:&!s1$11Q1MQ2H!s:&!s1$11Q1OQ2G!s:&!s1$11Q1QQ2F!s:&!s1$11Q1SQ2E!s:&!s1$11Q1UQ2D!s:&!s1$11Q1WQ2C!s:&!s1$11Q1YQ2B!s:&!s1$11Q1[Q2A!s:&!s1$11Q1]Q2@!s:&!s1$11Q1_Q2?!s:&!s1$11Q1aQ2>!s:&!s1$11Q1cQ2=!s:&!s1$11Q1fQ2<!s:&!s1$11Q1jQ2;!s:&!s1$11Q1nQ2:!s:&!s1$11Q1rQ29!s:&!s1$11Q1tQ28!s:&!s1$11Q1vQ27!s:&!s1$11Q1xQ26!s:&!s1$11Q1zQ25!s:&!s1$11Q1|Q24!s:&!s1$11Q1~Q23!s:&!s1$11Q21Q22!s:%!s1$g01A<!#3_$O1!sG$oQ10g01BiS3<Q2S!sB&2S3=O2Q2qQ3=g01CS!}<'!#3o$3>!|a$RO1S3?O2S3@O2S3AO2Q2Ng01D0Q2NQ3:!{d$5!~S$TQ2VQ!#7K%2]Q2cQ2nQ2pQ!#3`&Q2tg01DQS3BO1Q!#3:%E0S3CQ2UQ39g01EJS3Df9Q2_!#6{0AQ2af7O2S3E!#3},3FO2S3GO3S3Hg01G4S3IQ!#3w'!~}&9Q2}Q2~f7!#3B-J!sC%Q3Hf8Q!~w,O3S3KQ34Q37f9Q3HO3S3Lg01GOS3M!s}5g01I9S3Ng01Jap,4mem0!u'%g01LHQ2aO4S3O!uA,2aO2S3Pg01N<S3QQ15!#9K$3RQ10O2S3Sf7O4S3T!tx,U!t>'g01NbS3VQ2!#>O$S3Wg01PLQ3TQ1>Q3P!v>%Xg01R5S3YQ14Q3!x+$ZQ3Sg01RUS3[Q3ZO1O3O3S3\!t3,]!v,0NQ3OQ3PQ3SQ31O4S3^!sP,_g01S5S3`Q13Q2TO1g01SOS3a!s3$O2S3bg01T1S3cQ2{!vQ&!wJ%!uL'Q1e!#;p%2^Q2Zg01U^S3d!s7%O2dO3S3!sH'10Q2ZQ!sC%10!sC&fQ2YQ15Q2eO1S3g!sK,!s2$!sK&hQ3XQ3QQ2S!vy&iQ3SfeQ3`g01VAS3jg01VaS3kO2S3lg01WAS3mg01Y2S3nQ2T!w},3EO2S3o!s:$2Q2TQ3Vf0g01YPS3pQ3gQ2YQ!tV'O3!#C0$!wX$8O2S3qO3i261b!|8$6S3rQ!t,21AQ3E!tt&sO2S3t!t8+f0Q3qO3!sa'u!sa&!tZ/!|65!tD$v!#Y-%f0!se,wg01Z8S3x!}C$!sa,O1!s1/3sQ3EQ3`!sK%!#:M$!sF-O2S3yg01ZUS3z!~7+Q!~2%!#>e$vf7!#>]/3{O3S3|!sS&10Q!s7%}g01[<S3~!si$V!sE%O1Q2Vf0i271x!u-$7!s>-!#@,$[aS40!s<%f1f0O3S41O1i281y!sX$8!s^%S42!tg,Vf0!st'0O1S43g01\?S44Q2N!tM&!u>%2t!sS/!s1/N!v2'tf0O1O2!t4'5Q3B!uK$!sD$!w<$<S46Q3{!s%$!s<$3{O2S4!uA&!s@%O3eS48O<f0O4S49Q!v,$\dQ3>Q3?O2S4:Q2q!s~$>O2!#7j$!s?$!s<'@!#?U0S4;!sK'>O2S4<!#8X$]L!sw%f1!xu$000i292Ha!u3$9S4=Q!sP$!sa'!s{/!sF$>!t~$[g01^0S4?!~N$^\S4@Q!s3&_<S4A!wP$O2S4Bg01_ZS4C!wx$g01`8S4Dg01`\S4E!s;'aGS4Fg01afS4GQ4Gg01bFS4Hg01bfS4I!xU%cQS4JQ2VQ!s+$g01d4S4K!wH$aO2S4Lg01dWS4M!w=$7O2S4NO3S4OQ!sL%!|_$4PO3g01e:S4QQ4OO4g01eaS4RO7g01fAQ!td&Q4HO2S4Sg01fcS4Tf0f2Q3`Q3jg01gUS4UO2S4!zb$!s9$h5f0f2O2Q4UO3dg01ha!tB%f1O3S4WO4S4Xi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!wb$=S4Y!{{+!~:,!uJ$Z!uR$Q4ZO3!wn$=S4[f0f;O1i2>7__arith!sz$>i2?8__sat109!s8$?i2@!s8&10!s8$@i2A3Hi!s3%AO8Q3V!#9D&4\g01i@S4]!#:_'f7O3S4^O6!sM$o!w+&_Q!sI+!#4y$3S4`O6Q2Xf9Q2_O2S4af4O6!#4n&i!#58/i!#4Q&!|<$TQ3iO2!sa&!#8T+O3S4bO2g01jhf9O1O6S4c!wi$ZQ3SO2S4dg01lTS4e!#=@&!#:e%1Q3SQ3zQ3|Q3}Q!#3u7!#3p1!#3@,10Q!~&+47!}e%Q3}Q4:Q4;Q4=Q4>Q3[!{t$Q!{|,n;S4f!sr&!{r%Q4D!z&,FQ!{^$Q4HQ!{T$Q4Pg01nYS4g!z{&3!|]$hO4Q4RO7Q4SQ!zR&4VQ4WO4!yi%!y]%!yT%!}y'1O2f!x:%>!x_%!xS%S4i!xO%g01o@S4jg021<S4kf7f7g0238S4l!ui%49!uW3!~b$!uZ0Q4B!uP'g023WS4m!uU9!ulAQ4gQ4N!u\&S4nQ3aQ4GO1Q4nO8!ul$X!u`5!|-'o!x7$oQ10!{}%p!s3&!vY$q!#4v,=S4rf0f;f6O2!v85!v5%S4s!se&!{_$teg024;S4u!s<$Af7Q2tQ!v@&O1S4vO2S4w!wn&x!sK+!#;;+4y!sC&z!z1,2o!#9H/!u7%VQ40Q2of1f0O2O1!#:a-Q4wQ4yg02!yc$!s%31A!#:I:!{8-A!sS&3`Q2Vg025L!s7%g025!u&$!tE%4O2i2B1m!s]$Bi2C1n!s1$Cf7f7!sc%f7O2Q4v!uY'Q!#<&M45!vY'!sd+!#;t%!vM'O<OB!}`$!s@'3!s;$S4{!zMSQ!zHXOg026SS4|!}6&2lO2S4}!zX+~!zX,!sn@!#:O$N!#9y&!x|+50O3S51!{V$!~4'!{HD5!#B;$qQ4Z!t_$!y|&1!s~/3!vH$!{S054!{S$5!{S=O4Q4xeO=OD!#Eb&3Q3ZO1!#?1%55!#I{/4yO4S56Q55!#Ms3:Q3Wf0!#J='57!#Jg&Df:!#O'23v!u-/8O2S59O3S5:f9Q!#K%,5;O3i2D1o!u{$D!#GS,!#dA'2|!#dA%S5<Q2T!td5f0Q2~Q1Af8!tA/=O1S5>!t7,?Q5;!#9p+!#OF3!#]45!#]7%8O1S5@!#\N'2Q2~Q4yO1S5A!t+,B!v%'jQ2Ug027:Q2QQ3eQ3fO3f9Q3Df9!s5$V!#;1$3eO2Q!#Jm/!|8&!#LJ+!uA'dO3S5!#g:$3n010!s#$20001Q3VQ1h!#P-$5DQ!t^/EQ3_Q3bg027gS5F!#N\/1h!sQ+Q1i!td$eQ5Cfa!#A9&29TS5GQ1i!vh%Hg02:TS5IO=!#KX/!wO2!xu+3Vf0!uR:!#MF$O3Q5DQ!wc/J!wc0!t2%G!t2>f0!sj5K!sj51l!sj75:f0!s`0L!s`-S5M!y43Q3HQ1l!v}0N!s@,3VQ1l!wJ&O!sK0P!wJ+<E!wG,!st2Q1mQ!#R_'2f!#R_+2f!xi&Q!#R_&OQ2dO1S5RO1S5S!zf1k!#d+'5T!sj&5SQ5T!sj&Uf]Q3lg02>4S5V!w$0!#Fb%2?eS5Wf0Q2XQ5:Q2g!}$%XQ4U!vs2!#C1$gO2S5Y!sg+Q5WQ59f0O2S5Z!sZ-S5[!s]'mQ!s2&V!~~$=Q3FO2S5\!s7$!tS&AMS5]f0Q3<Q2S!#U#&!sS$2lO2S5^!td%_O2S5`!t5$i2E1z!t:$E!t'&5^!sx+Q5]!se&!#40$!#Gx$5b!to,E!#:n%11!sX+!#;j$S5c!sL$!#Q0%2f1O3S5d!#S#%4!sU-2f!|4$e!s{&!#6R$fQ5d!sI,3f!u,$g!sI-g02Aj!t9%f0n20!~7'12!s-%!#<;$B!#=,$!ts&5fpB1!s;$112Cf0Q5aQ5^Q!#TG<8!#TG/5h!uE'Q10Q5hO3S5i!#GHR43Q46Q5hQ5h!#=R%5hO2!s}&!s=$O3eS5jO<f1O4Q5i!#=b22VQ3YQ4?g02BJS5kg02C6S5l!#@4$C_S5m!s1%DH!s-&iS5n!u:+og02EGS5pQ2VQ4l!#C',5qO2S5rO3S5sQ!sF%3BO2S5tO3g02F0S5uO2!#?2&O3S5v!#I:+2F\S5w!sz$A!x^$O2S5xf1Q!#IO%O4S5y!#?[`PQ4Qg02G:S5z!vK$!s+-4}Q4LO3S5{Q!#R@%6!uh+|O3Q!#?7$!#@/'5!#@/,!tYW!#@F$LQ5|O3S60Q4|Q!#A4'!#A1R!s/$60!tq$O3S61Q4Q!sE-}O3S62!u/'63O8!#A?Bi2F4__x!#Yh$FQ!z[-Q10!{B,1!{B064O3S65Q2qQ2b!#Au$!#SR&f2!#SW+3!s[/O2S66!sG%2lO2S67O3S68!#qu112=!s+$Ff0f<Q3=f3f6!#NP%!#BJ63i2G1H!s3$GQ5_g02G]S69Q5^!#FY4p-0Q!#F\Vg02IFS6:!wf9ng02IjS6;!sE7f3O6!xRLPQ4gQ!x'+!w~EH4__p!#LA$HS6<!uU&11Q4p!wu$!#Qj$1Af1!w7&=!#FJ0!s+$HS6>f0Q3AQ3=f?O3!w0;!#JH~!#JH'62Q4|g02JN!v/$!#T[$>O2Q2SO3S6?!{>+@!vq+6@!vGC!{9$qQ1Af0!zh%3@!#`w$6=!s1$S6A!v4/f0Q3=p,3Hnw!#IZ6S6B!z9'O6!#<#/5\!{J%CQ69Q5\!z><!#78&Q5kQ5lQ2VQ5s!s/'!#6e&3B!|u%DQ5tO3S6EO3Q!#6M0!w9+!#5~D!#4mD!{B<Q!{=:4!{=T1!{=+S6F!wyC!#4:$!{@%!vT,65!{C$qf3!{C+66!{9'S6G!#3J4!{H%!{E$f;!#3S$?O5!{IQ!wx9!wo'5qO1S6HO2!s?'r!wx$O3S6I!wx<w!sP$xf1!#;D%3O2S6JO4!x7f@!#:HfM!uk$!$/<%2!#Su+5@O1S6KO2O3Q4|Q!}F+!xwI61!s[0O8O8S6L!xyIi2I4__x!#Ds$I!w],65Q6A!~<&4Q6K!~<-1Af3!#:$+4!#:$0!#lP3!yR:I!#GC&p,3srcO2S6M!y`&!#3%$p,4HsnwO6!yk;O3O6!#I&+3GQ2mO2S6NQ4UO3eQ5Yf3O6Q2XQ3H!#I\$6Og02K1S6P!#}A$3GQ2g!sh$5Q2gQ2_O3S6Qg02L_S6RQ14f0O1Q14!$6}$!$:N$4f2O1!#qu$!#=-%3<!#G<$!s/%1O2!#Gb'6S!sI,2f1!sI%2!$<s$!ss&3O1!#H`%6!#ta&6T!s\,4!}G$!s/$2!t#,g02M=f2!tT%f1!#HB6i2J2b!#?_$Ji2K2b!#:k$K!#HT$S6UQ!uW46S!w^$J!s+$K!#Hh$S6Vf0Q2Q!v=%f1O4!tj+!s<%!tl$!s1$_O2S6WO3g02MaS6X!y]$!#a5%p-0f0g02N=S6Yg02NZS6Z!s;$Q6YQ22Q6Yi2L1pn0112L0003!uF$!uK&Q6Y!s?$E0003001012L!s'$i2M1e!uH$MQ2ZQ2^f0O6Q!t0$O?Q6Yf0O2S6[!yD$Gi2N2Hc!s2$N!s8%!s`$Ng02O^S6\Q6QO1eO5S6]!yL,!uK$^g02P7!yI+!yF&_Q4bO3S6_Q6UQ!vE+_Q4b!vE-6W!v=&4b!xc$!v5&^!v5-!ux+!uZ1!uu'!uU,10!uU&Q!uI'!uC5Q6\Q6_O1eO4S6`O6O>!#V>&pQ!#Ue9p!#U@,!s=+g02QdS6aQ1pQ3p!#Tb%16!$>o%O1S6bQ2YQ6b!#Tj+2hO1S6c!sD%d!#Th%6bQ6d!#Th$6e!~|$!t;-!#VR&SL!#VR1!ta,Q1qQ6efY!#Zn$Q5GQ1qO1O2g02U;O;!#_K61o!tA$O2S6f!uj:6f!uj:VlS6gf8!#[9%3h!u$;XU!u$1!sw-Q20Q!$Bs/!$+7,!#^F,Q3hf8f=!#Wq$ZD!#W7/[O2S6hQ!#sp+f9!#W''6i!sQ%f8Q6i!#s}$f8O2Q6hf5!zu,!sh$jQ!#5>-[!zv'[!#5>%k!zv0[!~=8[O2Q6W!zv+!uH+!z{0!~$-!{1$!}{R!}v6!{GCk!}_$O6S6l!{G'f8!xZ$xQ2VQ55Q2~Q2~Q31Q4y!#U2&5!#6]%2~O2!#?u8!#SL+!#k]cPQ4Q!#Ru/5{Q4N!#R]&6m!#=t3!t3:!#l,Jh!t>$!#D7+!#I/F!#Q?40!#=`/3Q!$GV'1O2!#Q@-31!#QC%!#Qk+n!#::&!#If0f;f3f5!#Li<O8Q12Q55Q32Q5A!z#%!s4&5!#d`6;!$;h89!#?i0O3S6of:!#lO+!sg&6of:!#ky,!|c&Dg02\5S6p!t<'5;O2Q5>f0!#?a%GQ!~s$10O2f6!#Hl$VQ1pQ6dO2Q4]!#4&'oQ6dO3O6!u/5HQ!#6I$!sX$!#3V/O3eO7Q5O!sn/kQ1C!sn25P!sR,D!sR/g!sR$S6q!$$g+!w[,r!$$l0!s?&3S6s!ts7!$?f%6r!#h_%!#f~+6t!tL%Q!$%C$O7Q3W!tS-!#o=$3S6u!s}5f9Q3W!sr0v!sr&!sO96!sO,w!sO&3\g02]_S6x!#r9'f7Q4sO5!tY%Keg02_OQ35Q!$L1%Q3Y!#=9%!s/&g!s/'!#7?&5R!#l3%S6y!sB36c!sB+z!sB32i!sB+{Q3[Q35!$?<$!s$%S6|!yj&0S6}f9!#6|&g02a>!#>v+2_O3g02aXS6~Q6QQ6~!sB&6y!sB$!s7-z!s73{!s7&Y!$Xh$O!$1c$5Q2_!}h$!uw$!x4$|O3eg02b2Q6}f9O2O7Q3LeS70O4O4i2O2Hi!tx$Oi2P3Hk!#{|$Pi2Q2Hk!s2$Qi2R3H1!#Dr$Ri2S3H1!#Ds$Si2T2H!s2%Ti2U4Hret!s4$U!s+$!sY%!v#%4!$GT$!$GNJQ4lf:O1!$GM'2cb!#<U'J!sk$!yB$0Q2}!#o^-7!t[%0!$T/$!#;}$Q2Xf0Q2[O2f9O3!s=3_!$W,/AQ2aQ5=O2O2S72!sT5gO2Q2mO3Q38!w<%S73!t@,33i2V2r!um%V!$Gm&O2Q!$IW$!tb%!{U,30Q71O3Q73O2i2W2r!u3%WQ3HQ!$I>/!$H|,!uf$!|S,74O3S75!tu,6jf8O3S76!s9-^!uW34yO2S7!$h/$78!sP-O!uS$S79Q3LO2S7:O2S7;O2!#Ar,3UQ!$GT,!t]$!}a,7<Q3bQ!$Fx@3eQ3fQ!$Eu%iQ3SfgQ3lQ3m!#w/+!$DP'3tQ!$Cy-3wQ!$CAHy!#mW/4lf;O1O1S7=!$BW$7>!#;:&AQ2tf;O!$#w-7?!sK&@!#m^J7=!$+d0!#^E$!sx-A!sA%S7B!t=&O1S7CO!$,XT!ty$7C!s^'!sa'4l!sa&7Bg02eTS7Df;!uP'!$C:';O!$,h$7EO<!$7v&!$B]&7FQ7@g02f8S7Gf<O!$S:%Q2tf<!u:%H!#A[/4YQ4[f0f<O1!#=h4i2X4cstr!s4$X!#=v'4\Q4^O6Q4_Q4`O6!#9:%Q4cQ4dQ!$:R;7>Q!wPP7?!vtZ?Q!v7/!$;/&7@Q!v/&7HQ!$98%!uI&Q4jQ!$94$!$2:'!ve$!sW/!vQ/oQ4rf0f<f7!$-V;!t$&S7IQ4teQ4uQ4xQ4zQ4{!t%@52Q54!t%$6!t%C!$/_055Q!$/=2!$/$'5:!}p$!$/m,5=O4!#Ai2!}S&!$-E25?!sl0!#7H-JO!$-045BQ5EQ74Q3bQ!$'`IcQ5HQ!$'F=5JQ!t9/!$&^75K!sJ5!$&>25L!sJ-S7K!u+/N!#C]0lQ3pQ5SQ5U!#P=2!uP$g02f]!$%kB5QQ5Uf_Q3lQ!$$c6Q5XQ3k!u%2!$$B/Z!sF-S7L!#P^&mQ!s2&VQ!$$,,Q5`!sU,!$#S7b!sF/!}9&!#~g'c!sC$Q6\Q5dO1S7M!#]O&\Q4!$ng%3jQ5e!sj&1000S7NQ7M!s@'g!s@-g02hL!#~|C!$>V&!tY%7NpB1!s;$1127!#~|74lf<!#6o$OQ!#~l-A!#52%!#7N+!#~}$7P!#3sKO!s?/!#8&$!t9&Q!#8&V!~7$Q!#8&=Q7Df<!u,'!#7}'<!#7}$O<!$$P%!$$6'7PQ7Gf=!#7r-=!#h:$!#kCFr!s/&6DQ5m!s8$o!#k<%!#p5=!#k;$!s+$6Jf2!$#P+!$#\-!#SWcg!$#7&8O2S7R!#t_&7S!#k^e7R!#TH$7TQ4QQ!$$,+7U!t''g02h!#m/93O6!#SxD!s+$!#q-$!#k',!$HH$2!#}z-3!zY-!#TH'2!#~a/7VO3Q68Q6Y!#k-I2tfAO1f=!#q^$4!#q^;!#8|&!#T^$GQ5_Q!#~/$!#9}>6<Q!#{-,B!#UC;!#<-&!sr3!#xD%!tJ+O6Q!#x7'!tF>!#xA<rQ!#w{5S7W!#w~M!zKF5|!#Zc2!#v{Z4qQ!#v`B<Q3=f7fB!x$C!wo@!z4,!#vs<6H!z7$6I!~MI!#vc$4O2!~T2!#vqF!}oE!}4,Q6L!|qQi2Y4__x4!s4$Y!uq0!}&%3!}&/4!}&-!|k$2qQ67!#uF-5!#uX34Q1AQ2rQ!#uQG!}O8!s+$Y!}U%@O1Q6M!$0e&4!#uX08!xcA!#u^,6NQ3k!#uS,6OQ6]O6Q6^Q!#l}0!%5M15n!$qG$7!%<@$7KQ!#^M+74O2!$Cb%7X!#^00kQ7X!#^0>!sX&!#AI/!#]\'6qO6Q6rQ!#\|16t!sK%!#\[/!#\I16v!sJ&!s9-wQ7<!#[u$Q!#[p07I!#[p%75eQ3IQ76Q7;Q6l!s2$8Q7:!#BN22Tf0Q72!#BM+!#Q3AFQ77Q3y!}2C!$1G>!#~xEOQ50O3!$9I,LQ51O3S7Y!#46&!#fpJAQ4Z!{W-!#Us$7A!#yV%!#f6$!#OH7!z308!yk'!vf$9Q3L!#En2!vf$2m!#Em+Z!#Em,Z!$cz%2mO2!zl3!#];$!s$%Q2UQ7!#Z/01!#Zt$:O!s=4!#Zt51Af9!#gB/2!s]5!#Z}+4Q37f;f1!$t|%!%1L,!#c633!$|N$Q1Af;!t/-1!#hB0!$;q$!$|W,!t2&=f0O3!$pZ%VO2f0!t_'\f<!to0`!uG6<!uG@4!uG4>f4!$wE&!sN-5!vN;=!t,72n!ss&?f5O3!v:B7!v:,?!#@F-[!v=6@!v=7Af0O3S7\!v@7Xf7!u087[!v'68!v'4Bf8!u6$!sL+5Y!sE/Cf9O3!uS@;!uS,C!xg@D!uP7E!xg;Xf;!tz4Ff<O3fHf=fFQ1Af!%+2,fDf9f5f1!#Lc2I!#KP$]!#Di+E!#Di0^!#Lz1I!#Lz/7^O3S7_!#LzK]!#Lz4!tP&`O!#LzUIO1Q7`!#LzAI!u,'!#Lz'IO!#Lz&7^Q7^!s?&7^!#=y'!s=$O3eO<f>O4S7aQ7_Q7GfJ!#M<-J!v?%b!$B#en!$<nN!#w],!#7iD!$l[&Q53!$D`0f0fJfE!#[NBQ!uq0!ub52VQ!#GN-!#Cp,5x!#O?Z!#N_a!#NQ$!#{y5!s[@Y!$O0/!#DjJ!z/'q!yN&6nQ64!#{O,Q6n!#{P%!#C`:!#CT$NO1fJf3f4!$M5;!wVM!#Hx2!#TD&6DO3Q5t!$ET^!va@51!#Ri/!{8JN!$%/6J!s/$|!$Rw%!s,%!{YI!w]0!~&&A!wZ%!s4$f!$[%+!wb%!#76+3!wc7fJ!we'4!#Q^BO:!#8T?>!#8T+F!#8T?G!#8T6>!#8T,1!#<;A?!t8,G!t8@H!t87?!t8/!t6@@!t6,H!t6@I!t67J!#:v3!t49A!t4,I!t4@J!t417\!#=J$!sv3B!sv,J!sv>1fK!u+7Bf1!#>+AD!t-,L!t-7S7c!u%+M!t17N!v75!t1+!sb+3!sb9Ef4O3!#y=9!s_%G!tm,O!vm@P!t-7Q!tj/f5Q!%D55F!t/,N!t/>5fO!t/7Pf5O3f1g02iQ!s6%Ff5f9f0O6!$#n$Z3AG!tN%Zi2[3RUN!s3$[!#g8$n21!$@Y&121!#g6,!$7t$V!sL'01!sL,127!sL$212Mi2\2A!sR%\i2]3R!$$]%]!t,Ci2^3R!$$}%^!t47!sS1_2R!sR%_!sRC!s+$WQ!#LC$!z6?2!w>,:!xG@;!w>7<!z31!#5a,WeO!#jk$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$!$'V5i2`2IH!s2$`!s+$5f0O!#Y]$5i2a2Hd!wA$ai2b2_!sN%bi2c4C10!tF%c!wBEd4C10!sz%d!sT+!wC<e4C1!s4&e!sTEf3C96!s3$f!sSEg3C9!ut%g!sSEh3C8!uY%h!sSEi3C8!uX%i!sSEj3C8!s3%j!sSEk3C7!uW%k!sSEl3C7!uW%l!sSEm3C6!uW%m!sSEn3C6!uW%n!sSEo3C6!s3%o!sSEp3C5!uW%p!sSEq3C5!uW%q!sSEr3C4!uW%r!sSEs3C4!uW%s!sSEt3C4!s3%t!sSEu3C3!uW%u!sSEv3C3!uW%v!sSEw3C!#vI%w!sSEx3C2!uW%x!sSEy3C2!s3%y!sSEz3C1!uW%z!sSE{3C!#7\%{!sSE|2C!uV%|!sR'!#7[<}2C!uU%}!sRE~2C!s2%~!sR=i302HCpB2130o").
Qed.

  (* [comment removed for export] *)
  Lemma copy_iter : forall regs (j : Z),
    getr regs 10 = dst -> getr regs 11 = src -> getr regs 12 = Z_to_bv 64 4095 ->
    getr regs 13 = Z_to_bv 64 j -> (0 <= j < 8)%Z ->
    exists regs',
      msteps segs (mkst regs (at_ base 8) (MK j) rom) (mkst regs' (at_ base 8) (MK (j + 1)) rom)
      /\ getr regs' 10 = dst /\ getr regs' 11 = src /\ getr regs' 12 = Z_to_bv 64 4095
      /\ getr regs' 13 = Z_to_bv 64 (j + 1) /\ regs_agree CL regs regs'.
  Proof.
    get_code. intros regs j H10 H11 H12 H13 Hj. pose proof (u64_range dst). pose proof (u64_range src).
    eexists. split.
    - av C8 D_701e4 (at_ src j) ltac:(apply v_add_at; lia).          (* [comment removed for export] *)
      mlbu C12 D_701e8 j.                                              (* [comment removed for export] *)
      ab_ft C16 D_701ec
        ltac:(unfold c_eq, bv_eqb; apply Z.eqb_neq; pose proof (u8_range (b_ sealed8 j));
              rewrite (u_Z2bv (bv_unsigned (b_ sealed8 j))) by lia; rewrite (u_Z2bv 0) by lia;
              apply sealed8_nz; lia).                                  (* [comment removed for export] *)
      av C20 D_701f0 (at_ dst j) ltac:(apply v_add_at; lia).          (* [comment removed for export] *)
      an C24 D_701f4.                                                  (* [comment removed for export] *)
      msb C28 D_701f8 j.                                               (* [comment removed for export] *)
      ab_tk C32 D_701fc ltac:(condv).                                  (* [comment removed for export] *)
      mk_at (j + 1)%Z. apply mst_refl.
    - post; try (unfold istrncpy_clob; solve_regs_agree). unfold v_addi. unorm. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma copy8 : forall regs0 rr,
    regs_agree CL regs0 rr ->
    getr rr 10 = dst -> getr rr 11 = src -> getr rr 12 = Z_to_bv 64 4095 ->
    getr rr 13 = Z_to_bv 64 0 ->
    exists regs',
      msteps segs (mkst rr (at_ base 8) (MK 0) rom) (mkst regs' (at_ base 8) (MK 8) rom)
      /\ getr regs' 10 = dst /\ getr regs' 11 = src /\ getr regs' 12 = Z_to_bv 64 4095
      /\ getr regs' 13 = Z_to_bv 64 8 /\ regs_agree CL regs0 regs'.
  Proof.
    intros regs0 rr K A B C D.
    Ltac cp_iter :=
      match goal with
      | K : regs_agree _ ?regs0 ?rr, A : getr ?rr 10 = _, B : getr ?rr 11 = _, C : getr ?rr 12 = _, D : getr ?rr 13 = Z_to_bv 64 ?v |- _ =>
        let jj := eval vm_compute in v in
        let jj1 := eval vm_compute in (v + 1)%Z in
        change (Z_to_bv 64 v) with (Z_to_bv 64 jj) in D;
        try change (memk mem0 dst sealed8 v) with (memk mem0 dst sealed8 jj);
        eapply (runs_trans segs _ (fun r => mkst r (at_ base 8) (MK jj1) rom)
                 (fun r => getr r 10 = dst /\ getr r 11 = src /\ getr r 12 = Z_to_bv 64 4095
                           /\ getr r 13 = Z_to_bv 64 jj1 /\ regs_agree CL regs0 r));
        [ destruct (copy_iter rr jj A B C D ltac:(lia)) as (r' & RUN & B10 & B11 & B12 & B13 & K');
          exists r'; split; [exact RUN | repeat split; try assumption; eapply regs_agree_trans; [exact K | exact K']]
        | cbv beta; clear rr K A B C D; intros rr (A & B & C & D & K) ]
      end.
    do 8 cp_iter.
    exists rr. split; [apply mst_refl | repeat split; assumption].
  Qed.

  Theorem istrncpy_run : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = dst -> getr regs 11 = src -> getr regs 12 = Z_to_bv 64 4095 ->
    exists regs',
      msteps segs (mkst regs (at_ base 0) mem0 rom)
                  (mkst regs' ret (wbytes mem0 dst strncpy_sealed_bytes) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_BothIStrncpy ()) [] "#'|&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p,5HCODEg0000p,4segsp,4baseg001ZS10g0028O4g0043S11g004NS12g004hS13g005JS14g005mS15g006KS16Q!s%-g0070S17O1O1S18O1S19O1S1:O1S1;!s<%<O1S1=g007US1>!tY&g008WS1?!ta&Q10O2S1@O2g00:;S1AQ1<g00:]S1BO2O3S1CQ11Q12Q1=Q!sl+Q!sg+g00<NS1DQ!uM$<kS1EQ!t^%FO2S1GO2S1HO2Q!t#'=IS1I!t#%J!t#@Q1DQ1GQ!sm%KO2S1L!sm-?:S1M!sm%N!smEK!sm&OO2!sj-@kS1P!sj%Q!sjEO!sj&R!sj0B\S1S!sj%T!sjER!sj&U!sj0D!u?&V!sgEU!sg&W!sg0F>!sg%X!sgEW!sg&Y!sg0Go!sg%Z!sgEY!sg&[!sg0I`!sg%\!sgE[!sg&]!sg0KQ!sg%^!sgE]!sg&_!sg0MBS1!tS&a!sjE_!sj&bO2S1c!sm-O3S1d!sm%e!smEb!sm&fO2S1g!sm-PdS1h!sm%i!smEf!sm&jO2S1k!sm-RUS1l!sm%m!smEj!sm&nO2S1o!sm-TFS1p!sm%q!smEn!sm&rO2S1s!sm-V7S1t!sm%u!smEr!sm&vO2S1w!sm-WhS1x!sm%y!smEv!sm&zO2S1{!sm-YY!sj%|!sjEz!sj&}!yH0[J!sg%~!sgE}!sg%20!sg0];!sg$21!sgD20!sg&2!sg0^!xJ%23!sgE2!sg&4!sg0`]!sg%5!sgE4!sg&6!sg0bN!sg%7!sgE6!sg&8!sg0d?!sg%9!sgE8!sg&:!sg0f0!sg%;!sgE:!sg&<!sg0ga!sg%=!sgE<!sg&>!sg0iR!sg%?!sgE>!sg$!sd0kC!sd%@g00m4S2AO2S2BO2S2CO2S2DO2S2EO2S2!tH$GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\g00moQ15g00n[S2]Q16Q!#>m%2^O1S2_Q14Q15!s>$;O1S2`O1S2aO1S2bO2S2cQ2bg00o^S2df0O!v9$2bg011ES2ef2g012mS2fQ2_Q1E!t&$g013PS2gO3S2hO2f1O3S2i!s_%Q2ef3Q!sU,6Q!tU%jO1S2kQ!s[%lO2p,3dstO3S2m!s_,4!s_,2]!s_&nO1S2o!s_&pO2S2qp,3srcO3S2r!sb,5!tC016Q2]!v#+sO1S2tO1S2u!so&vO2S2wg01N<S2xQ2a!tB'!s%@!sv'yO1S2zO1!s$%S2{!s1'O1S2|O2S2}O3S2~g015aS30Q2cQ2cQ11g016;S31!z5&g017eS32g019MS33f7Q1@p,4mem0p,3romO5Q32Q33f0f6g01PLS34!sG,dstg02kBO3S35!sW'O3g01=@S36Q14Q2_O1S37g01>kS38Q37f0g01?BS39O3i201rpB0120S3:f7f0O3O2i215regs'!s@$1O2pB1000!s+;i223retpB1122i234regs!s4$3S3;f0Q1CQ2!#>p$JQ2[Q!s:%!s1$11Q1NQ2Z!s:&!s1$11Q1QQ2Y!s:&!s1$11Q1TQ2X!s:&!s1$11Q1VQ2W!s:&!s1$11Q1XQ2V!s:&!s1$11Q1ZQ2U!s:&!s1$11Q1\Q2T!s:&!s1$11Q1^Q2S!s:&!s1$11Q1aQ2R!s:&!s1$11Q1eQ2Q!s:&!s1$11Q1iQ2P!s:&!s1$11Q1mQ2O!s:&!s1$11Q1qQ2N!s:&!s1$11Q1uQ2M!s:&!s1$11Q1yQ2L!s:&!s1$11Q1|Q2K!s:&!s1$11Q1~Q2J!s:&!s1$11Q21Q2I!s:%!s1%11Q23Q2H!s:&!s1$11Q25Q2G!s:&!s1$11Q27Q2F!s:&!s1$11Q29Q2E!s:&!s1$11Q2;Q2D!s:&!s1$11Q2=Q2C!s:&!s1$11Q2?Q2B!s:&!s1$11Q2@Q2A!s:&!s1$2c!}|$!#4/$2iQ2mQ2rQ!|O$A<S3<!#34%1!|Q%3lS3=Q10g01BiS3>Q2a!sG&2S3?O2g014HS3@Q3?g01CS!~r'!}t%3A!~J$`O1S3BO2S3CO2O2Q!t3$src!t3$Q!t-$Q!t%'srcO2S3DO2Q3@Q3DQ3CO2S3EO2g02MaS3FQ2bQ13!#6i&9O1S3GO1S3HO1!|3%S3Ig01;HS3J!#3q/16Q!#3E&S3K!s,%LO1S3MQ3IQ!#3A,Q!#3<'!~p&:!#32=9f1!~m,Q36Q3:f:!~;%!~2'i241o!s3$4g02cbS3N!t-18Q1@g01JaS3O!#3y11LHS3PQ10O4S3Q!t8'S3RQ2c!tR'!#<A-E!v1&SO2S3TQ!sY/U!#4+$!uZ&!#7t'0Q!#8s/3V!sD3pO2S3W!#8X'3X!sG3vO2S3YQ2}O3S3Z!sD3!#9]-sO1S3[O1S3\!#8l$3]O2S3^Q!#8g%0O2S3_!vf+9!vf%!s$%S3`!u7,!wD'8Q3M!uX'i252r!w;%5!sg&8!z`$E0S3a!xL=9Q1@!vG-Q3UO3Q3`O2i262r1!sw$6g01EJS3bf8Q3]Q3_O3S3cg01G4S3d!sy/R!s|%Q3cQ!wF2eO3!v:/Q3c!w@$S3f!wC,g!sH4!wD$h!wD,i!sH4!wE$j!wE&k!sE3!w$%l!u%&m!v7'Q3!st$nO2S3oO2S3!t6$q!vN$GOS3r!uG3f8g01NbS3sQ1@!#C|$3t!uV0uQ3eg01S5S3vQ13Q2bO1g01SOS3w!s3$O2S3xg02mCS3yQ33!t1&!{e$!sp+Q1B!yJ&2uQ2gg01U^S3z!s7%O2dO3S3{!yl'0Q2gQ!sC%10!sC&|Q2fQ15Q!y~%}!#@4/3[!#>{'3~!sb&3}Q3~!sb$p+01gQ3vg01VAS40g01VaS41O2S42g02o2g01Y2S43Q2bQ3_Q2bQ12Q40g02?eS44Q2ef9!wW%45f0O2Q41O3i271b!y\$7Q!sa%2}!sa+Q44f0Q3_!sR&!sM+g00o@S46Q2|Q46!t5+AMS47f!#6,%!s]$S48!t6+81z!sg$8Q43!s\$0!sb+Q47Q2|!tb+!sM%S49Q46!sJ$1!sM+f1f0O2S4:!sO$g02O^S4;!sE$6f!#EX$4<O1S4=!#6m$Q!sC+1f0O3S4>O!ss-2f!v]$?!tD&1000S4@Q4=!sI,3f2O2S4A!sI-g02hL!tW%f0n20010!s#$12!s-%0i291y!u;$9i2:1x!s1$:S4B!uF&4@pB1129!s+$:S4Cf0Q2|!#:g$\dQ3AQ3BO2S4DQ3@Q10Q3AO2!#:$&B!#9r$10!#9r$4E!#B`-S4F!sN'AO2S4GQ2Ag01]L!sz%f!vz%!tp$;2Ha!tf$;S4HQ!sP$!sa'C!#Co,!sF$Ig01RUS4Jg01^0S4K!|I$^\S4LQ!s3&n;S4MQ46!s3$_ZS4N!s3&2hmS4Og01`\S4P!sH'aGS4Qg01afS4RQ4Rg01bFS4Sg01`8S4TQ!sQ&Q4QQ!sG$Q!sB$bfS4UQ46g01d4S4VQ!zA$O2S4Wg01e:S4XQ!s<%1!y<$YO4g01eaS4ZO7O6g01fA!t%,SO2S4[g01fcf0f2Q3v!{,$1gUS4\O2!{='1h5f0f2O2Q4\O3dg01ha!t1%f1O3O4S4]i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>!zP%!xa%!{'$N=S4^!w:%f0i2?7__arith!sU$?i2@8__sat109!s8$@i2A!s8&10!s8$AO3i2B1H!s3$BQ48g02G]S4_!|t$DQ4FQ4HQ4IQ4J!wx$Q!x$&Q!w{&Q!wv&Q!wA9Q!w<$Q4Yg01nYS4`Q4YO4Q4ZO7Q4[Q4]!uo%!uc%!uZ&!yc%1!|3$!u>%!u2%!t~%S4a!tfq26SS4bg02JN!s9$!xt$!|G$2aO3S4c!t~C4E!tv7O3S4dO6!#5%%2}O2S4eQ4_Q2|!u6oQ4`Q4W!tq&S4f!vtB!{Z%g!u#7!tdnWQ4bQ!vW+S4h!td=@Q2|!#4?%i!ve;jO!#8<'4Q2}!#9M+eQ2ef8!#:8%kf2O6!s7&!#<5+O3S4lO2S4mg01jhS4nf8O1O6O>!#:S%1HQ2b!#As4f0!#Ar/!#A2$bf9!#A]&!#A<14o!#;''!#?J,!#G+&!#FF+FO2!s~540Q2cg027:S4pQ2_!u6&3\!#>E+3\!#>E$4qQ3|O3f8Q3bf8Q4qQ3s!uj%3|O2g01YPS4rQ15Q2tO1S4sQ2fQ4s!#?9+!s2$!sr&tO2O2O3n!#9}&20001Q3sQ1H!#A@$4u!t{0eQ3xg027g!#@s0H!#@s,I!ta$|Q4tp+01c!#5p&29TS4vQ1IO1O2g030cO=Q!#?V-!wF2!w1,sf0Q4rQ!u?1!#Gd$S4wO3Q!tr1!wN-!xM&L!t,AQ3!#BB$S4xO3!xc1!sr4!ty@f0O3Q1L!sg9g02\5S4y!s`+eO2Q4xg032TQ3_O1O6Q4ug01i@S4z!yD+GQ1FO3O6!tB78Q3]Q4x!ux43eO3eQ4mQ!{P+7Q3tQ!s|-0!s|6u!s^%O7Q3dQ3gQ3q!#CZ&!|^$!|P${!#Cd%2bf!#O-%!uU'S4|!sU%!s=%Q4|Q3v!s5+O2Q4{f4O6Q3fg02K1S4}!#K6&Q2lQ12Q37Q2lQ3]O3S4~g02L_S50Q14!#b,$4f1O!#jY'4f2O1!#Br$!#;T%3>!#BJ$!s/%1O2O3S5!#S;&52!sL,2f1!sL%2!#gr$!sv&3O1!#D/%5!#CQ&54Q5!t,-4f3!s_%4f!|@$!#CT'M=f2!#DN%55f1!#CY8C2b!#N}$Ci2D2b!#N8$Di2E1n!s1$ES56Q!ue452pB112C!s+$D!s+$ES57f0Q2!vT$3]f1O4!tr+!s<%O2S58!s4&3]O2S59O3Q3FQ46Q2kQ46Q46p-0f0Q4^g02NZS5:!s6'Q2AQ4^i2F1pn0112F0003!uD$!uI&S5;Q4^!sB$80003001012F!s'$i2G1e!uD$GS5<Q2gQ3\f0O6!t6%O?Q4^f0O2S5!#8G$Bi2H2Hc!s2$!#?a%!sc$HQ4;Q4~O1eO5O6!zJ$iQ3p!zJ0pO2S5>!zJ1src!zJ+5?!zJ+srcQ5?!zJ+srcO2Q5>f!{c$hQ!zE/p!zE'p!zE%5@Q56Q!w6+p!w68!tY$AQ!w'/o!w'1Q!v~'!s-'!w'$!ve'!w%6B!sE5!w&'00!wE<!w@%!w=0Q!w1'!w'95@!w'/kQ3o!w'&4k!vy-Q2}!vv,C!#OM+5C!vs%Q2}O2Q!#<i%3j!vp0v!vp'v!vp&D!vp0v!vp8vO2S5E!vp0uQ!yg2!uPCD!uP/mQ3nQ!#R81!uP$3_!#=H+!uA$3_O2Q3lg02P7S5F!u?+!u<%3]Q4lO3S5G!u</!s<$!u<-59!u?&4!}A$H!u<+3\!y-2!xv$!x;1!xu'!|U'IQ2gQ10!ulJGO1eO4O6g02_OS5J!u'$!#kt'R5S5K!{F&!s/&v!s/&3]!s8'!#q%-yO1S5LO1S5M!#A|$5N!sM32zO1S5O!sE&PQ4JQ37O1O3!s$'S5Q!w&&0S5Rf8!vq'g034@S5SQ5@g02aXS5TQ5DQ5T!w2,!yH%U!s:,5N!s:$!s7-P!s7%4^O2O2S5VO2S5WO2Q5S!ss$Wg02a>S5XQ5UQ5VQ3v!t%%O2!tk%!v;%!ut$QO3eS5Yg02b2S5ZQ5Rf8O2O7Q3neO4!s$,Q2cQ3`!#a?/1!#bD05[!sD3pO2S5\!#]~'5]!sG3!{X$^!#]}$5_!sD2!#7j$`Q!#as,:f1!#as&!#f[?!#Ex1!#b9';!#b9,!s{+<!#fX,5O2f0Q2mQ11Q2r!t_04!t}&a!t}&b!sD2!t}%c!t}/=f4!t}+!sS/5!v9&d!v9,e!t@$~!sM2!sz%f!sz/>f5!sz%!uw@7!uw:?!uw7@!uw4!tQ+7!tx&g!tx,h!tr,4k!v&&!#cG/!{P$O2S5j!u-/Af8!u-&!se,5!se&!#cg/f9!se&l!se/Bf9O3!ukB;!uk:C!uk7D!uk=;!xX&m!tm&n!tm0<!tm&o!tm/Ef<!tm$!sO/=!sO&p!sO/Ff=O3!u<@?!u<:G!u<7H!u<=?!tM&q!tM/If@O3g034ZfJfAf0f=f9f5f1O7!tb@B!tb9!s<$!#oD0Q3PQ3SO4S5r!sT'S5s!#jD0!#mX'2k!#OK+2k!#NW$5t!#3Y+!s[9o!s[-o!s[&u!s[$!z`$!s[23{O2!x6$!s>24qO2!#na%3SO2S5v!vC+K!#na-!#rQ+!v@@C!v@2!uj'!#q1$!#pn$!#pV-3^Q5vO3S5w!tC&L!tC7!tA@D!y?:L!y?7M!#5;4!s{8E!u>L!u0+N!u01!s|7F!ty81Q3TQ!y>,!t7%!#9<$!#8y$!#8a-5`!vO&x!tE&O!#8Z+!wbBH!#WV15y!vJ+P!vJ7Q!vJ4!sx,!sb+3!u31S5z!yy24!#;d/Q!#9G'!#9/-5c!uK&{!tI&R!#9$+!#9&4!su2!#9&45f!su&|!su&S!#8{&!v@BL!ya:T!v=7U!#8}?l!}u75>!}T/!#8}-5j!u%&}!t+&V!#8v&!uv29Q2p!~C1!#9,-5l!sm&~!sm&W!#8~$!unBP!un:X!un7Y!#9$?p!#409<Q2v!#4035o!t}%60!t&&Z!#96$!#983!sb7p!sb&1!sb&[f=O!#;aBT!u_:\!u_7]!#9K>!t`62ef@Q3]O2Q!#6C,^f@O!#;X2A!#:1$6!sO0_fA!#;XAX!u3:`!u37a!u3=C!tM&3!tM/bfDO3Q!$'D2Z!#39164Q2cQ5s!#IG$!tv'!#5j<d!#5j-S65!s^,!u3'c!u3-!t{%!sa&cO2Q!$$i>[!#7H665!ui&6fEQ!$$K/64!s^&E!#6l6!v:+E!#Y7$66!#IE'67!sG3!{I-S68!sD3vO2S69!#Ai$6:!sD2!w?%;!zx&<!ua'fEO3S6=O2S6>O2S6?O2S6@O2fAQ3dQ67Q6@f=!s1$8Q6?f9!s1$:Q6>f5!s1$<Q6=f1f0!#Ko265Q!#9A7!#93'e!#JgC5z!wq+f!y~7g!#JT?!#83$!#7}'h!#J#0!#7`-!#7R'i!#IOL!x4,!tr+j!tr7k!tr4!#I4$!#7#$!#6q'l!#Hi-!#6T$!#6F'm!#HFJ!tb6n!tb7o!tb5nQ11Q!#5a'p!#Gq+!#59'q!#G\H!tR6r!tR7s!#3&95q!~x/tf@!~x6A!#>616AQ!$6t;!$G/'9!$Ex'2S6BQ3JQ10O!$8r'S6C!#3^/!|F+0Q2hO2fu!}b/3W!t3$3dstQ1DQ3S!#l0$6DO2S6E!sP0Y!sP,2|O2S6F!uR+v!#4N+S6G!#4L4u!#4L:u!#4LAB!wN26CO3Q6G!#4L&Q3b!s%5fAQ5N!tz%src!#H]$6HO3S6IQ5N!$4T$6JQ2p!uF,!sJ%KO3S6LQ5N!#I?&LO2S6MO3S6NQ5Ng036US6OQ6MQ6KO2S6PO3S6Q!sW+g038=Q3L!sD&RO2S6SO3S6TQ2vQ6FO3S6U!#6M1A!u_%Q6UQ!x87V!#6V0Q6U!x2$S6WftO3S6X!sD4pO2S6YQ6EO3S6Z!sE4vO2S6[!t[&\!wL'Q6UO3S6]O2S6^O2S6_O2!#v{,!tt+!v{$!#MN$5M!#MN+5M!#MN$6`Q6HO3Q3sQ3T!#uM$6a!{D0bQ6VQ3xg03:0S6c!#uS,!{o0Q1MQ6`Q5uQ4qQ6Hp+02\Q42g03;^Q42!#hc/!#bf&g03=OS6df0Q2efB!#8r%eO2!tb$!yF$!#t'&5v!s\+Q6!#Y+%f0!sP0g03?8S6f!y[+!#}iNg02IFS6g!#}n8!$#kE!$%n$!zS$h!#~8&6i!saA6h!#~h06j!$&F=1!$G;'!t3$kQ3@Q3S!#~{$6l!$+\96mO3Q62f1!#~Z$A!z'$f9O6O@!#xp&!$Yo-3S!$Yo%Q!#x88BQ5N!w8$S6nf0!#6l3!~:66n!}w,oQ2pQ!}i%p!so$MO3!s-$P!s-&SO3!},'!|i8q!$#L:Q6I!u?-2uO2S6r!tm540Q2cQ!$#K$6`Q4lO!s`$3bQ6IQ6`!#3J&>Q3GQ2xQ3G!#6X%s!#5|$!}u$u!#~n46!$eY%6v!#5N/!|D&@!|A-!t6$!tg,Q1PQ6`!tY$tQ6sp+02X!|B%BO!we&6H!{^&13Q4LQ3HO1S6wO1S6xg03D@S6!#|D'5rQ4wg0238S6zg01DQS6{O1O4Q1AQ6wQ5KQ3HQ6sQ4J!sn$O3O2S6|!#~p2!#7'&!#9F$!$?z&6xQ!t8/f0Q6zQ!t,&!sj,S6~!#me%6}!$7o$!u9%6}O3Q!$Nc$6HQ6~Q43!sx0!#\/%!sC$!s},x!tG%f0!t0,4p,4Hnul!t[-!$Z-1Q3PO3!so0g03Eg!sT+P!sT1!sO,Q!$AT%DQ3D!|r%70Q46Q5T!}-$Df0g014dS71!t%+1S72O2S73Q3?O!$>h$DQ3?Q!sI&!s%8!$]A,!$EJ%74O1S75O2S76f0O!#[A&8g024;S77!tP+Q70Q!t?%8!t?$S79Q3=Q76Q70O2S7:O2S7;!sU0!$ag%O2S7<!sZ&=!tv,!u\%>!se&?O2g03GXQ79Q7:Q7=Q7?g01[<S7@!#qu$Q3=Q46f!#qY$:!s4%!$>T$[aS7AQ3!#HY$2O!#}{$9!sN%S7BQ78Q7<g024fS7C!ss&!s%/1D!t#/!s19!sJ$!tT$v!tC$25L!tN'25oQ1D!tK&4O2i2I1m!s]$I!s+$ES7!v\%0!sc%!uh&EQ72!$e&,\?S7Fg00mPS7G!tj,71Q71!tb:7G!sw'1f0O1!x%&:S7!ym,!t-&!sN&!wW+O<OBS7I!wM$?!sC&!wg%JO<Q!w8=7B!x_$>Q!vf_7!xm%?Q7JQ75Q3SQ7FQ!ujLHQ74Q3S!u''S!uC'K!w%&7EO<O6!#<l0!t#%!#<r0g02F\!yV%_<S7LQ46f2O2f!#=3'O4!#=5,3WS7M!$Ev83H@S7N!#=QSg01cQS7O!$FW%WS7P!vb$6!|B+QQ4WO3Q4`Q!sA&7O2S7R!$@a'!#=s>!s~$Q7R!$G?&EQ2]Q18!~Q%!%$Y$7T!t%$Q!sv&O7Q3wQ4RO1Q!uDV!t?'!tE'6hO3S7U!tM,!uK'VO3S7W!tH0!t#HQ!sy$!s^$U!u$+O8!#@?:i2J4__x!~i%Ji2K4__x!|-%K!x~&!#6Y'1Q2|O2f0!#6C&f0Q7SO2S7Xf1O2O2!#5&+!sS$!#4f$Y!uK/Z!$4q$!sc$2!sG$Q7Y!#6J$!$Mh'J!s+$Kf0!{c$Dp,5HdisjO3!#Ao4O4Q7;e!$ET%6HO2S7[g03Hd!#E37p-0!{E6Q!{8%!tm$\!$D%'!{&9Q!#EP\!zM+S7]g02IjS7^!s[7f3O6S7_O7S7`!y~+!t-G!x[+!xY<!xQ'L4__p!x_%L!v2&!#F4&f0O!$UK$7a!#FE%7Y!wc6Lf0Q3EQ3Dfq!w]7!#3Z3!w83!w-D!{OAT!#H^07b!vGI7U!s^0!vGCQ46Q3@Q7X!#I3$7c!s4$Y!$UW2Jf0!zd$4HsnwO2S7d!zf7S7eO6!#@J%!#@?$3=Q73!ss&0128Q77!s:$8!t=&f!s4$<!s4$!#9_A8Q7<Q7IQ3C!s%$!#8>$!sk$gO<!wSe!v~LWQ4`!v~Q7c!u:$Z!vs4Q!ve9Q7feQ7[Q!vl$!vO&!ub'h!s4$>!vOG!#=0$K!vO&!vDi!#9\IWO3!zD0!zyM`!zyT1Df!$Rk$!v2%3=!z};?p,3HnwO2!w:9heO9!$QT$!#J~1!#J$1|O3eQ6}f0O6!sc$BQ3sQ6HQ10O2Q4z!#7;+10O3O6Q2eQ6IQ5NO2Q5F!#\K$6HQ!$5a'4lO3S7i!$:%-!s<$!$<?35NO2S7jQ!$:%,5MQ!$9QP7iO1eS7kO4O6O?!#S|62u!#S|?!#SJ%6tO3!#Sz0!#Rn,!$Ie652Q54Q51Q!$Hv$4O1f3f!$HM'Q55!$ds8!sx$!#bm$D!s+$ES7l!$H/54!$H/57mf0!$hQ$Q6t!#Fp&0!$`a%6Q48!#<@&tO2O3dO4!x<&!#c5%_!u[$!#P7%!$P=:Q3bfC!#W-'7nQ5Nf0O3!#eO1:O1S7oO2S7p!#WMF7!#WM+7q!#WM'7r!#WM&S7s!#WP&S7t!#WSF7u!#WS<oQ!td76og02QdS7vQ7pQ4rQ3}Q2fQ!$nk'2tO1S7wO1S7x!$nd+7x!#`W$7y!#A_$!y5/!#W#$JP!#W#-!tJ0Q1SQ6`Q3|Q7yp+02U!#V|$L?!$Cz2!$nQ&2eQ7qQ4l!t:$4\!#V:12eQ6n!$CC$7z!s`/Q3_!$m{$!sX+S7{!$K]+B!sZ&|Q!s<+3_!s2&!$no3f0!sq18!#76%!#de$40Q4:!sC$Q4<!$nI&>!s@'?!s]&1000S7}Q4<!s@'A!s@-g02Aj!$m~>!tF$!#Ph%!tL&7}!{i$I!{o%f0!$eZ$!$c1pX!$f|E!|w%!$g#$3!$aH8!}&&48Q4d!$aQ-3_!$aQ%\O3eQ7|Q4nfBO1O6Q7zQ4}!#a3&Q4!$Vr&4lQ5NO3S7~!#6H-!s<$!$IK-HQ7j!#6='!x:%!$I@&!$O5/!$I@:80Q2gQ5M!#6mI~O1eS81O5!#8V%o!ys$Q4}!#bj'Q4lQ!sG0!#8w%!sG,!#7T%>!#7T67o!}&$!#7T87q!#7I0!~dA!#s26j!#[\%82O2S83!#3^2!#8d,oQ5uQ6K!#l'$83!#bb$84!#4838!~i&Q!#l'-Q6oQ!t+3Q1`Q5uQ5tQ4qQ6Kp+02=!~o%N0!#l1'!~C&2lO2S86Q!#k[,!~}+3!%PA$6K!~K+87!~K/!sb%8Q8!#3>03]O2S89!sy/!$':$2l!#P&%!sx/:!#dO&eQ!s2'!#u@&!ta063!s_0Q!#me9dstf0O2S8;!sS/6f!#st'Q!#ji$ef2O6Q88f>O6Q89!{~/3]Q!$N?'!{~$8<!$RK1!{~19!{~/!$R@35B!$WUAS8=!{~O8<!{~$>O5S8?!{`+!w:%@!|+03]Q!sM%AO6Q86!uY/!$bM-!uY%B!$W</!~Y38!uY/!$_$2Q!$^{,!$[-';!$Z_>S8C!$Z{^!vILB!vI$D!#3$,2!#3I22lQ!sG%!#pW882!#CY=7rf0!~64!#30>p!#307n!$#7&!#3&9!#oT13|O3S8EQ6pQ3bQ6pQ6`g03OaS8F!u[$p!$Fg%!s1$4qO2!$oC11!$oC%c!#3o%G!tE4!#?W&QK!#3n-pQ1c!#3n2d!t_${Q4qp+029!$oN$Q4vQ1d!$oI%S8!$oI'!wH&vO2S8!$st6Q3bQ!#C0$8F!#42%r!#42%O3Q!tv6!w1,S8I!#5+0!t3$JQ!s=-fB!s<&K!s<,8@!tUB!#4f%vO!$jI&!tTBL!t#'9Q!s2+6e!s2,!%29$!unA63!t8E!#5T/!u6@}!u/G!{`'g!suEQ5!vc$M!$s+$!sx=7lQ!#Jc&6MQ8M!#Vs&L!#Jc'!#J`%MO2!s1&8M!#Jk6!sd$!#s|+M!tq:!$,X'D!#59$!#z$$3_O3!#I|'8N!#K%'g!#<}<!s%+!sU$!#JS$8OQ!#JS&8PQ!#JS%S8Q!#JV>8R!~f<7s!tP=!~K%8EQ7s!w@$sQ6`Q6O!{t$sQ6`!~8%7sQ5u!~8<g!~8&S!wg6!~8%Ti!~8-!t]6Q1h!#zo%5up+026!~8-h!~8&VT!~8+!w\<!vW&O!~,%8OQ2p!~,'!tk5!vP-!~&+7r!$/}$8T!t0BQ6M!{P'!t$?S8U!u&'KQ!s2+1k!t+78P!{I6!xE?tQ1k!yo=7t!vq$S!#Cn$1k!wk&V!yP5W!wn+XE!wn/!t-5Q1l!wn&!$~U$5O!%$n+5OO2dO3Q6Sp+022!#D/$Z4!#D/+6PQ2!$17+[eS8X!%#L1!$iL%!#D4$S!uo,F!}v,8XQ6P!t:$S8YO2S8ZQ!#OJ$2bQ8Y!$&h$!w_%!sc$8g03]O!xK$x!se$ZO2Q8Yg03]k!s6$YO2O4Q6Rg03^]!$77$!#N;O!$1pcLO2S8[!#g`&8\!saA8[!#gX0!$1mF!t0$]Q3@Q3LQ3CO2!$1j8!#^?&7t!#LF'!#Wc&!#LF&!#@A'o!z~8Q!z~@g03`RQ6!vc$!%C&%Q6RQ10O3O1g03bK!wEV8\!uw<8]!u\9!v8,6RO2S8^Q3@Q6RQ7oO2S8!$:l0!#7L4!#8C$E!#8C&S8`!#8F&S8a!#8I+b!#7r+c!#7r+d!#7r+eQ1o!}r:8e!}g$o!}g&f!}g5g!#4>,e!#8c?hQ3xQ!%LM-Q!tH6Q1p!#Zl%!#[}-5L!#P^$i!#[z+8i!%K`&20!~>%dD!~;'SQ!#[83!vV5F!#;s:!vM'!vJ'!vG,j!#[|'1!#7U48d!#[H$8k!tL/Q6Sf!%Jy/7S8l!s[-c!s[&mQ!s=0b!s=&n!s=1a!s=&o!s=1`!s=&p!s=/fE!s<&q!s<,3_!s2$BQ4C!%MA'6SO2S8rQ4!%M2&6R!~w$!%L&&0Q48O3!$/5%!%MV0!|J-f0!sJ,f2!#Z7'8rQ4_!sx$!#y`D!#pyD!#xB+!#m}:O!#n<UR!#]+/O6S8s!t6,]O8!#mfB!s+$!#xz&7a!vU&1Q10O3Q!%H%&S8t!#y;%!#}f-!#y/48_Q6Rf4f5!#D9%!#y1;!vd\!#8t97_!vEEb!#8w%7oO2!$'v5!t>9!vl-!t/G!#q|+!w>P11f1Q3@f0!tk%2Q8tQ3@f2!#r00!w66^!w6>O3O6O!#bJ&!~0-Q!%Dm,8qQ4nfEO1O6Q8pQ4}!#77&!#`0,8oQ4}Q!#7E&!s?/n!s?$!#7S%!#bt/2pO3S8u!#bt12p!#bt05A!#bt-!#bD$2o!#UyIu!%/L&8m!tU$!#8w%!tn/k!s?$!#9,%!#bR08e!#bs'!#9C&!sG4!#=S&!sG+!#bs2s!#=S7j!#=S5!#9\+j!$QM'8v!#9_7w!#6i+x!#</38eQ1s!#;4@s!#;4%y!t%5zQ!#:e9!sy2Q1t!#Ur$!#:e/7w!#:e${!#:e,{!%_G'l!#:e$f5!#9J/!#Tg$|!#:p48j!#c'&!#9R-}!#9R/!sc%~Q!s=0b!s=%90!s=1a!s=&1!s=1`!s=&2!s=,69!sI1d!#_i$93!ts/Q2efF!sb&4!#;I29!uZ/!%e`%96Q!s=0b!s=&7!s=1a!s=&8!s=1`!s=&9!s=,6;!sI-!%b62!tl$!v^4!sT&!#e0'!%P>&!u62!#;K%!%b_,Q!%bZ,5!uj$:!sX/!#;}&3SQ49!#<n'2|!$TOQ!#:~W4WQ4XQ!$T?'O6!#q-A!td$!#:X,!#q7?9:Q4_!u<S6i!tQ<6kf!%VVb6j!t+=l!#K3;4eQ!%U{35v!#84'6;f5O6Q69f9O6Q99!#86-!#h:%O6Q98!#86/!s?-7!#86/!#k+-2pO3S9;!#k+1!#8609!#86-!#k+3!#gw+!#g^=!#8cJ9;O1eS9<!u,%6!#8f/!uF-3!#8f/!s?,!#8E$3]!#8f1!s`-2!vY/!%Ch-5NO3S9=!%Ch1!#kR0E!#kR/uQ!#kR<;!#k'~!#k'&9=!vK$>O5S9?O6Q91!xn02vQ!sB%@O6Q90!xq0!up/!xq%A!up2!xq1E!xq/!%FO'!xDLA!tw$BO5S9CO6Q8~!xG0!tw+DO6Q8|!xJ0!sB+E!xM+!#7{$F!xP0!sM+G!#=u-wQ!#<p9w!#=v=eQ3{!#PT$3sQ1w!#<{$9H!#<{39I!#<{%!#xb/!t+6Q1xQ3{Q5t!t#%p+01h!#<Z$gf!#xb/8d!#w~$9JQ2!#xb28j!un$O2!ti$!#:f&K!#:f/!sc%LQ!s=0b!s=&M!s=1a!s=&N!s=1`!s=&O!s=,66!s2,!#>G'!#yQ'F!#yQ,!tg-P!sW'~Q!s2+90!s2-1!s2-2!s2,69!s2+!#z%794!t70Q!#<M12bQ8;!sF/!#yt'!%i&Q!#]b:fQ4h!#\X@4gQ4i!#\E:!#7h&66fA!#4<$!}o'!}['!|-'!{r'!{^$9FQ9GO6Q9O!#4l/!#v>&Q9N!~W1!s?,M!~T1!#yr,!~T%Q!#yr1!~T18!~T0k!~TSQ!#IW&9L!~N1!tn,J!~K1!s?+!~H&!#IW2!#y%5{Q!#I96v!#_f6!#Hg'Q!%cN+8hO2Q9H!%b<-v!%b<4!~J$!%b<$8y!sR/r!sR58z!sR,f!sR/n!sR6g!sR'i2M3HAR!vb$Mi2N2HA!s2$NQ8V!sk/j!sk6WQ7u!t?&S!sR/fQ!%eS97t!#kq6!sk$Q8TQ5FQ!$<p&!yF'p!$C7$9R!%\B1!%V:0A!$C+-2o!$C+Q9RO1eS9SO4!#eT%sQ2p!xo%!$>D&Q!%]|-!#=H$T!t`2!#=H0A!#=H/oQ!$'wP9T!t`$U!zQ'7s!#g6+!t`'!#Pa%7Q8M!$GB,8G!wO/b!wO;!$#+$5N!#vf$!#~N7O3e!$/Y'Kf6!$/Y$8?O6Q8@Q8A!$&=%p!#A''!$rA&Q3]Q!#A~%8J!$,W/!#;q$O6Q8HQ!$&n/!s?+!sx%2v!sx22vQ9B!}4$7Q84!uW-!$'1$!zT2!u3&O7Q3sQ7pQ7xO2!sZ-!$7j$!v376oQ!$B^$!sX$!$H;1eO7Q6t!w0-6v!s{-!$I=$!s{8uQ!$rz2!ss&a!sf-!$v{$!sf16b!sR+3dQ6XQ6_!#;w+6T!%#@$9V!#9x'f0f!$#}+9W!sR-Q!sR&XQ!s=0N!s=&Y!s=1L!s=&Z!s=1J!s=&[!s=1I!s=&\!s=/fA!s<$Q9W!#}Z%2efu!s9%!#;v'!$&}$hO2f0!u+&2f0Q2h!%]>+2pQ2hO3S9]!s:-v!s:&^!%^3/!s:%_!%^3/!s:%`!%^6/!s:%aQ4^O2S9bO2S9cO2S9dO2S9eO2S9fQ5TQ9]Q9eQ4^f0Q9]Q3F!t\&37!&NT$!#H=%6p-0f1!$7WAi2O;bv_unsignedi2P8bv_is_wfn101127!$E4$12O12P!#HZ$S9gQ2gQ2h!#342i2Q1X!sJ$Qf0O1Q9e!t|$^Q9d!t|&^!t|'v!t|>!%nK<!ta>h!ta9!t\/d!t\$_Q9c!t\&_!t\&3]Q!uI;!sf/c!sf$`Q9b!sf&`!sf&5NQ!tNGb!sf$aQ4^!sf&a!sf'P!tNG!s]$!s`$!$&?'!$E^$Bf0O!%tP-211!$E~/!sF:1!sF31!sF{Q4;Q9fO1eQ4;!%et%2hQ5QO3!s:339!s:$O2ftfrO6Q9\Q4}!$Xt'2h!|u'h!#;+%!$Xw/!s<$!%n84!~^$j!$I`/!$uN%!#Q^;4^Q2A!%r#8!$A1B9k!#<8OiO1eS9l!#C|$[Q4}Q!%8f&Q2hQ!s?'Z!s?$J!#9f&!u}-!#F,$m!u}2!#F,/9j!#h^/!ur&!tv%!#F2Km!#F2'Y!tZ$L!#?_&!ts,X!s?$N!#F2&!s?,V!s?$Q!#F&&!s?+6W!s?$!%:-%!uM1vO3S9n!uM3v!uM2E!uM;u!uMJn!%sX,6ZQ6^!#:a0pO2S9o!#:a,Q6E!#:b+p!#:b0!sS$qQ!s=0N!s=&r!s=1L!s=&s!s=,6KQ9p!%,x&EO2Q9sQ5F!xc,!#D-%9r!wE1pQ!#Be%9q!wE1!s?,o!wE1!s?+6Y!wE1!#Dq,!wE%t!#Dq1!wE05A!wE/!#Dq'!w@Lt!w@/\Q6]!u~'F!w50!#Qi+!v9&FO2Q6[!v9$!u0'!#<i'!#HZ$u!#ZP1!#HZ0E!#HZ/u!#HZRu!%w3%Q5JQ5Rfu!tT,5SQ9t!#>H0!vd$v!#>H0v!%uA/N!s73P!s7%!%uR$O2S9wO2Q5XQ9vQ9w!%uA%2v!%uA$!#65&v!%u?%9x!td,!x]'5SQ9TQ5TQ9=Q5TQ8<!tK0!#6C$y!tN05N!tN&S9zO2S9{O2S9|!%v}$9=Q9|Q5SQ8<Q9{!tf$yQ9z!tf&5N!%w%&!tj+5N!tj'}!tj,!zb'!s:/!{7'!s:/!{a'5X!zX-p!vM%9A!s+$;!vj1p!vj3p!vj-O2!v^'pO2!v\,p!tp'~!tH,!#7%&!t\,!#9z'9}g02iQS:0!s>%!s@$Z!s2$O2g03iWQ5R!sY'37Q5Rf0O1!y--pf1!tt/!|c$!s6-3]!s615N!s62P!s6$!uK/8Q37f2!u=$!%OT$!t5%!uZ$!#DJ&5RQ9~f3!#J?$!#=J&!tT02!tT22!tT2!s61P!s6$!tT-!sq/3!sq23!sq2!s61P!s6$!sq'!uE&4!uE2vf4!uE,v!uE$xf5!uE;3]!sU$!tB/!s61P!s6$!tB+!s_/5!s_2!s61P!s6$!s_%!ty&6!ty13]f6!ty+3]!x|$Yf7!ty;5N!sU$!t0/6!t0,!sM/7!sM27!sM&!tU&8!tU15Nf8!tU+5N!vP$}f9!tU<P!sU$!sv$!s;/9!s;$!t1&:!t12Pf:!t1,P!u`$S!ww'pQ5P!{N1!s7$S:!wm0!s:&!u_0!s:&!uc0!s:&4!#4G$:5O2S:6O2S:7!#4G$:1Q:7!s/$2Q:6!s/$3Q:5Q5XQ!s[$!#4P&P!#4P+!#4R+P!~`%f;!v;2!#D7$!uq%<!uq&n!$g''i2R2H!&u7$R!#H//1!#G#3!sFK1!sF{!s+$0f0O6O6O7!s$/Q6]e!%b=1G!%ZE/1!#Rc$v!%kl/\Q!%Z+05^Q!%Yv,w!%b^&!&-EA!$+S4!sA&0fx!%]p6y!%it<3!tt%x!%WG/q!tt3a!tt/z!%c=&!sG-d!sX22w!sX/{!%cK$!%cIA!uL>|!uL7}!%`>:g!t[24k!t[/~!%c^$!sE-5!sE-p+01@!}s$!%cb@!t{=p+01A!t~6p+01B!u%;m!tQ2Cf<O3g03kGg03mFS:8!$0A%!&t=%:9O1S::f=!sS$Q1!tD$B!&'<$Q!&Zmn!%,b$6hQ4Y!%,b%W!$t]B3@Q6D!%=S%!s9$!$%2077Q!#E$$71Q::O1S:;g015DS:<Q!s%%!$'8$2Q!%#L$!%=f':=O!&J_%g03mfS:>Q10Q:9O2S:?Q!sD$!%1?'!sM$O!%F+/!s9,!tK$AQ4>!%KZ0Q:;Q:?!%FtQ::!sZ&46!s],:8!sL0!tB$!t|$f0!%J+&g03nCQ:9Q:!$dX$6!u?$O<O<Q:=Q:=!s;'=O2O<g03o0!uc'Q5T!zQ$@!ut,@!vp&:?Q:9!{C'3=Q:9!vb$S:A!sG,1!%fa%Q:?!t|$!$Ax/!$>{%5KQ4Kg02BJg02C6!%Me$C_!s-%DH!s-&i!w_&g02EGS:BQ46!%1V'2O3Q!s8&{O2O3g02F0O2!zJ'O3!$FeNN!$C>r!&hg&!v\%C!$CA+!$V0V:CQ!&eZ/!%BH94!#97$!$D&LXg02G:S:D!t3$!s+-4W!%HC%YO3Q7VO3!%7NI!s+$Li2S4__p!zE%S!xb-T!$Db$!y?$f0!y_-:Af!%tR%!sA$1!|y$!$Dk4!s+$S!#5%$46f3!z$$Q:@f3f4!$D{/Ai2T!&jP&1!s8$Ti2U4z!&jp&Ui2V4H!s4'VO4O;!#73?>!#73AD!#936>!#70,!&7+B?!t/BE!t/7?!t//!t,@@!t,BF!#9C9G!%yb4!t-8A!t-B!&>A7A!t'%!sv7B!sv=1p+01H!sv7Bf1!#<BAD!$F:6:E!tx/J!v$:K!v$4!t',!sh+3!sh;fE!#M9$!%tn=G!vaBM!tg:N!tg/!&$+$!t%3F!t%=5p+01L!t%:Mf5O3f1Q:0!s7+Ff5!#Kn$O4O4i2W3K1!#9z$Wi2X3RUN!s3$X!%4t$!#G|,12!s/$!#hC&i2Y3r!s`&Y!sS+1!sS,12:!sS$212Gi2Z2K!#</$Zi2[3M1!ud%[!s_'1!t4<\3M1!#<o$\!t47!sS1]2M!sR%]!sRE^2r!t`%^Q!#He$!z5?2!#EN>w!yE7x!z+1!#5`,6eO8i2_2K8!sC$_i2`3L1!#_n$`!v/Ea3L!v\&a!sS+!u[<b3L!v\&b!v0Ec3L!x?&c!sSEd2r!u6%d!v]$5!v]B!&&@8e!vX7f!vX@!vR%!vKI!vDI!v=I!v6Ke4RUN!tt%e!szHd!|KEf2K!sX%fi2g3A!yB&g!}YEh3A!yB&h!yBEi3A!yB&i!u]Ej3A!yB&j!sSEk2r!s2%kQ!&Zh$!yBD!&<`5:!yB7;!yB@Q35g03oRO6i2l2Hs!vn$li2m2H!%Ty$mi2n3H!vA&ni2o3H!uy&oi2p3H!uY&pi2q2H!s?%qi2r4Hret!s4$!#WG$!sf%3i2s2_H!s2$si2t4C10!xw%t!~4Eu4C104!s4$u!wqEv4C1!s4&v!sTEw3C9!#Yo$w!sSEx3C9!uF%x!sSEy3C8!uY%y!sSEz3C8!uX%z!sSE{3C8!s3%{!sSE|3C7!uW%|!sSE}3C7!uW%}!sSE~3C6!uW%~!sSD303C6!uW$30!sSE13C6!s3$31!sSE23C5!uW$32!sSE33C5!uW$33!sSE43C4!uW$34!sSE53C4!uW%5!sSE63C4!uW%6!sSE73C3!uW%7!sSE83C3!uW%8!sSE93C2!uW%9!sSE:3C2!uW%:!sSE;3C2!uW%;!sSE<3C1!uW%<!sSE=3C!#4B$!%{]&!sS?>2C!uV%>!sR'!#7/;3?2C!uU%?!sRE@2C!uT%@!sR=i3A2HCpB213Ao").
Qed.
End ISTRNCPY.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress_fuzzer_both.

(* [comment removed for export] *)
Definition both_istrncpy_entry : word := 0x7024c.
Definition both_sealed_src : Z := 0x119e7.  (* [comment removed for export] *)

Lemma both_istrncpy_code :
  code_at TgtO_zlib_uncompress_fuzzer_both.M.loaded_segments both_istrncpy_entry 0 istrncpy_words.
Proof. unfold istrncpy_words. code_at_vm. Qed.

(* [comment removed for export] *)
Lemma both_sealed_src_img : forall mem,
  (forall i, (both_sealed_src <= i < both_sealed_src + 9)%Z -> mem (Z_to_bv 64 i) = None) ->
  rdn TgtO_zlib_uncompress_fuzzer_both.M.loaded_segments mem (Z_to_bv 64 both_sealed_src) 8 = Some sealed8
  /\ rdn TgtO_zlib_uncompress_fuzzer_both.M.loaded_segments mem (at_ (Z_to_bv 64 both_sealed_src) 8) 1 = Some [Z_to_bv 8 0].
Proof.
  intros mem Hnone. unfold both_sealed_src in *. split.
  - rewrite (rdn_ext _ 8 mem (fun _ => None)); [vm_compute; reflexivity | u_norm; cbn; lia |].
    intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Hnone. revert Hx. u_norm. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  - rewrite (rdn_ext _ 1 mem (fun _ => None)); [vm_compute; reflexivity | rewrite at_u by (u_norm; lia); u_norm; cbn; lia |].
    intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Hnone. revert Hx. rewrite at_u by (u_norm; lia). u_norm. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
Qed.

Theorem both_istrncpy_sealed : forall mem0 (dst : word) rom regs (ret : word),
  (forall i, (both_sealed_src <= i < both_sealed_src + 9)%Z -> mem0 (Z_to_bv 64 i) = None) ->
  store_ok TgtO_zlib_uncompress_fuzzer_both.M.loaded_segments mem0 dst 4095%nat = true ->
  (bv_unsigned dst + 4095 < 2 ^ 64)%Z ->
  (bv_unsigned dst + 4095 <= both_sealed_src \/ both_sealed_src + 9 <= bv_unsigned dst)%Z ->
  ret_ok ret -> getr regs 1 = ret ->
  getr regs 10 = dst -> getr regs 11 = Z_to_bv 64 both_sealed_src -> getr regs 12 = Z_to_bv 64 4095 ->
  exists regs',
    msteps TgtO_zlib_uncompress_fuzzer_both.M.loaded_segments
           (mkst regs both_istrncpy_entry mem0 rom) (mkst regs' ret (wbytes mem0 dst strncpy_sealed_bytes) rom)
    /\ regs_agree (fun r => In r istrncpy_clob) regs regs'.
Proof.
  intros mem0 dst rom regs ret Hnone Hok Hnw Hdisj Hret H1 H10 H11 H12.
  destruct (both_sealed_src_img mem0 Hnone) as [Hs Hn].
  rewrite <- (at_0 both_istrncpy_entry).
  apply (istrncpy_run _ _ mem0 dst (Z_to_bv 64 both_sealed_src) rom both_istrncpy_code Hs Hn); try assumption;
    unfold both_sealed_src in *; u_norm; lia.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
