(* E24b, IbA_Tab1 (       ): inflateBack's TABLE arm, the header (          0x1a4; NEEDBITS(14) loop 0x1b0-0x1f8
   with PULL; the counts and the "too many" check at 0x1fc). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Tab1 () := KReplay.lz_vm "#$5`I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!w>D1!w>>Z!vq/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2lt!uO@1!s`<3pow!sC<6modulo!tE>e!t#=sub!xZ9or!u@>3add!veZ6MemRel4cellC:!siU4D17b3D6U6Segs6u8s6u_segsK!|R;3nat!yK4!sE2!yNB;bv_unsignedC!xh8notK!}{C2!}&>N00!tQA5bv_eqK!}N;1!te86eq_ind!~+:x00I!~+V6CatSim6msteps!~pcmkst!xvg7s6u_rom!t\W7CatExec6wbytes!#6j:?!s<26BvBase=Z_to_le_!sc%!|B<mul!#86;4bool00!|bZ9!#4I$Tac6reg_in!zI<4lis!{s?!sF%1K!tvA2!u[<=pow_le_mono_rI4!sM&9micromega:ZM!s1';!sb%!u]$!#9h3!ta30K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!||5!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!y|B1!sxA=!sx0C!xo<4find!yT@2!y6F8!sJF5!sJF3!wyE2!wyI3!};<>pow_pos_nonnegK!ve@!}<0!tIE5Psatz06!sOK2!tLN1!wl@!vXF7!yh,5Lists7ListDef6Forall02I!#@CY!#6_$8sidecond!#7P[!so+c_denot!#8?c3mkEC!#@i;app!#9IdNoVals!snd2F!#:}d3F0'K!x1j1K!#Mi?5Instr;branch_!sX$2K!#JXc4e!~@%!soj1!v'k5!v'T6!u:k3!u:k!sob6region!y-V!#8FF7!#7{H1!#Hy75False!#3{[!#Qp-e!#Nva<cell_read_at!#K:78!#K:$_r!#Qg<of_nat!sF<9mod_small!#=l5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!uv9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#Ep;3na!#Eo8!#<O14!#OR_3rdn!#S'C1!#N<Rbytes_le_to_Z!u9E!#Am<7add_0_r!#?'B1!#>:`9scs!#>;i=!t`%_o!{h$!#Ur73and!#3\9!#^p$!#='d7pins_ok!#Lf<prod00I!#9#i0K!t7A1!#5}evv!v5d8vb_go!#Apf8f!spk7rg!sp$I!#;pg!#G'a7flat_ok!#F=<snd!t1a6sok!t0@fst!#3vJ>Riscv!sE+8store_ok!w[d>symex_!sv'!}b3Peano2le!#ee44Znat5Nat2Z6inj_le!#8TA7!#;v%!#=0<to_na!#4Gd8!y~&!zpe;!v;&oundC;!ssU!#a]$J6B8IbA_Tab13FXG5itE_C!tkd4RVal!#EL`9sym_state!#IC[!#5w3@!#F@F5aluop!#G[[!tC4<!#oA?3!#3xasentry00K!smh1I!wzk!#5Ya3run!|1e!uK$!t_%!#5@;6length!#7Xaregs!#5I\!wL+_reg!#:kechang!#L?[!so-sr_pins!uMa5sr_i!#:Nbinv!v~d4s_pc!sia9mem!#Ez_!v2+_log!#tc9x!#tc98eq_tra!wVc6sr_ge!u7[!#56-zaluC3!#wC$7tactics<f_equal_help!#K<D5!tUW3J6S7InflMem>zalu_sll!#Rw%!#=X::pow!#fv%!#>K59SatDivModCZ_mod!sP&!#gO<!#fR75!sOK7!sOK!#fZ>3Pol!#gm7!sG0!shD1!#ZCE!#JXe6szwrap!zy^Aux>!sk%32!x[&!#A-ltab_H!svrE".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* the code points: NEEDBITS(14)'s head, in()'s return, the decode, the order loop's head *)
Definition tab_H : Z := (addr! (AddrU.f_inflateBack + 0x1a0)).
Definition tab_R : Z := (addr! (AddrU.f_inflateBack + 0x1b4)).
Definition tab_E : Z := (addr! (AddrU.f_inflateBack + 0x1ec)).
Definition tab_O : Z := (addr! (AddrU.f_inflateBack + 0x238)).
Definition itH_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x1a0))] [].
Definition itE_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x1ec))] [].
Definition itO_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x238))] [].
Definition itD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition itI_C : cfg := CFG [] [] [ELit AddrU.f_ib_in] [AddrU.f_ib_in] [].
Definition itF_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x115c))] [].

(** bits >= 14 at the arm: straight to the decode *)
Lemma tab_skip : forall (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 25 = zw bits -> 14 <= bits < 64 ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TABLE)) M s6u_rom) (mkst R' (zw tab_E) M s6u_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R bits H24 Hb.
  unfold pcb_arm, tab_E. cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symex s6u_segs itE_C 5%nat [true] (@nil (option expr)) [(25, EVar 32%nat)] [(32%nat, 64)]
    NoRegions [bits] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x194))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits <= 13: to the loop head (a1 = bits) *)
Lemma tab_head : forall (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 25 = zw bits -> 0 <= bits <= 13 ->
  exists R', msteps s6u_segs (mkst R (zw (pcb_arm TABLE)) M s6u_rom) (mkst R' (zw tab_H) M s6u_rom)
    /\ getr R' 11 = zw bits /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R bits H24 Hb.
  unfold pcb_arm, tab_H. cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symex s6u_segs itH_C 5%nat [false] (@nil (option expr)) [(25, EVar 32%nat)] [(32%nat, 14)]
    NoRegions [bits] NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x194))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop: one byte from next, back to the head (bits <= 5) *)
Lemma tab_step_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 11 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 5 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_H) M s6u_rom)
                (mkst R' (zw tab_H) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 11 = zw (bits + 8)
    /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte H2 H8 H24 H11 H10 H9 HFR HFRa Hh Hb Hhv Hnx Hby HnF Cnx Cby WN.
  unfold tab_H. symex_pc_lit.
  assert (P5 : 2 ^ bits <= 2 ^ 5) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 5) by lia.
  symex s6u_segs itH_C 20%nat [true; true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (11, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^5); (35%nat, 6); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1a0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's last byte (6 <= bits <= 13): to the decode *)
Lemma tab_step_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 11 = zw bits -> getr R 10 = zw have ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 6 <= bits <= 13 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_H) M s6u_rom)
                (mkst R' (zw tab_E) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Tab1 ()) [] "#'0~p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000g002]Q!t@$3IS1?!t7$!t/&@O1S1AQ1:O2S1Bg003nS1CQ!s%1g004LS1DQ!t@$4fS1Ef6g005hS1FQ1Ag006KS1G!t#/Hg006iS1Ig007ES1JQ1AQ1HO2dO3O2g007hS1Kf5O1O3Q!t%$Q1Ef7Q!sw$Q1G!uC&LQ1IQ!sc&L!sc$S1MO2Q!sa58!sa-?!vm'?!t^+NO1S1O!s2%P!s{-P!s{&Q!s{89!s{1@!sf%R!sf-R!sf&S!sf%6!sf1:!sf-2!sf+T!sf-T!sf&U!sf8;!tN1!x}$VO1S1W!si-W!vs&Q1KQ1HO1S1XO3g008mS1Yg009HS1Zg009dS1[f;O2Q1Zf;g00:BS1\Q1H!t,'!s%/!vU&]!s,%^O1S1_O1S1`O2S1aO2O2!tt$Cg00:_S1bf<!sl$!ze$cO2Q1[O3Q!tM$;?S1dQ1[f<O2S1eQ1Zf<Q!tF$f;O2!sp%YQ1d!sf$!wm$ff<O2Q1d!sz&?!s=&gO1S1h!sW+Z!sz&!sw-!sU$!tz$iO2S1j!t'23O1!sW+g00;[S1kQ1a!sB'O2S1l!sY+!tw'G!yb'8!v%%mO1S1nO2!{'$<8S1oQ1dg00<RS1pf>!ss,Q1pfB!sf-!s%%!x+$qO1!s$%S1r!t?%d!sT6?!sT$!sQ,sO2f>!tG'oS1tg00>2S1ufEQ1pfCQ1r!sB$??S1vQ!s%7g00?^S1w!sv%xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~f?O5Q1tQ1ufFf@!sg$wO1!s<%:!vt'pfF!tE'@=S20Q19f0O2S2!uw$ZQ21!sJ&s!xY%g00@gS2!yS%>fIf1O1g00A@S23Q1=O1O3O1!#4e$i201xpB1120g00AbS24Q10f0O1Q10f1O1!tR$DQ10f2O1f1f0!|H&CQ20f3f2O2!s/%1O2O3S25!s}%!sI,2f1!sI%2f0O2!sc&0f3O1!sA$3!sV%S26Q25!sB&4O1!t$$3!#6X'B@f2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S27Q!uR426!uq$1!s+$2!s+$3S28f0Q1!#4C$9!yC42!}u-2!s51!z/,29!yi,!ys-2:Q1IO3S2;Q1KQ2:O1S2<g00BdS2=!vN$:!~P'Q!xT$Q2;!v[$!s1$<O2O3dO4i241HpB2124S2>!#4u&!t{$!t/$Q1J!s2%O2dO3Q2<O3S2?g00C>S2@Q1:Q2;!#9[$CZS2AQ1B!s%$Yg00D4S2BQ1ug00E8S2Cp,2fxfJf1fKg00F:S2DO5Q!s>'0Q1K!v>-!v;/!s8'!v#;EO1S2Fg00GFS2GfK!sp$pfI!{M$!zk$HIS2HQ1~Q1pfE!~N,!yY$2DO5O3!zX':Q1Ef0!#7j&L!w%&IO2S2J!s~&Hg00IFS2KfD!#5k%GO2S2L!sv$1!sq;P!sq&MO2S2N!sq&GQ1L!s[?T!s[&OO2S2P!s[$kfF!u7-!s`$0Q1AO1S2QQ1Dg00IcS2Rg00JCS2Sf0g00KKS2TQ2QQ2IQ!s/&O!s/&!t7&R!t7&U!s=1GQ1OO1S2V!sE$!sB4qO1S2W!sB/2Mg00KkS2XQ2QO1S2YO3!s$-2g00LKS2ZO3S2[!ug,!~6$S2\Q1EfL!~\%!#3X&51q!|Y$5!#4<$O2i262R'!}>$6O2i271b!s3$7Q27Q!|}12E!uM&]Q2FQ!{|&E!{|3]!{|,F!{|&!{w'^!{w1E!{w-E!{w&FO3S2_Q!{r&]!s+$!{m,Q!{h$!{K+KQ2;fLQ!{_1f1Q2GfL!y%&J!zt&Q!zo+F!zoB!zW+IQ2KfE!zR&H!vN&!yr0!z7+H!z76!yw+G!yw22QQ!ws+!wj%M!wj/!we1!w_'!wZ%g00LkQ1HfFQ1hQ2Xg00MRS2`!}L$N>S2aQ!s3'^S2bQ1C!s3$O<S2c!s3+ZS2dg00P>S2e!s;'PiS2fg00QHS2gQ2gg00QhS2hg00RHS2i!#@v$S3S2jQ1CQ1[O2S2kg00SVS2lQ!s<&HO2S2mO4g00T=S2nO7S2og00T]Q!t9&Q2hO2S2pg00U?f0f2Q2=Q!|m$V1S2qO2S2rQ1D!s9&Qf0!#:c$qO3dg00W!z1$1[f1O3O4S2si284__ff!yw$8i298__varmap!s8$9i2:5__wit!s5$:!#Ai$!tv&tf0i2;7__arith!sG$;S2up-0!{3$X!vh$Q!vp,W\S2vQ1C!|j%wQ!vp,X:S2x!uX,fQ!va$Q!v\$X^S2y!sB:YBS2z!sB7f3O6S2{Q2d!sD7Q!wU'YfS2|!v0$3O2S2}g00ZIS2~!wU'hO2O4Q!wM$30O7S31Q23Q2gO1Q30O8Q2pQ2s!vY%!vM%!vD%i2<4__x!#==$<i2=4__p!s4%=!v<&1Yf1Q1df0!t3$S32O2S33Q1df1!s8$!{0-<!s+$=f0Q1dQ1ffGO2fGf:O3!w8%O5!s>$!|r$FO2!#FD&!s|$4O2g00[0S35Q1HfGQ!wd;Q!wU,Q!wP9Q!wK9!w$@!ve'fO2S36Q2~Q2}!vn+7Q2{O7S38!vq+!sqAk!sf29!wF=!w>%!w6%S3:!w9+!v_&0O2S3;!zD$3<!s:$[!s3%=!w<5S3>!w?$f!vq%fHf;!w?+4!{t&2LO2!t2'CQ2TQ2`g00[XS3?g00\DS3@!z,%\mS3A!sM$xO2S3BQ!s?$Q!s:&!#GC$O2!s6'wO2S3CO3O3g00]VS3DO2!w~'O3!|f-^BS3E!so$!s+$!|r%!yg$Ff2Q!#4s%O4f1!s2,!x[D!wQ@!|A%4O2S3GQ2~g00^`S3H!sB$mQ11Q1gO1O3S3I!wt&!xQ,!yrQ!~:94O6!toB}Q2lQ3G!tL&!tN/!s]F!u''O8!yxCi2>4__x!#9Q$>!~>1C!~&%34O2Q1Yf3Q1Zf1f!#Qb%Zf2!s@$!z-+!z41>!~P0[fJO2S3J!~B&IO2fJf2f=O5!zF%Q1ZfIQ!~J&_CS3Kg00_dS3Lg00`mS3MQ1ufMg00b4S3NfLg00c9S3O!zl&1CfK!s-%!{3$!s7$J!s-&I!s-&H!s-&G!s-&FQ2X!ya%!#B+-3g00cVS3P!s0$d^S3Qg00ebS3RO4S3SO3S3Tg00fgS3UQ2qg00h0g00hbS3VQ!#Q#9!s%a~O1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1O1S3oO1S3pO1S3qO1S3rg00ikS3sQ1[O1O4S3tQ2TQ!wp$k4S3uQ3VQ3nO1S3vQ1rQ1~Q!v7%!se%wO1S3xO4S3y!s]%Q!ve'l=g00loS3zQ3xQ3s!#Ag'1O2S3{!s8$HO1S3|O4S3}!tC+n8g00oAS3~Q3xQ1[!s^+3S40Q3~Q!tV&sO3S41O2S42!tH'u!sX'!#4f$!tw'wO1S43O1S44O4S45!tw-Zg010H!uY$pO1S46!te$fO1S47O4S48Q2XQ3L!tL%9O3S4:O3S4;O3S4<O3S4=!#:[~!#:[4kQ2l!#9h,4>!#:P$4?!#3U&g011:!t#V}g011^S4@Q2k!#3s&6!#:mH!#:j,ZQ1[f0O2S4Af!wa$B!#Je$f1Q1[O3g012E!#3g9=f0!#3<$1jO2fIf<!#:r&Q2!#_z'12bS4CQ3SQ3rO2Q!s1&!zx&2O3O1eQ!#3a%!s@$tO4eQ3K!x[$TQ3yQ4<g013gS4D!sK%1pfKQ1rO2Q1~fGfGf7g0152S4E!#3`$1C!u6&Hf0O3i2?1z!uj$?!xaC!#7zA4@!x3,!w%AS4F!tT,0f0O3!vR%S4Gf0fHO1!#6o&bfG!#BF%2KQ1Lg015PS4H!#3u$4IO2S4JO2S4KO2g0160S4LfGQ4Kg016SS4M!#?r&[fGO2S4NQ1Z!sF$O2S4O!#as$!s;'!t5-Q1LO2S4PO2S4QO2S4R!t,$7>S4SQ4NQ4O!s+$Rg017gS4T!s4$NQ!yK%4NO2!y'$8MS4U!#:A&Z!u`$!ut$0!s4%!xj%92S4V!#:Q$0O2O1i2@1y!sM$@!sS%S4WfGfG!#Qz$fGO2Q4KQ4Qg019PS4X!t-'!s%/\!t:0!s19\!sS&!s}$g01:6S4Y!td+:YS4ZQ1\!td&4O2i2A1m!sc$A!s+$3S4[Q1H!vQ$!#LY$HO2S4\Q4JQ4PQ!tg82K!tgE!sJ$!tg+Q!tb'Q4ZQ2K!t],!tX1]!wz%!tX'!x'$^Q4I!yH%;=S4_g01;bS4`!t\,4HQ4H!tT:4`!tN'Hf0O1!t>&0S4aQ1~Q1LQ4^O<S4bOBOBO<O6Q1!#I_~!#I_5!#i{'4c!#H|04d!#BYEg01<AS4eQ1CQ!#D|/_!#8a$fQ4cO3!sy+g!#C^-!u&939!#CxG!t:+9O3S4h!#De'!#79B!uj$!#m1/0O2S4iQ1Zf0Q1lO2S4j!~,%3=!|\$!#mz,8O1S4kO2S4l!#WM$!#7J+f0fHf;O2!#K-&O3!#8m$AQ2aQ1=O1S4mQ4m!#Xx&;Q4mO1S4ng01<dS4oQ1uf!#YO%Q4CQ3NfMQ!#Cu-L!#Cu2K!#C}D!#Cu6Q3PO3Q3QQ3RO4S4pQ3vO2!#[u&1~O4g01=eQ4m!v6%q!#j{&g01>GS4rf0O1Q4CQ4pQ3xO2S4sO3O2i2B2bs!w$$BO2!#9[0y!#9[0}Q4;!#>Rr4d!#=}%t!#JTImQ2~g01?DS4u!yk&4cO3S4v!#Jg'!#=pP4i!#=f$w!yp$HQ1pf1!|j/x!#Uu:ZfH!z4$!#Q\-Q1d!#=R&|!#=]+{O2!vy3}!vy042Q4:Q!#=1-o!#qc%H!tY,Q1pfLQ!#t-/LQ1sO!#os$!#4L$?f8!#h#%[O2S4yg01?gS4zfGO1O6!s}+!tg'!xu${!t10!sA'vO2S4|!t=0Q4|!t>$!s1${!t1$!uO442!uO15Q49!uO/2AQ!|\/4nQ!|O%OQ1K!#s%$!#TG%4Q!{$,Q!z{%fHO3!u^&B!uf'Q!#@~%fG!s`'fFfFf6!tB&!#?H,G!#?H$!s[%FQ4Gf0fG!#?K-F!#></4H!tY+1S4}O2S4~O2S50O2Q4LfFQ50Q!#?A-FO2S51Q1Z!sA$O2S5!#z6%!s;'!#?A/!yu+53O2S54O2S55O2Q4SQ51Q52!s+$5Q4T!s/$1!#?<%51O2O3Q!#?7<4WfFf!#ia%fFO2Q50Q54Q!#>`^!#=x'4\Q4~Q53!#=m_!#=<'4^Q4}!u~'Q4_Q!#=+Ka!#Lr'!sd'!#>0%!vr,6O<!#='w!#;#H!#=4%n!#cT+57!#<'t<!#=2'!#<$O!#L2$58!#;{%nO2S59!#;{7L!#l?&!#;p/Gf:!#;p34yQ!#3h'!~>;!#;g's!#3>$!~G@!#:D%44O2!~P/!#3o05!#3o0!#R,'!#:@[!#dJ,3!#9<P!#c^%ff1!#gq;fJ!#cX$Jf=!#8z447!#8z'46!#6Q48O4eg01@H!ub%O2O6!s$,g01@iS5:!sU+!#UX%tQ4=O3O4S5;eQ5;g01B1!s?$!t#$NQ4p!#w\$3L!vZ$!s/%!#V>&!#Vv+!#Wc%Q!#XR+t!#V6+!s$,S5<f0O4Q!tV%NQ4pQ5<O4S5=eQ5=g01C@S5!$#F'EfN!#y=&HQ1IO3O2S5?Q1KfM!#{S3NQ2IO2S5@Q1Kf!#WT$5A!sH3MO2S5BQ1KfK!sH%C!sH3UO2S5D!sH-E!sH3OO2S5FQ1KfJ!sH%G!sH2!u$&W!u$+HQ1XO3S5Ig01C[S5JO2S5KO2S5LO2S5!tc$NO2fGQ5>Q5AQ5NfF!s1$CQ5MfE!s1$EQ5LfD!s1$GQ5KfC!s1$IQ5JfBQ1IO4!s$,!t],!vJ$!#EB%N!#EB/M!#EB2L!#EJD!#EBD5OQ3v!#x~2!wX$Q4CQ5OQ3VQ3oO1S5P!sL4B!sL,!{B$1S5Q!sG0DQ!s72F!s~-r!sv4H!sD-|!sD&5J!#yu&O2O2S5ReQ5Reg01D7Q5OfNQ2Tg01E@S5S!#G6$E`S5TO2S5Ug01FiS5VQ1CQ5TQ1HQ3vO4Q2TQ5UQ!s=,LQ5P!s=6PQ46!s=6R!s=9TQ3r!s=6WQ3|O4Q2XQ5U!|d3WO3S5XeQ5XQ5>!#7j+NO2S5YQ1ZfNQ1aO2S5Z!#7j$!sH+!z;$[Q1ZfMQ34O2S5\O2S5]!sK0!ze$^Q1Zf!#?y$2Q!$>=%5_O2S5`O2S5a!sX0!{D$bQ1ZfKQ1jO2S5cO2S5d!sK&3JQ1ZfJ!tb&eO2S5f!sf0!~%$g!#^L%nO2S5hO2S5i!x1$S5!sx$kO2S5lO2S5mO2!{u$YQ5Z!#7}[!#aw+Q!#ttK5n!t=&4BQ!#tV75o!#Ix$O!ua$fOfC!#7|&!#dcs{!#>VF4f!#?R'pO7S5q!uj+5p!#M#Qf1!#>Z%!x2$rO2S5s!#>W%!s8$t!#L|9Q1[fO!v&1O4!x,$]Q5m!s/$[Q5\!v>s39Q2{!#B=,!xRMu!#Oj+58f1O2!xY:v!xY%N!#rp%MO2O2fNfA!u\'f3!u^&aQ5l!s/$^Q5`Q3:Q!#zl&M!#>:$Mf@!y<d!$%J,!#EaK5_!#Ea'!#@eP!#vE$!sf$!$%X=M!uQ1!v'&dQ5k!s/$bQ5cQ5nQ!|A'L!#i}$Lf?!|A~!|AF!#^2/^O1!#^&+5w!yf-5w!|N[jO2S5x!#yw$1!s5$!|H>L!v11!vc&fQ5jQ5>Q3JQ5e!#5X\t!|+Vy!#5X&w!{}:z!x=%K!#XR$Kf>!x=~4gO7S5{!#5'_4!wV$|Q!#4o:!#b5+K!uF1!wR&iQ5J!s/$gQ5hQ5uQ!~w'JQ1n!#IP0!uxv!#PQ/57!uuU!#OL$!zH$n!zH:3J!u;/O4!#EV6!#=_%g01GIS5}Q3NfO!#EX/N!#EX2M!#E`D!#EXE~Q3nO2S60!u<$Q6!#:>$!#A'0Q5}Q5~Q3oO2S6!$QE%6!$+C$!sO9pO2S6!$+Q$Q62!#5~$!sO8qO2S63!sO&3Q!$Vf,!sO2wO2S64!sO&4!tr=43O2S65!sO&5!#V+$2!#FG266eQ66eg01HNQ5~Q2TQ5S!#Xx$O2S67Q5V!#Y-%3nQ1a!#E2$!s=0oQ34!s=6pQ5_O4S68!s@4qQ1j!sW6w!t,843Q1nO4S69Q2XQ67O1S6:!#F?/6;O2S6<eQ6<Q1IQ5JeQ5Jeg01IXQ3NfP!yQ0O!yQ3N!yYE!yQDQ6:O2S6=eQ6=Q5>g01JbS6>Q1ufRQ3NfQ!tQ0P!tQ3O!tYE!z|E6?Q5Vg01KkS6@Q2RQ41Q2ZO4S6AO4S6BQ1YQ!ta'!sR$Q!sM&0!sM&CO4S6D!sM<1Q2qO4S6EO4S6F!#Gr$6G!#Gc$!z4%1pfPQ1rO2S6HO2S6I!s>$!s;$sO2Q4lO2S6J!#H2f!$>UE!#l#'!#^h%!te$KO3S6L!#<q&6M!#58O4B!u^,1!sw&NO2S6O!#l%:Q!#I/$QfE!#5F&S6P!uv\!#H>,!uv@!up3sO2S6QO3S6R!v7$!#uc&S6S!uvP5s!x>&1!sz&T!xA&U!#?Y=Q!uv'S6V!#8A+!#4V&!#lx$6?!#lx$6W!vt&XO!#l{&6W!yR,O2S6Yeg01M2S6ZQ6?Q41O2eQ2Rp-0g01N8S6[!zl&6AO3g01NUS6\!{2'g01OZS6]!sI-S6^O4Q!ss%6^O2n!$_O&20101eQ6BeQ5>Q6DQ6G!#l[%LQ!#ID&!v+&M!#o@,!#xF&012?!#Hs%1!#pR&!sK0Q5yQ!#@k&M!#@k$!#I/f!#@L,!y9Av!xx0!xuQ|Q1dQ4x!u>$!#@tB!#I,4!v'%[O2Q4zfL!#s7$!x}5xO2S6_!#r\%!xz'_!w04e!x&&40!xw+Q!xr,CO3Q!xm,Q!xh,CO3S6`!xh,`!xh6D!xh%F!#Bo%1YQ6IQ6JO!$lh'r!{l&aQ!$Sa%1P7S6b!t=%1KQ6H!#{x%Q2qO3S6cO2Q!#C6n4>Q5p!#laD6MQ6S!#l+K4AQ5r!uZ%6OQ6U!#ka3QfE!#ka&!v>$aQ6c!uJ5!$Jr$!uO,!zJ?6KQ2~Q6QO!$75@Q6af0!tG%g01Q7!xE&HQ1~Q!#6S~!#6S/6L!#6S&LO2S6dO3S6e!|Y^!#6P%Q6N!sx$!|a:Q!#69&Q4Mg01RGS6f!#tN+~!|/&!#tV%!th%gQ4U!#Av%6fQ4HQ1dg01R!#u,456!$3-,!x7a!$2?$6d!x7Dg!x7'O4Q!$rR-Q!#8M%hQ!$rF/Q6hQ4I!#F+$f<f1g01S!#sq'pfR!s\&i!$dO$f1O2S6jO2S6kQ1ZQ6j!si$i!si$S6lO2S6m!{H&!sG1!#t;&S6nQ4SQ6kQ6m!sJ4!#x},LO1S6oO2S6pO2Q4VQ6kO1!#{~?Q6jQ6j!#yA%6jO2Q6lQ6p!#|%9pQ!#|%Dp!sS&!$9z41p!$9z8Q6iQ6i!tR'iO2Q4IQ6oQ4b!#zj$f0O4Q6n!s~'!y#2!$VS%F!$V7O!$93U6LQ2~!$VT&!%+,%2S6q!#@I'r!sfBqQ2lQ6e!}L'!#5}D!swIRO!#{UJ!s+$>!x:'!zk'0!zk&sf!{H%f!{G%s!z;+!sQ&6Nf!$Ul'6TO2!~u6>f0!{X&3O2fT!$yQ$212;i2C3Hx!|q%CO2i2D2Hx!t]$D!yM%O8!#Sp&6Y!s+$!#:a%Q!#:\-XO!|w$jQ1kQ1s!$7h%!#:k%!#<i%!#<I+41O4!#<n4E!#<n:EO3S6t!#<n+t!#<n5Fe!#Up'g01TJ!sm+!#QV$!sp$O2S6uQ6AQ2TQ6uQ6C!s/'EQ2XQ6u!#MG&S6vO4S6weQ6wg01UTp,2fxQ1ug01VaS6xQ3bQ2TQ2RQ2q!s/4Z!{l$R!ss,yQ2TQ1;Q5T!vB$X1S6zQ3xO1!s>-Q6zQ44O1Q2X!s9'!sg%S6{Q5WQ6;Q6vfR!#OG%Q!#Ox2P!#P$D!#Ox6S6|Q3P!#Oy$Q2:Q2<fSQ2Dg01Y7Q3sQ2EO1S6}!vb$TQ3V!#8Z$!s4,!$3R&!s9'v!sB-y!sP0z!s40{!s40|!s40}!s4,zg01ZAg01[JS6~Q44Q46O3Q5PO2!sI'|!s/%g01\6Q1GQ17O1S70Q3zQ3rQ3sg01]?S71!~q%1!|A$!t+'Q!$V=%LO1O2S7!s?'47!t\,3[!tj/3\!s40]!s40^!s40_!s4+46!s=-a!sK0b!s40c!s40d!s40e!s40f!s4+!u'+3VQ3h!sK0i!s40j!s40k!s40l!s40mO!zC$!z@$3!s$aS73!#{+$]]S74g01^dQ!$]++{O4Q2XQ74O1O3S75Q1vQ43!tZ%!#\52!%4,1!s%~!s%am!%'J,76O1!s$ES77!sKE!s$AS78O1S79!#^a5oQ1GQ!tW$!sB'!#_E8GQ7!|G$:!sj6wQ!t%-69!sF31w!we&7!%9Q$7;!sj5!#Dt&!sB8x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=83W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=%!#gf0!s$c!t4$@Q41!s/'0!s8-XQ6@!#5f$<!sR'!#@L$6@O2S7=Q!#e7$!s]%4!~5$XQ7=O1O3Q7<!sU&!s%&TQ1CO2S7>Q4`O2S7?Q5TO2S7@Q5VQ!s4$!s/$>Q4`Q5V!sV%!$kX$O4!$@X-!#ks%!s^BvQ1rO4!#Wh$3x!tg&@!#9;%9S7AQ5<Q2=Q5Sg01_kS7BQ2a!$<b$2S7C!sy$!s9+Q!sU$O4S7DO2Q1DQ7Cg01a5Q1uQ!#B]%qQ6yQ6{g01b7Q2:!#A[$g01cDQ1CQ6|O2Q6vO5Q!$=o&8Q7DO3dQ2rQ2=Q1:Q2<O2f4f3!%A0%L!%4R-g01cdS7EQ3NfS!#kS/!#Ba%!#BY+!#Bj%!#Ba>!#kSD7Fg01djQ7AO1S7G!%D3$YQ2Q!#H8%!%:S$1eog01g8Q5Wg01hAO2Q7G!#@a$ZO3S7H!$9F%!%4?$U!%9'0E1rpB112E!uU%iES7IQ1ufTQ7FQ7AO4!%7>1SQ2<fTQ!%?w44CQ!t}$jJ!t}&JO2O1g01kMS7KQ7FfTg01lU!sD&L!%7E'!#Kx$i2F1RpB012FO2!%8f/!w5%T!w50S!w53R!w=E!w5FMQ!w'0!vX2V!%7q3E!tn$!vN$UQ7M!vN7TQ2<fU!vN:MQ!vD%Q7KQ7MfUQ!v54!v0%!%;n=UQ2;fV!t-32]Q2GfV!%:a%T!%;o3P!#d2+!%;o@SQ2KfO!$2m%R!tb%O!%;o8R!%;o>Q!t?-!%;o8W!%;oDf0!y%0V!y%0U!y%3T!yB1!y97!y%FN!y%@X!y%?WQ7N!y%7VQ2<fW!y%:N!y%/NfW!y%5!uw,W!uw0V!uw3U!v#E!uwFOQ7Gf1!uw51E!%Q4$Q1EfY!u}?XQ7O!u}7WQ2<fX!u}11!u}'O!u}/OfX!u}3!{x>YQ2;fZ!{x9Z!zj&X!{x4T!{xKWQ2KfS!{x&V!{x@V!{x?U!{xD[!{xH!xy%Y!xy0X!xy3W!y:1!y17!$$+D7Gf3!xv86!xv'\!xv?[Q3NfZ!tv0Y!tv3X!t~E!zqFP!z,7ZQ2<f[!y,14!z,'P!z,/Pf[!z,4!uk57!uk']!uk?\Q3Nf[!uk0Z!uk3Y!usE!ukFQ!uk7[Q2<f\!uk15!uk'Q!uk/Qf\!uk1!|p>]Q2;f^!|p9^!{b&\!|p4X!|pK[Q2KfW!|p&Z!|p@Z!|p?Y!|pD_f1O2S7R!|sD!xj29!xj$!s^2!xd-_Q3Nf^!xd0]!xd3\!s-&[!y,1!x|/!xdFS!xd7^Q2<f_!wf18!xd'S!xd/Sf_!xd2!u:+`Q3Nf_!u:0^!u:3]!uBE!u:FT!u:7_Q2<f`!u:19!u:'T!u:/Tf`!u:/!zv>aQ2;fb!zv9b!yh&`!zv4\!zvK_Q2Kf[!zv&^!zv@^!zv?]!zvDc!#8hH!x6$bQ3Nfa!x60`!x63_!xO1!xF7!#8mE!x35bQ2<fc!w71<Q!$`^'b!td0a!td3`!tlE!ytFU!yB/Ufc!yB1!t}0cQ2<fd!sB$S7V!s=+=Q2FQ2Gfd!x'&b!y94^!y98S7W!$rn+!t7$!s{0!u}+c!u}0b!u}3a!v,E!u}FXQ6}!u}+XfdQ75!u};dQ2<fe!w|1>!uz&e!uz&c!uz4_!uz8!za%ef0O1Q7WQ2>Q2?Q4E!{1$<!s+$!tI0ff0fg!tH1@!tH&g!tH&e!tH4a!tH:0127f1Q2;f0O6!t72eQ2;ff!t81?!t8&f!t8&d!t84`!~i92^Q2_!uL'F!uL5hQ2;fi!yn&Y!s=+Bf0Q2Gfi!t=&g!t=4c!t=1S7Z!uR4]!uR6gQ2;fh!uR1A!#5=%h!t;&f!t;4b!uR8g01mY!#6N:iQ2;fj!t71!#6N&j!t7&h!t74d!#6NJgQ2Kfc!#6N%fO2O2S7[O2S7\!#6T9f!#6T%S7]!#6W7e!tH,S7^!#6Z9k!#6ZBfBQ5>!~/'!x<-Q2]Q!wh+!tL,1EfBQ2IO2!ts+2Kfb!uL&e!#8t+S7_!s[3M!s[+e!uP+`O3S7a!sP3O!sP&k!v|0!s|$b!uZ01EfD!#F7&j!u`5S7cO2S7dO2S7eO2f0Q5>Q7_Q7eg01n3S7f!tB+1MQ2QeS7gO2S7h!#4|+h!#4|/g!#4|2f!s-&e!s-&d!s-&c!#5U+!#4|Eig01nQS7jQ73Q7g!vb%!vJ%g01oVS7kQ6~fbfeO3!yQ$1S7lf>Q7gO!%%z$:Q7lO2O6!v5&7hQ7lO3!}z&!sn$Q!si%cffO3S7mfg!t1%:!sX%!#T_$!{F$2Kf!%cl&!v&$n!t\%S7o!}_'!$C:$Q7[!v$$D!t1+f0fh!#7:$!sQ'?g020]S7!$0_$!sM%!t[%[fgO2Q7\!%+0&:!w}%Q1KO2S7q!s:$!$0:CvQ1Cf3!$dP$!$6JGuQ1Cg021:!t$$}Q6qO3S7r!$/y&?!|\+sO3Q4@!$:>%7sQ7r!$bB'!$-_Fi2G4__x!u{%G!uC,1D!s+$pQ2Kf0!#H{$t!$-Q$pf2Q7t!z~&!$-K'!s+$Gf0fhQ7nfdO!$Cw&8Q7mg021]fcffQ35!%hW'7uQ2t!$C~&hO2!$JN$!%^A3S7v!sK'HO2S7wQ5Jg022lS7x!sr%!$/_$!&%K$H2Ha!u@$HS7yQ!sS$!sd&!s~0!sF$z!t\'`O2S7{!t\-`!t\+1a!t\3|!s|&!tL&`!tL,!tF'}!tF0!sh0!sF$~!tF%fjO2S80!tE+fk!tD,!{9$!%D10000S81!tK/fm!tJ482!tJ1!sn$m!sn0!sM$3!uq'iO2S84!uq-i!tS,j!tL35!uq1i!tM56!tM1j!tF37g023PS88fpQ1cO2S89!us&pO2!s\'!s>$:!s4'bfr!s9$!t[3;!$dK-m!$dK$mf`!z6'i2I7__sat2!%d@$Ii2J!s7&6!s7$Ji2K!s7&7!s7$Ki2L!s7&!|;%Li2M!s7&!|F%Mi2N!s7%3!$6[$Ni2O!s7&!%=8$Oi2P!s7&!$GJ$Pi2Q!s7&!tg%QQ7uQ7vQ7yQ7zQ7{Q7|Q7}Q7~Q80Q81Q82Q83Q84Q85Q86Q87Q89Q8;!#3e6!$t{\7Q30!%8:j!$G5$4k!$r[+!$K1J3;Q3!#[#%!%7{&!sm$!$K82pfcO!$K8%!x9%!x-%!w{%!wp%!we%!wZ%!wO%!wD%!w9N!{w%4kO2!{t,4!}I,!$Hg/000!{q04k!{q3!{n0!sb,S8!#6+$H!xP18!{J&!{r&rO2Q!{g/t!{g6p-!s%&!#7X,!#9{$TQ2`Q3?!%sN$g024AS8!%Y0$24jS8!$?x$!$15~!$15b!&5f$_O1S8?O1S8@O1!s$~!s$/2S8AQ!vK'!%1<%26!zn%3g026]!s9%7>S8B!vf'3O1O2Q13Q!s9&[O2O4O3!%wZ+{O2S8C!#B%$@Q1C!t0%Q!wP,?!v#@!s%~!s%&!w${S8D!vs%E!ui&!v/%3WO2S8FQ!v27!sP'8FQ3!vQ?2!s%~!s%`!x:;2Q8?!vPE!s$|2!wH01~O2S8G!s4'|O2!w15!{o&Q8G!wP~!wP~!s%J!za$!s$~!s$H2S8H!vw'CQ3B!w5$!s6&H!x$1yO2!|G&!#Nb0!&+67Q!&+1/!$T]$f2!#KS%5O2O4f1!&+O/4O2f3!$U/+O!$U1Dx!$U1T!&1+%m!#>n%S8I!#?p+!su8g027_!s?7O5S8J!$rrO!$`4+O8!tDB!s=;!t}DQ!tbQ!$Wz'!tb^2o!s_D!wXF!#Ph$NO2S8K!#PP'!u?Kl!u?R!$YbB~Q!&2Hy7O6!%-f0!$]Lm!&:/$!v\-!tQ98O6!tNy!x70@O2S8!${2&!s^A8L!x/1!tk|lQ7s!v;B9!v;1!sx?7rQ2l!~31!s$/!#XMF!#XE$i2R4__x4!s4$Ri2S4__x5!s4$S!s+$=i2T4__p!#bg$Ti2U4__p!#Y'$U!#HZ;7wQ8<!#JN/!#IW$!#X11!#UY+7!#K6&f5!sI21df4!&8G'9Q1Zf4!%1E&1!$b:$ff9O2!&du$!%L6&!%6K%9f7!sO+Z!s>&f>!t9%2Kf8!sN$!#LO2!s+J!#[F1!s+$R!s+$S!s+$=!s+$T!s+$U!#T[$tQ1aO2Q1dfr!#[?%!t{$oO2frfsft!#W]%rO2fof4f6f7f[fbfefffhO@!#Oo^i2V!#T;%!&R[$Vi2W!s7&!#U|$WO5O6Q1EfCQ2IO2f0O6i2X1A!sC$XQ5>Q7aQ7dQ!#ec-QQ2QeS8MO2S8N!#ec%7iQ!#dO$8M!#dO%7`f>Q8MO!#d2'`!#d2,8NQ7`!#d2'7]!#cr4g!#zT'!z1$7!sl']O2!t}&M!t}%!tx-bQ7c!tx0U!tx%OO2S8P!tx4O!#fI'g028CS8QQ70!#mL$!$_T&!#e4$8Rf>Q8O!uA+8R!uA/PQ8R!#fM-!sm+e!sm,S8SO2S8T!#fT4kff!#m@,8U!uh-!#ep18TQ7^Q7q!#f`%8S!sD$!&0t$Q8U!#fT&Q!#Y/A!#eZC!%/n+!u|,3S8VQ4@Q!&#}$!%x&%!#eJG!ts+Q1pf0!sy,Q1kf0!#mV,3!#XL'f!%r['8Tg029L!ua&!%#,ow!#[TD!#8%@!v?'77O1S8WO2Q2~Q8V!#9sHV!#\6+7:!#\6T4AQ!%L/$YQ1dQ8WQ1pf1!z'/X!#5A$8X!t,%!#\N2ffY!#\N&O2O6O8!|`&O!|`/f:!%E9+i2Y3Hm!te%Y!s+$4!s2/i2Z4__rc!s4$Z!ty$Yi2[4Hinv!s4$[!$w?$n211100001012!s/$!#\+%4i2\3Hfr!s3$\!sSE]2H!$N>$]!sRC!s+$6!sL'0!sL-!&m/$i2^1e!u-$^i2_4Hsok!s4$_i2`3Hfb!s3$`i2a3Hv!s3%ai2b5Hpin!v,%bi2c4Hsc!#dN$ci2d3Hs!v$%di2e3Hh!w0%ei2f2P!sL%fi2g3P1!#dN$gQ2F!w<+4Q2<!s3/!$2};H!#4d$:YO1fI!#{\2!sA$;iO1Q2GfI!#6O%G!#{c3C!#{cA!&i%$!#xg+FQ2KfB!#:K%E!#yD+!sX3Q!sX+E!$3A5!sJ%!&|T$Q1kfD!#y;0!$V/0Q!&hj%M!s/'!&i@'SQ!&i,-2V!&|u+2V!&fB%!sF/!&}=,2W!sF0QQ!&iD2Q2ZO!&~9&!#}>$J!$4rDei2h2WN!s5$hi2i3Cb!&>%$ii2j3Cn!$z,$ji2k3HnF!s3$ki2l3H!sM&li2m3H!sM&mi2n3Hh!|K%ni2o2H!&j+$oi2p2Hh!s2$pi2q4HFR!#r]$qi2r3HF!{}%ri2s2H9!s2$si2t3H1!{v%ti2u3H1!&_+$ui2v3H!|2&vi2w2H8!s2$wi2x2H!uQ%xi2y4byte!s4$yi2z2!ts&zi2{4hav!s@%{i2|4bit!&3y$|i2}4hold!s4$}i2~2!ti&~!s+$Fi301MpB0130o").
Qed.

(** have = 0 at the head: up to in()'s entry (ra = 0x1c4, s2 = bits) *)
Lemma tab_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 11 = zw bits -> getr R 10 = zw 0 -> getr R 22 = zw AddrU.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits < 14 -> 0 < CP < 2 ^ 63 -> cell s6u_segs M (FR + 136) 8 CP ->
  exists R', msteps s6u_segs (mkst R (zw tab_H) M s6u_rom) (mkst R' (zw AddrU.f_ib_in) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 144) /\ getr R' 1 = zw tab_R /\ getr R' 18 = zw bits
    /\ (forall q, reg_in q [1; 10; 11; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H11 H10 H21 HFR HFRa Hb HCP CCP.
  unfold tab_H, tab_R. symex_pc_lit.
  symex s6u_segs itI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (11, EVar 33%nat); (10, ELit 0); (22, ELit AddrU.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 14); (34%nat, 2^63)]
    NoRegions [FR; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1a0))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma tab_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps s6u_segs (mkst R (zw tab_R) M s6u_rom) (mkst R' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M s6u_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_R. symex_pc_lit.
  symex s6u_segs itF_C 5%nat [true] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

(** in() served n > 0 bytes: the byte, back to the head (bits <= 5, from s2) *)
Lemma tab_ret_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 18 = zw bits -> getr R 10 = zw n ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 5 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_R) M s6u_rom)
                (mkst R' (zw tab_H) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 11 = zw (bits + 8)
    /\ getr R' 10 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H8 H24 H18 H10 H9 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold tab_R, tab_H. symex_pc_lit.
  assert (P5 : 2 ^ bits <= 2 ^ 5) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 5) by lia.
  symex s6u_segs itH_C 20%nat [false; true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (18, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^5); (35%nat, 6); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma tab_ret_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 8 = zw hold -> getr R 25 = zw bits -> getr R 18 = zw bits -> getr R 10 = zw n ->
  getr R 9 = zw 2 -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 6 <= bits <= 13 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 144 \/ FR + 152 <= nx) ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M nx 1 byte ->
  (forall x : word, FR + 144 <= bv_unsigned x < FR + 152 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw tab_R) M s6u_rom)
                (mkst R' (zw tab_E) (wbytes M (zw (FR + 144)) (Z_to_le_bytes 8 (nx + 1))) s6u_rom)
    /\ getr R' 8 = zw (hold + byte * 2 ^ bits) /\ getr R' 25 = zw (bits + 8) /\ getr R' 10 = zw (n - 1)
    /\ (forall q, reg_in q [8; 10; 11; 12; 18; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H8 H24 H18 H10 H9 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold tab_R, tab_E. symex_pc_lit.
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 13) by lia.
  symex s6u_segs itE_C 20%nat [false; true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (8, EVar 34%nat); (25, EVar 35%nat); (18, EVar 35%nat); (10, EVar 36%nat); (9, ELit 2)]
    [(32%nat, 2^63); (34%nat, 2^13); (35%nat, 14); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1b4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
