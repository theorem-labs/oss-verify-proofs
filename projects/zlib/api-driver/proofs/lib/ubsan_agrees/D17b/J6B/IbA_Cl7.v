(* E24b, IbA_Cl7 (       ): CODELENS's entry (0x5f0: have = 0), its end (0x608: mode != BAD), the "invalid bit
   length repeat" exits (0x117c / 0x1188 -> 0x520 -> dispatch), and the tables after the loop (0x95c-0xa20: lens[256]
   = 0 is "missing end-of-block"; inflate_table(LENS) with lenbits 9, then inflate_table(DISTS) with distbits 6, each
   refusal to the dispatch with its message; then mode = LEN and LEN's arm at 0xa24). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2 IbA_Tab4 IbA_Cl1 IbA_Cl2 IbA_Cl3 IbA_Cl4 IbA_Cl6.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Cl7 () := KReplay.lz_vm "#$+gI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!w>D1!w>>Z!vq/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2lt!uO@1!s`<3pow!sC<6modulo!sc=add!ujZ6MemRel4cellC:!siU4D17b3D6U6Segs6u8s6u_segsK!{W;3nat!xP4!sE21!tYW8ZlibSpec6zmodel<InflateState5TABLE!s}t3BAD!|v>N00!zmA;bv_unsigned!sPA5bv_eqK!}l;1C!s@76eq_ind!~J:x00I!~JV6CatSim6msteps!#36bmkst!z7g7s6u_rom!#6g;4bool00!|6Z9!~z%Tac6reg_in!{#<4lis!{G?!sF%1K!tvA!sf-5Lists7ListDef6Forall02I!~OZ!u?%8sidecond!v0\!so+c_denot!vwd3mkEC!~u<app!x%eNoVals!snd2F!y]e3F0'K!x1j5K!#;7c4expr02!sok1!uQk!|6C1K!#Am?5Instr;branch_!sx$2!#;p`<cell_read_at!#6s78!#6s$_rI4!#=F%9micromega:ZM!s1';!#=[$!tO$!#Bm3!#3520K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!#9c4!u@-uni!t\?4ki!x_%!tXK!sQ77EnvRing5PE!zF%!stC3Op2!y|?!u'$1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!#DH<mul!#E,<of_nat!sF<9mod_small!tM6;ZifyClasses;rew_iff_rev!#GB=e!smB9and_morph!sOB6eq_iff!sLB5mkrel!}Y9!t{%f!uOC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!|M<3na!~&I5!{ZI3!sMI5!|sE7!#D0_3rdn!#Noeed!}z<!#Si&1!#Si:?!s<26BvBase=bytes_le_to_Z!w@F7!#H775False00!zH83not!#CqB1!#C$`9scs!#C%i=!t`%_o!~I$!#KS73and!#Vz-!sA-!#To$!#Aqd7pins_ok!#9`<prod00I!#@[i0K!t7A1!#=3?2!yOF8!|sE!smG3!{iD2!t7E3!}Cfvv!xSd8vb_go!#H|f8f!spk7rg!sp$!#N9`6region00K!smh!~|b7flat_ok!#N8<snd!t1a6sok!t0@fs!#4Id8!wb&!xTe;symex!#C&%;!ssU!#W@$J6B7IbA_Cl73FXG5clT_C!tjd4RVal!yNa9sym_state01!{/bsentry!#6g[!t_5!#W2a3run!xme!uK$!t_%!zq<6length!}1bregs_ok!|lc_reg!#53echanged!soesr_pins!uMa5sr_i!#4#binv!v~d4s_pc!sia9mem!#B`_!v2+_log!#g&9x!#jTX!#4\224cl_X!#5Nk4cl_T!#hN8or00!u$g66cl_B17!srg4!sr%6!#L@V7CatExec6wbytes!#K3RZ_to_le_!sc$!#^}j3!#T=;>pow_pos_nonneg!sN<:pow!sJ'!#Dj49SatDivModCZ_mod!sP&!s,&!#G>?3!#FOE6!vcK>Riscv!sE+8store!~Y]!#4{+>!#>K%!sv&!{03Peano2le!#xb44Znat5Nat2Z6inj_!#XLC7!#Y;%!#ZM<to!#ZM?3sub!#@>nD_CK!#>^g1!#dU;tra!#8vb6sr_get!~[`6IbCtx68pcb_disp".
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

Definition cl_T : Z := (addr! (AddrU.f_inflateBack + 0x938)).
Definition cl_LR : Z := (addr! (AddrU.f_inflateBack + 0x97c)).
Definition cl_DR : Z := (addr! (AddrU.f_inflateBack + 0x9e0)).
Definition clH_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x5f8))] [].
Definition clT_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x938))] [].
Definition clD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition clIT_C : cfg := CFG [] [] [] [AddrU.f_inflate_table] [].
Definition clLEN_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xa00))] [].

(** CODELENS's entry: have = 0 to state + 140, a0 = have (from s2), into the loop (nlen + ndist > 0) *)
Lemma cl_entry : forall (M : word -> option byte) (R : bvmap 5 word) (S nl nd hv : Z),
  getr R 19 = zw S -> getr R 18 = zw hv ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 257 <= nl <= 286 -> 1 <= nd <= 30 -> 0 <= hv < 2 ^ 31 ->
  (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (S + 148) 4 nl -> cell s6u_segs M (S + 152) 4 nd ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw pcb_cl) M s6u_rom)
      (mkst R' (zw cl_H) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 0)) s6u_rom)
    /\ getr R' 10 = zw hv /\ getr R' 12 = zw nl
    /\ (forall q, reg_in q [10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S nl nd hv H26 H18 HS HS2 HSa Hnl Hnd Hhv OS Rod C132 C136 W140.
  unfold pcb_cl, cl_H. symex_pc_lit.
  assert (Nm : szwrap 32 (0 - nl) mod 2 ^ 64 = 2 ^ 64 - nl).
  { rewrite szwrap32_small by lia. symmetry; apply (Z.mod_unique _ _ (-1)); lia. }
  symex s6u_segs clH_C 20%nat [true] [RVal (EVar 33%nat); RVal (EVar 34%nat)]
    [(19, EVar 32%nat); (18, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 287); (34%nat, 31); (35%nat, 2^31)]
    NoRegions [S; nl; nd; hv] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x5cc))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (rewrite Nm; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EN" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's end with mode TABLE: on to the tables *)
Lemma cl_exit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S : Z),
  getr R 2 = zw FR -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  cell s6u_segs M (S + 8) 4 TABLE -> cell s6u_segs M (FR + 64) 8 BAD ->
  exists R', msteps s6u_segs (mkst R (zw cl_X) M s6u_rom) (mkst R' (zw cl_T) M s6u_rom)
    /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Cl7 ()) [] "#$x<p%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1000g002]Q!t:$3IS1=!t1$!t%&>O1S1?Q1:O2S1@g003nS1AQ1Ag004LS1BQ!t-$4fS1Cf2g005hS1DQ1?g006KS1E!ss/Fg006iS1Gg007ES1HQ1?Q1FO2dO3O2g007hS1If1O1O3Q!t%$Q1Cf3Q!sw$Q1EQ1=!s%$!uf$JO1S1KO1S1LQ1GQ!ss&L!ss&Q!sn'g008mS1Mg009HS1Ng009dS1Of!sK$Nf3g00:BS1PQ1F!t1-!s%+!u1&QO1!s/%RO1O2S1SO2O2!tr$Ag00:_S1Tf4!sf$!wI$UO2Q1OO3Q1NQ1Of4!t:$g00;?S1Vf5Q!v6&!s%%=Q!xN4Q!t?'!s$3S1WO2Q1S!tK'Q1Tf6Q!t>+g00;\S1Xg00<_S1Yf:Q1Vf7!t>$!y7$Z!w-$=lS1[Q!s%'g00>KS1\!t-%]O1S1^O1S1_g00>jO5Q1XQ1Yf;Q1Vf9!sq$!ys$`O2Q!sl-Q1_O1S1aO1S1bO1S1cO1S1dg00@AO5g00AVS1eQ10f0O1Q10f1O1Q1M!u=$0f2O1f1f0!xf&Ag00B4S1ff3f!w-$ff3f1O2O3S1g!zs%!uu'ff2f1!sI%2f0O2!sh&0f3O1!sA$3!sV%S1hQ1g!sB&4O1!t$$3!{g+B^f2!tO%f0n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1i221n!s1$2S1iQ!uW5hpB1120!s+$1!s+$2S1jf0Q19!{>$9!xz-=!xz'=!y1:K!wi%k!y29O1S1lQ1GO3S1mQ1IQ1lO1S1ng00CBS1o!vN$l!yP,f!tL$m!v[$!s1$nO2O3dO4i231HpB2123S1p!}@'!t{%l!|{'9!sr$dO3Q1nO3S1qg00C\S1r!sS$m!~v%D8S1sQ1@!s%$Mg00DRS1tQ1Yg00EVS1up,2fxf>f1f?g00FXS1vO5Q!s>'0!u<$E!|-7!vD2!v1>wO1S1xf?Q1vO5O3Q10Q1?O1S1yQ1Bg00GdS1zg00HDS1{f0g00ILS1|Q1y!#4#0>!su%}!w$$Q!sG62!#37-~!s,$20!sT$g00IlS21Q1yO1S22O3!#5G%JLS23O3S24!#5F+!{6$S25Q1Cf@!{\%!ze%i241q!yY$4S26O2i252R'!z;$5O2i261b!s3$6Q1iQ!yz2w!y-%27Q1xQ!xy&w!xy227!xy,x!xy&!xt&28!xt1w!xt-w!xt&xO3S29Q!xo%27!sT$!xj,Q!xe$!xH+?Q1mf@Q!x\1f1!s9&O3Q1yQ!v3+!v&%A!v&/!u}%O2!ut'!uo%g00JlS2:g00KMS2;g00LVS2<Q1Yf>g00M]S2=f=g00NbS2>!uq$|Q1Af<!s-&;Q21Q1AO1O3!w|$O?S2?!s0$PGS2@g00QKS2AO4S2BO3S2Cg00RPS2Dg00SYS2E!#5h0!s%bdO1S2FO1S2GO1S2HO1S2IO1S2JO1S2KO1S2LO1S2MO1S2NO1S2OO1S2PO1S2QO1S2RO1S2SO1S2TO1S2UO1S2VO1S2WO1S2XO1S2YO1S2ZO1S2[O1S2\O1S2]O1S2^O1S2_Q1ZQ1_g00TbS2`!#4Z0!}?2R!}#&2a!}602bO1S2cO4S2dQ1|Q2;Q2DQ2EQ!t5%eQ1`Q1dQ!t'&!s}1!sq3fO1S2gO4S2h!sq%g00Ukg00W4S2ig00WTQ2cQ!sI%jQ21Q2;O1O3S2kO3S2lg00XFS2m!x~$Q1Vf;Q1ZO2Q1_Q2bQ2bf3g00YQS2nQ1AQ2b!y7$!|0$2bf0O3i271z!z%$7Q21g00YoS2oO1g00Z[S2pQ!s3&[;S2q!y^$g00[YS2r!s3'\7S2sg00\[S2t!s;']FS2ug00]eS2vQ2vg00^ES2wg00^eS2x!#;W$_PS2y!tZ%O2S2zg00`3S2{Q2zO4g00`ZS2|O7g00a:Q!t'&Q2wO2S2}g00a\f0f2!~Z$zQ2iO2S2~!uS$zg00bNf0f2O2Q2iO3dg00c:!ur$Of1O3O4S30i284__ff!~o$8i298__varmap!s8$9i2:5__wit!s5$:!vU+Q2bO3f0i2;7__arith!sG$;Q1T!w#$PQ1Fg00cYS31Q1Zg00d6S32!#?4$33O2S34O2S35O2g00dVS36Q2bQ35g00e9S37!#9N$edS38Q1O!v;%39Q1N!sM%O2S3:O2Q1MQ!s<+!#Cs$!t>$!z3$4O1S3;O2S3<O2S3=O2S3>!t>$f@S3?Q39Q3:!s+$>g00fiS3@!s4$9Q1op-0Q39O2O3g00gOS3A!vW$AQ1NQ1Af0i2<1x!yI$<!s9%!x;%h4Q1Nf1f0O2O1i2=1y!sJ$=!sP%S3B!vY%!#7Q%2bO2Q35Q3=g00hRS3C!t3'!s%/P!t?$!t:'!s19P!sS'o!tV%i8S3D!td+i[S3EQ1P!tg&4O2i2>1m!sc$>!#@t%3FQ1!s%%!#9<$FO2S3GQ34Q3<Q!tg831!tgE!sJ$!tg+Q!tb'Q3EQ31!t],!tX1H!x/$Z!tX'ZO2S3IQ33Q3;g00j?S3Jg00jdS3K!t\-2Q32!tT;K!tN'2f0O1!t>&<S3LQ1_Q3;!sD';O2O<OBOBO<O6Q21!~V$Q!~^&Q!~Y&Q!~T,kCS3M!}J,uQ!~E$Q2wQ2s!s=9xQ1AQ!~M%1OO2S3Ng00kgS3O!~M$Q2|O7!scBzg00lNS3Pg00m5S3Q!sy-!w{$RQ11Q17O!~A$!sx$O7Q2}Q30!~C%!~7%!~-'!|N41E!sc%2O2O2f!sZ%;O4O3O6O8Q1sQ2pQ1<O1S3SQ3S!#Ia&;Q3SO1S3Tg00mXS3UQ1Yf?Q1IQ1Vg00nYS3VQ2=f>Q!#=6-=!#=>'!#=6,Q2?O3Q2@Q2AO4S3WQ2_O2!xu$O1Q1_O4g00o^Q3Sf0O2S3X!#J{+10@S3Yf0O1Q3VQ3WQ2cO2O3O2i2?2bs!xd$?O2eQ!#>y%Q2BQ2dO4eQ2:Q2;Q2CQ2hQ2kQ!#9A,<Q!#M$$dQ2fQ2ff2Q!#9<%f!u=$!#5e$ff0O3!t,$7!yMC!y1G2fO2S3ZQ2{Q3Z!y++!x0;!tQ&Q2fO3!wv'Q1T!tp$!#5h,32!#?`$3[O2S3\O2S3]O2Q36Q2fQ3]Q37!x{$!#6l$!tO$^!y-$fQ3]O2S3_!#6l%!s<'!#6l/!}Z$`O2S3aO2S3bO2Q3?Q3^Q3_!s+$bQ3@!s/$^!#6Z&^O2O3Q!#6U2!}r'NQ3B!uJ%!#6%&fO2!tt$aQ!#5|^!#5<'3GQ3\Q3`!#51_!#4X'3IQ3[!s/$JQ!#4CKLQ1d!sc%!#3{LQ!#3vV3NQ3O!y`/!sS@ZQ3PQ!#3\$3RQ19O3S3c!#3OH!y111!x~$d!#3M:!#3E-3TQ!#38/!}u'eO2!sm$O1Q1dO4Q!~K,Q!~F1g!~F%!~@9h!~@1!#Do'!#80D11=!#8,Uz!}o0O6!}qCb!}q$g011a!#Lt$!vM'g012>!uf'V!uB$cO2!s1'!uj%1!ub1jO4eg012W!ud%O2O6O6O6g0138S3e!sO+!#I$%dQ2l!#D8$feQ3fg014@!s?$!sy$?Q3W!#Rr$2;Q2j!s/'h!sd-!#HY&O3O3S3gf0O4Q!t5%?Q3WQ3gO4S3heQ3hg015OS3i!#Rp+?!#Sn&FQ1GO3O2S3jQ1If>!#a_$M!sP6L!sP+kQ1If=O1O3S3lg015jS3mO2f<Q3iQ3lQ3mf;Q1GO4O4!sq,!t-$!v^$=f?!#:$/>!#:0'!#:$<n!zO$!tk1!tV$!zD$nQ2_!sD&3mO2O2S3oeQ3oeg016FQ3nf?Q1|g017OS3p!#:N$7oS3qO2S3rg0198S3s!xY$qQ1FQ2eO4Q1|Q3rQ!s=,LQ2_O4Q21Q3r!tr%S3tO3S3ueQ3uQ3i!#7j'f?O2S3vQ1Nf?Q1SO2S3w!#7h$!sH+>O2S3xQ1Nf>!sH&yO2S3z!u6$!ve$vQ3wp-0!zd$!|:1g019XQ1Af1O2S3{!|A-:6S3|!|,8!#4jZPg01:Z!wr$!xi$}!|h&S3~g01;!}Y8f3O6S40O7S41g01;aS42Q2vO1!#6%G!t0+43O8!}u;i2@4__x!#ah$@i2A4__p!s4%A!vS&1M!#gP%0O2S44!vK$45!wE&!s3$6!#XF,@!s+$Af0Q1Nf@!wY$f@f<O3!~l%!wO9Q!wC,Q!w>Q40!v&B}!#8X01!#Ub$3S47!v=+8O7S49Q!vz'48!vM=!vE%!v=2f1Q1Nf0!ub$O2S4:Q1Nf1!zL%4;!v::Q1Of@!v:1O4!zn$zQ3m!s/$xQ3y!vKZ~!uD,3!uDCQ1AQ44Q!x41f0f?f:O2!th%!tTY!w_?g01<CS4<!wj&!#Iq%W!#B-$PQ!wd-=!w_N!sk$NQ1Vf0Q!#nK'S4>Q!wM1!uS$9!uS'O4!#6a-!#3^%g01<fS4?Q2=f@!#6c/?!#6k'!#6c;4@Q2]O2S4AO2Q1NQ4A!y2&!t0/Q4?Q4@Q2^O2S4B!sO&B!sO'!#6|%4CeQ4Ceg01=kQ4@Q1|Q3p!#B|$O2S4DQ3s!#C2%2]Q1S!#6k$!s=0^!s=%21Q4DO1S4EO3O3S4FO2S4GeQ4GQ1GQ3meQ3meg01?5Q2=fA!uh0@!up+!uh;Q4EO2S4HeQ4HQ3ig01@?S4IQ1YfCQ2=fB!sv0!s~,!v`=JQ3sg01AHS4KQ1zg01BOS4LQ!#a+%!#`y$!#i>$4MO3S4NQ23O4S4OO4S4PQ1MQ!tN'!sr$Q!sm$Q4LQ!#`d%!#l#-J!#`T'4QO3S4R!sr&SO4S4T!#9@+!w}$1Vf@!#O/$2!s8$Vf@Q4MO2Q3dO2!}ed!#8#E!|C3ZO2!#S'+!~JI!u@+1!u@&!|+2Af<!~Ya!}l-!uH@!uB24M!~_%OQ!#H|+!uHG>!wP&1!wP,!uH4;!~N/!}:'!#Ht$4JQ2_O2S4U!xG0Q4U!sv,O2eg01CVS4!sV$4NO2eQ1zp-0g01D\S4W!yy'OO3g01E9S4X!z?'g01F>S4Y!sI-S4ZO4Q!ss&ZO2n!#w}&20101eQ4PeQ3iQ!z=$!z;0A!#Jk$!z;'AQ4Q!ui'!#<JZ41!z>_`!z>N!#<$/!#?'&!zG&`!zG3!#?0-!#5o$fBf>!#?0c!#>%,!zZPQ!zZT!ud1:!zc,Q!zc6!#>Z1B!ud1!zs9eO2S4[!y#0Q4[!t-,O2e!yy'R!zn+Q!zi,SO3Q!zd,Q!z_,SO3S4\!z_,\!z_6Te!#;~%g01F[!sk+!#:A$!sn$O2S4]Q4OQ1|Q4]Q4SQ21Q4]!#Ij%4^O4S4_eQ4_g01Gep,2fxQ1Yg01I2S4`Q2GQ1|!#m$$Q21Q1z!#C?$a!s<$;Q3qO1g01JAS4bQ2cO1!s>-Q4bQ2gO1!s^$!s9%!tD'cQ3tQ4FQ4^fC!#:#%B!#:7'!#:/,S4dQ2?!#:0$Q1lQ1nfDQ1vg01KGQ2`Q1wO1S4e!uf$qQ2EQ1\!tQ%!s4&[!s7$!s9,!sP/^!sP0_!s40a!s40b!s40c!s40d!s4/2F!s40G!s4,c!s=-I!s=,g!s=-K!sb0L!s40M!s40N!s40O!s4,_!s=-Q!sK0R!s40S!s40T!s40U!s40V!s40W!s40X!s40Y!s40Z!s40[!s40\!y%%!x~$3!s$aQ21g01LQS4fO1Q1[Q2!xD&!#Bt2!$+Q:!s%~!s%^8!#zt-!s$~!s$-S4gO1S4h!#F<7!s=71\!vt&4g!sf%i!sJ6!}6%Q!sB8]!s=9^!s=9_!s=9a!s=9b!s=9c!s=9d!s=82F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=%!#Nf$!s$c!t+$KQ4N!s/'RQ21Q4K!#N1&1!#=A%4KO2!#5p$4!#8Y&p!s%'q!#Pz%jQ3KO2S4kQ3qO2S4lQ3sQ!s4$!s/$jQ3K!u=$q!u=$eQ1`O4!#ig$2g!u^&!sYA_Q1ZO4Q1_O4Q2c!#Qj%l!#7O%9S4mQ3gQ1oQ3pg01MXS4nQ2p!#f8$2S4o!sy$!s9+Q!sU$O4S4p!$8X$4og01NbQ1YQ!#?A$2iQ4aQ4cg01OdQ1l!#>U$g01Q1Q1AQ4dO2Q4^O5Q!#gE&8Q4pO3dQ2~Q1oQ1:Q1nO2f4f3!$B<%L!$8a-g01QQS4qQ2=fD!#R\/!#?[+!#R\<rg01RWQ4mO1S4s!$Di$MQ1y!$/:$Q!$=a$1S\g01TeQ3tg01UnO2Q4sO2O2Q23O3S4tQ!$9X-F!$<\0B1rpB112B!tz%W2S4uQ1YfEQ4rQ4mO4!$:r1DQ1nfEQ!$@P43VQ!t}$X7!t}&vO2O1g01Y:S4wQ4rfEg01ZB!sD&xO3!$;L%O2O2O2i2C1RpB012CO2!$<B/!vZ%E!vZ0D!vb+!vZ=yQ!vP0!u}2G!$<W3B!t;$!us$FQ4y!us7EQ1nfF!us:yQ!ui%Q4wQ4yfFQ!uZ4!uU%!$>o=FQ1mfG!t-327!s:&!$>p7H!$>p>f0!vc0G!vc0F!s-&E!vc>z!vc@I!vc?HQ4z!vc7GQ1nfH!vc:z!vc/zfH!vc5!uD,H!uD0G!uL+!uD={Q4sf1!uD51C!$N9$Q1CfJ!uJ?IQ4{!uJ7HQ1nfI!uJ11!uJ'{!uJ/{fI!uJ3!y#>JQ1mfK!y#6K!y#=L!y#B!v[%J!v[0I!s-&H!v[<Q4sf3!vX86!vX'M!vX?LQ2=fK!tC0J!tK+!wx=|!w47KQ1nfL!v414!w4'|!w4/|fL!w45!u847!u8'N!u8?MQ2=fL!u80K!u@+!u8=}!u87LQ1nfM!u815!u8'}!u8/}fM!u81!yD>NQ1mfO!yD6O!yD=P!#qp$~!#3H>!vL19!vL$!sX2!vF-PQ2=fO!vF0N!s-&M!vF=50!vF7OQ1nfP!uH18!vF&50!vF-50fP!vF3!t_'QQ2=fP!t_0O!tg+!t_=1!t_7PQ1nfQ!t_19!t_'1!t_/1fQ!t_/!w}>RQ1mfS!w}6S!w}=T!~CC!up$SQ2=fR!up0Q!s-&P!~H>!um5SQ1nfT!tq1<!$#d+S!t10R!t9+!v{=2!vI/2fT!vI1!tJ0TQ1nfU!sB$S53!s=+=Q1x!s=&O3S54!$3\+!sd$!sP1!tw'T!tw0S!u#+!tw=5Q4e!tw+5fUQ21Q4fO1!t|;UQ1nfV!vH1>Q1x!s:&!wy'ef0O1Q54Q1pQ1qQ2n!#Dv$!s+$!sv0Wf0fX!su1@Q1x!s:&O!$<V$6f1Q1mf0O6!sd2VQ1mfW!se1?Q1x!s:&O3Q28Q29!tN'x!tN5YQ1mfZ!wD&6!s=+Bf0!s<&!tQ-27!tQ6XQ1mfY!tQ1AQ27!s:&O3g01[F!|&;ZQ1mf[!sd1!|&$[!wE+!|&4\!|&=fBQ3i!y8'!uD-Q27!uE+!sx01CfD!#8l&[!s~5f0f:O4O4i2D3HmspB212D!s+$3!s2/i2E4__rc!s4$E!tY$Di2F4Hinv!s4$F!$It$n211100001012!#e<%!sF$3i2G3Hfr!s3$G!sSEH2H!#Gs$H!sRC!v6&!sL&0!sL-12<000i2I1e!u-$Ii2J4Hsok!s4$Ji2K3Hfb!s3$Ki2L3Hv!s3%Li2M5Hpin!v,%Mi2N4Hsc!#j;$Ni2O3Hs!v$%O!#5k=>Q1m!$cU%!xg1!$ci'26!#5H+eQ1xf0O6!w5%Q1n!s3/!t2<<Q1Ig01[`O1f=!t93!sA$\j!sA+!y/%!#N6+Q1!$dK-}!$qU,}!$ab%!sF-20!sF,20!sF%!$dP&Q23O3!{#0>!#8'>ei2P4Cbad!s7$Pi2Q2C!$Qs$Qi2R3HSa!s3$Ri2S3HS!s]%Si2T2HS!s2$Ti2U4HFR!sM%Ui2V3HF!yC%Vi2W3H26!s3$Wi2X2H!sf%Xi2Y1!se%Yi2Z2!sV&Z!s+$Ci2[1M!s1$[o").
Qed.

(** "invalid bit length repeat" (from the repeat's check at 0x117c, or from 16 with have = 0 at 0x1188) *)
Lemma cl_bad_rep : forall (M : word -> option byte) (R : bvmap 5 word) (pc FR S ZP : Z),
  (pc = cl_B17 \/ pc = cl_B16) ->
  getr R 2 = zw FR -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw pc) M s6u_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_12))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 11 = zw BAD
    /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Cl7 ()) [] "#&8/p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1S1=pB1000g002]Q!t=$3IS1>!t4$!t+&?O1S1@Q1:O2S1Ag003nS1BQ!s%'g01^8S1Cg004LS1DQ1Bf3g01^RS1EO3Q!s8,_^S1FO3O2!s:$:g004fS1Gf5g005hS1HQ1@g006KS1I!tO/Jg006iS1Kg007ES1LQ1@Q1JO2dO3O2g007hS1Mf3O1!t=&:Q1Gf6Q!sw$Q1IQ1>!s%$!vE$NO1S1OO1S1PQ1KQ!ss&P!ss&Q!sn'g008mS1Qg009HS1Rg009dS1Sf5O2Q1R!u&$:BS1TQ1J!t1-!s%+!u1&UO1!s/%VO1S1WO2S1XO2!ux&Bg00:_S1Yf6!si$!x'$ZO2Q1SO3Q1QQ1RQ1Sf6!t@%6Q!sa/Q1Yf7Q!sT67!sT%7!sT48!t2$!y<$[!s\+Cg00edS1\g00;?S1]f9Q!wC&!s%%!u7&O1S1^O2Q1]f:Q1[!t$%\!s5&!tS$!s`42!u~,O1S1_!s/'`O2!se%C!sh,^O2f<!sy+<!so-8!s[%aO1S1b!tO+!sj&g00;\S1cg00<_S1df@Q1]f=!tV1!x_$e!tL'f!s\$=lS1gQ!s%7g00>KS1h!sT%iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1of;O5Q1cQ1dfAQ1]f>!tH$!}0$pO2Q1og00@AS1qO5!zS$Q!uW&>!u8$g00B4S1rQ19f0O2S1s!x%$Q1s!sJ&^!u\'12>S1t!x9$=fDf1O1g01;aS1uQ!}|%vO3O1!~$%i201xpB1120!tB0@!w}$Q!t31!|+%_O1S1w!w]'!t6'Ef1O1Q!t%/!s|'C!~2&BQ!~?-BQ1F!|E$D8S1xQ1A!s%$Qg00DRS1yQ1dg00EVS1zp,2fxfEQ1MfDO1fFg00FXS1{O5Q!sC'0Q1M!yd4!ym/!s/+!s%%!xM&!s$9S1|O1S1}g01`jS1~Q1~fF!t/$]fA!yb%1g01amS20Q1o!~+-!t=2!tO/7!t<<21O2S22O3!t1&B!|>%1Q20Q1k!t+'!uC2!s+%V!su73O2S24O3Q1{O5!~H&!#5:&0!#5:0?!sX%5Q1KO3S26O2S27Q1MQ23O1S28O3S29Q10Q1@O1S2:Q1Dg00GdS2;g00HDS2<f0g00ILS2=Q2:Q26Q!s/%!t5&w!t$$g00IlS2>Q2:O1S2?O3!#7-%JLS2@O3S2A!tq,2f!v-$BQ1GfGf1O2O3!zg'11q!yi$1O2O2i222R'pB0122O2f>!ym&C!yz$g00YQS2CQ1BQ1E!s+$!yy,Q!yt$!yR+GQ1Mf1O1fHQ!yj3}Q!xl%H!wa&C!xl&Q!wu-D!wu+!w:129!v/$!uP'!uG%I!uG/!uB,!u<'i232pc!s4$3S2Dg00AVS2EQ10f0O1Q10!|q%!x?%0f2O1f1f0!|a'Q1rf3f!}J$rf3!t8%S2F!t;%!sI,!w#$!s/%0O2!sc&0f3O1!sA$!tk&S2GQ2F!sB&4O1!t$$3!#>;'B^f2!tJ%f0n20010!s#$12!s-%0i242b!uN%4i252b1!s2$5i261n!s1$6S2HQ!uR42G!v4$4!s+$5!s+$6S2If0Q19!yk$!#9'->!|$7!s>/O!|+5J!s51K!{a&L!{\$KO1S2Mg00CBS2NQ1BQ2K!#;Y+rQ19Q2L!v[$!s1$MO2O3dO4i271HpB2127S2O!{1'!t{$!t/$Q1L!s2%O2dO3Q2MO3S2Pg00C\S2Q!y4$L!sY$!zb<Hf1fI!z]<I!zI,!z]4E!z]OJ!z]C81b!s3$8S2RQ2HQ!w`2|!vl&SQ1}Q!v_%1|!v_3S!v_+1}!v_&!vZ'T!vZ0!su$!vZ&1|!vZ%1}O3S2UQ!vU&S!vUAIQ2LfJ!vV2f1!vU&J!vA,!vU4F!vU4S2V!vX>K!vX7S2W!v[,!vV%g00JlS2Xg00KMS2Yg00LVS2ZQ1dfHg00M]S2[fGg00NbS2\!zA$=Q1BfE!s-&D!s-&CQ2>Q1BO1O3O3O3g00O?S2]!s0$PGS2^g00QKS2_O4S2`O3S2ag00RPS2bg00SYS2cQ!#@a9!s%UoO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2!sb$pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|Q1fQ1oQ!uG+!s=%}O1S2~O1S30O4S31Q2=Q2Yg01bjg01BOS32Q2|Q1p!#>v3?!#3#,33O3S34Q32Q30Q1`Q1^O3S35O2S3!#;2$YQ2b!so'og00TbS37!#</$38O4S39Q2>Q2YO1O3S3:O3S3;g00XFS3<!xd$!zA&fO2Q1ofCfCf7Q2C!#:j%B!#:u%Df0O3i291z!y^$9!y/$>g00YoS3=O1g00Z[S3>Q!s3%19XS3?Q1Bf1O2S3@g00[YS3A!yH$g00\7S3Bg00\[S3C!s;']FS3Dg00]eS3EQ3Eg00^ES3Fg00^eS3G!#Nz$:ZS3H!tg$3O2S3Ig00`3S3JQ3IO4g00`ZS3KO7g00a:Q!t'&Q3FO2S3Lg00a\f0f2Q2NQ2;g00W4S3MO2S3NQ1D!s9%bNf0f2O2Q3MO3dg00c:!t=$Sf1O3O4S3Oi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x!#9x$=!vr,0f0!}h$12=f0fDO1i2>7__arith!s`$>Q1YfCQ1TQ1Jg00cYS3PQ1[g00d6S3Q!{^%3RO2S3SO2S3TO2g00dVS3UfCQ3Tg00e9S3V!#G{&SfCO2S3WQ1R!sF$O2S3XO2Q1QQ!s;'!#P-$!t5$Q1[O2S3YO2S3ZO2S3[!t,$f@S3\Q3WQ3X!s+$[g00fiS3]!s4$WQ2Np-0Q3WO2!~j$gOS3^Q!#T&%R!um$!u~$0!s4%!#Pc$h4S3_Q1Rf1f0O2O1i2?1y!sM$?!sS%S3`fCfC!#7z$fCO2Q3TQ3Zg00hRS3a!t-'!s%/T!t:0!s19T!sS&!s}$g00i8S3b!td+i[S3cQ1T!td&4O2i2@1m!sc$@!#?&$Q1JQ1J!#9a&JO2Q3SQ3YQ!ta83P!taE!sJ$!ta+Q!t\'Q3cQ3P!tW,!tR1[Q1[!tR'!wz$dQ3R!y?%j?S3eg00jdS3f!tY-QQ3Q!tQ;f!tK'Qf0O1!t;&0S3gQ1oQ1[Q3dO<S3hOBOBS3iO<O6!u#$!~Z%Q!~b&Q3@Q!~N+1:6S3j!}D,DQ!~?$Q!~:$kCS3k!sB7Q3B!s=9!~h%0_PS3l!uG$!{d$mg00lNS3n!~h$Q3KO7S3o!sk@Q3IQ3ng00m5S3p!s7$!sw%JO2S3qQ11!#LR$3!sv+rO7S3sQ1uQ3EO1Q!u/VQ!tw$kgS3t!tw/u!twFQ!tr&qQ19O3S3v!sd&O7O8Q3LQ3O!#4@$!#44$!#4'$!x'$!#3{$!#Yh&0O2S3wQ1Rf0Q1XO2S3xO2S3y!#3,+1O2S3z!}G$!~p&1pO2S3{!#Bl$!#?J'=f0fDf<O2!#4]$O4O3O6O8Q1xQ3>!#UA$3|Q3|!#JQ&;Q3|O1S3}g00mXS3~Q1d!#Dl&g00nYS40Q2[fHQ!#?a-F!#?i4!#?a-Q2]O3Q2^Q2_O4S41Q2|O2S42Q1fO2O1Q1oO4g00o^Q3|!ur$43!#Kx&g010@S44f0O1Q40Q41Q30O2O3O2i2A2bs!v\$AO2eQ!#AY%Q2`Q31O4eQ2XQ2YQ2aQ36Q3:g01d3!vG$W!#WV%S!~n%!vo$!s<0X!va-000!sH'JO2S45g015jS46g01d[!sv%!#M&$!#LC$B2Ha!tb$BQ45Q46!sc'!sz/12Bg01e?S47fF!#^'%!xD$FO2S48!sY'ZO2S49!s4'YfH!s9$!tj2!si%[O2Q!s_,[!uL,!s\$[!s\7I!tG/IO2Q!t9/K!t97!#5M%!#3L0g01f!sA$!#?3$2O2f1g00[;S4:!xq%4S4;!#3o&Q!#3j:1fNS4<!#3jU1<CS4!|L$!#?Z%!#fc%2S4>!#32&^O2S4?O3S4@Q!~2/!~/A!s|&I!sl'bO2O3Q3t!s?&!t,,`O2S4AO3S4B!~M+!#4-'!uKV!tH333O2O3S4C!tK$B!u3I@!tx,!u9,p!so%D!#4DKi2C4__x!#9W$CQ!#:<%!#e=&1!vy&Ef0!y`&]f0Q!#e'&1!v8&F!#er01!uF$S4GQ1]f2!#eO%!sB&2Q!#g9&1!#4~$4H!#4~2!s+$Cf0fIfKf>O3!#5-$i2D7__sat27!s7$Di2E!s7&8!s7$Ei2F!s7&9!s7$Fi2G!s7%30!s7$Gi2H!s7&1!s7$H!u&+Q40Q2`!#4d%I!u6$!s<,30O2S4J!u?0Q4J!u@'Q4I!w>%2!#4R26!#4R0!#I{'Q!#Il0!#fu$Q23Q23f6!#In$Q23!wO$D!s2%!#E|$0129!#=z3!};&!}6,!#:a?!y<$2!we$KQ3JQ4K!z'+!y<9!tQ+Q23O3f!vh%>Q1YQ23Q3TO2Q3U!s1%Q!#Fc,!t1&LQ1R!sN'S4M!#Fe$!s<,ZO2S4NO2Q3\Q4LQ4M!s+$NQ3]!s/$L!#FF%4L!}N%!#FA;3`!tn%!#Aj%23!#Er&Q!#AQ%!vRD!#?%W!}6$K!}cIKQ3nQ!#>k,!w5=!v?/{O2O2!w:'!#=p/!#=h,3}Q!#=[/Q42!zN%!#<e$Q!#<Y+Q!#<T08!#<T$!#<N89O4eg012W!z|%O2O6O6O6g0138S4O!sO+!#R]$31Q3;O3O4S4PeS4QQ4Pg014@!sc$!s|$IQ41O3!sU'9!s/'6!sg,!#S$'O3O3S4Rf0O4Q!t8%IQ41Q4RO4S4SeS4TQ4Sg015OS4U!#[t&GfI!#h?&JQ1KO!z>$VQ1MfG!#x1$Q!sP6P!sP+WQ1MfFO1O3S4XQ46O2fCQ4UQ!s3$fBQ1KO4O4!sl,!t%$!~~$[fI!#A`/G!#Ah4!#A`=YQ2|O2!tp1!t[$!wk$YQ2cQ2}O1S4Z!sL&46O2O2S4[eQ4[eg016FQ4YfIQ2=g017OS4\!#;|$7oS4]O2S4^g0198S4_!xp$]Q1JQ2|O4Q2=Q4^Q!s=,PQ4ZO4Q2>Q4^!t|%S4`O3S4aeS4bQ4aQ4U!#Eu+HO2S4cQ1RfH!#F?$4d!~=%!sH+GO2S4eQ1RfG!sH&fO2S4g!sK&48Q1RfF!sA&hO2S4i!uT$S4jO2!wB$cQ4dp-0Q!#LH?!#?W9!~2<og01;=!sB7f3O6S4kO7S4l!#J|+u!#<0DI4__p!#VY$IS4m!u%&1QQ3wf1O2S4nQ3z!#;%3IS4of0Q1RfI!u{&pfIfC!#;7&!uos4kQ3rO7S4q!uR,r!uRC!uJ'r!uJ+f1Q3xO2S4s!#Ka%X!#=T5IS4t!uQ$!#EP%S4u!uQ/O4!xM$gQ4j!s/$eQ4fQ4mQ!v-$4dfHfA!sQ'Q4rQ!sr-HO2!sD/!so&iQ46!s/$8Q4h!so,ffGf?!so:GO2!sD/O4!~@&!~B&!{&&g01<fS4vQ2[fJ!~D0H!~L5!~D>wQ2{O2S4x!#KH$4x!$&G'!t:,Q4vQ4wQ2}O2S4y!sO&y!sO>~O2S4z!sO&z!sO'!~~%O2S4{eQ4{eg01=k!sV$=Q4\Q3fQ1BO2S4|Q4_!s4%Q2{Q1X!~o&!s=/}!s=9~!s=&>Q4|O1S4}!#7X&~O2S50eS51Q50Q1KQ46eQ46eg01?5Q2[fK!va0I!vi5!va<Q4}O2S52eS53Q52Q4Ug01@?S54Q1dfMQ2[fL!t'0J!t35!wf=55Q4_g01AHS56Q2;Q34Q2@O4S57O4S58Q1QQ!t8'!sR$Q!sM&5!sM&9O4S5:!sM<2Q4ZQ1[Q1wO3S5;!s[&<O4S5=!t&>3MO4S5>O4S5?!sM;5;!sM&!sy$A!#6?$5BO2S5CO2S5D!#6I$!#O]%]f!#VD$!#H]'J!#Fi$3{O2!#3v[!#6'-!#AgE!#Ka'!#4%G!td&4n!{b'H!#3u6!#6E$K!{j$fKfE!#6Bc!#5{-!#C^?CQ3t!#C^,!uJPsQ1\Q4G!wD%!uJ9Q1SfK!uJ1!#4P%!x?&Q40Q55!#L#$5E!xK0Q5E!xL,O2eg01CVS5FQ55Q34O2eQ2;p-0g01D\S5G!yg'7O3g01E9S5H!z,'g01F>S5I!sI-S5JO4Q!ss%5JO2n!#~<&20101eQ58eQ4UQ5:Q5D!z?0H!#PB$5KO2S5L!zE&H!#Mb$3{O2S5M!zH~!zH0!#SA&4AO3S5N!#a=&5O!zYZFO2S5P!x884pfI!#:U+S5Q!zX~!zX&!uT+?O3S5R!zf0S5S!ziWE!wh&T!uZ9u!uZ%S5U!zh>30O2S5V!xt&W!zk,V!xr,O2S5Xe!yt&35!zi+Q!zd,9O3Q!z_,Q!zZ,9O3S5Y!zZ,Y!zZ6:!zZ%=Q5C!zZ0I!#l%$5ZO2S5[!zZ&IQ1w!zZ+\!zZ~!zZ8!#Zu%!te$]O3S5^!x1+_!zeY!#Yq$!sw$!wI$a!#6M:J!#6M$J!#C>+S5b!zv~!zv2!up&wO2S5cO3S5d!{%2e!{%V!us%!sz$f!xA&g!#6y=J!uv'S5h!{:>4!yG$i!vt&j!{:,i!yR,O2S5k!{:'5;!{:7<!{:;<O3S5l!{:,l!{:6=!{:%?Q5B!#Nf%5LQ5!#Yi%1\!$$E%2S5m!#|S&1g2S5n!t=%1MQ5K!#V/&3MO3S5oO2!xXY!#qQD5OQ5S!#p?H!#ox$5PQ5T!#o\3IfA!#o\&!ur$mQ5oQ!#^]_4A!}3$?!#^RB5m!#Z3&g01h2S5p!w|&KQ1oQ!#8+~!#8+/5NQ!~s%q!#?lb1]Q4!#m{%!#?t8Q!#7{&Q3Vg01iBS5rQ1gQ1h!yL%!{Y%IQ13O!#3d&sQ3^!#JR%5rQ3QQ1\g01i\S5t!s`,!sX&!#|#%I!#lH&5u!#{-,Q!#cye!t%-vQ3tQ5]!xRDs!#__+!$LC/I!#:Z%w!$LF0Q5wQ3R!#N;$f<f1g01j>S5x!s_,!#gh$S5y!$:Y$f!t\$zO2S5{Q1RQ5z!sl$y!sl$S5|O2S5}!}v%!sG2!#rM$O2S5~Q3\Q5{Q5}!sJ4!#dP,[O1S60O2S61O2Q3_Q5{O1!#d~@5zQ5z!w]&!tr$62Q5|Q61!$&581]Q!$'pD]!sS&!$&541]!$&58S63Q5yQ5y!tX'yO2Q3RQ60Q3hOBO<O6f0O4Q5~!t%'!y@3;!#[mZ!yi?5NQ3tQ4>!#:%&64!}dB>Q3nQ5qO!#sB3!tL:!swJR!#rDK!s+$C!ws'!zO'0!zO%65!$ID$Rf1Q1]Q65!yw+!sQ&4F!$J0$Rf2Q4EO!#qf9!{<&3O2S66fL!#{y$212>i2J3Hx!|[%JO2i2K2Hx!t`$K!y1%O8!#Yo&5X!s+$!#:B%Q!#:=-WO!|a$eS67g01kES68Q1^!$BU%!#:T%O2O2e!#<2-35O4!#<W4>!#<W:>O3S69!#<W'69!#<W5?!#<W$A!#\b%1QQ5[Q5\!#<W+[!#?G$6:!u;6ZO1Q1k!#<R&6;!#<R}_Q5e!#<ROaQ5g!#<R3JfC!#<R-6:Q6;!#76`5]Q3tQ5c!#6~B6:!#ss'!#<M'ZQ1kQ!#E[~!#E[/5^!#93,4O1S6<O2S6=O3S6>!#<`e5`Q6<!#<`=!$?#&3VQ!#<[-k!#<[0!tc%?!#<[4Q!#<V55uQ1kQ6<!#6N%!sb%@!#<Qb!#<A$6=!xAD?!#<A9J!#>q$6A!#<A16A!uA$kO1S6B!#<I%;f1Q!#<D-K!sb&C!#:F%D!#;M+6CQ6BO2S6EO2S6F!}Y%!sG3<!#<:%6GQ3\Q6DQ6F!sJ3!#:c,6<O1S6HO2S6I!#<:$6DO!#<:G62Q6EQ6I!#</_63!u&$!$A{%Q6CO2Q6BQ6HQ3eQ!$>[Kg!xs&6@O<!#<4,6GQ!#<4~!#<43^!#<41J!#;;F6>!#<4L!swH5d!#<4d!z?$K!#<40K!yq+!sQ&5`!#<4+5f!#<4;66fM!#<&+!s+$J!#AL%!#;u4k!{8$!#9`6jO1Q67Q68Q1w!#=f$!#;k;5;!#;k6@!#;k:@O3S6L!#;k+L!#;k5Ae!#p^'O4O4g01F[!sq+!#nH$!st$O2S6MQ57Q2=Q6MQ59!s/'<!s/'>!s/'@Q2>Q6M!#l0&O3O3S6NO4S6OeS6PQ6Og01GeS6Qp,2fxQ1dg01kbS6RQ2oQ2>Q2;O1Q2=Q1;Q4]O1g01JAS6SQ30!s>0Q6SQ38O1S6T!s<0TQ2>!s4'!$$4'6UQ4`Q4~Q6NfM!#n%%K!#nA4!#n9-S6VQ2]!#n:$Q2KQ2MfNQ1{g01KGQ37Q1|O1S6W!vD$]Q2c!#7g$!s4,!#7x$!s9,|!sB-j!sP0k!s40l!s40m!s40n!s40o!s4/2d!s40e!s4+38!s/'0!sF-!tz02i!s40!tl02!tl02!tl02!tl,4Z!s=-!tg1p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!s40x!s40y!s40zO1Q2>!y2%3!s$aS6X!$'R$LQS6Yg01m1S6Z!#sH&kQ38!#w:$6YQ6Z!$\?&oQ37Q21!~B$2>Q6!$/n%S6[Q1gQ2~!t{&!#xC1!$uB:!s%~!s%XaO1!s$~!s$4S6\O1S6]!#{Y7!s=8~!s=81h!w%&6\!s}%^!sJ6!#C#%!sB8i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=82d!s=9e!s=9f!s=9g!s=9h!s=9!v292!v292!v292!v292!v292!v292!v2:p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=%!$+'&!s$cQ2=Q56Q34!s/'5!s/&5;!s87>Q56!#58&_!sh,!#?<$56O2S6`Q!$%Z$!s|%35O!#5o$`O1O3Q6_!sU&!s%&]Q1BO2S6aQ3fO2S6bQ4]O2S6cQ4_Q!s4$!s/$aQ3fQ4_!sV%!$kv$O4!#jR%!#7<&!sYDf!sY+0!tb&c!#9'%9S6dQ4RQ2NQ4\g01MXS6eQ3!$@e%2S6!sp$!s9,Q!sU$O4S6gO2S6hQ1DQ6fg01NbS6iQ1dQ!#A2$3M!#A5'6Ug01OdS6jQ2K!#@I$g01Q1Q1BQ6VO2S6kQ6NO5Q!$B'&8Q6gO3dQ3NQ2NQ1:Q2MO2f4f3!$}Q%L!$v8-g01QQS6lQ2[fN!$0]/LQ!#AR3!$0]<6mg01RWQ6dO1S6nf0O3S6oQ1QQ2!#Fh&!%+b$1S\g01TeQ4`g01UnO2Q6nO2O2Q2@O3S6pQ!$v]-P!%+70L1rpB112LS6q!u2%W2S6rQ1dfOQ6mQ6dO4S6s!$x\1NQ2MfO!$|43MQ40Q!u-$X7!u-&t!%1Y%Y:S6uQ6mfOg01ZB!sD&v!$x`&6w!#H`$O2i2M1RpB012MO2!$z//!vp%O!vp0M!vx5!vp>xQ!vf'y!vf&!v;2Q!$yr3LS6z!tK$!v1$PQ6x!v1&{!v12OQ2MfP!v1:xQ!v#%Q6uQ6xfPQ!up-|!up'!uk%!$|r=PQ2LfQ!t132S!$|s%Q!$|_%L!$|s5M!#Lk%!$|s,6}!$|s=R!$|s76~O!$|s'f0!w]0Q!w]0O!s-&N!wm,!w]=70!w]'71!w]9S!w]672!w],RQ70!w]%73!vR2QQ2MfR!w]970!w]-70fR!w]-74!w]'!uZ,R!uZ0P!ub5!uZ>5Q6nf1O3S76!uZ31G!%3%$Q1GfT!u`77!u`,SQ75!u`&8!u`2RQ2MfS!u`11!u`'5!u`/5fS!u`/9!u`%!z7>TQ2LfU!z7<U!y{&P!z76Q!z757:!z7>V!z787;!z70!wU%T!wU0R!s-&Q!we,!$A><6nf3O3S7<!wR66!wR'W!wR7=!wR,VQ2[fU!tS0S!t[5!y&>>!x8&?!w52UQ2MfV!w514!x8'>!x8/>fV!x8/@!x8'!uK47!uK'X!uK7A!uK,WQ2[fV!uK0T!uS5!uK>B!uK&C!uK2VQ2MfW!uK15!uK'B!uK/BfW!uK/D!%OC$!z[<XQ2LfY!z[<Y!zG&T!z[6U!z[6E!z[>Zf!zK$F!z^5G!z^0!wC29!wC$!s]2LS7H!w=,ZQ2[fY!w=0W!s-&V!s-&U!w=@I!w=&J!v<2YQ2MfZ!v<18!w='I!w=/IfZ!w=/K!w=%!to'[Q2[fZ!to0X!tw5!to>L!to&M!to2ZQ2Mf[!to19!to'L!to/Lf[!to/NO3!y+>\Q2Lf]!y+<]!xp&X!y+6Y!y+6O!y+>^!#4a8P!#4a0!vd$]Q2[f\!vd0Z!s-&Y!vt,!#4f=!va$!ub3]Q2Mf^!ub1<Q!$_?']!t>0[!tF5!w|>R!wG/Rf^!wG/SO!#<[2^Q2Mf_!sE&T!s=+=!%AV+_!w&&Z!w>6[!w>6UO3S7V!#l,+!t=$!t%1!u]'^!u]0\!ue5!u]>WQ6W!u]+Wf_Q6[!tQ+X!u]4_Q2Mf`!w61>!uZ,`!uF,!uZ4\!uZ6Y!yR'ef0O1Q7VQ2OQ2PQ2C!#K0$Q1:!tO2af0fb!tN1@!tN,b!t:&]!tN6^!tN4O!$ox$8S7Zf1Q2Lf0O6!t=2`Q2Lfa!t>1?!t>,a!uR,!t>4]!uf6[O3Q2TQ2U!uX&1}!uX5cQ2Lfd!sW&\!s=+Bf0!tC&d!t/&_!tC6`!tC/S7!~d%S7^!ua'f1Q2S!u^6bQ2Lfc!u^1A!#3:+c!vb,!tA4_!u^6_O3g01[FS7`!#4T:dQ2Lfe!t@1!#4T,e!uG,!t@4a!t@6aO!#4T<f!#4T8b!#4T&f!$A#$!|o%!w8-Q2SQ!va+cO!$lq0BQ26O2Q28O3S7d!tD01GfD!#?[&e!tJ5S7eO2S7ff0Q4UQ7dQ7eg01n8!t#+!$mr$25!%fh+25O2dO3S7gQ2:eS7hO2S7i!~_,c!~_0a!s-&`!s-&_!~_>g01nVQ6XQ7hO2!vs%8f>Q7hO1!#UF&8O2S7jO6!uT&7i!uk$!}Z'!u,%DQ1:f0!s?$!z#%Q7jQ1GfC!vD$f0O6i2N1ApB212Nf:O4S7kO4O4i2O3Hms!s>$!#vt$7!s2/i2P4__rc!s4$P!t$$Oi2Q4Hinv!s4$Q!$8E$n211100001012!#t8%!sF$7i2R3Hfr!s3$R!sSES2H!#T0$S!sRC!yQ&!sL&0!sL-!%V}$i2T1e!u-$Ti2U4Hsok!s4$Ui2V3Hfb!s3$Vi2W3Hv!s3%Wi2X5Hpin!v,%Xi2Y4Hsc!$%g$Yi2Z3Hs!v$%ZQ1}f0O6!vC%Q2M!s3-!#>V<!%at$EO1fG!},3!#5#'G!|q&B!},6C!},6l!},>H!},9m!#>[+efD!u0%0127!%Yw$!%^}&F!yx&BQ1FQ2D!%U=5!#nz->Q1>Q!%YL17n!%U^$7oQ1MQ7nO1S7p!$%m%7nO!%Uf07oO!%Uf&7pO!%Uf/7q!~5'!tF$!s}$!%Uf%7n!%Uf$7pO3S7r!%Uf%7oQ2R!#85&!%UxI7o!%Ux&2VO3Q!%Ta4Q4QQ4PQ4TQ4SQ!$vK$!$jD$!$iE$6PQ6OQ!#{@+Q!#{;0!#zD0!#yv-7nQ7pfNQ1{!#b'$Q!#a|&Q!#aw;Q6jQ7n!sw'!#aeB7p!#ae<Q!#`c$6q!s+$!#_P47p!#_P&!#^c+!v,$!#^^3y!s+$!#]E$!#]547p!#]5&!#\aO7o!#\a&6}O3Q!#[I7!#ZV$!#Z0$!#Yx57p!#Yx&!#YL0!#XY$!#X,$!#Wu57p!#Wu&!#WIG7o!#WI&7:O3Q!#V11!#UA$!#Tm$!#Sw57p!#Sw&!#SK-!#Rw$!#R%57p!#R%&!#QUE7o!#QU&7EO3Q!#P:1!#Ol$!#Nv57p!#Nv&!#NJ+!#MT57p!#MT&!#M$C7o!#M$&7OO3Q!#Kh1!#Ju57p!#Ju&!#Ic77p!#Ic'sQ!#Hy$t!#Hy2sQ!#Gg77p!#Gg&!#F}3tQ7qQ7r!#<I%7pQ7Zf1Q7o!#Eo77o!#Eo&!#E,I7o!#E,'uQ!#DAF7o!#DA&7_O3Q!#CR>7o!#CR&7aO3Q!#B:9uQ7cO3Q7ff0Q!#>>$!#>7:!#>/-!s+$Q!#<~GR!sLH!#=rc!#=m$!#=e$!#=^$!#=W$!#=N$!#=F$!#=?67p!#=?MF!#=?+7lO3Q!#<#?!%od'102!t}$!s'$!t2>DQ1MfCO1fE!y%&v!sA+!#>M,E!#>9%@!#>M5A!#>M'!%xp$qO2O3S7w!sv$!#GS-!%ws$1qO1O3!#>e5F!#>e$S7x!#>h0!ud-!u>6!t~1Mg01o[O1Q!tM61Gf0Q7gO2!tT1!#sM+Q!%x{$7gQ!%y+3!&07&w!%pB%!%y'%Q2@O3Q!u#>i2[2WM!s5$[i2\2WZ!s2$\i2]4Cbad!s4$]i2^2C!s@%^i2_2D!sg%_i2`2D!%2+$`i2a3HZ!%OU$ai2b2H!sW%bi2c3HS!s?%ci2d2HS!s2$di2e4HFR!s@%ei2f3HF!#FR$fi2g3H2!yM%gi2h2H!t@%hi2i3H!%xB%ii2j2Z!}2%ji2k1!s~%ki2l2!so&l!s+$!#3F$Mi2m1!ua%mo").
Qed.

(** lens[256] = 0: "invalid code -- missing end-of-block" *)
Lemma cl_tab_noeob : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP : Z),
  getr R 2 = zw FR -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) ->
  cell s6u_segs M (FR + 128) 8 (S + 168) -> cell s6u_segs M (S + 680) 2 0 ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_T) M s6u_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_7))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 11 = zw BAD
    /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP H2 H26 HFR HFRa HS HS2 HSa HZ HZa D1 D2 C128 C664 CZ Cbad WZ WM.
  unfold cl_T, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex s6u_segs clD_C 20%nat [false; true]
    [RVal (EAdd (EVar 33%nat) (ELit 168)); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
    NoRegions [FR; S; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x938))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** lens[256] != 0: lencode = next = codes, lenbits = 9, then inflate_table(LENS, lens, nlen, &next, &lenbits,
    work) (ra = 0x9a0, s2 = have) *)
Lemma cl_tab_lcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S nl e hv : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 12 = zw nl -> getr R 10 = zw hv ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= nl <= 286 -> 0 < e < 65536 -> 0 <= hv < 2 ^ 31 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (FR + 128) 8 (S + 168) -> cell s6u_segs M (S + 680) 2 e ->
  cell s6u_segs M (FR + 16) 8 (S + 1384) -> cell s6u_segs M (FR + 32) 8 (S + 160) ->
  cell s6u_segs M (FR + 112) 8 (S + 136) -> cell s6u_segs M (FR + 24) 8 (S + 808) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_T) M s6u_rom)
    (mkst R' (zw AddrU.f_inflate_table)
       (wbytes (wbytes (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 9))
               (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) s6u_rom)
    /\ getr R' 10 = zw 1 /\ getr R' 11 = zw (S + 168) /\ getr R' 12 = zw nl /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 136) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw cl_LR /\ getr R' 18 = zw hv
    /\ (forall q, reg_in q [1; 10; 11; 13; 14; 15; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S nl e hv H2 H26 H12 H10 HFR HFRa HS HS2 HSa Hnl He Hhv DfS OS Rod C128 C664 C16 C32 C112 C24 WS.
  unfold cl_T, cl_LR. symex_pc_lit.
  symex s6u_segs clIT_C 30%nat [false; false]
    [RVal (EAdd (EVar 33%nat) (ELit 168)); RVal (EVar 35%nat); RVal (EAdd (EVar 33%nat) (ELit 1384));
     RVal (EAdd (EVar 33%nat) (ELit 160)); RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EAdd (EVar 33%nat) (ELit 808))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (12, EVar 34%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 287); (35%nat, 65536); (36%nat, 2^31)]
    NoRegions [FR; S; nl; e; hv] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x938))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LC" G end.
  match type of Hms with ?T => idtac "HMS-LC" T end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
