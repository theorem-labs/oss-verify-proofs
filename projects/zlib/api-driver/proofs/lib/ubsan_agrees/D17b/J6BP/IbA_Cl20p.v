(* ZIB_P, IbA_Cl20p (mmap-port): the P twin of              (       ): TABLE's whole arm (tab_arm), against
   back_TABLE: the header (IbA_Tab16p), CODELENS' entry and loop (IbA_Cl7p / IbA_Cl17p), then the tables (IbA_Cl18p /
   IbA_Cl19p). Every end is an arm's end (ib_arm_post), or LEN's arm entered at +0x8ec when both tables are built
   (g-residue's framework IbArmL6p.ib_arm_postL, r3). in() has nothing left to give at TABLE (the loop's invariant),
   so no step reruns on a refill. P's CODELENS entry stores strm to FR + 0 (cl_ibmem_sp0,        's lemma). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateArms InfBack InflateInv InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbRomL6p IbMem6p IbMem8p IbArmL6p
  IbA_Stored4p
  IbA_Tab8p IbA_Tab9p IbA_Tab11p IbA_Tab16p IbA_Cl1p IbA_Cl7p IbA_Cl9p IbA_Cl17p IbA_ClM3p IbA_Cl18p IbA_Cl19p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Cl20p () := KReplay.lz_vm "#$8vC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b4J6BP7IbCtx6p4ibstI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!u7>Z01!sD@2I!wOh5IBMEM00!stjibctx00C8!stU7CatExec6wbytesC9!siU2E1:SymEx2Expr2zw!wB<3add!sC=sub!{Mi5bc_sp!sri8IB_FRAMEC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!vu$K!{1;3nat!{u/!sE71!{M82eq!{L>6moduloC!~+@;bv_unsigned!yRW8PropExec4getr!x&mR0K!#44C1!#3IF1K!vX74True01!#3$=t!zc=pow!u_mZP!#7~ibc_S!temC!tenW!temWN!{o9or00!t4i6bc_INP!ssoN!ssmNIN!vkmNN!#<M;4bool!#3b=3lebK!scA!|k=6leb_!#<q-!#5%11!uYa9IbA_Cl20p@cl_rod_below_img!t#\3J6P9InflRod6p8ROD6P_HI!#;qY6MemRel@!s7$_out_w!#8q@4list02!wu=prod!#Bt-!sF81!t-B1!uEa>!uE,reflI4!xm&9micromega:ZM!s1';!y&%!t3$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1I!vaA!u@76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!u|=uni!t\?4kin!zG$!t|D4K!t|L!su77EnvRing5PExpr!w@8!sI21!t?D3Op2!spG!#CR<!v=%!}>=!#LD&2!v?F5!sJF!t{F4!xY<8B!sm&!sH6!|--CZ!sT$Checker_sound!sXA=!sX0!sR6!{>&4findC!#8t68eq_ind_r!zG<3nat!#GB>of_nat!xaI5!vdE7C!xA<length!#NV^D!si%_!#Jm/!v686!v6%!vq6;ZifyClasses7rew_iff!sMB9and_morph!wJ9iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!|MF6!#EC75False00!#;t`:in_frang!#Sw[!so&;sub!spi9!#=W'!x_83not!{,XStoreOk<!#@s$_grows!#BhpLO!x<F7!sJF2!v`a<disj!wS+;!#FDh3Sp0>cl_ibframe_sp!#LYi7!sx&!wRj;rod6p_clear!vea4cell!td\2DP5DPImg5pseg!z$X8ZlibSpec6zmodel<InflateState7is_mode!t#t3w_!t|h7InfBack3b_w!wOW7DslSpec8ZArmsGen7ib_instI!ssg8ib_outst!#T`X!waDlast!t#t8is_wsize!t$yhave!|Aa5cell!yTh6ZIface7arr_ge!viu9is_wind!#_'X!xmBr_next!}Pwr!t|x!xg$!yiuc_inpu!u~xc!yzoz!#GC%!#I<;snd!#5hqi!t;=fst!#6,g9ibo_total!u2ro!tmmcalls!suh;ibo_stopped!swh5ibo_h!#b<A2!zEn;arr_of_li!#90X!#B84;ib_msg_add!#3>t6ic_msg!~;uLE!#h'i:ib_codept!utu:is_lenc!#B_v;is_dist!t'x!u/&bits!u/|bitsI!#:Fs!x9&00K!t%|1!#;Kus!zB$!#Rra6mapped!{~i6ibarrsK!ssh!$+n%!#k{bcell!s<%!#UO$!#S%39SatDivModCZ_mod_nonneg!s,&!#_H;>pow_pos!sN&!#Y@7!#|t$!#`4<:pow!sf9!#8]+:comparison!sp>7!sL%!#H3a?cells!vL-!#uu;mul!#akD5!#b]H!$$P83and!#v$b!ya'<!zV%!sF%".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

(** a lift that answered with in() exhausted: the helper ran on the state as it was *)
Lemma lift_ok_inv : forall {A : Type} (a : AM A) (b b1 : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) (x : A),
  lift ZArmsGen.ib_in a b = BOk A x b1 -> snd (ZArmsGen.ib_in (b_i b)) = [] ->
  a (b_w b) = ARun x (b_w b1) /\ b1 = bset_w b (b_w b1).
Proof.
  intros A a b b1 x E Hn. destruct (a (b_w b)) as [y w1 | wl | rc w1] eqn:EB.
  - rewrite (lift_run a b y w1 EB) in E. injection E as <- <-. split; reflexivity.
  - rewrite (lift_null a b wl EB Hn) in E. discriminate E.
  - (* E goes back into the goal first: a cbn of lift_k on the literal 64 unfolds all 64 levels *)
    revert E. unfold lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|]. cbn [lift_k]. rewrite EB.
    intros E. discriminate E.
Qed.

(** after a refused repeat (mode BAD) the tables are skipped *)
Lemma tables_atbad : forall w, is_mode (w_s w) = BAD -> back_tables_am w = ARun tt w.
Proof. intros w Hm. unfold back_tables_am. cbv beta iota delta [abind gs]. rewrite Hm. reflexivity. Qed.

(* copied from        's                   (        , lines 38-140) and IbA_LenSym3p's rod_below_img (        ),
   renamed; a framework candidate (g-residue) *)
Lemma cl_rod_below_img : ROD6P_HI <= AddrP.img_hi.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Section Sp0.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* zlib 1.4 (                 , STATEMENT EDITS, read off inflateBack + 0x54c `sd s1,16(sp)`): the arm's spill
     slot is FR + 16 (out; 1.3.1: strm at FR + 0), so the two spill lemmas take the slot's offset d <= 16 (as
     IbA_LenSym4p.ibframe_spo / ibmem_spo) *)
  (** the frame's tracked cells lie at FR + 24 and above: a store to a spill slot FR + d keeps them *)
  Lemma cl_ibframe_sp0 : forall (M : word -> option byte) (d x : Z), 0 <= d <= 16 ->
    ibframe v M -> ibframe v (wbytes M (zw (bc_sp v - IB_FRAME + d)) (Z_to_le_bytes 8 x)).
  Proof.
    intros M d x Hd Hfr. pose proof C as C'.
    destruct C' as [_ Csp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
    assert (Ih : 0 <= AddrP.img_hi) by (apply Z.leb_le; vm_compute; reflexivity). unfold IB_FRAME in Csp1.
    assert (HA : agree_out [(bc_sp v - IB_FRAME + d, 8)] M
                   (wbytes M (zw (bc_sp v - IB_FRAME + d)) (Z_to_le_bytes 8 x))).
    { apply agree_out_wbytes; [apply agree_out_refl | unfold IB_FRAME; lia | rewrite length_Z_to_le_bytes; unfold IB_FRAME; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [in_franges]. lia. }
    destruct Hfr as (Fsv & F120 & F72 & F80 & F96 & F64 & F112 & F56 & F32 & F48 & F8 & F40 & F24 & F16 & F88 & F104).
    unfold ibframe, IB_FRAME in *.
    split.
    { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
      assert (Ho : 136 <= o <= 232).
      { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
      eapply cell_agree_out; [exact HA | intros y Hy Hin; cbn [in_franges] in Hin; cbn [Z.of_nat] in Hy; lia
                             | lia | lia | exact Fq]. }
    repeat match goal with |- _ /\ _ => split end;
      first [ exact I
            | eapply cell_agree_out; [exact HA | intros y Hy Hin; cbn [in_franges] in Hin; cbn [Z.of_nat] in Hy; lia
                                     | lia | lia | eassumption] ].
  Qed.

  (** IBMEM across the spill store (sd s1, 16(sp)) *)
  Lemma cl_ibmem_sp0 : forall (b : ibst) (I0 : Z) (M : word -> option byte) (d x : Z), 0 <= d <= 16 ->
    IBMEM v b I0 M -> IBMEM v b I0 (wbytes M (zw (bc_sp v - IB_FRAME + d)) (Z_to_le_bytes 8 x)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_IbA_Cl20p ()) [] "#0Cvp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3p'4g0000g001;S1!s-$YS11g002<S12g002ZS13Q!s%1g003?S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g003dQ11Q12Q16!sY%<O1S1=pB1000S1>Q10Q!tK$4FS1?g004aS1@g005=S1Af1O2S1BQ1@f1g005[S1CQ!t:%DO2O2g0069S1Ep,1vf5f4f3O4p,1Cg007GS1Fp,1vO1Q!s/%Q!sN&8f7g008US1Gf6g009XS1Hg00:]S1Ig00;:S1Jg00;WS1K!sh%g00<cS1LO2S1Mf5O2!s9$>2S1Ng00>oS1OQ!s%7g00?NS1P!uq%QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1Wf4O2O3O4f0g00?mS1X!v8%@GS1Yg00@gS1ZQ1:g00AQg00BS!tk+C_Q!wx$DBS1[!wo$!wg&\O1Q1C!s5$g00DgO3O2O2!s9$!sK,]O2Q1AO3Q1?Q1@Q1I!s%$CQ!xk4!s%7[!s+'!s/+!s|&^O1!s$'S1_!s3,!s$1S1`Q1L!ta,!s%2!yc$a!sU/bO1S1cO2Q!wb'O2S1dQ!yR$ECS1eQ!w{-E_S1fQ1]!t+$[!s%1!tu&gO1S1hO1S1iO1S1jO1S1kO2S1lO2S1m!v2$X!zd$Y!t$+Q1DO2S1n!vT$S1o!vT$!sB+!t?5\O1S1p!u8'qO2S1rO2S1sO2S1tO2S1uO2!t8$eQ1Ag00F<S1v!uU,w!sB'IQ!s='!vN4!u>$x!t0%yO1S1zO1S1{O2S1|Q!uC%}!u@-!sm/!}w$~O2S20!uH%21O2S22!tb1GHS23!tb+24!tb,!s='!tb1[!s/'z!x`225O2S26!tc%27!tc,!sn,DO2S28!t[&9O2S2:!t[1HSS2;!t[,<!t[-;!t[7^O1S2=O1S2>!tR%?O2S2@!tR&A!tR-!se+!v/$B!tR&CO2S2D!tR1I_S2E!tR,F!tR-E!z@+JjS2G!sK,H!t@&I!so+Q!sE,Q1e!s4+!y]-iO1S2JO2S2KO2O2S2LO2S2MO2g00L6S2N!z=$|Q1JQ1MQ1cO2S2OO2!zS1!yd+O2Q!sX%26Q2OO2S2P!sP0!xR,!sP,@Q!sw4!wD,!sM,H!sM6E!sM41|!t2-!tW&!tm61|!t2-!tT&!sM:E!sM0H!uc;!st3!u`76!st5!v/:!sM4!v//!y<-LPS2Q!sA'S2R!y<-!s=&g00M]S2S!sK,T!y<&U!#78&AQ!sE,!y<$!s4&Q!y%'VO2S2W!to,T!wQ6Q!u>5T!vJ-!vl'!sM8!wx4!sM:!w&4!sM9!v[4!sM/1@Q1`!tg3`!t&/!ws+!#5[2b!#3m-X!sa,!x16HQ!sG/!ze/!w:'g00NjS2Y!sA'S2Z!x'-!s=&g00P7S2[!sK,\!x'&]!sS$!x-+!sH+!x-$!s4&!x-+^!~k'!sM01A!t6+O2!#Ai%2_O2S2`O2S2a!uD,\!x^6Y!uk5\!x^6!sM8!x^5!sM9!x^4!sM9!x^4!sM0P!vE$dQ1u!#C%&zfyQ1GfxQ1HQ1IQ1MfwO2O1Q1NQ1Wfv!#A^%O!s['?Q1mQ1t!sd'~f}Q1Gf|!sd,{!sd-z!#BD&!s['?Q1oQ1s!sd&p+01Cp+01BQ1Gp+01A!sm+p+01@!sp-~!sp,!sg%0!s%$?Q1Xg00QCS2bg00QcS2cf1f0O2g00R@S2dO3Q1@f2f!xD-eQ1@!sK%Q1XQ2bQ2c!sG%Q2dO3S2f!sO%Q2fQ1@f3f!yL$g!s;%g00R`!sc%f1n20010!s#$12!s-%0i201mpB0120i211n!s1$1!t~&2epB1120!s+$1f0Q1AQ1`g00S@S2h!tY$dO2S2i!tg+!sH%!ti&dO3i221HpB212!yk%!sD&1?Q1wQ22!vw-Hp+01G!vw&F!vw0E!vw,p+01D!vz&[!sj'?Q1}Q21!ss-Lp+01K!ss&J!ss0I!ss1H!wo,!sj%?Q24Q2:!ss-Pp+01O!ss&N!ss0M!ss1L!ss&b!sj'?Q27Q29!ss-Tp+01S!ss&R!ss0Q!ss1P!th+!sj&?Q2<Q2D!ss-Xp+01W!ss&V!ss0U!ss1T!ss&i!sj'?Q2AQ2C!ss-\p+01[!ss&Z!ss0Y!ss1X!th,!sj%?Q2FQ2M!ss-`p+01_!ss&^!ss0]!ss1\!ss&p!sj'?Q2IQ2L!ss-dp+01c!ss&b!ss0a!ss1`!th,!sj%?Q2RQ2W!ss-hp+01g!ss&f!ss0e!ss1d!ss&m!sj'?Q2UQ2V!ss-lp+01k!ss&j!ss0i!ss1h!th,!sj%?Q2ZQ2a!ss,20p+01o!ss&n!ss0m!ss1l!ss&k!sj'?Q2]Q2`!ss-4p+023!ss%22!ss/21!ss020!th,!sj%?Q2^Q2_!ss-8p+027!ss&6!ss05!ss1!#Q^'!sj%g00SZQ1@g00U3S2j!~\&!sn$:!sn'J!#Eb,!#=K1h!#=G&k!s,%lO2S2mp+029!tF18O2S2nO3Q1>g00VCg00WRS2og00X2!#4|$O2S2pg00XRS2q!#77&IQ!su%:O2S2rQ1~O4g00Y2S2sQ2pO1S2tO3S2up+02;!s'$Q2r!tE,9O2S2vg00YRQ!sK&O2p-0!#6>&og00Z_S2wg00[KS2xg00\7S2y!#Tm$\`S2z!sR$QO2S2{Q!s?$Q!s:&OQ1P!#>v$|!s9'PO2S2}O3S2~O3S30g00]IS31O2Q2sQ2wO1O3S32g00^5S33!s8$g00^US34!tA%_3S35Q10f2O2S36f1g00_QS37Q10O1O4S38g00_oS39!s8$g00`MS3:g00a1S3;!s;'a\S3<g00b;S3=Q3=g00b[S3>g00c;S3?Q!sQ&Q3<Q!sG$Q!sB%_S3@!tX%dJS3AQ10Q!s+$g00dmS3B!u]$`O2S3CQ!s4%!xc$3DO3!s6&1cO2S3EO3S3Fg00ePS3Gg00f7S3H!sF$4O2S3I!x7$fZS3JO7S3Kg00g:S3LQ3=O1Q3:!tn:g\S3M!sB7Q!uI9Q!uD$!th'AO2S3NQ3GQ!tY&!#Y?%2S3OO4Q!tY%Pg00h@S3Q!sv7f4O6S3RO7Q!ty+!tF@!t;%!v_&hdS3S!s=$IQ3DO3S3TQ3OO3S3U!tL&O8O8g00iG!sz,>O2S3Vg00iif0f2Q!#=c&g00j[f!y>$!#=c$g00kG!u]%f1O3O4S3Wi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__p!sB%8!|R,1!#\d'`!xy$!xn&Xf0O2S3YQ!#Gm&!{7%Zf3O!#?P'IQ1Jf2!yW&[f3O2S3\!#B6&!s++126!s+$7!s+$8f0Q1@!~H%1DO2!s0&!#4O%fq!~T%5i297__arith!uQ$9g00kfS3]g00lDS3^Q1WQ3^!u4,!#3m$;O2S3_g00lcS3`f0!#Fv$!#T}'9O1S3aO2S3bO!v5%1!v#,32Q!~0&Q38Q!}U&!{0:!yLBIg00mCS3cg00mjS3d!{&-]O2S3eQ12Q1j!#3U$f!zy+gQ!|OAQ!|J;R!t_BO!{,$!tO%DO2S3h!tB+i!{rL!#3S$U!sn'~O2S3jO3S3k!t+$!u[%eQ1:O3S3l!{x-Q3VQ3W!{&%!zv%!zm%!ze%!z]%!zU4ef0!#O4$3mQ1?f!#I,$!u4$!z?&IQ3\!tT$Q!x<%!z3DQ1A!#98&!z31!#;7%5!z$+nMS3nQ1<Q2vO2S3og00nmS3p!#:4+O6!ts$!|&$3_!#JZ$!u$$IQ3_Q3`Q!sf%!#:g':O2O2!#N3$O2g010>Q3^!sK3;!uR$3^!}&'!{<'=O2S3q!}7%rQ1ef2!t6$qQ!{I'O2!{5'f0!|#$p!sx-6!su3<O2S3sf!#RG$f1!sr$sQ3`Q1WO1S3t!ts,ZQ1?Q!tA2tO2S3uO2S3v!#K/$!sF11~!se%S3wg011AQ3rQ3v!sK30f0i2:1x!u'$:Q1~O1S3xO2S3y!tH$1jS3zQ3rO1g012H!y&+!s`$!s['e!}o'z!u>$f0O2O1i2;1y!sH$;!sN%f2f2Q2h!#=%%Q3uQ3yg012m!s{'!s%/I!t/0!s19I!sS&!sz$g01!#8a$!s1$46Q1I!tX%S3{O4!w\&!sa%1!v]$q!s^%Q3qO2Q3tQ3xg014Z!xd$!#48'`!wT$!tM83^!sg'!xj&!sI'WQ1~!sA&!wJ$<OBO<O6f0O4Q3w!|g-0!#@Y&!#5E+4!sw$6f1Q!#@J$3O2S3|O4!#5\C!#=aVU!#=V,[!#=V'}!#4?'~!sfB}Q3cQ3k!sV'40O7S41!#4r&g015?S42!sh841Q!#>U95O6O7!#4XHi2<4__x3!s4$<!s+$!#4f-0!|},1Jf!#B=%43f1O2S44!zB$!{p'44!|=+Q2N!s^01!s^&5!~T$46!#<e$ef3!s^$6!s^+f4!#5Q,!#5K0<!#5Q&g015cS47f4p+02?!#5N+1!#5I&i2=3Hy0!s3$=g016@S48Q2oQ2pQ!#IB'!~;%4Q2tO3f2O2ei2>2Hy!s[$>!u}$!s+%;g017IQ2uQ2r!{1$oO1O3eO9g018S!#I=&f0O3Q1;g019[S49Q1XQ1=p+02=f!wb$LQ1<O1S4:O3O1S4;g01:4!#6%+<!#7k$>Q1HQ3qO1!}'$5!tT/Q1;Q4;Q!t%'f3f1O1Q!sv%!vP-!sN$!w@$g01;=S4<Q1ZQ1:!}z$4=!w<$Q4=Q2jO!wP$>f3f1p-0!s%%!xc-0!vN$wQ2x!#K+0SO2S4?!s:1RO2S4@Q30O3S4AO3Q!#K$0!}O3!s+%!}P$4O2S4Bf2Q!#Jo'f1Q3|O4S4C!}d[!{x96O6S4D!}BH!~&%5O2S4E!#>5&7!#@YC!t#?4EQ3GQ3C!st&!srDK!#AoZP!uu;7O6S4F!tI,g01<MS4G!#3^82!tCP~!tC;8O6S4HO7g01=1!sH7O5S4IO7O6O8!s$%!#B9K<i2?4__x4!s4$?!#4e$i2@4__p!#9:$@i2A4__p!#5/$A!{J91?f4Q1ef2f!$$\%@f4!#Vs%@Q3Xf!#l3-f4O2f8!#5244Q2lO2f5O2f6O2f:O2Q47!s'$!#CK1!s+5!#586?!#5>$!s+$@!s+$Af!#>j$!}~$!}l$JQ!#JD-?O2!#6?%!#KQ%?Q1D!u9%4<Q4JO2Q2jQ4J!#6,2f6fu!#Bn$;!#66$Q49Q!#6#4!t6+>!t6%!#61$!t]&!#C4$1e!#=O%!#4[->!#4X%4f1O1!tJ$f1O1O3!#4\0!t1%!#vA+!#9O$K!v}%!#i-$S4LQ26O2S4MQ!#:-&f4!#E{-f4!x-%O2S4N!xO1!#4y=VO2S4O!s:1UO2S4P!s:&!#5>'4@Q2|O3S4QO3O3S4R!#5:'!t#8WO2S4S!s:1TO2S4T!t#32{Q2}O3S4UO3S4VO3!#6;3O3S4W!#6@7!#66$5Q10f!v;$XO4S4Yf1!#6_/5O2S4Zf3!#6_+S4[O4S4\!#ACw!#69$\O2S4]Q3GQ!#A>'!#6wGA!uM$]!sm'^O2S4^O3S4_!#7,'S4`!#70`_!#XP'Q4E!#[y&!vD$aO3S4b!#7IJ!#8=D4]!#CZ'c!suC!#6p:!t4@b!uA$!#Z`$TQ3EO3S4d!w6II!to$!#:|&S4e!uhF!#9i<!#Sz-!#9IP41Q!#8O&S4f!#8TT!#8L$i2B4__x!sF%Bi2C4__x!sN%CQ!~l5!#3G&!#F:,f4!|8%g!#3J$h!#4,%5!|h%i!sH$!y=$!#8r$!s>&j!#z6%1If6!sD$Q1JQ1Jf3!#Fl%k!#\k$4l!s\%3!s\%m!#9J-!tD$n!sz$!#Uc&!#9U15!#9U$!sa$of7!u&%7Q1IQ4o!#H>+!#9h5S4p!#9qWB!s+$Cf0f5f6!#7>+2p+02D!#95-3f4p+0!#F?$B!#9:IC!#9:-S4qf1O2O1e!#93-g01=US4r!sj<A!sj/f3f2O3S4sei2D2H!#9}$Di2E2H!#aR$Ei2F2n'!s2$Fi2G2a!s2%!#bz$0Q4KQ4MQ4s!v>4F!s+$!sM'!#Vp&Q1CQ2>O1S4tO!#:<%uQ1@Q4L!$>E-4v!t%$N!#H$A4A!#GQ:!#F}\!#E^E!#7;'4D!#5@a!#_'%T!#6G%4tO2S4wO3S4x!#3h/!#3cY4F!#3c^!s{;HQ40O7Q!#EP-!#3xR!s+$8!s+$@!s+$!#E6;Q2gf4O!#`q&45!vB$!s8%?f7!~u$!~W0f9Q1ef5!#Cg%4k!sQ%!~E>!#E%\!#_&,EO2S4yf!#bj&A!s:&!#5u'6f5O2O2f6!~e%E!~e/4!~6%:!~^HD!~^1z!~^6Q!~Y>B!~Y7{!se%D!~M%!~G%!~A1uQ4vQ4{!~AFv!#E\-|!~7'|O2S4}!sq$!#E56!#C#,!#B6D!#@Ov1{O2S4~O3S50!}$J!#?zx50!~U$!#?l'!#??/!#=w\!s+$B!s+$!#=g6!#=F$!#==&1{!|9%!#=4/1{O2Q4lO2Q4mO2Q!#;ag!yC+!{z$F!#;a5Z!{Y%!#;a?4y!{w-51!{w:4q!{T&52!{TD|Q4}Q52!{TE!$;z&!{T$53!{T&2@O2S5!#K%$!{T~!{T]2?O2S55O3S56!{T~!{TF6!{T~!{TJ2?!{T62?!{Tu!yC+!{T$G!{T6Y!#9+$!#D7HF!#7p/!{[:z!{['7!{[C53Q54Q57!{[FE!{[/8!{['HO2S59Q!{[;!{^1!#T/%!#Ss+!#Si$5Q10f7O2S5:O4O4S5;!#CKw^!#S`Z^!#S`&gO2S5<O3S5=!#cgh5=!}^04]O3S5>!#SRm^!~GK!}}W>!}}BS5?!~$ei2H4__x!sF%HQ!yy8!#QP$5!#QP+4i!#Q%%!#Bc$!yr$@Q4g!#P_$5f7!$LJ'5@!~O6S5A!~RY!s+$H!~X'!$[O&!|I+!~a$H!~a;FO<!~aHG!~a5S5B!~d451!~d'C!~dD8Q59Q5C!~dB!#Sh'!$Oc&!#~{$@Q3{Q2\O!#fs+!$Uc&!sF/T!#bG%5D!wx,3!#bk/3f2!#H}%!xS9!tR%!#ap7OQ1WO1O2S5E!#aa&!#c#&4TQ4UO3!#aY'S5F!sk&!s/+!st+!#b['!#cQ+TQ!#cC$!sd+G!sd'G!sd3!tJ/!#br,S5H!t66!#d:'S5I!sx'!s/+H!#cN-!s$/!#rq8!#c>,8O2S5Jf4!#rw,2Q4X!#r~$!sT49O2S5Kf5!sT-3Q!#7'$!#cm}6O2S5L!#73Y5L!#~s,5O1S5MO2S5NO3S5O!#7;K!#q`Q!#9MD5L!u@H5O!sS$!#94-!#W5[!tAQ!#9K&!v<_!#:hD!#dvP^!wv5!#9$f!#8x$i2I4__x!#Vk$Ii2J4__x9!s4$JQ!#3g=!#4H$7!#cl/7!|f%P!#bF/f6f8!#9Z'8!|Z%QQ5@!#5^+f4!sH'5QQ!#dR$!#9n+PQ1JQ3[Q1c!#:I%f2f7!s1$!#9s`!s+$I!s+$Jf0f4f5!$c2,!#7^%!$hL,Q!#:9<p+0!$RC$Q!#:<$>!#:<%!#9b82f1O3S5Rei2K2Ha!sB$K!#9b6DQ5R!#9Y4g01>`p+02Dp+02Cp+02Bp+02AO4g01@;S5!u%$!#XZ&!s4%!$QY%E!$RI/D!$Q%0CO2O3!$/D&!$S3,!s`$F!se&!s<+H!sA$f;O4!tK$g01AIS5Tp+02ZO1g01B\S5Ug01C_S5Vp+02[Q1!$v>-~O2S5WQ1Sg01DgS5Xg01F@S5Yg01GUS5Zg01HeS5[g01J2S5\p+02]O3O1O1O5Q5UQ!s}%\!s}1CQ2=O1S5]O2S5^!t,%KBS5_Q5YQ5ZQ5[Q!sq%^!sq5]!sq3!$Tg'5MO1S5`!$Tl%5aO2S5b!t'%L[S5c!t'3_!t'5^!t':[!t'$!t$'dO2S5e!t$%N5S5f!t$3`!t$5_!u,<1pO1S5g!t''hO2S5iQ1W!$ht+5g01OOS5j!sr&!$m6+!so$4O1!$Tf&!#C+'g01PSS5k!$<q$QfS5l!ts3b!ts&2O7Q!t%+aQ1I!sC$g01SAS5mg01TZS5n!sa0cO3O1S5o!$Jh$!tQ1g01UoS5pQ5oO1!|1$!tS&WHS5qg01XbS5r!su0dO3S5sO1O1Q1IQ5mQ5nQ!s6%S5tf0O2O3i2L1j!}0$LO7!vt,b!|7%!tR$aO1S5uO2S5vQ1W!u>&cQ5tO2O5!#pz'Q5pQ!uD2e!uD%wO1S5x!#5%%X!u0$x!%,]$!#DX3!t'&d!tz$w!#C1$y!#6<&Q5yQ5xO2S5z!#Dv8Q!sR'5z!#Dw'!sM'!uP+d!$~8,W!$t>+5!sK21I!$~`15{!zV%Z7S5|!w?%[JS5}Q2bQ33Q10!wh$[gS5~!ux,fO3S60O3!vH'!t/:!}f$61Q1SQ2b!t&%]7S62!t&-Q60O3!y%,An!$lj&20000!u5ADO2S63Q1Wg01]TS64g01^cS65!tw26!u~B4tO2S67!so%`3S68Q!sZD1CQ18O1S69O2S6:!vb%aBS6;!sb'!s_>!~$+\O1S6<!zw$6=O1S6>O2S6?!tX%bSS6@!st&!xc,O!$pn&!ve1!wd/gO3O3g01c^S6!%5+&!z^%|!s+$}!s_;hO3O3S6BO2!$}E+3!~J,f!zP,!#3M3!#<@&!}s'd>S6CQ6B!#36$!#9w+!vo-f!}B$!%1>&2?O2S6D!uq%eUS6Eg01fgS6FQ!~\2h!#46%!w'0!ss11CQ1yO1S6GO2S6H!{x$!$x_&5!v`%10Q5X!#592i!t%%g01h?S6I!vZ%!t2+h!#:33kO1S6JO2S6K!u/%iTS6Lp,1vg01jeS6M!t03jO3O1S6N!v6$5!t,>5uO2S6OQ1WQ!sx+lAS6PQ!scF1!%4616O1S6Q!#:/'6RO2S6S!zs%m^S6T!s{%!syI[Q!sq/UO2S6V!sq%o:S6W!sq+0Q1Xg020WS6XQ!v$5k!w2'222S6Yf0!z'1j!uG@!%<`&6<O1S6Z!t]'!tc'[O2S6\!s\$5O1S6]Q1S!u80!s/+!#<6&!sb,^!{&'23MS6!#?H3l!#;L+!{:%i2M1opB112M!}X'!{S&!#C:+hO2g024gS6`!y}$Q1MQ1LO3Q!s6%j!zx-{!s<+k!uu,25!s<+l!#=b+!%67'!sB'm!#3m+2?O3g025lS6ap,1v!u=230O3!$;e$n!%A,+!#;2531!zn%bO1S6c!#;2-6c!#;2?30Q5mQ6bO1O2S6d!#;2'6dQ6cO2S6e!#;29!sR'6e!#;2,!#Ey+32!td$feO4f;!u+<3!wk'!#=2,!sK44!uQ%fO1S6g!uCA3!uC$f!uC%h!uC,hQ6gO2S6i!uC;!sR&6i!uC-g0279!uE'5!tX$fh!$@J%3]!$O#$35f1O1Q1=!$@\%0Q4:O!$E&$MfJ!%%a%jf1O1fg!$ZS%6!#K\/5TfhO1e!s-3g028GS6jQ5V!#_G:3!u>$!#sb'6k!uw$fhQ5WQ1S!#63435O3S6lO1S6mO1S6nfgfdQ5WQ3`Q1SO1S6og029TS6p!{M-~O2S6q!x/&!%1J1A!sE&r!s4&20!$bx0S6sg02:ES6tQ1]Q1kO2S6u!%36%1]O2S6v!so'kO!%3O&1l!%-''6w!s/'x!sN'!s\$yg02:mS6zg02;IS6{!t,%f1!wA$!tN$012KS6|Q6yQ6z!sc'l!$V=/KS6}Q6p!#4k,DO2S6~!uD'3!uc3DO2S7!$e2%Q28!uc271Q!u^&qO2S72Q!uS,q!uS,r!uS+7!$Fi%S74!tt&!u>&q!u>475!u>1r!u>276Q6p!${>,!tw$7!sT'!$3~'Q!u3+1n!u338!v$$!#EH/79!ua'!%6;+!xZ,B!sh3:!uu&2JO2S7;!uu,2J!uu+2K!uu,<!s/'=!uu02J!uu5>!uu0!sk,!uu'?f1Q2hg02;mg02<S!y@'O2Q6veS7@O1S7AQ7<f6Q!s3%BQ73f:!s3&CQ6wQ!$a`65Q10f1O2S7D!#bG+!#[xD!$5M%IQ3jO3S7!$5<+!#[s>S7F!~<$@!#h4$!$n1%7G!ub$!sF$Hf0!zS,1S7I!#X7$i2N7__sat1!s|%Ni2O!s7&!$]z$Oi2P6!s7$6!s6$Pi2Q!s6%!$^O$Q!s<'R!s<%7!s6$Ri2S!s6%8!s6$Si2T!s6%9!s6$T!t&'U!t;&1!s7$Ui2V!s7&2!s7$V!tc'W!s=&!ul%WQ6qQ6sQ6uQ6xQ6|Q6}Q6~Q71Q72Q74Q75Q76Q77Q78Q79Q7:Q7;Q7=Q7>Q7?Q!x;$Q!x4$Q!x,<!w{L!wu$7!$#f&6]O2S7JO3S7K!x<04aO3S7L!x<H!x9%Q1IQ7G!sx&M!xE%25O2S7N!xE'Q!x5'!vE%!vs%!wW%!s+$Q!s2-R!s+$S!s+$T!sP-U!s+$V!sh-WO4!v~~!v~6!#xIU3NQ3cQ3I!vn&S7O!#fo+!s^CGQ!|d+!#e[BS7P!wS$eQ1Af0O2S7Q!#5[&If!#5@&R!#3X/6S7S!|z-p+01bO2S7!w:%!wpr!wnT!#6d$3aO2S7U!#6d+3a!#6d'!$xp+S7V!s/'W!#6d/3a!#6d4X!#6d/!$y]/!sF$Y!y95f4!#6A%ZQ7Vf9!s3&[Q73f=!s3&\!yTy7L!yT$!%#4'7]!yTI!~2&!$}G&S7^!yWC!yT&7N!$}7$7_!~7'R!~7$!vG$S7`!yV/!yS2!wq$a!sz$9i2X!#5^%!#6{$X!y$-S!yX-!ydZ!sz%i2Y!t3&!#8@$YfGO<!#P?$!#DN'6nO5S7beQ7beQ!#E?$!#Dq,^Q1SQ5_Q6mO1S7c!#DY$^Q6o!#7]~!#7]Q!#<Z1BQ10Q5]O2O3S7d!#<bI!$|D$!#<b'5]O2S7f!#<b+g!#7Fy!#;D~!#;DWdQ!#;9$hQ3GQ!#;'Tf!#;'%iQ!#:y~!#:y~!#:yQ!#:LQd!#:LKj!wU$!#:B/!zT%k!#:B2lQ!#:0~!#:0M7UQ7WQ7XQ!#8q6Q7ZQ7VQ7[!w7$!#8\\!#8/Kh!#8/1m!#8/F!#7|+k!#7|-n!w8/Q!#7j&!s+$!#7_w!s+$YfF!#7T-^Q1SQ7cO5S7oeQ7o!#7T5bQ1SQ5c!#7T%p!#7T$b!#7T~!#7Tia!#7T$q!#3uM!#7Q'aO2S7r!#3s~!#7N~!#7NZq!#7N%s!#7NXr!{D%!#7K~!#7K~!#7K~Q!zE+!#37G!#7H0!zK$t!#7H0!#7E~!#7E~!#7E~Q!zw%!%Fo,!#7BNt!#7B+!#7?~!#7?<E!#7?-bQ1SQ7pO5S7ueQ7u!#7?5eQ1SQ5f!#7?%v!#7?$e!#7?~!#7?id!#7?$w!#7?VdO2S7x!#7?~!#7?~!#7?Zw!#7?%y!#7?Xx!#7?~!#7?~!#7?~!#7?&w!#7?\!zK$z!#7?~!#7?~!#7?~!#7?2y!#7?]z!#7?~!#7?FD!#7?-eQ1SQ7vO5S7{eQ7{!#7?5!$<6/!#7=$iQ3t!#7=~!#7=fh!#7=$|!#7=VhO2S7}!#7=~!#7=~!#7=Z|!#q;%~!#7=X}Q1~!#7=~!#7=~!#7=~!vl$|!#7=\hO2S80!#7=~!#7=~!#7=~!#7=2~!#7=\8!#y;$!#7=~!#7=AC!#7=-!$L&1S81eQ81eg02=4S82!#7H0!$L7C!$7d$Q5lQ6mO1O2S83fgf!$Lp+g02>BS84!sg+!&EU,!#84~!#84VI!#h|H85!#7y&f0O2S8!$Xw$6S87f0!vw,!#|v$!#7~~!#7~g!vT6!%sO-!#8%D3Ig02>_S88!s4$!%-h$C!%dQ&89Q3OO3O3S8:!#<80OO3S8;!w8H!s+$7!t|&!|b$f0Q!yi,!%QU$!s<$f!tB$<O2S8=!w\%!s+$!w_$!$p-2O!$%O$!#98~!#98f!wd4!$j[$!wiI89Q3GQ89!w,B!vs$!~?'!x&'f!$-5$!v>rS8>!#<Q~!#<Qx!~x+!#mNC8?Q!#<T%B!#m</8@!~z-p+01R!z=y!#<T~!#<T&!#39A!$#+U8;!$#+/!waI!#3W%!#=%J!#3K$S8A!#3N&eQ8<Q1l!$E4&f1!#3Y-!$G,$!#=H2!#3S$S8B!#3V6p+01QO!tH%!#=i~!#=i$BO?!$N{$!#=;G83O7S8CeQ8Ce!$Hr26lO1S8DO1S8E!&\l$8F!$Hh;4Q5mQ8D!#8&$G!$Hh'8GQ8EO2S8H!$Hh9!sR'8H!$}2+8I!u8&i!t'&5!$b:&!$Fl,6O3S8JO1S8KO1S8LO2S8M!u_45pQ!sF%NQ!$cX&Q5q!$Wp137O3S8OO1S8PO!$cQ,!s9%QO1S8R!$cT$!yB$LO7f0!vH&8N!&i#%!%v#'A!%#3+!$LY48O3S8SO1S8TO!#:;$!#5Io!%KF3!}J%!$~41!%#;,2}O3!%qgI!#9T$!$}V14Xf6!$}L,!s2-!s4%!sK%[f2Q4B!$}e{!&;I,5`O2S8!&9v&!#3,AUQ3cQ3!$}DL!tTDcQ5N!#4X3!sr]<!sr&S8V!suf!%bn'!sraF!w3$}!srhOg02?BQ3!vS44H!%As&!$|sg8!{~91?Q4nQ1ef5!~;$!$<L%f5O2S8WQ!s%%!%rf$!$c1'f5!~M$f<!#8K'!s+A!${sH8f0!#ND%zQ1I!#5J%F!#5J5GO3S8XO1S8YO1S8ZO2!#:9-!%D9$!#5P'!#5B,8XO!$qZ%8Z!sM$3O5f?!$];,!$S$'!$Un'!$Pz&5pQ8YO1f>p+01^p+01fp+01np+02;f@O=!wR$!#@;qi2Z2H!$s<$Z!#6q$!#8_%j!v;&6Q8RO2S8[!#8?7QO1S8\Q!#8?18SO!$tW+8TO1!#7y-S8]O7ei2[2H!$Af$[f0O1!#;458M!#:z+MQ8NO2S8^!#:z:!sR&8^!#:z'Q!#SN$!$[9:!%[4%!$[9$p+035fjQ!u\68\Q8]fifaQ8[!xq-Q8\!#9Ia1!#977!#C[1!%FWD!%4Gm!#e?/OQ3}O3S8!%rp&S8`!#QAF8_Q4EO3S8a!#Py/4]O3S8b!#8O,!%67[!t`-c!#9mA!tR$!%6:,!#5N-!vUP!urL!#T0$89!u{$O3S8d!u%$!uoE!uBDd!uB4!%5JfQ!zD9!%4_&0Q1If1f2O2S8e!}D,ef3O2S8f!#UF$4O!$}1'1@f5Q!sP'8f!%G|%!%5Y-1Q1I!&+3$S8g!sx,g!#6\-!sw$S8h!tK%5!t,06Q!s]'8h!%69%!#J>6!#8S?Hf0!%4~4!%5J+!#Dz4BO3S8iO1S8jO1S8kQ5mQ!s1%lp+03!&qh+f;O!$[%$9!#7:^O3Q!#TP`!%j>6!xM/!#E|4~!&&F94O!sB/!#F5&O3S8m!#F:8!s+-5:f8!#F0,8Q4ZO4f2!sJ1J!sJ3XO4!%ER-|f8!#FOJ!#F8D!#BwK!#D5g!#GC'S8n!suf!%FC%7O2!s}+o!s}mx!s}-p!#F6f!s}$2=!s}-q!s}C!%H2n]Q3GQ!#cb,!&;>8:O6!#:&Y5<!t/H;O6!#L^0!zcE!sz+!#Hg-!#8:f!s+$I!s+$!%vO&!#3-@3Z!#Hv%4!#I$'9O2S8rQ!s%%!#I$$9!#8,-8Q5@O2f>!#7V'9!s7%!#GW%@Q1AQ5P!#7X,!#IQl!%FF-!%w$%!%vz'!#FI$AQ8lO2Q8kO2S8sQ2T!#9?%sQ2\O2!#HrG!#8|+!#E|'!#8Q$p+01!s'$I!%Z<&1ap+01ip+026f;OA!#8fd!#b7j!xeB!s%+!#82E!$r6$:O2f7!#7m,;Q5J!#893!sQ%;O2f;!sQ-5Q5K!#8@/4Bf3!#8T%!#8@_4_!#cV9!#5%VAQ!~Q%5LO3S8t!t$P!#8KD!#7nD!#79D!#6\s!#4~8=O6!#G0G;!#J\%uQ3GQ!&>T,!t=R>!t=C!t/%8t!#IY6!tvI!#I$'!u#%vO3!#iI1!#7'{Ji2\5__x1!#Re$\i2]!s5$!&5d$]!#7OM!s%,eQ1If3!#7W$l!#7\$5@!s1+1Af<O2S8wQ!s%%!#7g$<!&/8'A!#6,%5@f8O2S8xQ1If9f:!#HP'fBQ1@Q!s>%;f<O!%3r'!s]%P!#I<-9O2!&jA8!#8;rJ!s+$\!s+$]!#8M4!%B_+Ip+03C!#[35DO3S8yO1S8zO1S8{O2S8|!uM%!#86+|!#8qJ!#Jx<!ss+5pQ8zO1Q8{!ta$f~!%Y0'[p+01cp+01kp+028f=OD!#90d!s+$!$,`+?i2^2Mr!yr$^f0O1n2011!%Jc%!s/$!s'$!#oC'8G!#Xe4EQ!#[;2JO1S8}!#^;%L!#l40S8~eQ8~!$>}41IQ2m!%C@$90Q1WQ8GfgfcQ90!$?&~!$?&S!&;l$!#Wu%!&<3&!u+%1O3S9!#Fd&!$;TJ43Q4tO!&ec$3!so&3!$;_&f0!%30+1S94!xn-!$-D~!$-Da!$?D`92!$?D$95Q!$1}L!vn,93Q1~O2f0!$?C'!vUy!%+;~!%+;MK!#JoN!z[+!$;8F3Y!#Ht%!&A:$!zX%6!#YY0!z^-p+027!$%}~!$%}~!wAXg!wAI!{-&!$?SN3m!{3'6!$?S8!w>26!w>0!$$w~@!$?b,!#7L&O5e!$?v+v!s:+g02?iS9!%A$&8EO2S98Q2NQ8FQ8IO2S99f1f0O4Q1?Q98Q99O2S9:eQ9:eQ!%SR,33!%`+E33Q5{Q1S!%ZEB35O3S9;O3O2S9<!sj4!%_V,!%[j19;O3S9=!#;E+!%_T1S9>!st53Q1WQ64Q!%_<,!tO%?O1S9@!sW57!sW$8Q!sG%A!sG5:Q1SQ6;!sG&B!%Zd,33Q6?!se$@!sD&C!%^9-!so+fi!vmCfi!vjJ6O3S9DO3S9!xK$F!sj1!vj>D!%c=Hfi!va9!tF$G!u&3!v[,!sA5!vU+G!%^8+fi!vO-G!%a_2f>!vx,5!z?G6!vSJ8O3S9HO3S9!{j$J!sm4!vV>H!%fmK36!vY9!tL$K!u36!v\,!sD8!v_+K!%aq/36!vb-K!vb1!si07!v<J9O3S9L!}U%M!tU27!v9?L!v9M7!v99!tI$!%`X337!v9-!sD8!v9+N!v917!v9-N!v9/!zX,m!}ADm!vVJ:O3S9OO3S9P!%ce/fm!vS?O!}>Jm!vP9!tC$Q!u#3!vM,!sA5!vJ+Q!}>-m!vG-Q!}>40!vp,9!v'J;O3O3S9RO2S9S!ww2:!v->!sj/<O3!yhM:!v>9<O3S9T!yJ4:!vA-!sD8!vD+T!yh1:!vG-T!yh8!ut$!uXJ=!uXO;!uX9=O3S9U!u:4;!uX-!sD8!uX+U!uX1;!uX-U!uX,!yZ,q!|@Dq!y;J>O3S9V!%w,1fq!|=?V!|=Jq!vK9!t@$W!t|3!vH,!sA5!vE+W!|=-q!vB-W!|=?=!xwJ?!xwO>!uR9@O3S9X!xY4>!uU-!sD8!uX+X!xw1>!u[-X!xw6!u-$!tY9AO3S9Y!t;4?!tY-!sD8!tY+Y!tY1?!tY-Y!tY'!wm,u!zPDu!zPJBO3S9Z!zP3u!zP?Z!zPJu!vI9!t@$[!t|3!vF,!sA5!vC+[!zP-u!v@-[!zP?A!tU9CO3!wW4B!tU,!sQ/DO3S9\!sT7!th+\!x,1B!tk-\!x,4!tM$!t99EO3S9]!t94C!t9-]!t91C!t9-!sA$!y>/y!y>Dy!y>JFO3S9^!y>3y!y>?^!y>Jy!wg9!t@$_!t|3!y>,!sA5!vA+_!y>-y!v>-_!y>?E!wX9G!y>6F!t:,!sQ/HO3S9`!we1F!tM-`!we2!t,$!sq9IO3S9a!sq1G!sq-a!us1}!xVD}!xVJJO3S9b!xV3}!xV?b!xVJ}!xV9!t@$c!t|3!xV,!sA5!xV+c!xV-}!v<-c!xV?I!w89K!xV&!sN+J!sw,!sN/L!sN&9!&9[+!%p$,Q!#Nj;1A!wHJMO3S9d!#KT$eO5S9f!sm2!wQ>d!wQ>S9gO5S9h!st3!wZ7!tR$iO1S9jO5S9k!sZ3!wc+!sJ$lO5S9m!sJ3!wl+!sJ$nO5S9o!sG0!wu+!sG$pO5S9qO2S9rO2S9sO2S9tO2S9uO2Q!%{F@JO!%{F-9v!x=$!w^=p+01@!#5q-!#lYs85Q!$r%$!%v-&1S9wpB!#jf~!#jf~!#jfF7E!#na,IQ55O3S9x!#jfN7G!$qM$2?O2S9y!#ji+!vXx!#jis8?Q!$ki$;!y|+22O2S9z!u5w!#hm~!#hm]!#hb?x!%ko09{!#iBH!yp&!#iBN1eQ9y!%kl$9|!yr$R!#iE6!wq/1O2S9}!so$!#iH~!#iH$EO<Q97Q9fQ9u!#52%!#4d/!#8w$9e!#4X&5{!%JHt7FQ7HQ!#4E~!#4E~!#4EKKQ3GQ!#47QMQ!#4,~!#4,x7PQ7SQ!#3s~!#3s~!#3sV!#3F,!%wbH9|Q!%wD0Q!~O~!~O1A!~O&hQ9t!~O7!#CY$9g!~O'61!~OveQ7g!~O~!~O~!~OOh!~OVi!~O~!~O|jQ7l!~O~!~O~!~Ofm!~OKn!~O~!~O>=!~O&kQ9s!~O83Q1WQ9j!~O+3!%Q'~!%Q'chO3S9~!|bN!&?b'DO2S:0!|k~!$8]~!$8][~!$8]$:1!#4;T1IQ:!%H}%!#4C~!#4Cx1!%;P~!%;P$!zE+!%P{T!zK%!$k81!#6A~!#6A~!#6Ab!w1@!zw%!#N2O!#N#$1IQ:2!%P{9!#6{~!#6{/9!#6{%mQ9r!#6{77Q1WQ9l!#6{'7!#6{~!#6{b4wO3S:3!#6{U4tO2S:4!#6{~!#6{~!#6{Y:3!#6{%5!#6{X4!#6{~!#6{~!#6{~!#6{%!zE+!#6{T!zK%6!#6{~!#6{~!#6{~!#6{25!#6{]6!#6{~!#6{F5!#6{%oQ9q!#6{7:Q1SQ9n!#6{':!&%<~!&%<h69O2O3S:7!#7'U69O2S:8!#7'~!#7'~!#7'Z7!&%<$:9!#7'X8!%y>$!#7'~!#7'~!#7'~Q!zE+!#7'T!zK%:!#7'~!#7'~!#7'~!#7'29!#7']:!&%<9!#7'~!#7'/1O<!#6z7?Q1WQ9p!#6z'?!&$y~!&$yh6>!#6z$;!#6zV>O2S:<!#6z~!#6z~!#6zZ;!#G#%=!#6zX<!#G#~!#G#~!#G#~!#G#&;!#6z\!zK$>!#6z~!#6z~!#6z~!#6z2=!#6z]>!#G#~!#G#F0O<O4!s$,i2_3Chh!ty$_i2`4Cstp!s4$!,4/%!,4,'1012!$6o%!sF$2i2a4Ccal!s4$a!sT+1!sT;b4Ctot!s4$b!sTEc4Csrv!s4$c!sTEd4Cin!,5]$d!sTEe4Cin!u\%e!sT=!$='+h!$?fCh!$%K&<!s<1!#v8%>!s<2!#j}$@!s<2!#[>$A!s<2!#KW$!$he'fh!#;n&!$hZ/O2S:?eQ:?e!'Gu%9=Q6AO3S:@f>f0O1Q1!'G\&9F!'G4,S:A!'@2'34!%'V,!%#y1!'G70Q6CQ9EO1O2S:BO7!$C{$!'HbG37O3O3S:C!'Hb835!tQO:C!'@G$!uR-J!s|4fk!uLPI!sy%O2!%oB'9M!tx88!s}PP!tx&9!,R}&9S!tx5n!syPR!wF%DO7f1!%_6A8O!%_619!t:H:Dfmfe!sO,!&3l-!u2'2S:E!#;op!,1@,!#7j1!%?k$7Df2Q36O!%?i+!%<+:R!%_PX!+{^$!%ow&!#@bF3OQ!%:;&!%^@'!%;5$!#8h>!s+$!+{&32Nf!|]$86Q8=O2!#@t&!s+$!%6v$8f!%vd&!'g$+!#4B&!%8=&!wz+:EO2!%en&!%5T3!%||/!#Apl!%Xqb!#As5!$?f'!$Fd,PO!%%R~!%%R|8AQ!&%X$!wU3p+01O!&%X~!&%X/0O?O4i2f2Hc!zB$fi2g2H!#=e$g!#>;10!#;]+i2h1!&B6$!#>t$2Q:@Q1?Q!#9?&fi!#3`FB!'Y;+S:FeQ:F!%$/26DQ1WQ6EQ!'Y$$6l!'R/%:G!$Q}-3Q!'X]2!#<'+i!sj08}!sg$5!sC,!'Y>3f<!t#,5!sc1P!sc/p!$wL$!tG3!$S:&fl!u33!%@^-9O3S:H!uC'I!t_+l!sw5!$O~@6!$O~/:Jp+037!tJ+:IfkffQ6D!#SJ~!#SJY!#O[Of0!#OR,f0!'Ms+1S:K!sU$!#S7~!#S7~!#S7I9x!#S7%L!#vw0~O3S:M!#SEQ9y!#KG$!$-}${O2S:!&UJ+!vny!$'M~!$'M{x!#SO[2?O2S:O!#OF0!zv-p+01nO2S:!vg%!#Sa~!#Sa~!#SaO!#SV@M!$S@0:Q!#T6ILQ!$S@U:!'@-%:R!#TA&O!%=g<!wy-mO2S:!wI%!#dO~!#dO2!#7},!#8l/!#8'$H!#dO~!#dOiG!#dO$T!#dOVGO2S:U!#4N~!#dO~!#dOZT!#8>%VQ3GQ!#80S:U!{6%!#7~~!#7~~!#7~~Q!zE+!#dOU!zK$W!#`F1!#7l~!#7l~!#7lV!#7?KV!#7?S!#74+W!#dO9!#6z~!#6z/0O<O4i2i2Zs!tn$ii2j2Z!,p|$j!#dB<!#`B/!#HP$G!#`B-!#K33S:XeQ:Xe!'t-&nQ6IO3S:Yf<!#`>&!#K3'4Q6KQ1!'|$&!'ys%8JO1S:Z!#Yz$[!$}Z14Q!'|Z-Q6PQ!sP'\!sP5SQ1SQ6T!sI$S:]!sG5V!sG$W!sG&^O!'{T%Q!'{O'8OO1S:_O1S:`Q!'{C&S:a!#^m+6Q6\Q!'zW$!'z1&Q!'z+$8SO1S:!'vX$:cO!+\k+!'yx,!t_05!v+1:`!'~|235!ut5_O1!sM7!uq+_!$zp235!un-!sD&!uk-:bO1S:dQ!'~$337!u`<:HO1S:eO!'|\,!u]/!yY,k!uX2d!%$>0k!uU5b!uU2fk!uR-b!#Rv0k!uO-b!uO5eO1S:f!uO2fm!uL<!#R;-!,H#$:g!uY;!%$:07!u]2f!wh48!u`5g!x768!uc-g!x748!uf-g!uf4!u82;!u8%hO1!xI6:!u{H<!si%i!xVDp+039!uX5h!uX69!uX-h!uX49!uX-h!x@5iO1S:j!uF6;!uFH=!uF%k!uF9!yn,o!x=2j!zP1o!u`5i!zt3o!u]-i!zt1o!uZ-i!uZ5k!ww4fq!uTH>!uT%l!zqI;!u;5k!wu6<!u>-l!wu4<!uA-l!zOC?!tn%m!zO8>!uYH@!si%n!x/B!xZ$!u/-m!u/4=!u/-m!wJ5nO1S:o!tu6?!tuHA!tu%p!tu7!xv,s!y|2o!yX1s!wg5n!y|3s!u[-n!y|1s!uX-n!uX5p!y|5u!#:w<!}-$q!yoI?!tb-p!w?4@!te-q!yHCC!vf%r!yH8B!t}=yO1S:s!wD@!wm$!tZ-r!vA5sO1S:t!tH6C!xsHE!u3%u!tU5!wk,w!xq2t!xM1w!xq5s!xq3w!w5-s!xq1w!uV-s!uV5u!xq5y!uPHFO!+;p1!x{=C!tQ-u!x]78XO1S:vO1S:w!w16F!t_HH!w1%x!w16!#iA'z!w12wO2S:y!vM/z!w45!#xf%zO5S:{!sP0!w:+!u1$|O5S:}!sG0!um+!sG$~O5S;0!wF1x!wF-S;1!wI&|!uhHI!wI'S;!uh2S;3O2S;4O2S;5!%<AC!,6>0;6!zw$!vJ+:yfyfvQ6K!#Z<~!#Z<iJO2O3S;!$OaWJO2S;!$Oa+!'A`~!'A`~!'A`P;7!#Z<$;9Q!'A`V;8Q!'A`~!'A`~!'A`~!'A`$;!$Oa]!zK$:!#fA3!+#F,2!~;$!,/~%!vI-!#ZN~!#ZN~!#ZNC!'ArJ;!$OsT!'Ar';:!#j\;!wA/3O2S;!,$^%!s+$!%$+~!%$+%:{Q;!#|2&!#7I,OQ1WQ:z!#7I$O!#7I~!#7Ib91O3S;=!#7AU5uO2S;>!#7A~!#7A~!#7AZ=!#7A%?!#7AX>!#7A~!#7A~!#7A~!#7A&=!#7A[!zK%@!#fN1!#7/~!#7/~!#7/~!zw%!#7/Y@!#jW9!#6u~!#6u/!%#~%:}Q;4!#6u4SQ1SQ:|!#6u$S!$o{~!$o{iR!#G@$A!#G@VRO2S;B!#6}~!#6}~!#6}ZA!$o{$;C!#6}XB!'r9~!'r9~!'r9~!'r9%!zE+!#G@U!zK$D!#6}~!#6}~!#6}~!#6}2C!#6}]D!$o{9!#6}~!#6}/!%$$%;0Q;3!#6}4VQ1SQ:~!#6}$V!#6}~!#6}iU!#6}$E!#6}VUO2S;F!#6}~!#6}~!#6}ZE!#6}%G!#6}XF!#6}~!#6}~!#6}~!#6}&E!#6}\!zK$H!#6}~!#6}~!#6}~!#6}2G!#6}]H!#6}~!#6}F1O<!u;$!$dyBF!$dy2G!#i21;2f{fxQ6\Q84Q6]Q6^O2S;I!#7V~!#7Vf[!#7V$J!#7VV[O2S;K!#7V~!#7V~!#7VZJ!&z=%7J!vb'^O2O3O3S;L!#7iXKQ;I!#7i~!#7i{!vh3!'pRO7J!vL$!z8CQ1@!|]$]!'pHz!#:u~!#:uyJ!#:u\!}j$M!#fs?!&i:0!#;+~!#;+~!#;+rL!#;+]M!~?%!#k3A5O!&mR~!&mR-2!,6&%?i2k2Ho!u%$k!s+$M!%+O+l2T!uC%li2m2T!-UB$m!%&DDn2T!'#I$n!sREo2T!->r$o!sREp2T!'0T$p!sR?212hi2q2H!$I0$qQ:Y!$$7+i!#~$&!$G]-fi!#ms&\!s<2!#^:$]!s<2!#NQ$!$G3%!$Fi&fk!#>K/!$FN:!s:%S;NeQ;Nef^f:O1!,AV%fhO2S;OeQ;Oe!-a}'Q2mQ!-an,!'&w$2l!$,P%hf1f;!x9&!-UX06`fh!sQ&3S;PeQ;Pe!s;%!,BP%!t1-!'/T'!t7/|!t/+:!t/=!,C4/S;QeQ!s&'!u6,3!t'526!t'+9!u4>!s`'25O3S;ReQ!s&'!t',E!t'6H!t'+8!t'>!,Dj4S;SeQ!s&'!t1,;!t16@!t1+7!t1>!s`'2?O3S;TeQ!s&&g02@D!$0B$kQ6mp!'0C%!#9|~!#9|T7O!#9RJe!/,9$!#I50!+@9~!+@9N!vBv!#8~+7]!#8TJe!$m9%5O2!,A\2!,%C2^!#<kxfgf!,Yv$!';&'CQ13Q6=O1O1S;UO2Q6]!#Kr~!#Kre;!#\J%V!#KrU;UO2S;W!#Kr~!#Kr~!#KrZVQ7J!%3f$!#K\TW!#\G~!#\G/!zY8!s%%!,Wz+S;XO!/m4-!,XL'!/mi/S;Y!{+~!{+hX!{+%Z!{+WXO2S;[!{+~!{+~!{+]Z!vY'YO2!{4[[!sd$!{4~!{4,4O;Q!,\\%6mfhO3S;\eQ;\eOIi2r5Mrng!#FG$ri2s!s5$!#Fb$s!#FV1!%6;/t4Mar!'IT$ti2u3Mm!'Q3$ui2v3MmW!s3$vi2w3MmS!s3$wi2x3Mm!'~@$xi2y3Mm!,|s$yi2z3Mf!st%zi2{4Mtab!s4${i2|3Mz!$iy$|i2}4M!%La&}i2~4Mct!/5~$~i304MrngpB0130i313Mn!sA$31i323Min!s3$2i333Mwc!s3$3i344Mw!sA&4i353Mwh!s3$5i363Mw!tG$36i375Mlast!s5$7i385Mmode!s5$8i394Mrod!s4$9fDfCfBfAf@f?f>f=f<f;f:f9f8f7f6!/~L$!#L`%Ei3:6bm_rodi3;7bm_modei3<7bm_lasti3=8bm_wsizei3>!s2$havei3?9bm_windowi3@6!s3%i3A5bm_ini3B7bm_nexti3C8!s:$rngi3D6bm_ctxi3E6!s<$pi3F5bm_zsi3G7bm_tabsi3H5bm_fri3I8bm_map_fi3J!s2'Zi3K!s2'Si3L!s2'Wi3M!s2'Ci3N7bm_arrsn4!#M-$!y[%E113:13;13<13=13>13?13@13A13B13C13D13E13F13G13H13I13J13K13L13M13Ni3O3Fr!{e$3Oi3P3Dj!|J$3Pi3Q3Dj!}6$3Qi3R3DjC!s3$Ri3S3DjZ!s3$Si3T3DjF!s3$Ti3U3Dj!st%Ui3V3Rod!s3$Vi3W3HMm!s3$Wi3X2HA!s2$Xi3Y2M'!s2$Y!-',,<p!/Aq$!/V`0Mp!/V0'2nO3O4ei3Z2RB!se$Zi3[2_H!yP$[i3\3NI3!s3$\!%@H<!{V$2i3]3NI2!sS$]!sSE^3NI!~D$3^!~5>3_3C!tO&_i3`3C!t/&`!t/Ea3C!t/&a!sS=i3b3CW!t/%bi3c3CW!t/%c!t/Ed3CW!t/%d!t/?e3CC!t/%ei3f3CC!t/%f!t/Eg3CC!t/%!%De>3h3CS!t/%hi3i3CS!t/%i!t/Ej3CS!t/%j!wJ?k3CZ!t/%ki3l3CZ!t/%l!t/Em3CZ!t/%m!u8?n2Ih!z<$ni3o4Csp4!sZ$oi3p4Cs!//J$3p!t=Eq4Cs!/0-$3q!sTEr4Cs!/Sh$3r!sT'1!uu6s2Sb!sL$si3t3DNW!s3$ti3u3DNC!s3$ui3v3DNS!s3$vi3w3DNZ!s3$wi3x3DNf!s3$xi3y2NI!s2$yi3z2O!sr%zi3{2O!sd%{i3|2O!s}%|i3}2O!so%}i3~3DI!sW%~i403DI!sL$40i413DI!se$41i423DI!sZ$42i433DI!tK$43i442C!tK$44i453DC!ss$45i463DS!s3%6i473DS!t$%7i483DZ!s@%8i493DZ!s@%9i4:3DZ!tB%:i4;3Df!sM%;i4<3Df!sM%<i4=3Df!sM%=i4>3Df!ti%>i4?2!tO&?i4@2C!sX%@i4A2C!sW%Ai4B2C!sV%Bi4C3Csp!s3$Ci4D4Cret!s4$DfPfOfNfMfLfKfJfIfHfGfFfE!#;?MQi4E6bx_reti4F5bx_spi4G5bx_ZPi4H4bx_Si4I5bx_CPi4J4bx_Wi4K7bx_d_fZi4L!s1&Si4M!s1&Ci4N!s1&Wi4O!s1%ZSi4P!s1&Ci4Q!s1&Wi4R!s1%SCi4S!s1&Wi4T!s1%CWi4U6bx_INPi4V!s;%Ifi4W!s1&Zi4X!s1&Si4Y!s1&Ci4Z!s1&Wi4[6bx_o_Zi4\!s0%Ci4]!s0%Si4^!s0%Wi4_6bx_NINi4`!sc%Nfi4a!s1&Zi4b!s1&Si4c!s1&Ci4d!s1&Wi4e9bx_Sbelown1!}8+Q114E14F14G14H14I14J14K14L14M14N14O14P14Q14R14S14T14U14V14W14X14Y14Z14[14\14]14^14_14`14a14b14c14d14ei4f2C'pB214fi4g2HM!y<$gi4h2Hd!s2$!%Sg$:i4i1!s7%ii4j1!sN%ji4k2I0!s2$ki4l1!~Z$4lo").
Qed.
End Sp0.

Section TabArm.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6p.

  Lemma tab_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 -> snd (ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_postL v (back_TABLE ZArmsGen.ib_in b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm Hb Hh HS Hcs Hn.
    destruct (tab_hdr v C ITABLE b I0 R M HM HF HV Hm Hb Hh HS Hcs) as (R1 & M1 & pc1 & MS1 & TP).
    pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSz & _).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Marr].
    destruct Marr as (L1 & L2 & L3 & _ & _ & _ & B1 & B2 & B3 & _ & _).
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ _ _ _ _ _ _ _ _ _ _ CI _ _ _ _ _ _ _ OS _ NI _ _ _ _ _ Sb].
    destruct CS as (CS1 & CS2 & CS3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3).
    cbv beta delta [back_TABLE bbind].
    revert TP. destruct (lift ZArmsGen.ib_in back_table_am b) as [ok b1 | b1] eqn:EL; intros TP.
    2:{ (* in() refused in the header *)
        exists R1, M1, pc1. split; [exact MS1|]. left.
        first [ exact TP | cbv beta iota delta [tab_post ib_arm_post] in TP |- *; exact TP ]. }
    destruct ok.
    2:{ (* the header refused (BAD) *)
        exists R1, M1, pc1. split; [exact MS1|]. left.
        first [ exact TP | cbv beta iota delta [tab_post bret ib_arm_post] in TP |- *; exact TP ]. }
    cbv beta iota delta [tab_post] in TP. destruct TP as (-> & MF1 & I1 & CR).
    destruct (lift_ok_inv back_table_am b b1 true EL Hn) as (Hlt & Eb1).
    assert (Ei : b_i b1 = b_i b) by (rewrite Eb1; reflexivity).
    destruct (back_table_clinv (b_w b) (b_w b1) L1 L2 L3 ltac:(split; [exact B1 | split; [exact B2 | exact B3]]) Hlt)
      as (HI1 & _).
    unfold clr in CR. cbv zeta in CR.
    destruct CR as (HM1 & HF1 & TK & C128 & C132 & C136 & C140 & C104 & Elc & C120 & C144 & Hlb & Hnx & Hh0 & Hm1).
    pose proof TK as (T18 & T21 & T20 & T27 & T19 & T25 & Tb & Th & Ti).
    pose proof HF1 as (F2 & F26 & F22 & F9 & F23 & F24 & _).
    pose proof HI1 as (Hnl & Hnd & _).
    pose proof HM1 as HM1'. destruct HM1' as [Mrod1 _ _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ _ _ MmF1 _ MmS1 _ _ _].
    assert (Hhv31 : 0 <= ir_have (w_r (b_w b1)) < 2 ^ 31).
    { split; [lia|]. destruct Hv1 as [H0|[Hr|Hr]]; [clear - H0 Hv0; lia | clear - Hr Hv0 NI3; lia | clear - Hr Hv0 CI3; lia]. }
    clear Hv1.
    (* CODELENS' entry: have = 0 to state + 156, out (s1) to FR + 16 *)
    unfold IB_FRAME in Csp1, Csp2, Sb.
    destruct (cl_entry M1 R1 (bc_sp v - IB_FRAME) (bc_S v) AddrP.f_ib_out (is_nlen (w_s (b_w b1)))
                (is_ndist (w_s (b_w b1))) F2 F26 F24 ltac:(unfold IB_FRAME; lia)
                ltac:(unfold IB_FRAME; rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3
                ltac:(vm_compute; split; reflexivity) Hnl Hnd
                ltac:(left; unfold IB_FRAME; lia) C132 C136 ltac:(intros y Hy; apply MmS1; lia)
                ltac:(intros y Hy; apply MmF1; unfold IB_FRAME in *; lia))
      as (R2 & MSe & R2_12 & R2_10 & FR2).
    set (M2 := wbytes (wbytes M1 (zw (bc_S v + 156)) (Z_to_le_bytes 4 0)) (zw (bc_sp v - IB_FRAME + 16))
                      (Z_to_le_bytes 8 AddrP.f_ib_out)) in *.
    assert (HE : cle v b1 I1 R2 M2).
    { unfold cle. cbv zeta.
      split; [subst M2; apply (cl_ibmem_sp0 v C); [lia|]; apply (ibmem_sfree v C b1 I1 M1);
              [exact HM1 | rewrite length_Z_to_le_bytes; lia]|].
      split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1|].
      split.
      { unfold IBVARS. cbv zeta. rewrite !FR2 by reflexivity.
        split; [exact T18|]. split; [exact T21|]. split; [exact T20|]. split; [exact T27 | exact T19]. }
      split; [rewrite FR2 by reflexivity; exact T25|].
      split; [subst M2; apply cell_write_same; unfold IB_FRAME; lia|].
      split; [exact Tb|]. split; [exact Th|]. split; [exact Ti|]. split; [exact R2_12|].
      split.
      { unfold clcells. subst M2.
        split; [apply cell_write_other; [apply cell_write_other; [exact C132 | ..] | ..];
                rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia|].
        split; [apply cell_write_other; [apply cell_write_other; [exact C136 | ..] | ..];
                rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia|].
        split; [apply cell_write_other; [rewrite Hh0; apply cell_write_same; lia | ..];
                rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia|].
        split; [apply cell_write_other; [apply cell_write_other; [exact C104 | ..] | ..];
                rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia|].
        apply cell_write_other; [apply cell_write_other; [exact C120 | ..] | ..];
          rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
      split; [exact HI1|]. split; [exact Hm1|]. split; [rewrite Ei; exact Hn | rewrite Ei; exact HSz]. }
    (* the loop *)
    assert (Hk : is_nlen (w_s (b_w b1)) + is_ndist (w_s (b_w b1)) - is_have (w_s (b_w b1)) <= Z.of_nat 320%nat)
      by (change (Z.of_nat 320%nat) with 320; lia).
    destruct (cl_loop v C 320%nat 321 b1 I1 R2 M2 HE Hk ltac:(change (Z.of_nat 320%nat) with 320; lia))
      as (R3 & M3 & pc3 & MS3 & MF3 & POST).
    rewrite (proj2 (Z.ltb_lt _ _)) in MS3 by lia.
    assert (MF13 : ib_mframe v M M3).
    { eapply ib_mframe_trans; [exact MF1|]. eapply ib_mframe_trans; [| exact MF3].
      subst M2. eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
      apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
    assert (MS13 : msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R3 (zw pc3) M3 s6p_rom))
      by exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MSe MS3)).
    assert (Hcs3 : mapped M3 (bc_sp v - IB_FRAME - 4096) 4096) by (intros y Hy; apply (proj1 MF13), Hcs, Hy).
    cbv beta iota delta [bseq bbind]. rewrite back_codelens_eq.
    revert POST. destruct (iterZ 321 cl_step (fun b => BOk unit tt b) b1) as [u b2 | b2]; intros POST.
    2:{ (* in() refused in the loop *)
        exists R3, M3, pc3. split; [exact MS13|]. left.
        unfold ib_arm_post in POST |- *. destruct POST as (_ & POST). split; [exact MF13 | exact POST]. }
    destruct POST as [(-> & (I2 & HE2) & Hge) | (-> & (I2 & HM2) & HF2 & HV2 & G11 & Hbad)].
    - (* the loop's end: the tables *)
      destruct (cl_tab_l v C ITABLE b2 I2 R3 M3 HE2 Hge Hcs3) as (R4 & M4 & pc4 & MS4 & MF4 & POST4).
      assert (Hcs4 : mapped M4 (bc_sp v - IB_FRAME - 4096) 4096) by (intros y Hy; apply (proj1 MF4), Hcs3, Hy).
      destruct POST4 as [(-> & w' & HT & HM4 & HF4 & HV4 & G4) | (-> & He1 & Hr0 & HL)].
      + (* missing end-of-block, or the lengths table refused *)
        exists R4, M4, pcb_disp. split; [exact (msteps_trans DPImg.psegs _ _ _ MS13 MS4)|].
        rewrite (lift_run back_tables_am b2 tt w' HT). left.
        split; [exact (ib_mframe_trans v _ _ _ MF13 MF4)|].
        split; [reflexivity|]. split; [exists I2; exact HM4|]. split; [exact HF4|]. split; [exact HV4 | exact G4].
      + destruct (cl_tab_d v C ITABLE b2 I2 R4 M4 HL Hr0 He1 Hcs4)
          as (R5 & M5 & pc5 & MS5 & MF5 & w' & HT & HM5 & HF5 & HV5 & [(-> & G5) | (-> & Hlen)]).
        * (* the distances table refused *)
          exists R5, M5, pcb_disp.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS13 (msteps_trans DPImg.psegs _ _ _ MS4 MS5))|].
          rewrite (lift_run back_tables_am b2 tt w' HT). left.
          split; [exact (ib_mframe_trans v _ _ _ MF13 (ib_mframe_trans v _ _ _ MF4 MF5))|].
          split; [reflexivity|]. split; [exists I2; exact HM5|]. split; [exact HF5|]. split; [exact HV5 | exact G5].
        * (* both tables built: LEN's arm *)
          exists R5, M5, (pcb_arm LEN).
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS13 (msteps_trans DPImg.psegs _ _ _ MS4 MS5))|].
          rewrite (lift_run back_tables_am b2 tt w' HT). right.
          split; [reflexivity|].
          split; [exact (ib_mframe_trans v _ _ _ MF13 (ib_mframe_trans v _ _ _ MF4 MF5))|].
          split; [exists I2; exact HM5|]. split; [exact HF5|]. split; [exact HV5 | exact Hlen].
    - (* a repeat refused: BAD, the tables skipped *)
      exists R3, M3, pcb_disp. split; [exact MS13|].
      rewrite (lift_run back_tables_am b2 tt (b_w b2) (tables_atbad (b_w b2) Hbad)), bset_w_self. left.
      split; [exact MF13|]. split; [reflexivity|]. split; [exists I2; exact HM2|]. split; [exact HF2|].
      split; [exact HV2 | exact G11].
  Qed.
End TabArm.
