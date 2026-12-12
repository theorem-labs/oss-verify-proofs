(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateGarbBase InflateInvTab.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6 InflA_Distext3.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflDec6 InflA_Dist3 InflA_Dist7.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*      step 3,      text-local (         ,               ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_Lenext3 () := KReplay.lz_vm "#%E^I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!vuY4D17b3J6U8InflCtx64LMEM00K!wjs2iw01C=!tq^=InflA_Lenext3!s4013FXG:!s2%Loop3NJSC!u8f:!u8&Inv4RINVC!w%h5cv_NI!srnO!ubsCINVC56Stdlib6ZArith6BinInt1Z2lt!sB<3addC!yQs7ir_bits!}i>Z!|w?1Z01!tcxhave!}N25Logic3and00!xPeDec65LFIXc!t582eq00C8!uPVPropExec4getrK!#4+C!#5A,!tM-4True01C9!tOU2E1:SymEx2Expr2zw!{tmP0!xZt6ir_put!trmI0!zNyol!}4ynextI!|n?0!~p=mul!sC=sub!#3n=!|k92ex00I!{\V6CatSim6msteps!}V_D6U6Segs6u8s6u_segs!}=amkstC!}=@7Z_to_bv!u'g7s6u_rom!{7`9InflNeed65pull1!|+msp!sri4cv_S!temZP!srmR0!sri6ic_ret!z;W5Hoare6ret_ok!z:A4BvWf!usjic!xNl8IMG6_TO!w^j9INF_FRAME!svi;INF_SCRATCH!#5X<pow!sC<6modulo!w@m!{%k4ic!|hlic!#;UY!sr9P!srnWB!~Pm!srpN!#;_8or0!utj8ic_flush!sujcv!suo7ic_TOT!ubj7cv!stn8ic_hooks!x]mfa!srn!#7ni6cv_opq!ssi9ic_nofastI!#K-<!#;xmo_Z!ssjoffimg!thoS!ssoI!ssoP!ssoW!~hmd_fZ!#Q:Y6SymAux3sep!t^pS!stpI!stpP!stp!x6pZ!vVpZ!vVpZO!stp!vVpS!u`pS!y8pS!u`pI!tjpI!tjpP!stnsp47!sti9ic_Sbelo!#_Ii6lm_rod!sseRod6:rod6_clear!tli5lm_sc!sr`3IS6;is6_scalarsK!#9QU3J6S8ISLayout7is_ptrs!#hSu9iset_hea!#a,t3w_!#FAmhd!|&jlm_lens!#>-ZMemRel5cellsK!#vP:3nat!#mf-!sE7!x:h6ZIface7arr_get!x2t7is!vL%!wBlwork!tux!t#[!tu58lm_codes!tvt8is!t$]!#6H8winC!#sG7not!#34v_wind!#8Yj5lm_in!w,vc_in!#p~Y!#5&Bc!x&mo!tpyr!xfvc_outbuf!xfmz!{kj4izs6!temf!#?-i7iframe6!#68loutc!#:T`4cell!y3t6ir!{0[!#6z8leftc!tut7ir!t$$!tvmmap_f!wXa6mapped!tbqZ!suqS!suqP!suqW!y?t5ir_in!#pa;=pow_lt_mono_r!#Cj;4list01I4!sm&9micromega:ZM!s1';!t&%!u+$!$<O=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!$6S:1!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!v^I3!{qB2K!{qM2!tAD5Psatz06!sOK!tLO1!|w@3!sD@2!|wF8!zrE!#PJ<!$H;&2!skE7!tZF5!sJF3!#6af!#Q`-le!#Ijt:ic_next!#Jnv;ic_avail!t'{!u/$!#J+v<!u0+!t+w;ic_tota!v6x<!t'+!u1w8ic_adler!$/~<opp!uKxdata_type!}xE3!#6yH!$;@`;InflArmLib6:cells_bm!#eva!sz/4!stp:bmod_rang!v^F4!#6E+5Lists7ListDef6Forall02I!#xE\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!#bW;app!t0d6NoVals!y6mfamA!uneF0'K!x;j1K!$`U?5Instr;branch_!sX$2K!$Q9c4e!#>7$!soj!u:U6!tIk3!wNk5!t`k>!v'T!#ANF7!$3275False!~o\!$W;-ed!#fY78eq_ind_r!$OX_3rdn!#E<C1!$iG:?!s<26BvBase=bytes_le_to_Z!#Xj`!sr&read_atC3!$J>$7tactics<f_equal_help!#=[;7add_0!#TU-!#8V81!#7e`9scs!#7fi=!t`%_of_rev!#P-73and!u$\!t8,7pins_ok!#Px<prod00I!};j!#Qi=!t7$1!#O2J5!sOK7!#>`D5!}]fvv!wRd8vb_goals!wS<3nat!$?ha!#A}/h!#A}'!szmw!sz,!vtd3vf!{Ie8f!vu&!|;erg!sp$!#D^`6region00K!smh1!#[KA2!#5+`7fla!$Z9$!zR;snd!t1a6sok!t0@fs!#6Qd8!x&&!xte;symex!#`I$C<!|E^!$y@B4ilXL!y;a9sym!%&#%1!#A~j<!$u9?3!t5k@!#C5F5aluop03!}Hbsentry!#;+[!w35!#Opa3run!zfe!uK$!t_%!|j<6length!#3&aregs_ok!~ec_reg!}Ve6reg_i!v^e7changed!soesr_pi!$8|\!so%5sr_i!#6hbinv!wnd4s_pc!sia9mem!#GQ_!v2+_log!$xa=N00!$mj@;bv_unsigned!sPA5bv_eq!#qb9x01!#Nd76!#Nd$!#O$;tra!y-c6s!$=L$!#6udzalu!sme6szwrap!#E#k8bmod!uX[3J6S7InflMem>zalu_sll_sma!$/%X!to8<pull_hold_!%3Y=7le_ref!%#k<>pow_pos_nonneg!$#aAe!$#a%!yR^Aux>!wr%32!v1%!#MiJ4!#Mi=3Pol01!%<fs!%AR%!$L&t6ir_ret".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
(*      step 2 (         ,               ): hide the context disjunctions from a symbolic run's lia calls *)
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.

Module InflA_Lenext1.
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvKit OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6b OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflNeed6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflDec6.
Import ListNotations.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ilXL : cfg := ilSx [(addr! (AddrU.f_inflate + 0x288)); (addr! (AddrU.f_inflate + 0xeb8))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section LenextLoop.
  Variable v : icv.
  Hypothesis C : ictx v.
  (* [comment removed for export] *)
  Variables (b0 h0 n0 ex : Z).
  Hypothesis Hex : 1 <= ex <= 15.
  Hypothesis Hb0 : 0 <= b0.
  Hypothesis Hn0 : 0 <= n0.

  (* [comment removed for export] *)
  Definition NK (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXc v R /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 11 = zw ex /\ getr R 16 = zw ex /\ getr R 19 = zw b0 /\ getr R 12 = zw h0 /\ getr R 14 = zw (cv_I0 v + n0).
  (* [comment removed for export] *)
  Definition NJS (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    NK r R /\ getr R 25 = zw (ir_hold r) /\ getr R 13 = zw (ir_bits r) /\ getr R 15 = zw (ir_bits r) /\ getr R 23 = zw (ir_have r)
    /\ getr R 5 = zw (cv_I0 v + ir_next r) /\ getr R 17 = zw (cv_I0 v + ir_next r)
    /\ b0 + 8 * (h0 - ir_have r) = ir_bits r /\ n0 + (h0 - ir_have r) = ir_next r /\ 0 <= h0 - ir_have r.
  (* [comment removed for export] *)
  Definition NJE (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIXc v R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 11 = zw ex
    /\ getr R 25 = zw (ir_hold r) /\ getr R 13 = zw (ir_bits r) /\ getr R 23 = zw (ir_have r) /\ getr R 26 = zw (cv_I0 v + ir_next r).

  Ltac open_njs HJ :=
    let X := fresh in pose proof HJ as X; unfold NJS, NK in X;
    destruct X as ((HF & G9 & G11 & G16 & G18 & G12 & G14) & G22 & G13 & G15 & G24 & G5 & G17 & Ib & In & Ih); open_fixc HF.

  Definition xlpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (11, EVar 45%nat); (16, EVar 45%nat); (19, EVar 46%nat); (12, EVar 47%nat); (14, EAdd (EVar 43%nat) (EVar 48%nat));
     (25, EVar 40%nat); (13, EVar 41%nat); (15, EVar 41%nat); (23, EVar 36%nat);
     (5, EAdd (EVar 43%nat) (EVar 44%nat)); (17, EAdd (EVar 43%nat) (EVar 44%nat))].

  Ltac nje_close HR Hfr c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 :=
    let Q22 := fresh in let Q13 := fresh in let Q15 := fresh in let Q24 := fresh in let Q5 := fresh in let Q25 := fresh in let Q17 := fresh in
    symex_reg HR (25%bv : reg) as Q22; symex_reg HR (13%bv : reg) as Q13; symex_reg HR (15%bv : reg) as Q15; symex_reg HR (23%bv : reg) as Q24;
    symex_reg HR (5%bv : reg) as Q5; symex_reg HR (26%bv : reg) as Q25; symex_reg HR (17%bv : reg) as Q17;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold NJS, NJE, NK, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ assumption
          | lazymatch goal with |- LFIXc _ _ => lfixc_close Hfr HR end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite Q22; f_equal; lia
          | rewrite Q13; f_equal; lia
          | rewrite Q15; f_equal; lia
          | rewrite Q24; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia); f_equal; lia
          | rewrite Q5; f_equal; lia
          | rewrite Q25; f_equal; lia
          | rewrite Q17; f_equal; lia
          | lia
          | match goal with |- ?G => idtac "LJ LEFT" G end ].

  Lemma lenext_step_H : forall s c r R M,
    LMEM v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < ex -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x288))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x288))) M s6u_rom)
               /\ NJS c (pull1 c r) R1.
  Proof using C Hb0 Hex Hn0.
    ltac2:(KReplay.run1z (kr_t_InflA_Lenext3 ()) [] "#1pip%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&8!sd%@O1pB1!tv%8Ap,1vg009NS1Af4f3f2O3f0O3g00:dS1B!s:'g00<PS1Cg00=dS1Dp,1vO1g00?0S1E!s4%f4!sN$@<S1FQ!sI'Q!sD+6!sD$APS1Gg00AlS1Hg00BIS1If6!sr$CbS1J!tw$S1KO2p,2exO2Q!sV$D@S1Lg00D^S1Mf7O1O2f4Q1Bf9f8f7!t%$F7S1NQ1Ng00FRS1Op,1vf8O2!s9%G^S1P!v5%H8S1Qf8g00I:S1RQ15Q1JQ11Q!vy%SO1S1Tg00I]S1UO3S1VO2g00J9S1WQ!u+$K>S1X!uz+LJS1Yf9O1O2O1O3Q1NQ!t9$Q1Qf8Q!t/0!xV$ZO1S1[Q!t&%\O2Q1W!ub%!sc?!xZ$]!s[&^!s[J1Q1S!xe%_!s`&`!s`'b0!s`@!z0%1!z3+aO1S1bO1S1c!sp&d!sp'h!sp&!sm:1!sm/eO1S1fO1S1g!sm&h!sm$!vu%MbS1i!vu%p,2n0O2O1S1jO3O2!s$,!uc?!to$kO1S1l!t,&m!t,$g00NnS1n!wk$!vOB!u`$oO1S1p!sj&q!tq&I!se%S1r!shA!u[$sO1S1t!sh&uO2Q!s\C!y+$vO1S1w!s\&x!tF&M!u,D!ym$y!s]&z!vp'Q!vk'g00PGS1{!zb'S1|!tZA!}9$}O1S1~!s{%20O2Q!s\,g00Q`S21Q1H!ya$g00R>S22Q1Kg00R[S23!y/$!u2'2S24!x&%!vb%!tK'!sh'n0Q24O2Q!tq&3g00S8S25Q1L!s?$!s$3g00STS26Q1>!s%$Ng00SnS27g00U2S28g00V?S29p,2fxf:g00WAQ1<!{A1!s%%2!s/-!sA+2Q1}!w:$!s$:S2:O2S2;f9g00WgS2<O5Q!t='0Q2;f9Q2<O5O3Q1Bf<g00Y3S2=f<f;O2f0O3O2i202R1pB0120O2f0!v1$!#4c$:!{L2:Q1V!xC,!#4#%Q1Yf;!#3z7:Q!#3\?:Q!#3F?:Q!#3'?:Q!~X=:Q!~,%!}h7!uP%;!uP2;!uP;<!uP8;!uPA;!uPA;!uPA;!uP>;!uP7!sd0<Q!#3r%Q1nf=!}f6<Q!#3O,!sG$S2>!sJ5uO2Q!s>7!~k,!t':!~U5Q1{!sS$2O1S2?!sX4!~2$!s>-!~,,Q!~$$Q!}{-!sm$S2@!um%!u6%!}{7@O2!tD'3Q!}v&@O!}v4Q!}q-Q27Q28!|K+>Q2;f=Q!|_5=!|_-@Q2=f@f?!|Z'!|T'!#@h$f0!z,'=!wk2>!z,;?!z,8>!z,A>!z,A>!z,A>!z,>>!z,D?!u@;@!u@8?!u@A?!u@A?!u@A?!u@>?!u@5!sb0@!|E/A!{@6@!|E/!sG$S2A!sJ5!|E$!s>6!|E,!t':!|E9A!|E'B!sX4!|E%!s>,!|E?!sm$S2C!|E'A!|E:CO2!tD'!|E+C!|EPBQ2;fA!|E6A!|E-DQ2=fDfC!|E=!u]'A!yu;B!yu8B!yuAB!yuAB!yuAB!yu>B!yuBC!tgAC!tgAC!tgAC!tg>C!tg3!s`0D!{\/E!zW6D!{\/!sG$S2D!sJ5!{\$!s>6!{\,!t':!{\9E!{\'E!sX4!{\%EO!{\G!sm$S2F!{\'E!{\:FO2!tD'!{\+F!{\PFQ2;fE!{\6E!{\-HQ2=fHfG!{\EE!yDAF!yDAF!yDAF!yD>F!yD@G!tFAG!tFAG!tF>G!tF1!s^0H!zb$S2G!ze&I!y`6H!ze/!sG$S2H!sJ5!ze$!s>6!ze,!t':!ze9I!ze'I!sX4!ze%I!zeH!sm$S2J!ze'I!ze:J!ze%I!ze/J!zePJQ2;fI!ze6I!ze-LQ2=fLfK!zeEI!x~AJ!x~$S2K!y%/S2L!sK3dO2S2M!y//S2!sH1hO2S2O!y5$S2PO2S2QO2S2R!sp0K!z=AK!z=>K!z=/!s\0L!#5w-M!y36L!z8/!sG$S2S!sJ5!z8$!s>6!z8,!t':!z89M!z8'T!sX4!z8%T!z8H!sm$S2U!z8'M!z8:U!z8%M!z8/U!z8PNQ2;fM!z86M!z8-PQ2=fPfO!z8EM!xZAN!xZ>N!xZ<O!s\>O!s\,!sZ0P!y6/Q!x16P!y6/!sG$S2V!sJ5!y6$!s>6!y6,!t':!y69Q!y6'W!sX4!y6%W!y6H!sm$S2X!y6'Q!y6:X!y6%Q!y6/X!y6PRQ2;fQ!y66Q!y6-TQ2=fTfS!y6EQ!x9>R!x9:S!x9/T!w46S!x9/!sG$S2Y!sJ5!x9$!s>6!x9,!t':!x99T!x9'Z!sX4!x9%Z!x9H!sm$S2[!x9'T!x9:[!x9%T!x9/[!x96!tX/T!vX/U!uS6T!vX/!sG$S2\!sJ5!vX$!s>6!vX,!t':!vX9U!vX']!sX4!vX%]!vXH!sm$S2^!vX'U!vX:^!vX%U!vX/^O!{iMVQ2;fU!{i6U!{i-XQ2=fXfW!{i3!{c/V!wU/W!vP6W!wU/X!wU%_!sJ5!wU$!s>6!wU,X!t'9!wU9X!wU'`!sX4!wU%`!wUH!sm$S2a!wU'X!wU:a!wU%X!wU/a!{,@X!v5/Y!v5%b!tz2X!v5&!s>6!v5,Y!v56X!v5;Y!v5'c!sX4!v5%c!v5H!sm$S2d!v5'Y!v5:d!v5%Y!v5/d!zbLZQ2;fY!zb6Y!zb-\Q2=f\f[!zb?Z!w2/[!vN6[!w/%!sG%\!sG9!w8,!sG:!w89\!w8'e!sX4!w8%e!w8H!sm$S2f!w8'\!w8:f!w8%\!w8/f!zE>\!up/]!uO6\!up/!sG:!up9]!up'g!sX4!up%g!upH!sm$S2h!up']!up:h!up%]!up/h!z$J^Q2;f]!z$6]!z$-`Q2=f`f_!z$?^!vm/_!vL6_!vm/`!sG9!vm9`!vm'i!sX4!vm%i!vmH!sm$S2j!vm'`!vm:j!vm%`!vm/j!y]<`!uM/a!uM6`!uM;a!uM'k!sX4!uM%k!uMH!sm$S2l!uM'a!uM:l!uM%a!uM/l!y:HbQ2;fa!y:6a!y:-dQ2=fdfc!y:?b!vJ/c!vJ6c!vJ;d!vJ'm!sX4!vJ%m!vJH!sm$S2n!vJ'd!vJ:n!vJ%d!vJ/n!xo:d!u&;e!u&'o!u&2d!u&&o!u&H!sm$S2p!u&'e!u&:p!u&%e!u&/p!xLFfQ2;fe!xL6e!xL-hQ2=fhfg!xL?f!v#;gO!#gj6g!u|%!sU5h!sU2!v;?!sR$S2q!v;'h!v;:q!v;%h!v;/q!x=8h!te;i!teN!sR$S2r!te'i!te:r!te%i!te/r!wxDjQ2;fi!wx6i!wx-lQ2=flfk!wx?j!ub;k!ubNl!ub%s!ub'l!ub:s!ub%l!ub/s!wG0!t4?m!t4%t!t4'm!t4:t!t4%m!t4/t!vnBnQ2;fm!vn6m!vn-pQ2=fpfo!vn9!u1?o!vk$!u-&o!u-:!sU,p!u`%u!u?%p!u?/u!vK6!sc1q!sc%v!sc%q!sc/v!uz@rQ2;fq!uz6q!uz-tQ2=ftfs!uzA!t`1s!ut%Q1{!s1$!t]+!sH,t!sH%ff!#}\&t!}I2u!$8o0!$8i$2!$5L%2!#9H%23g00Z@S2y!{,'!$1q';!sW%zO1S2{O2S2|O1S2}!#4>1!t4+K!t#&~!t#$g00[LS30!s|%O1S31!s_;!t?%SO1S32O1S33!so%34!so'\WS35!so,6!so>3O1!sd&7!}X&J!$3{6!$4>-sO1S38O1S3!$8M$!s$0S3:O1S3;!tA>!$<d&!tF&<O2Q1Qg00]cS3=!vs&3<O2S3>O3!si97O1S3?!sg&@!sg$Q!sb,@O2S3AO!#w`+!zM=wQ2;fv!zM6v!zM-yQ2=fyfx!#59>wQ!y7$!x\4xQ!xN$!x;4xQ!wu$!wb4xQ!wO$!v_4x!v1$Q!v11x!ub$Q!ub0!s[/y!tK:y!tK:y!tK:y!tK7y!tK3!w,>{Q2;fz!w,6z!w,-}Q2=f}f|!w,?{!uH:|!uH:|!uH:|!uH7|!uH4!sY/}!t1:}!t1:}!t17}!t11!vQ=p+01@Q2;f~!vT6~!vT,p+01BQ2=!s-$p+01A!v]>!s{%!u=8!sa$!u@9!sA&!uC4!s>&!uF0!s]2B!sx=B!sx:B!sx/!v>ADQ2;p+01C!vA5!s=,!vD+F!vD&Fp+01E!vDBD!u/=E!u/:E!u/0!s[2F!s[:F!s[,!ubAH!uK&G!ub9G!ub1J!ub&Jp+01I!ubBH!tj:I!tj,g00^op,1vp,1CO2g00`<!#6r/!#9G2g00a=S3B!s<-O2d!y;$1g00a`!ss,!ue$5Q1H!$N&$blg00d;S3!t6%eKS3DO2Q!#<]&!vy&G!s7+g00f]S3EQ2wQ1JQ39O1S3FO2S3GO2Q1PQ21g00g:S3H!sZ+Q1]O2Q1LO3S3IO2S3J!t:$gZ!td11GQ1LQ!#<8'2S3K!s='H!s=+!#>>,2Q1fO1S3L!#;O$MO1S3NO2Q!tX,Q3!s_/K!tS+OO2S3P!tS$hf!tS80!tS,Q!tS-0!tS7!#=U&3!#z^$3R!#=5-SO2S3T!tb30!v75UO2S3!$V`$j1!tb7!#I?&O2S3W!tb,!#IV+D!wy+3GO2S3X!xY&3?!sB-S3Y!s_$!$Z6&!x8,8!sE%ZO2S3[O2S3\O2S3]!t`$k=!t`8X!s|,^!t`-!$8v'E!t`2_!z;'L!sB-S3`!s_$!s7&Q!tP%aO2O2S3b!tM$lIp!z~4Lg00mUS3c!t2+!wm,!s:&g00naS3d!tT0g00om!#36%21Q!sD'!wL&e!s='c!s=-!t&&!y3+!sw,25!sg,!vh&w!#:j,!sU%!tp-!xo+!t,+!xo'!#?7&O2g010G!uf811VS3f!vV,g!tN$!s7&!zR$aO1S3hO2S3i!so$2e!so943S3j!te,GQ!s4'!x~,1;O1S3kO2S3l!te&5A!st1!sw-6PS3m!sw0!s4&Q!sd%!sU27\S3n!sU0n!sU4!sR'8hS3o!sR0o!sR0!tk&:5!tk,g01;ES3pg01;a!s=0<nS3q!~r,3N!s<$>;!uO-3q!}V,3S!sF$?H!uo/!{b%!|`-rQ3q!}>7!$e7&1@U!sf5!{f-s!sf$!|D5!sf+Ab!tn2!yU'!zI,g01B!#9%/1D=S3tQ23!s%$!#70&3CO2S3uQ3DO2S3v!|<$C!s4&w!v604g01E?!tF/tQ3vQ3w!v<04g01FM!sL/r!sO,!v154!uI+G[!s[/s!s[-!u~4!s[,Hi!t^8!v+44g01J7!sR2!uR,!u84KE!sR=!u;6g01LS!sX>!u85g01Ma!t^>!u88N!x>-!vv'!u/,!v|@P!#7V-!v|&!sa/!w&>QK!tv2!s^-!tv9RY!sX1!tg4!v0:Sgp!uV3!sa5!tA6!ty+U!~Q-!u\&!t84!sg@VC!sg-25!|5-!#5\'1Q!sZ$1!#3l%WQ!sX13TQ3v!s@$X!xN$Q1Ap+01np+01mp+01lO3p+01jp+01i!um$Y!sC$jO1g01[?!s[-o!s`,O3S3xp+01k!sR%4g01\K!s7$!wW+g01]X!y]-!#9]'g01^cg01`>S3yQ3x!sQ$aS!sE'!ss$b_!tG,20!tL,O3S3z!u-$!t;$!sR$cmS3{Q28!s=$!#A=B4O1S3|O1S3!$dg+2Q2wg01e1S3~Q3~g01ePS40O1O1S4!sl2!#B$$|!#Ay+!u4$eoS42Q21g01gBS43Q3yQ3z!w^&7g01h[!uF-1!uK,O3S44p!wS,4Q!uA+m!uACk!tS/!u;$Q!t|532!sJ,Q!tr'iiQ3yQ44!to-kB!to-2!tt,O3S45!xg-!to-n!toC1Q3!$hl22Q3?Q!w+$Q4!v}$6O1S47!sd-1!s/1ZO1S48!sl1!u>+lQS49!uA$5!uA-mk!uA-3!uF,!{P%!y^&4g01o8S4:Q3eO1S4;!uN+20!#A5,!#L0%3~Q40!}Z-!tP+oQQ3y!t9&4!t>,O3S4<!ta'!~,'20l!tg$4<!xn-4!tF/!#3e+!tF2!#3u'!tF&228S4=g023RS4>Q!t:,g024g!uu-5!tg,O3S4?!xG-!tH-!#5X-!tH3Yg0264S4@Q4?!wC/27IS4AQ4>!s>&!tL&8d!tL-6!tQ,O3S4Bp!wR,4g02:!yR$!s;$!sn$BO1O3g02;;!sj-7!so,!x/$!w$'4g02<G!sg'3O2g02=U!s_-8!sd,O3S4Cp!v$,4g02>cS4D!uv&4!{0$u!zD,!z0+2!zk&!zq&7O1S4EO1S4FO1S4GO1S4Hg02?fS4IQ4@Q4C!s]$5g02A>!t[-9!t`,O3S4Jp!v7,4Q!tV+5!tV&3NO2Q!t#$BMS4K!t#$J!t#+Cf!t#-:!t+,!v=%!vI&4g02E5S4L!s:$!#?p$!v{$F:!sd-;!si,!sd%!vN&4Q!s_%7!#BQ/3g02GI!se-<!sj,!se%!uX&!se'8!#@X/3g02HX!se-=!sj,!se%!u>&!se'9!#=/53g02I!{H/>!sp,!sk%!uE&4Q4;!sn&;!#<S53!}L%!tt%1C!%+74!s}$!#[5$!#Ox%{!t=$O1!#Iu,Q1M!s;0!#nM&!sS,!sH1!#A@&!s}/Y!s}64K!s}:!sS'!sH1E!s}/!#X2%2K6S4!tJ'!tH2!t6%!si+Q4I!ss,25!s5,!#Ib,!tl+23!sF-!tT0!u?1!uW,!t'-1G!s5,Q3k!#Ma/Q1n!sO1!s5'!#@|&!sn,!s$9!#^p?2?!#^Y$2>!#^p7!s=&!#^p&2A!#^p$2!yy$@!#^p5!y&/@!y&7A!y&:A!y&+A!y&BA!y&7A!y&:A!wT+A!y&;Q4!tE'!x}>A!x}+A!x}1A!x}B!tO4!u:1!x}2A!x}1A!x}<A!x}1A!x}2A!x}>!wW2B!wW:B!wW+B!wWBB!wW7B!wW:B!v-+B!wWBB!wW@B!wW+B!wW1B!wWB!tO4!u:1!wW2B!wW1B!wW<B!wW1B!wW2B!wW;!}TAC!}=&B!}T9B!}T1E!}T&Ep+02D!}T=!v}$D!xf:E!xf+E!xfBE!xf7E!xf:E!w=+E!xfBE!xf@E!xf+E!xf1E!xfB!tO4!u:1!xf2E!xf1E!xf<E!xf1E!xf2E!xf<!w@5F!w@+F!w@BF!w@7F!w@:F!uo+F!w@BF!w@@F!w@+F!w@1F!w@B!tO4!u:1!w@2F!w@1F!w@<F!w@1F!w@2F!w@9!|~AG!|g&F!|~9F!|~1I!|~&!t>$H!$0U=!xO&H!xO+H!xOBI!xO7I!xO:I!v~+I!xOBI!xO@I!xO+I!xO1I!xOB!tO4!u:1!xO2I!xO1I!xO<I!xO1I!xO2I!xO:!vi2J!vi7J!vi:J!u@+J!viBJ!vi@J!vi+J!vi1J!viB!tO4!u:1!vi2J!vi1J!vi<J!vi1J!vi2J!vi7!|8AK!{y&J!|89J!|81M!|8&!vY$L!#:8<!ud$L!wx7M!wx:M!vO+M!wxBM!wx@M!wx+M!wx1M!wxB!tO4Y!t}1!wx1M!wx1M!wx<M!wx1M!wx2M!wx8!vR2N!vR:N!u%+N!vRBN!vR@N!vR+N!vR1N!vRB!tO4Y!t}1!vR1N!vR1N!vR<N!vR1N!vR2N!vR5!{JAO!{3&N!{J9N!{J1Q!{J&Qp+02P!{J<!un%P!wa:Q!v8+Q!waBQ!wa@Q!wa+Q!wa1Q!waB!tO4Y!s2-!wa4Q!wa1Q!wa<Q!wa1Q!wa2Q!wa6!v;5R!tj+R!v;BR!v;@R!v;+R!v;1R!v;B!tO4Y!s2-!v;4R!v;1R!v;<R!v;1R!v;2R!v;3!ztAS!z]&R!zt9R!zt1U!zt&Up+02T!#@R?!uc$T!uy+T!wJBU!wJ@U!wJ+U!wJ1U!wJBU!tO+U!wJ-U!wJ:U!wJ1U!wJ<U!wJ1U!wJ2U!wJ4!ud2V!ud@V!ud+V!ud1V!udBV!ud+V!ud-V!ud:V!ud1V!ud<V!ud1V!ud2V!ud1!z-AW!yo&V!z-9V!z-1Y!z-&!u>$X!z-<!vs%X!vs@Y!vs+Y!vs1Y!vsBY!vs+Y!vs-Y!vs:Y!vs1Y!vs<Y!vs1Y!vs2Y!vs2!uD2Z!uD+Z!uD1Z!uDBZ!uD+Z!uD-Z!uD:Z!uD1Z!uD<Z!uD1Z!uD2Z!uD/!y7A[!xx&Z!y79Z!y71]!y7&]p+02\!y77!vS-\!vS+\!vS1\!vSB]!vS+]!vS-]!vS:]!vS1]!vS<]!vS1]!vS2]!vS0!ta2^!ta+^!ta-^!ta:^!ta1^!ta<^!ta1^!ta2^!ta,!x4A_!wu&^!x49^!x41a!x4&ap+02`!#AC8!up+`!up+`!up-`!up:a!up1a!up<a!up1a!up2a!up-!t45b!t41b!t4<b!t41b!t42b!t4'!v|Ac!ve&b!v|9b!v|1e!v|&ep+02d!|2<!uC+d!uC1d!uC<e!uC1e!uC2e!uC'g02LM!s>,f!sw$Q1UQ3pg02M4S4Ng02MTS4OO1g02N@S4PQ!s3'`S4QQ21!s3$O>S4R!s3+\S4Sg02P@S4T!s;'PkS4Ug02QJS4VQ4Vg02QjS4Wg02RJS4X!#r5$S5S4YQ2!#}@'O2S4Zg02SXS4[Q!sA%2wO2S4\O4g02T?S4]O7g02T_Q!t;&Q4WO2S4^g02UAf0f2g02V3S4_g02VMS4`g02VmS4aO2S4bQ1PQ!s9$WMf0f2O2Q4aO3dg02X9!tW$Lf1O3O4S4ci214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!wG$!$#W%2wO2f0i247__arith!sI$4i257liafas!sZ%5!wC%Q4N!w+$Q!w4&Q!w/&Q!w&&Q4S!uc,UQ!vn$Q4WQ!vd$!vD&1LO2S4!u>$XS4e!s<&3kO2S4fO4Q4]O7Q4^Q4c!uE%!u9%!u0&!yc%3kO2f0!tx%!tm%O5!z=,!yD%!y~%!yt/g!z;$3l!$A8&p-0!w|$1!xP%Y?S4gQ4Og02Y_S4hg02ZKS4i!sD%[4S4j!u;$7O2S4kQ!s?$Q!s:&!x}$l!s4'0O2S4mO3S4nO3g02[]S4oO2S4!v^+O3Q!zn,\IS4q!t4%\gS4rQ21f2O2S4sf1Q!s5%3O2S4tO4S4uQ!{5,]ES4v!w69!s=:!wd>g02]iS4w!wi$2!{J+xQ4[Q!w^+S4yg02^LS4zQ4V!x^D!ss%1!ss+{Q4[g02^nS4|!sG$\Q1<O3S4}!t-&O8Q!t$+!u98g02_QS4~!uUTQ4dQ4e!ta'3O2S50!uK'5!u>B50!u{${!ts'7!tsBQ!tn9g02`5S52!sB7f5O6S53Q4y!t+/!u]9!t}J!vr'S54O7O8O8O8!|e;i264__x!%x}$6i274__x!#8>$7i284__x3!s4$8i294__p!sP%9!|P/Q1Gf!}}&55Q1Gf3!|y$S56!||%!#8Y'f1O2S57!sV$f!$bN&f!sY'!#9,0!{_$58Q56!}k+!s+1126!s+$7!s+$8!s+$9!#`~+!~V$h!~V%!~h-!s8%!s2+!#:+%hO1f1f2f3O7!#5[&:1H!s1$:!#:g2f!#:g0fO!$PE&p+02aQ!&3i6!t1%!#Q}+g02`YS59!z[$=p+02i!s{%D!#RP4!sL&A!sL-!#Rv/!ti$g02alS5:!sK-!s@,cHS5;!s@0!#T#'!sX+Q!sH0D!t/7deS5<!t/8fBS5=!t/:!sX'Q!sH0!u811!xc,0O2S5>Q1Gf0!tU,2O2S5?!wN,42!vW,kO1f1O3S5@!w[%5@Q2{!wT$!y>$i2;1i!y1$;!t9,!t/+!#I<,S5A!t/4A!t/0B!t/&B!t/0!t&,!v/-g`S5C!ue-GQ!s5+!$Wd72i=S5D!sW1D!sW@j[S5E!sW1E!sW525g02l5Q3ZO1S5Fg02lRS5G!s^1!s5'Q3ZO2!s$=!#E;@i!#D|%h!#E;8h!#E;0k!#E;%kp+02j!#TX;!|//k!|/Hl!|/;!{P&l!zy0!{[&l!{}:l!{}+l!{};!{F&!s}3=!s}:!sS'!sH1!{s3!{Q;n!zH'H!x$&H!zH:21Q!{4;!sj+I!sj&I!{4B!zx&l!{/1l!zV8!zs&l!{&1!sR;E!sR1E!sR525Q5F!z_&l!zn1l!znE!y78m!y7Bm!y77m!y7:m!y7+m!y7Bm!y77m!y7:m!y7+m!y7Qo!xK'J!vI&J!y7U!sj+K!sj&K!y7Im!y71m!y7?m!y71m!y7?m!y71m!y7<m!y71m!y7B!#4}@m!#4f%l!#4}8l!#4}0o!#4}%op!|p$!#4}A!w,'!zF?30!zF6!s;,!zF130!zF'!sH'!zF;!s}4=!s}:!sS'!sH1!zFJ32!yZ'L!wX&L!zFT!sj,M!sj&M!zFH!ty'G!s5,!zF<!sR-D!sR?E!sR1E!sR5!zF-!sO-!s5'!zFA!xg21!xg71!xg:1!xg+1!xgB1!xg71!xg:1!xg+1!xgQ3!w{'N!uy&N!xgU!sj+O!sj&O!xgI1!xg11!xg?1!xg11!xg?1!xg11!xg<1!xg11!xg@!#4,?31!#3n$30!#4,7!s=&!#4,&33!#4,$33p!|F$!#~\:!yI%3!yv74!yv:4!yv+4!yvB4!yv74!yv:4!yv+4!yvQ6!y2'P!w0&P!yvU!sj+Q!sj&Q!yvI4!yv14!yv?4!yv14!yv?4!yv14!yv<4!yv14!yvA!xP25!xP:5!xP+5!xPB5!xP75!xP:5!xP+5!xPQ7!wd'R!ub&R!xPU!sj+S!sj&S!xPI5!xP15!xP?5!xP15!xP?5!xP15!xP<5!xP15!xP>!#3F@5!#3/%4!#3F84!#3F07!#3F%7p!|,$!#3F;;!v{&!y_88!y_+8!y_B8!y_78!y_:8!y_+8!y_Q:!xs'T!vq&T!y_U!sj+U!sj&U!y_I8!y_18!y_?8!y_18!y_?8!y_18!y_<8!y_18!y_?!x959!x9+9!x9B9!x979!x9:9!x9+9!x9Q;!wM'V!uK&V!x9U!sj+W!sj&W!x9I9!x919!x9?9!x919!x9?9!x919!x9<9!x919!x9<!~pA9!~Y&8!~p98!~p1;!~p&!sB$:O!$6x=!yH%;!yH+;!yHB<!yH7<!yH:<!yH+<!yHQ>!x\'X!vZ&X!yHU!sj+Y!sj&Y!yHI<!yH1<!yH?<!yH1<!yH?<!yH1<!yH<<!yH1<!yH=!wb2=!wb7=!wb:=!wb+=!wbQ?!vv'Z!tt&Z!wbU!sj+[!sj&[!wbI=!wb1=!wb?=!wb1=!wb?=!wb1=!wb<=!wb1=!wb:!~&A=!}k&<!~&9<!~&1?!~&&?p!{;$!#=t;<!vw&!xq5@!xq:@!xq+@!xqQB!x,'\!v'&\!xqU!sj+]!sj&]!xqI@!xq1@!xq?@!xq1@!xq?@!xq1@!xq<@!xq1@!xq;!wK2A!wK:A!wK+A!wKQC!v_'^!t]&^!wKU!sj+_!sj&_!wKIA!wK1A!wK?A!wK1A!wK?A!wK1A!wK<A!wK1A!wK8!}<AA!|}&@!}<9@!}<1C!}<&!uf$B!}<=!wa'!xZ8D!xZ+D!xZQF!wn'`!ul&`!xZU!sj+a!sj&a!xZID!xZ1D!xZ?D!xZ1D!xZ?D!xZ1D!xZ<D!xZ1D!xZ9!w45E!w4+E!w4QG!vH'b!tF&b!w4U!sj+c!sj&c!w4IE!w41E!w4?E!w41E!w4?E!w41E!w4<E!w41E!w46!|fAE!|O&D!|f9D!|f1G!|f&!t;$F!#F$?<!vv&!xC&G!xCQJ!wW'd!uU&d!xCU!sj+e!sj&e!xCIH!xC1H!xC?H!xC1H!xC?H!xC1H!xC<H!xC1H!xC7!v]AK!uq'f!so&f!v]U!sj+g!sj&g!v]II!v]1I!v]?I!v]1I!v]?I!v]1I!v]<I!v]1I!v]4!{xAI!{a&H!{x9H!{x1K!{x&Kp!z0$!#9`5!wl=M!w$'h!t~&h!wlUN!sj'i!sj&i!wlIL!wl1L!wl?L!wl1L!wl?L!wl1L!wl<L!wl1L!wl5!uoAO!uo'j!sm&j!uoIM!uo1M!uo?M!uo1M!uo?M!uo1M!uo<M!uo1M!uo2!z[AM!zD&L!z[9L!z[1O!z[&Op!y@$!z[9!v~:Q!v~'!$Hn%5k!v~IP!v~1P!v~?P!v~1P!v~?P!v~1P!v~<P!v~1P!v~3!u%5Q!u%1Q!u%?Q!u%1Q!u%?Q!u%1Q!u%<Q!u%1Q!u%0!y#AQ!xh&P!y#9P!y#1S!y#&Sp+03RO!$V,=!v%%S!v81S!v8?T!v81T!v8?T!v81T!v8<T!v81T!v81!tS5U!tS1U!tS?U!tS1U!tS<U!tS1U!tS-!wcAU!wL&T!wc9T!wc1W!wc&Wp+03V!wc@!uS$W!ub1W!ub?X!ub1X!ub<X!ub1X!ub/!s}5Y!s}1Y!s}<Y!s}1Y!s}+!v_AY!vH&X!v_9X!v_1[!v_&[p+03Z!v_@!t}$[!u41[!u4<\!u41\!u4+fA!%77$!s9$!$Yn$!$M|'4gQ4OQ4h!$V~06O2S5l!s:0!%[P%O2S5mQ4mO3S5nO3S5oQ4oO2!$W/+S5p!$Zl+!$V\'!$V@Yn0S5qQ2!$Q:${O3g02nSS5rQ4x!$Zx'!$SA@51!$ScC!$U<B!$TY,S5s!$STi!u6'!$SQB!y-$6!s+$7!s+$8!x&,!#L5&!$`]$!#;N$tQ57Q1GQ1Lf4O2S5uQ1NQ58Q1Gf3f4O!#;`-!s+/!$RV1f0!%=O$3^!$u$,!y[&^O1p!&5G&Np!~c$6!$R>&<;!$`s%_de!$ab$<!zf+!#E,1]!sw+\!yM%v!z{&v!#=X%g02o:!|?%!%p~4!sp/^!zT%wp+01[fBO6!%cX'!sa0!%dz9g030NS5xQ5wO1O7!wi$?g031\S5y!t60!&]A$5zf1!}e$000i2=1j!w\$=Q!#Gh15xQ!sP%S5{!uO&{!#@%4=!}E%p-0!s%%!xJ,!}T0p!}]:FO2!s71EO2S5|Q5oO3O3!}O2!$aZ+Q4!|b$!s+&rQ21!yB%}f2!s5&5O2S5~O4f1Q4tO4!}|_Q!}w%!$^g%7O2S6!~&%Q5r!s<'aO2S61!~0J!}-;!$^F87O6S62!s[R8O6S63!s[R9O6S64!v&A61!~[$!$c3'0!&4>$3S65!#3h&66!~s$7!#4eceg0330S6!{9%!w:%S68!w+K!xAFxQ68!x6%60!#75Js!uNe!#6;+S69!#75h!wE-:!#78&!#7>Ri2>4__x4!s4$>i2?4__x5!s4$?!s+$9i2@4__p!#>&$@i2A4__p!sp%A!~a<!#83'3f2O2f4O3Q1Nf6Q1Nf7Q1Nf8Q1Gf5!#EF,S6;!#42%23f2!#8B$!sl,4Q23f3f5O2O2f6O!$qr$Lf6!%#s$!s0%S6<Q1NQ6<Q1Gf6!t%&!#9,7!#9?C!s+$>!s+$?!s+$9!s+$@!s+$Af0Q3YQ3XQ3W!#9\2aO!%PJ%3a!'j=%p,2h0p+0!$e=$Bp+02\p!%&W%3Yp,3Hn0O>!$q{,<!#74'!sa$O2S6=Q1G!&ZX$3ZO2S6>O2g033SS6?g0344S6@g035=S6A!#98%^g036DS6Bp+03_g037IS6C!zJ$g!wh$|!s/&!%oI'!s5&5!s51f!s50!uP%`!s6,X!sE1Y!sE14K!sU2n!s62I!sV2!s62!#;K'!s5&{!sE0p,2ex!s1+b0!s1+h!s1,n0Q4N!|R$O3!s$%S6D!s1'!s$5g037fS6E!s0$8nS6F!x8$p+0!&@y$3:<S6GO4S6HO3S6Ig03;AS6JQ4ag03<Jg03=<S6K!%vu/!s%k4HO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hg03>ES6iQ1LO1O4S6jQ4gQ6@Q!v1'?NS6kg03@@S6lQ6lQ!v:;!sw%mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6sO1S6t!si&!s4%uO1S6vO2S6wQ6i!%#{'1O2S6xQ6iQ2wO1S6yO4S6z!tj/Q6kQ6iQ3FO1S6{Q6KQ!t7%|O4S6}!sP%g03AIQ6wQ1LQ!#B]%g03BRQ40Q!tC%~O4S70!uj2C[!u_$|!t_$K!tZ$71!u+'uO1S72O1S73O4S74Q4NQ6@O1O3S75O3S76O3S77O3S78!#Lb+!%#U3rQ21f!t$$9!#@s_!#JF$!$xQ+7:!#:7&g03DM!#<QU0Q5rQ4d!#JE&6!#:%B!~7$G!$oU&7;!#8A$f!&IQ$g03E1!#7P4!#I]'bO1p!#QD$!#6>/4:!sl%g03ENS7<Q6HQ6hO2Q!s1&!zn&2O3O1eQ!#62+!sC$jO4eQ6?!x@$IQ6zQ77!#Fl'Q!#Q38lQ5nO3S7=!#Pb27>!#F:2sf!%+['O4S7?!x+C!#>h-!#E-O7:!#Cw:4O6S7@!#A&-!y8@\Q4e!#Ap%!#R2+xO3S7AQ4ZO3S7B!%$D'!#?^M!${{,57Q1!&NM%f1O2f3!#=k$2wQ1HQ1Hf!s8%!%37'!#=j3!#=R09f0Q3]!#8{%bO!#9<+p+01Rp+02CO5!yE025!y/'y!y:,xO2O2!y34z!y31}Q76!y30!}_3!}UF!#H{O3O6S7C!#TXG!%-&'7DO7S7E!x]I50Q!%3R+FO2!xI+!xGF!xA'1Nf1!$yK$3kO2S7FO2S7GQ25f!sz%!x#4!%$813!%=B%!s2'fmO3!ww:|!ww,{!ww8}!ww070Q75g03FSS7H!ty$!&|p/!#?E%O2S7I!zZ$6Q4PQ1@O1S7JQ7J!ze$PQ1?Q7JO1S7Kg03G1S7L!tA&`Q1Wf1!#T[+O4g03H2Q7J!#53$MO3!#4G'HTS7Nf0O1Q!#?K$cp+03dQ40!zx,O4O3O2i2B2bs!w#$BO2i2C1z!s3$Cg03IQ!uc+!#Vj45xQ5zO1S7OQ23Q7I!&]9-7PQ7IQ!#@m-!tH,`O1O4f2!#_X221Q!#^a-!#T9-!~u%}f4!#51+f2!s2-!#T<lx!#T%&8O2S7Q!#T<%{!#O+I!#6KE!#;sD7Q!t<4!%6E[!#RC$7AQ50O3S7R!t$+!sa?7R!%6E1!#OXR!#OP$Q!#Nl71f3O2f2!&~p&f2O2S7S!#7C%5O2S7T!#[s+23!#OG$4O2S7Uf3O2S7!$QN%7V!#Nj$!#N'L!#=k-!#Ml2!#7m2J!#7r&3Z!%3k&!~y%S7Wf1Q7PQ7WO!{$1!#7@3?!%BKH7AQ5r!#;@+7RO3!wl+!w7E!v}30!#C;$X!s2$!}M$Xf0O2O2O3!v6/f0!uo6!#@s0g03J]S7!%GW$1!~%3O3Q7O!#MG,7PQ4_!sQ%!wL%Q7O!v?j!#Cx$!#ZM%!}\'50O3Q4x!vJ\!v;%!zN$0O2f1!v?7i!y93!v?1O8O=Q1HQ7IQ1LO2g03K:S7ZQ7IO1O6Q26Q!#7z-7KQ!#7m'_!'6Z%7<Q!#SF$`Q!#SAjaO!#SA?!sE,!#SA$!sU-n!s62I!sV2!s62!#SA7aO1Q!#R]>Q6EO3!ya&bp+03cO2Q6GO4S7[Q6wO2!vh$!#:~-Q!#:r+Q!#:m%7<Q7[Q6~O2!#r~'B!#=/470!#=/0!#Lw'p+0!&oj$!#=m$71!#=x'73!#=x674O4eg03K[!sq%O2O6!s$'g03L<S7\!sV/!#Nj%jQ78O3O4S7]eQ7]g03MD!s?$!t''_Q7[O3!sU&74!s/'!#OS'!#P2%Q!#Pe+j!#O2+!s$'S7^f0O4Q!tQ+_Q7[Q7^O4S7_eQ7_g03NSS7`Q!&ya,3aQ2xO2S7a!'/g3!sD&~O2S7bQ31O3S7c!sG534O2S7dQ36O3S7e!sG67O2S7fQ3;O3S7g!sG51VO2S7h!'?K&!+,1+p!|y'!#LN$i!sa6\O2S7j!'uO-S7k!sN6^O2S7l!sN1m!sN6`O2S7n!'u}/7o!sN6dO2S7p!'v$/7q!sN6hO2S7r!'v-$7s!sG6mO2S7t!ur$n!uf'!st$u!sS6qO2S7v!sS$!#F:'1S7wO3S7x!sV6uO2S7yQ!sG%z!sG6!xi${!'N,$!tL0|!sS6zO2S7}!'D:4!wm-S7~O3S80!y^60O2S81Q!sG%2Q3pO2S83O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@!%I4$YQ7`Q7cQ8@p+02U!s4$eQ8?p+02Q!s4$gQ8>p+02M!s4$iQ8!$5e$!s4$kQ8<p+03K!s4$mQ8;p+03G!s4$oQ8:p+03C!s4$qQ89p+03?!s4$sQ8!|w$>!s4$uQ87p+03:!s4$xQ86p+036!s4$zQ85p+032!s4$|Q84p+02nQ7`Q80Q83p+02j!s4$2Q3pp+02fQ1UO4!s$A!w+,7aQ1W!#9:+a!#9:kb!#9:@b!#9:1b!#9:1b!#9:1b!#9:1b!#9:@b!#9:M!#LB$!#9:&8AQ6KQ6cO1S8B!'Pi27b!vL&!sL&dO1S8C!sL4d!sL1eO1S8D!sL4f!sL-iQ3:O1S8E!sL4h!sL-l!su$mO1!s-$nO1O2S8F!sY4j!sY,73!|k$8G!sG0lQ!s72n!u#03~Q7!s\$HO1S8I!t-4p!sT3!sO%JO1S8K!sT4r!u71!#dH&!sU%L!u:%M!s\4t!va1pO1S8N!sL4v!sL-|!u`%O!sG0yQ!s72{!sX-h!sv4}!sD-w!sv%P!sG/81Q!s7$3!'XK'!s$;S8QeQ8Qeg03NnQ8A!|k%4gg03P7S8R!#Se$PWS8SO2S8Tg03Q`S8UQ21Q8SQ2wQ8BO4Q4gQ8TQ!s=+1KQ8C!s=533Q8D!sT6!$&s%8E!sB6TQ8F!s=6[Q73!s=6]!s=9_Q8I!s=6cQ8K!s=6gQ8M!s=6lQ8N!s=6pQ6|!s=6t!s=9wQ6h!s=6yQ6w!s=6~!s=&NQ8TO1!#3,<!s$%S8VO3S8WeQ8WQ7`Q!#Ph+|O2S8XQ1GQ2|!&t15!s%~!s%^2z!&qZ&!s$'S8Y!s93!sG3ZO1S8[!sLA!s$CS8\O1S8]O2S8^O!$>J0!#9X&O2S8_Q1G!#9i+!sV%`O2S8a!sY1!'=;+8b!sY$5!sY0cO2S8d!sY&3g!sH$!'4V-eO1S8eO2S8fO2S8g!t'0!#:c$c!t+%hQ1G!s8,Q1JQ!v-%iO2S8jO2S8k!sc1!':2+8l!sb$X!th0mO2S8n!sY1Y!t>-o!sZ$!s8'Q!t6%pO2S8q!s[0!#<%$!s[&rQ1G!s8,!s[&sO2S8t!t81n!s[-uQ!%c\&!uP'12Q8\!wt%vO2S8wO2S8x!sh1I!sh-yQ!%qA&!sh$3kO2S8zO2S8{!tz1!s[/|!tz$I!tz1}O2S8~!t81!#aB+90!t7$i!vg/9!s?$!y_1!#>>$!t6%9!$&_${!t6094O2S95!s[/!#IQ$2S96!$$P$exQ1!t-$7O2S98!sQ2b0O2S99!sQ%b0!tY&:O2S9!$R'&!$%A,!tB%<O2S9=!so2n!so$>!sQ%n!sQ'?O2S9@!#Fe$9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9NO2S9OO2Q7`Q8XQ8^!#lwx!#dDE!#Yl%!%|E'!#4R?!'F>-!#3I/9PO2!%|o&{O2S9QO3!s{:oO1S9!sn+S9SO2O3Q4e!#y?+Q7C!#sgK!#d8,50Q9QO3S9TO!#n6W!xo$HQ1HQ9!%FL$Q9SO2S9U!#\4&!#9U&3f!u\'V!#nN93J!'36'p+02I!#nA1!$@N,!x]p7C!xwY0!$<O39O1O3S9W!wX+@!$<M0!su?9TQ!&&l'!};%X!wWQB012@!v=,!#rp$N!#rs%GO2f2O2!#gO$9V!t0$!wJ5!s+$@f0Q3IQ25Q9U!'Ql-!wa14!#a-/4!}H$aQ9O!s/$_Q8`!}Qy7:!{M151!v<IS9Y!zp,7;!zV$57!ux5S9Zf0Q3V!#=H'p+02G!zG~!zGg!#~a'!#y9$!~y&[Q!zGY!{>%!z<+S9[!z?c!#k@$3SO2!zG1f!{P'\!zI?UQ3Q!wU2!z;7dQ9N!s/$bQ8c!#k+%9YQ!x>%P!#B,'p+02H!x>~!x>vN!x>D!wilN!wi1!w_AOQ3K!vv2!w_7gQ9MQ7`Q3gQ8f!$'@y1!~t[]!~t,5>!~t>^f0Q3i!#HA'!$-Q$!y\9!yYt!$+jKh!$+j+!~JP!#9k%e!$,Q]25f0!tO%!~7'e!#={:g!vd?!yJ&kQ9L!s/$hQ8jp+01O!$7v2!$7M4!s+%!$%7$f2Q4sO4S9_!$7b-!wJ[@Q66!$S+f!#BP%61Q50!#wM,!woTiO2S9`!#7F'a!$7kZ1Nf!wt&!$hI&!#C0&!#xM$!sC$2!t>&b!$7hC6=!+$8&p+03eO1f5p+02`!$7a0!xP&nQ9K!s/$lQ8m!#7U2b!#Pr'p+02E!#7U@!x{8!xu&!$/[64s!$/O/!s2-S9c!s5/!yG_!#8F`!$0>$}O2S9d!#8I2!$-x\9!$Ch&Q53!$[?1!#97I7!#9=8!ya+NQ1GQ7X!'hj$9eQ1NQ57f!'z&&!#9D57!#9J2aQ3^!%5''!xt2!y]7qQ9J!s/$oQ8pp+01G!y5/!tn,21Q!$D015lQ7=O3S9f!$D029g!#3a?3!yd33!yd-!s2-!$6C$!sa?!s<,tO4S9h!sd1O4S9i!$7#e!yg,1Q1o!#VI$j!$dB-32O2S9k!#4>3!#5=[9j!srK!#=e9!$d>R6O6S9l!s[;62!#N8Ak!$_~/!|%3aO8S9mO8S9n!$7XS!|9'B!$_^95tQ58!&D2%!$_P+Gf3!$[{$9o!#kF%9p!s<%!#71$q!#71-S9r!$7K?!$^D3`Q3_Q3^!#_D%eO!&C,+!#`4%e!$7W$Ap+01E!}1%9!}16tQ9I!s/$rQ8sp+01C!}1<!|`-!{9h9j!$4\$5rQ!zv5!wmv!$8Z'2!#W{%3S9sQ!w?[!w++!w?,!wR+!w?+I!w?=xQ9H!s/$uQ8w!#<%&]Q9^f0!#d/+!&\N13!&\N%!sD,fo!#F>~!#F>,54!#@sWv!$L7cl!#Ed,v!$L1@!v3'!v?0n!#Eq7{Q9G!s/$yQ8z!wD6!w4'!&Y~%!s5'fp!w5p!$P&,7D!v?P7GQ55!v&?!yE,!u4=!v&&~Q9F!s/$|Q8}!#HpJ!#;B/2Q9_O4S9t!$KC2!#I&a!#:D@!#;=$LO2S9u!#dr1@!#;Hhu!#4D251!#Ht\Q25!$B3%2O2Q7SQ7S!#H[C!&qe&!#3n/O2!#8D,!sE+fxp+01!#B>1!#7r1!#N7M9c!x0h7@!#RXF!#8M'!#8O-m!#FKUB012Ai2D4__p!$vV$D!us61Nf2Q25!$J2$O2Q1Nf4!#=U-Gf2!%<=-!#MKB!#8p-!s+$D!#8v-!&w1&!wt1O!%UK+!x122EO8!}[592Q9E!s/$0Q91!#N$2]!$Nb-2F!#N$^9t!#MG~!#MGFsO2S9v!#MG1S9w!#3'X!#YJ$?O2!y~$v!#MR~!#MR$!#MG$25Q3?!$e&&!#MNK[!$zv0!xB0!#MN595Q9D!s/$3Q94p+01S!#CCF!#L+9s!#LY79h!#SIG!xOH61!#Ct%v!#Jxz!#J]]v!%']09x!%/|i[Q!%3o4!#[3$!#F_y7Xf2O3!#5'2!#KK&Q!$\?$3O2S9yQ!#KK0!#G/P!%&f4!#[x&!$$m%!#G/%M!z~$p+03]!#G/698Q9C!s/$6Q97!#F>x!wkAZ!#|o=!#hRJ!#F6'Q2!+JH'!#|%'!#h[6f0Q25!$'^%t!,w3%p,3Hex!#h_~!#h_V1tO2S9z!#=84!#I|K1]!#hbb1t!#I|+1]!#I|=!w@%!$/c'{!vv<!z;&;Q9B!s/$9Q9:p,3Hb0!#G$2!s%+!#\i0g03R@!s-&i!t|$KO2Q4kO3Q9f!%AB3!#6{8tf2Q!%A+&!#5{$}f5!#cAO!#FCD!#h|'!#<M%4O2S9|O3S9!&v^'9~!#5<_!#8-&g03SRS:!zh%Y!v1'S:1Q9}O3!%=NQ!t@F60Q:1O3S:2Q!%LO-!#9KY!#8oB4xQ4eQ!{n+S:3!#>|1!$l{X!s+$?!{]0!s%0!#l:&4!#?/$S:4!#Wn+1!+pK'f5f4O2S:!%<T$3O!$8s$Hf4!wI&6!$}_$Nf8Q25f4!|^-4!$+s0!#8ZH!%<N/f0Q!|v$!#mJ-!#Q&+!}7&2b0p+02`p!'6S%3^!}K&:!}K6=Q9AQ7`Q6=Q9<!#TK16>!t9$f5!#5}~!#5},6:!#=N1!#WlXZ!#Wl,i!#4n9!#q0%!uQ3!v3&@Q3p!s/$>Q9?!%?c$!#Cs;!#4^6Q5|!%/\&kQ9fO3S:7!#4UI!#D;%5Q4t!#DR-sf5!sH24Q5~!$Z+%!#D_d!#4^%eO2S:8Q9|!#Djh!%NY<!%N><64Q!#D=J!#6IiQ9}!ue%:!%MUg!#E^$9|!#E^:!#4gcB!#En?2!#Et,1Hf3f1!%Jv%6;Q!#4~-3Q:5!%JC%7TQ1Gf5!|;1!#4Q[!s+$!%IyD!#4]$!#4v-!%I~$!#FC-!#4q$a!#FM$=!}^2!$c+D!$c-%!$GW%g03T5S:9!$c0%b!$c0kcO!$c0?!sE,!$Ms+!$c0-!s6-I!sV2!s62!$c07c!$c0Md!w0%!$c0%::Q6cO2S:;!#Kp$:;Q8]!#ZB%!vT+Q:9Q::Q6dO2S:<!sO&<!sO>eO2S:=!sO&=!sO>fO2S:>!sO&>!$/r$!sO8gO2S:?!sO&?!zd$!sO9mO2S:!'1K%:@!tI>nO2S:A!sO&A!sx>oO2S:!'1<%:B!sO>pO2S:C!sO&C!#kQ$!sO8qO2S:D!sO&D!'9x,!sO3rO2S:E!sO&E!tI>sO2S:F!sO&F!ul>uO2S:G!sO&G!sx=72O2S:!'+`%:H!#Jp$!sO78HO2S:!'+E%:I!tI=8JO2S:!'#I%:J!tI=8LO2S:!'#-%:K!sO'!$d]DO2S:LeQ:Leg03U:Q::Q4gQ8Rg03VDS:MQ21O2S:NQ8UQ!s4$Q6cQ8]O4S:OQ4gQ!s@0d!s@&P!s@4e!s@&Q!s@4fQ8eO4S:R!s@4gQ8iO4S:S!s@4m!st&T!s@4n!sZ&U!s@4o!s@&V!s@4pQ8vO4S:W!s@4qQ3kO4S:X!s@4r!st&Y!s@4s!tj&Z!s@4u!sZ&[!s@372Q1!sZ$\!s@38H!st&]!s@4J!st&^!s@4L!s@&_Q4NQ:NO1S:`!#5=<!s$'S:aO2S:beQ:bQ7`Q2!#U~'L!#5[%fp+03gQ40f0O4S:!&Ad%:!&Ad&S:di2E1xpB112E!sc$!si;!%+N%!sn%!&=7%:eQ1JQ8YO1S:f!sv%g!sq%S:h!st@4!so&!&5[%:i!so$[O1S:j!so%k!so'l!$Z|$:mO2Q21Q!%o01fO1O2f0O2Q:depB012EQ7`Q:hQ:m!#SJ$Vc!sW'3!tJ$!sW,g!sW/l!%5M$g03X7!sW'9!sW2k!sW'!#<}&!uZ2g03YKS:n!#<d%d!#<dke!#<d@e!#<d1e!#<d1e!#<d1e!#<d1e!#<d@e!#<dM!xN%!#<d'o!z9%3S:p!xX&p!%sA+!z16:nQ:o!z&-3S:q!s_&qQ!yz%!s_?4!sZ&r!sZ&rQ!ye%!sZ&!#6Y&S:seQ:seg03ZQ!ws&c!wsld!wsAd!ws2d!ws2d!ws2d!ws2d!wsAd!wsNe!wx$!ws&Q!#4B140Q2{!s=5!%yk&:f!sY61Q:jO4Q!#4j'2S:teQ:tQ7`g03[[!%5I%cQ:oQ8Ug03\dS:uQ4`g03]k!%_>%!%U+&3S:vg03_2S:wO4S:xO4S:yQ3pQ!%Ng:!,Sh$:z!sD$NQ5>!y3$H!sP6!'Ps%!%V>&!$+;%!~<$CQ7`!yk'z!$F3%HQ:z!sT2!#`[D:7!#RbG!#NW$~!#`,-!$${2!#`b&5Q5}O!$Df]:Q62!#OWe!%Kk'QQ:8O3S:{!#_al9|Q:!%|@&x!#QXje!#QX5!s[F7A!s[&!#_iy!$aa$5!$M/':5O!%u526f!#__+!sK$!sU-1Hf4!%Mh=!#_KL3]!#QS-g!#QS%!|8&g!#x~1Hp+02bp+02c!%tW%:!#^m7!uf3!#xu4s!#xc34!#xs3!{V%!#[<hx!zl$!#[1f!#x[<9w!|q$!#YLg!#Z@5!s[?7BQ4e!'bz+!zp^!$#k62!#Y`01f!#g5'!#xW$Q!#g=$1f4!$`q&6O2O2Q5u!#6?%7U!#6?1!zmR!$$[,\!#xk5g!#8%'!zo21O!zt'3_!#xt3!#8#%LO2Q7ZQ:zO1O6!#?:+!%OV$:oQ6wO2S:|!%LY$!#8`'|!#963eg03_RS:}Q:oQ:vO2eQ4`p-0g03`XQ:uQ4`Q:xO3g03a5!#;R,g03b:!sF-S:~O4Q!sm&~O2n010!s#$20101eQ:yeQ1UO4g03bW!#<B-4gQ8R!so%O2S;0Q:xQ4NQ;!%Fy$;1O4S;2eQ;2g03cap,2fxQ28g03dnS;3Q6TQ4gQ4`Q4a!s/@NQ4`!%2$+S;4Q4NQ1?Q8!-n2$;5Q8VQ:aQ;1p+03eQ!#B2dfO!#B2?!sE,!#B2$!sU-n!s62I!sV2!s62!#B27f!#B2AS;6Q6E!#B3%gp+03hO2Q6GQ2:!&Fw%dQ2<g03fPQ6iQ2:O1S;7Q4gQ8SQ6K!#B/$!s4%8E!s/'B!sF-6!sF+6KQ47!s4,x!s/'~!sF-G!st,C!s/'F!sF,6M!sF+73!sF'K!s8'!sa+M!s83!sS+!tD+8D!s/'I!t,-W!t{/6X!s40Y!s4'g03gZ!|O$!v'$8Q6lQ6hQ6ig03hcS;9!%}L'O2!sf-[!st,lg03iAg03jJS;:Q6~Q6|O3Q8N!sW,x!s`-^!tV0_!s40`!s40a!s40bO1Q4N!{A%3!s$aS;;Q4Ng03k6S;<!%Y&$8L!t<%:NQ!#Z;'!#Z&'!#Yq'!#Y`'!#YO'!#Y>'!#Y,'!#Xt'!#Xc'!#XR'!#XA'!#X0'!#Ww'!#Wf'!#WU'!#WD':_!s/&!#J1-8v!#J1<!sB74!s=:6!s=97!s=9E!s=9F!s=9G!s=9H!s=86L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!#_PF!s$c!tJ$uQ:vQ4NQ:u!#Ot$N!#=C%:uO2!#3l$:u!#4&%R!s%'SQ21O2S;=Q:MO2S;>Q8SO2S;?Q8UQ!s4$!s/$=Q:MQ8U!sV%!#SN$O4!%ej,6~O4Q4NQ;?O1O3O9S;@Q7^Q4_!#g]$l=S;AQ4P!%c2$2S;B!s|$!s9+Q!sU$O4S;C!#Ki$;Bg03mGQ28Q!#>v%aQ;4Q;5g03nIQ2:!#>@$g03oVQ21Q;6O2Q;1O5Q!%d?&8Q;CO3dQ4bQ4_Q1=Q1W!#;_%DO2!/3D$f1f0OL!&\_-g0406S;E!#ZR%f!#ZRkg!s6,!#?F6!sE,!#?F$!sU-n!s62I!sV2!s62!#?F7g!#ZRMhp+03i!#_G&;Fg041<Q;@O1S;Gf0!%SG%6Q15O1S;HQ!+:I%42AS;If0g043Ig044RQ8Vg045[O2Q;GO2O2Q:wO3S;J!%T,%1Q!$wM$S;K!%aU%h!%q''000i2F1rpB112F!w_%6_S;!%p=&eQ;FQ;@O4!&aX4f!#AH%!--#3!%Uc$!uG$7d!uG&MO2O1g048gS;NQ;!#]K$g049o!sG&OO3!&b1%!#`h$i2G1RpB012G!&c11!yK+g!yKlh!yKAh!yK2h!yK2h!yK2h!yK2h!yKAh!yKNip+03j!yK+PQ!yA,;HQ!xa+!xX+i!xX/!xS+Q!xN+fQ;P!xN:g!xN&f!xN:PQ!xD%Q;NQ;P!ss&!x53!x0%!&h9@h!t7&g!&h98g!&h90j!&h9%j!uU$!&h96!y<1i!y<lj!y<Aj!y<2j!y<2j!y<2j!y<2j!y<Aj!y<Nkp+03l!y<+Q!y<Ck!y<BhQ;Q!y<:!+-N%3h!y<:Q!y</!#4'$!y<5!ww0j!wwlk!wwAk!ww2k!ww2k!ww2k!ww2k!wwAk!wwNlp+03m!ww+RQ;Gf1!ww51Q!$50$!w}&l!w}BiQ;R!w}:j!w}&!-9j11!w}'R!w}/R!ss&!w}1!~3Al!t/&k!~39k!~31n!~3&n!u~&!~34!y4+l!y4lm!y4Am!y42m!y42m!y42m!y42m!y4Am!y4N!t>$o!#r<&;G!#`=%!y136!y1-o!y1Bl!vm&m!vmln!vmAn!vm2n!vm2n!vm2n!vm2n!vmAn!vmNop+040!|{+S!|1:!+-Y%3!+-Y14!|1'S!|1/S!sP%!|13!wk57!wk,40!wkBm!wk&n!wklo!wkAo!wk2o!wk2o!wk2o!wk2o!wkAo!wkM40p+041!wk+T!wk:n!wk&!-Cr15!wk'T!wk/T!sP%!wk0!#4t?4!#4]&o!#4t8o!#4t/42!#4t$42!u2&!#4t4!xz19!xz-2!xzA40!xz%41!xzk42!xz@!sE-!xz$!sU/n!s62I!sV2!s62!xz7!sE$!xzK3p+044!xz+U!xz94!++;%4!++;18!xz'U!xz/U!sP%!xz1!w7/1!w7&2!w7l3!w7A3!w723!w723!w723!w723!w7A3!w7N4p+045!w7+V!w7:2!w7&1!w719!w7'V!w7/V!sP%!w7-!}1A4!t'&3!}1843!}116!}1&6!u0&!}15!xF'3!xF&4!xFl5!xFA5!xF25!xF25!xF25!xF25!xFA5!xFN!v<$7!#?/'!xC8!+%I%4!+%I1<!xC&!v[%5!v[l6!v[A6!v[26!v[26!v[26!v[26!v[A6!v[N7p+048!{{+W!{C/W!vP%!{C0!vw36!vw&5!sH$S;X!vz+=Q;D!s@,O3S;Yf0!zz$E!sm&!sS0!wO/6!wOl7!wOA7!wO27!wO27!wO27!wO27!wOA7!wON!}}$9!wO+ZQ;7!wO+Z!vf%4NQ;<O1!wT>7!wT&6!{M1>!wQ&!s=%!#<~&ef0O1Q;Yg04;3S;[Q16!s8$16f1O1Q1!&4W$6f2O1f1!#Sp$!&`X$4;QS;\!'$u$Q!s/$1O2O3S;]!t#%!$&f%;\!#`0$!s/%0O2!sh%16f3O1!sA$!tW&S;^Q;]!sB&4O1!/qQ$!sB%g04<;!#eB%3f0n20!$#S&12!s-%0i2H2b!#5l$Hi2I2b!+h2$Ii2J1n!s1$JQ!uT4;^pB112H!s+$I!s+$Jf0Q1<Q1RQ1<Q2:!-Ut$;_Q;D!&VH&:!$4o';\Q1<Q;_!uT$!s1$DO2O3d!%fA%:S;!&LO'!su,Q3B!s2%O2dO3Q;DO3S;aQ7HQ1=Q;DQ1=!x@5!+'@%4!+'%$S;b!xC+@f0!s?,O3i2K1b!ud$Kf1Q;_f0O6!su58!su&7!y71?Q;_!s=,O3g04<_!#:e=!#~v%49!#:e89!#:e0<!#:e%<p+04;!#:e0f@Q7`!~n'!uS-!um0!sp+!+,p%4!sB$:O2f@O3Q;`Q;ag04=9S;c!vi$_!vi8;!vO%:!u&1B!s</O!$3@$K!sz%!w`A<!s_%;!su1C!vh&;!sv0f2!wX<;!sW&!te3!s=0O3f0i2L3Hms!yv$L!y|%Q;Df0!'Br%:!%Do=!&vsD!$j{H:1O3S;d!$y+f7@Q!$xW/!tO@!tA&!&r>';e!%D<[!%qa%1KO2S;f!#Kq$Nf3Q25f2!$x++Q1Hf2!%$#$3kO!&v|D!%%f%!#8t%<O1p+045!$wP%!%DG1!-Jq$!sO$:O1!t3,g04=US;g!#M]%A!-Rr&l!#3@&5Q1l!#3@%HeS;hO2S;i!#;~/:!#;~k;O!#;~?!sE,!#;~$!sU-n!s62I!sV2!s62!#;~7;!#;~M<p+04=!#;~%g04>3S;jQ;;Q;!/,1$1Q1WQ1Hg04?8S;kQ;:!s_0!&rc'4;O1O4!t~,O3!uB,O2O1S;lf=Q;hO1!#x_%;lO2O6!#hC&iQ;lO3Q!x,+B!x,'p!x,-p!x,-mO2S;n!x,0;!x,l<!x,A<!x,2<!x,2<!x,2<!x,2<!x,A<!x,N=p+04>!#I3'!x$%m!x$/!tR-1K!wP%of>Q;m!wP,o!wP/nQ;o!wP/C!wP't!wP-t!wP-pO2S;q!wP0<!wPl=!wPA=!wP2=!wP2=!wP2=!wP2=!wPA=!wPN>p+04?!wP2p!wP6=!wP-rf?Q;p!wP,r!wP/qQ;r!wP/D!wP'w!wP-w!wP-sO2S;t!wP0=!wPl>!wPA>!wP2>!wP2>!wP2>!wP2>!wPA>!wPN?p+04@!wP2s!wP+g04@?S;uQ;8!w[$!uT+!$?<&!sO$S;vf@Q;s!wb,v!wb/tQ;v!wb/E!wb'y!wb-y!wb-wO2S;x!wb0>!wbl?!wbA?!wb2?!wb2?!wb2?!wb2?!wbA?!wbN@p+04A!wb2w!|41!$_u24?!$_u0O1S;yfAQ;w!wc,y!wc/xQ;y!wc/F!-j>+9RO1S;z!wk,;z!wk-{O2S;|!wk0?!wkl@!wkA@!wk2@!wk2@!wk2@!wk2@!wkA@!wkNAp+04B!wk2{!wkB@!wk5}fBQ;{!wk,}!wk/|Q;}!wk/G!wk'~!|P-~!wc-~O2S<0!wc0@!wclA!wcAA!wc2A!wc2A!wc2A!wc2A!wcAA!wcN!uo$C!wc2~!wcBA!wc4<1fCQ;~!wc+<1!wc-<0Q<1O3Q;cQ21Q5x!$vR-4CO1O2S<2!t%&!-5|%1!#o$+I!&ug$<3!t]&;kQ;:f0!v9&C!#DJ,!sq$O1!#OM%Cf6!t73!t2-3S<4g04AHQ!tI/fUO3!u,+!/tB%!t@&Q<!#Ee&B!tA-!0$7+!uS%!sQ%!tE/D!tE+!ty$S<5!u00!u`/J!u`&6!tF%f0!t3&D!uN20Q22Q<5!%ui-!ve'7O2S<8g04BZQ!t8/!%r4-!tl/E!tl+D!tl%9!&Qm$<9fW!%B^&!sT$!&@+nDO7S<!'Ng'Q<:!#PLB!vD$NQ5>Q7F!#pQ$57Q55!%Do0!y%+D!$_q$PO!sj%4g04CiQ1L!v/1!$q-'1!,$g%1LQ<7O2g04E?Q1LO1g04E`!w$0!%HS%!v'3!$gh%!v0,!$eED4\!#T_'!uo9!t`&!,TE$!#Qi,5S<;!%wI3!y{$!%wI+!ux,!x0&S<<O4O4Q<<fV!$bR11LQ<8O2S<!%8g%<=!ym'H!un/K!$5[$!v=$FH!sF0D!sF&S<>Q3kQ<;!yFY;e!#V|Le!#V|+!yQHGQ;f!v>%25!%P@$!#VK4!yX/EO1f:!yU'O5Q2!|z'<>!$gv&!$hz-!%sL:!%xV\!uw?60!$kA/!#[8Y53!$o,GdQ!%Wo$5!'S:%<?!%nP$!%Wg'!#[{J<?Q!,QC-!%fuW!$m6/5f!${a&Nf4!#Zf&LQ22!$mE$!%n1&Q1GQ22!'T1%!$lx5!$lr6!%~~,!sz&!#62/G!#62'F!#62$@!#70/F!#70$A!|>%!|\3F!|\+Q<AQ<@!t|$!'}^'M2H!~K%M!s+$:O5!#<3+!#;F&<8!#;52Q!&th$!/FF%JO2S<B!#mG&!#9O&VO2S<CQ!'5f6!#9V+S<D!s^3\O2S<E!'5;/<F!sK3^O2S<G!sK1HQ2RO2S<IO2S<!tb$K!#7a$!uE&!#;'%!#;%+Q22Q<9!vi0!tg%2S<LO2S<M!t#%N!tL3qO2S<OQ1WQ<>O1S<PO3S<Q!sL3uO2S<RQ!sD%S!sD3xO2S<TQ1WQ23!#CJ%DO!,fc-<UO1S<VO3S<W!sc3zO2S<XQ!'4s2H!#<H+!so/YO2S<ZO1S<[O3S<\!st220O2S<]Q!sD%!/-v$!$u_%!/OP6<UO2S<_!yg%>O3S<`!sY2n0Q<_O2Q<YO3S<a!{@&<_O2S<bO2S<cO2S<dO2S<eO2S<fO2S<gO2S<hO2S<i!&mx$<BQ<KQ!'>#,fJ!'=|$<j!/Fe4J!'=y$<k!'=y$<l!sD234O2S<m!'=v$<n!sD37O2S<o!'=s$<p!sD3<O2S<qQ3!uc$r!sA0@O2S<sQ3AO3S<tO2S<!xd$vO2S<wO2!#mX%!$4{$C!/Hq$1=!sh%f0!u=$!#m7$p+03;Q<jfBQ2xQ4_Q4`Q;I!s2$gQ;HQ1z!s/'RQ15Q3hQ1U!$_]$;HQ1q!s/'u!s/&20!s8'!sg+m!sg0;z!sg&NQ;HO!$li3S<x!#<m%6!wQ$lQ<w!uB3~!uB131!uB/7Q<kfBQ2~!uB-~Q!s|2nQ<v!s|2!/PR$!s|-6!s|/3Q<mfBQ34!s|,34!s|3pQ<u!s|37!s|2;!s|-2oQ<ofBQ37!s|-7!s|3rQ<t!s|3<!s|2>!s|/kQ<qfBQ3<!s|-<!s|0!ss1@!ss2A!ss/jQ<sfBQ3@!ss-@!ss-!%X4,<Be!u#$DQ<J!t22!0L%$!t2,!#7A7E!#Iq/Kp+041Q<CfBQ1V!tL,1V!v?3FQ<I!t>3\!t>3!#7T'!t'%S<y!$?c$<EfBQ1\!t--\!t-3HQ2R!t-3^O2Q!si%iQ<GfBQ1^!si-^!si22LQ2Q!si3`!tq6!'GY$!z5,eQ2KfBQ1`!t'-`!t'3NQ2P!t'3d!t'6h!t'2aQ2MfBQ1d!t'-d!y>=!032$!sz-j!ss/`Q2OfBQ1h!ss-h!y>8!%iS$<NQ<i!t0'!#>&$L!#Oi-S<zO1!yI6n!y@&!#@72F!#@7'EO1O3!#<I/!-[7+!uv+Q!'Z'$!tK&WQ<zQ<MQ!$&K$1=!$+{&WO2S<{!#Lx%!#Bm'!#M%3u!#L|H!#E=$<?!+9P'!#EN%{Q<?!'YsO!#DW$!t_,!#;G&Q22!']K%<|f2O2!#yB$<|!'Z/2!#D,$!#Sy'FO1!#B~$O!%nC08Q<6f0!{k&QQ<hf7!s1$SQ<gf!s<%WQ<f!x3,!#g?1D!#g?-S<}O2S<~!xC4!#?j'E!#>y-O1S=0!ws,H!vX$}Q!#V@+Wf0O1Q!sJ+C!#Z&&VO2Q<~g04FoQ<}!%p=;!'xd2k!&[c+4nO3!%}cK3!#Lc0sO!%;Wf60!&RD'4!%CHg!%DJ%0!#M]d!&6Br4{!&Yy>!tn:!+%/+!&1tX!~Y$;9!':]$=1!&>#$!&?:+!sE'!zH&3S=!&-I&!s~A=2Q4[Q!&kf'!%Et[!%pjB9sQ58Q9pQ9yQ!#X,$=!%En%!||,=3!#Ou$=!&\%$!%E`S!%pN<!#Os&!%=~14F!#Y~$np!/'_&gp+04>!%~+12O6Q<Tf5!#3\%\Q<e!#8S/!#eV4!+{L%!#Jr'=4O1S=5!#8i5!#KS3!#3X0!#8L,S=6!#8O2=4Q<ZQ!#8;1!#Zx3!'nFJB!'nF/!%Fe'4ZO3!'nQ^Q7X!%@i,!#dd$Hf!u[1!'nZ7!ww%!v?&!#[3&!#85&S=7Q<Xf4!wZ&^Q<d!wZ&=5Q=6Q=7Q<]f!#AD&`Q<c!#;X2!#6O3g04H<!s-&eQ!|]/Q5mO3Q4m!#6`3S=8!#6c7!+OX$!#6c-tO4S=9!$8fi!|f$:1!%S?%4x!+KI$=:O3!&4+;!t#Z!s/&{!xt&S=;!t2':!&;1O!%J5/!wJ0!%I{'!#S?+!#[g$S=<O!%J5'!&2i52Q23f3!y]/S==O2O2Q:6O3!#3/?>!#b#'F!~i0,2h0!&1z&3!&KQ1!y^$aQ<b!y^6!xt-!xRk=:!x9a=;!#C5-60!x/%!wxs=<!wg5==!~E%4!wa-!wUF{!wU<n!wU$B!&[86Q!#5ID!#?`\!+U6'x!'%5Q!sf2!}\,!#6H-!wKI!w<'5Q!&;e$!&Zi&!s7+1!{q%!#6K-!&6t47f0!vu3+0!#S9$!%Qw-O!&+18!#c2-!#c$6g04IFQ<YQ<U!#c6+!#|#%DO1Q<MQ<>!-Z#$!s@%!#aq&g04J_!#;u&9S=!/92$1O3Q<!0jl%!#bk1nQ!sJ$1!#]d-!#b7$1I!sA$S=?O1S=@!sG0RQ!s72T!sX$M!sX&A!sv2!#a^4{!sP&B!#IY$C!sU0]Q!s7-!#a<;=AO2S=D!uL$=!1/R4n0Q=DO2Q=B!%`$&!s6$!s$5e!$NX%!/0p%4E!v]%2fJO3e!x6$!#@I$:i2N2H!|@%Ni2O2H!xT%Oi2P2H!xf%Pi2Q2H!z3%Qi2R2H!zE%R!s+$!#iW%i2S3Hb'!s3$SO4!$Sw%!$M#%i2T4__r!{&%T!zp$Li2U4Hinv!s4$U!&g0$n211100001012!$VN%!sF$:i2V3Hfr!s3$V!sSEW3H!1:J%W!sSC!s+$0!sL'0!sL-12E000i2X1!vP%Xi2Y4Hsok!s4$Yi2Z3Hfb!s3$Zi2[3Hv!s3%[i2\5Hpin!$O{$\i2]4Hsc!#l~$]i2^3Hs!v%%^i2_3Hh!s@%_i2`4Hinr!s4$`i2a4Hin!sB%ai2b3Hby!s3$b!%%C@\!$s6%[!$U[7!s=&!$Ti&3^!%%C%^p+03]!$iB2ei2c3Cdt!s6$ci2d3Cad!s3$d!vP+0!wK;e3Cto!s3$e!v}7!sS1f3Cti!s3$f!sSEg5Cout!$YM$g!sUEh4Cin!sT%h!sTEi4Cna!u-%i!sTEj4Cao!s4%j!sTEk4Cn!sT&k!sTEl4Cna!v3%l!sTEm4Cai!s4%m!sTEn4Cn!sT&n!sTEo3Col!s3$o!sSEp3Ci!sS%p!sS?!~w%q7Rhold6!#36$qi2r5!s7$!sf$ri2s5Rbit!+Dd$s!z2Et5Routp!s5$t!sUEu4!sU$B012u!uOEv3Ri!$c@$v!sSEw3Rp!u|%w!sSEx4Rl!$kL%x!sTEy4Rpt!s4%y!sTEz3Rnh!s3$z!sSE{4Rhv!s4%{!sTE|4Rnx!s4%|!xYE}6Mmap_W!s6$}i2~!s6%P!s6$~i30!s6%SpB2130i31!s6%Z!s6$1i32!s6%f!s6$2i336Mleftc!s6$3i345Mou!s5&4i353Mfr!s3$5i363Mzs!s3$6i374M!xd$2137i384Minp!s4$8i394Mwin!s4$9i3:6Mcode!s`%:i3;5Mwork!s5$;i3<5Mle!#85$3<i3=3M!#8#$3=i3>4Mrod!s4$>i3?3CSb!s3$?i3@5Csp47!s5$@i3A3CP!v3$3Ai3B3CI!s3%Bi3C3CI!v=$3Ci3D3CS!s@%Di3E3CS!s@%Ei3F3CSI!s3$Fi3G3CZ!sM%Gi3H3CZO!s3$Hi3I3CZ!sM%Ii3J3CZ!w0%Ji3K3Cf!sZ%Ki3L3Cf!t%%Li3M3Cf!sZ%Mi3N3Cf!sZ%Ni3O3Cf!wa%Oi3P3Co!sg%Pi3Q3Co!sg%Qi3R3Co!sg%Ri3S3Co!sg%Si3T3Co!sg%Ti3U7Cno!-b;&3Ui3V6Chook!vz%Vi3W5CTOT!yb$3Wi3X6Cflush!s6$Xi3Y3CWB!s3$Yi3Z3CP!sP%Zi3[3CI!s3%[i3\2C!tN%\i3]3CZ!tu%]i3^3Cs!xr%^i3_4Cre!tX%_i3`2G4pB013`i3a2G3!s2$a!#3bC3b2G1!sR$b!sR'!#@>;3c2G8!sR$c!}'D3d3G!#N3$3d!sSEe2G2!sR$e!}VD3f2Ih!sR$fi3g2In!s2$g!u_Eh2Ib!sR$h!sREi3G1!u3%i!sSEj2G5!sR$!#<HD3k3G2!wm%!#<GD3l3G1!t$%!#<FD3m3G1!xc%!#<ED3n3G2!w7%!#<DD3o3G1!u&%oi3p3G1!s`%p!v8Eq3G1!yG%q!t5Er3G16!sS$r!sSEs3G1!zu%s!sSEt2G9!sR$t!sREu2HF!sR$!#<WC!sF'1!zh<v2H!zh%vi3w2H!z<%wi3x2CI!s2$xi3y2R!s2%yi3z2HJ!s2$zi3{2HM!s2${i3|1!s1%|!tG$G!s+$Fi3}1c!s=$}i3~1s!s1$~o").
Qed.

  Lemma lenext_step_E : forall s c r R M,
    LMEM v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < ex -> ex <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x288))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xeb8))) M s6u_rom)
               /\ NJE c (pull1 c r) R1.
  Proof using C Hb0 Hex Hn0.
    intros s c r R M HM HJ RI CI Hb Hb8 Hh. open_njs HJ.
    open_ictx C. open_lmem HM. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    hide_disj17.
    arm_symexP (@nil (Z * expr)) ilXL 18%nat [true; true; true; false] (@nil (option expr)) xlpins
      [(45%nat, 16); (46%nat, 2 ^ 63); (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)] v r [ex; b0; h0; n0] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x288))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTXE" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb Hex; lia).
    nje_close HR1 Hfr c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0.
  Qed.

  Lemma lenext_dry : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> NJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < ex -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x288))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof using C Hb0 Hex Hn0.
    intros s c r R M HM HRC HJ RI CI Hb Hh. open_njs HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    hide_disj17.
    arm_symexP (@nil (Z * expr)) ilXL 14%nat [false] [RVal (EVar 49%nat); RVal (EVar 35%nat)] xlpins
      [(45%nat, 16); (46%nat, 2 ^ 63); (47%nat, 2 ^ 31); (48%nat, 2 ^ 31); (49%nat, 2 ^ 64)] v r [ex; b0; h0; n0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x288))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTXD" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as Q26. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (23%bv : reg) as Q24. symex_reg HR1 (26%bv : reg) as Q25.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr.
    all: first [ rewrite Q24; rewrite Hh; reflexivity
               | rewrite (Hfr (23%bv : reg) eq_refl); rewrite G24; rewrite Hh; reflexivity
               | rewrite Q18; f_equal; clear - Ib Hh; lia
               | rewrite Q25; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - In Hh; lia
               | rewrite Q26; apply zw_neg_mod
               | lazymatch goal with |- getr _ ?n = _ => let G := fresh in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption] end
               | match goal with |- ?G => idtac "DRY LEFT" G end ].
  Qed.
End LenextLoop.
End FXG.
End InflA_Lenext1.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflA_Match2.

Module InflA_Lenext2.
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvTab.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvKit OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6b OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflNeed6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Distext3.InflA_Distext2 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Distext3.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflDec6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Match2 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Distext3.InflA_Distext2 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Dist3 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Dist7 InflA_Lenext1.
Import ListNotations.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition lx_len (s : inflate_state) (r1 : iregs) : Z := is_length s + ir_hold r1 mod 2 ^ is_extra s.
Definition lx_s (s : inflate_state) (r1 : iregs) : inflate_state :=
  iset_mode (iset_was (iset_back (iset_length s (lx_len s r1)) (swrap32 (is_back s + is_extra s))) (lx_len s r1)) DIST.
Definition lx_r (s : inflate_state) (r1 : iregs) : iregs :=
  irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ is_extra s)) (ir_bits r1 - is_extra s).

Lemma arm_LENEXT_run : forall s c r c1 r1,
  0 < is_extra s <= 15 -> 0 <= is_length s -> is_length s + 2 ^ is_extra s <= 2 ^ 32 ->
  NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c1 r1) ->
  is_extra s <= ir_bits r1 < 64 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
  arm_LENEXT ivar_16 (mkW s c r) = arm_DIST ivar_16 (mkW (lx_s s r1) c1 (lx_r s r1)).
Proof using.
  intros s c r c1 r1 Hex Hlen Hle HN Hb Hh.
  assert (Hv : 0 <= ir_hold r1 mod 2 ^ is_extra s < 2 ^ is_extra s) by (apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia).
  unfold arm_LENEXT. mstep1 (@gs_eq inflate_state). replace (is_extra s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
  rewrite abind_run. rewrite abind_run, HN. mstep1 BITS_eq. mstep1 us_eq. mstep1 DROPBITS_eq. rewrite add_back_eq. cbv beta iota.
  rewrite abind_run. unfold aux. cbn [iv_aux ivar_16 bkv]. rewrite us_eq. cbv beta iota.
  mstep1 set_mode_eq. unfold lx_s, lx_r, lx_len. cbn [iv_aux ivar_16]. irnorm.
  rewrite (BITSv_land (ir_hold r1) (is_extra s)), Z.land_ones by lia.
  rewrite wrap32_id by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
  destruct s; reflexivity.
Qed.

Lemma arm_LENEXT_zero : forall s c r,
  is_extra s = 0 -> arm_LENEXT ivar_16 (mkW s c r) = arm_DIST ivar_16 (mkW (iset_mode (iset_was s (is_length s)) DIST) c r).
Proof using.
  intros s c r H0. unfold arm_LENEXT. mstep1 (@gs_eq inflate_state). rewrite H0. cbn [Z.eqb negb].
  mstep1 (@aret_eq unit). rewrite abind_run. unfold aux. cbn [iv_aux ivar_16]. rewrite us_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_LENEXT_leave : forall s c r w1,
  is_extra s <> 0 -> NEEDBITS (is_extra s) (mkW s c r) = ALeave w1 -> arm_LENEXT ivar_16 (mkW s c r) = ALeave w1.
Proof using.
  intros s c r w1 H0 HN. unfold arm_LENEXT. mstep1 (@gs_eq inflate_state). replace (is_extra s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
  rewrite abind_run. rewrite abind_run, HN. reflexivity.
Qed.

(* [comment removed for export] *)
Definition lenext_facts (v : icv) (s : inflate_state) (c : icall) : Prop :=
  3 <= is_length s /\ 0 <= is_extra s <= 15 /\ is_length s + Z.shiftl 1 (is_extra s) - 1 <= 258 /\ dist_facts v s c.

Lemma sinv_lenext : forall s, sinv s -> is_mode s = LENEXT ->
  3 <= is_length s /\ 0 <= is_extra s <= 15 /\ is_length s + Z.shiftl 1 (is_extra s) - 1 <= 258.
Proof using. intros s H Hm. destruct H as (_ & _ & _ & _ & _ & _ & Q & _). exact (Q Hm). Qed.

Lemma lenext_facts_of_pinv : forall v s c r,
  is_mode s = LENEXT -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> lenext_facts v s c.
Proof using.
  intros v s c r Hmode HP. open_pinv HP.
  pose proof (sr_sane s SR) as Hsane. pose proof (sinv_lenext s PS Hmode) as (Hlen & Hex & Hle). pose proof (sinv_wcur s PS) as [Hwh Hwn].
  pose proof (sr_back s SR) as Hback.
  pose proof WI as WI'. unfold WINV in WI'. cbn [w_s] in WI'. destruct WI' as (Hwl & _ & _ & Hws).
  pose proof (sr_winb s SR) as Hwb. rewrite Hwl in Hwb.
  pose proof (dist_tab s PS ltac:(rewrite Hmode; reflexivity)) as DT.
  pose proof (sr_dofs s SR) as Hofs.
  unfold lenext_facts, dist_facts. rewrite Z.shiftl_1_l in Hle.
  assert (Hlen' : 3 <= is_length s <= 258) by (pose proof (Z.pow_pos_nonneg 2 (is_extra s) ltac:(lia) ltac:(lia)); lia).
  rewrite Z.shiftl_1_l. repeat (split; [assumption|]). exact Hofs.
Qed.

(* [comment removed for export] *)
Lemma dist_facts_lx : forall v s c L bk W,
  dist_facts v s c -> 3 <= L <= 258 ->
  dist_facts v (iset_mode (iset_was (iset_back (iset_length s L) (swrap32 bk)) W) DIST) c.
Proof using.
  intros v s c L bk W HD HL. destruct HD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & DT & Hofs).
  unfold dist_facts. destruct s; cbn in *. pose proof (swrap32_range bk). repeat (split; [assumption || exact DT|]). exact Hofs.
Qed.
Lemma dist_facts_lz : forall v s c W,
  dist_facts v s c -> dist_facts v (iset_mode (iset_was s W) DIST) c.
Proof using.
  intros v s c W HD. destruct HD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & DT & Hofs).
  unfold dist_facts. destruct s; cbn in *. repeat (split; [assumption || exact DT|]). exact Hofs.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section LenextBody.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_lf HD :=
    destruct HD as (Hlen3 & Hex & Hle & HDD); pose proof HDD as HDD0;
    destruct HDD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & (ext & TD & Hext) & Hofs).

  (* [comment removed for export] *)
  Lemma lenext_body : forall s c r1 R M,
    is_mode s = LENEXT -> lenext_facts v s c -> RINV (cv_NI v) (cv_NO v) r1 -> is_extra s <> 0 -> is_extra s <= ir_bits r1 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> NJE v (is_extra s) c r1 R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xeb8))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (arm_DIST ivar_16 (mkW (lx_s s r1) c (lx_r s r1))) R' M' pc'.
  Proof using C.
    intros s c r1 R M Hmode HD RI Hex0 Hbx HM HRC HX HJ. open_lf HD.
    destruct HJ as (HF & G9 & G11 & G22 & G13 & G24 & G25). open_fixc HF.
    pose proof G2 as P2. pose proof G27 as P27. pose proof G8 as P8. pose proof G9 as P9. pose proof G22 as P22. pose proof G24 as P24. pose proof G25 as P25.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. pose proof RI as RI0. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_length_h _ _ _ _ Msc) as C92. pose proof (is6_back_h _ _ _ _ Msc) as C7148.
    assert (Hbk : 0 <= is_back s <= 64) by (destruct Xbk as [XL _]; exact (XL Hmode)).
    assert (Hbm : is_back s mod 2 ^ 32 = is_back s) by (apply Z.mod_small; lia).
    assert (P2e : 0 < 2 ^ is_extra s <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
    rewrite Z.shiftl_1_l in Hle.
    set (ex := is_extra s) in *.
    hide_disj17.
    arm_symexP (@nil (Z * expr)) ilS 24%nat [true] [RVal (EVar 46%nat); RVal (EAdd (EVar 33%nat) (ELit 7160)); RVal (EVar 47%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat));
       (11, EVar 45%nat); (25, EVar 40%nat); (13, EVar 41%nat); (23, EVar 36%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))]
      [(45%nat, 16); (46%nat, 512); (47%nat, 2 ^ 32)] v r1
      [ex; is_length s; is_back s mod 2 ^ 32] NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0xeb8))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTLB" G end.
    rewrite (mask_exec (ir_hold r1) ex Rhold64 ltac:(lia)) in Hms1.
    rewrite ?Hbm, ?(szwrap32_small (is_back s)) in Hms1 by (clear - Hbk; lia).
    rewrite <- (le4_swrap32 (is_back s + ex)) in Hms1.
    set (v1 := ir_hold r1 mod 2 ^ ex) in *.
    assert (Hv1 : 0 <= v1 < 2 ^ ex) by (subst v1; apply Z.mod_pos_bound; lia).
    set (L' := is_length s + v1) in *.
    rewrite (szwrap32_small L') in Hms1 by (subst L'; clear - Hlen Hv1 P2e; lia).
    set (M1 := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 L')) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (swrap32 (is_back s + ex)))) in *.
    set (M3 := wbytes M2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16202)) in *.
    set (M4 := wbytes M3 (zw (cv_S v + 7168)) (Z_to_le_bytes 4 L')) in *.
    set (s1 := iset_length s L'). set (s2 := iset_back s1 (swrap32 (is_back s + ex))). set (s3 := iset_mode s2 DIST). set (s4 := iset_was s3 L').
    assert (Es4 : lx_s s r1 = s4) by (subst s4 s3 s2 s1 L' v1 ex; unfold lx_s, lx_len; destruct s; reflexivity).
    assert (HM1 : LMEM v (mkW s1 c r1) M1).
    { apply (LMEM_store_scalar v C s c r1 _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_length_h M (cv_S v) _ s _ Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM2 : LMEM v (mkW s2 c r1) M2).
    { apply (LMEM_store_scalar v C s1 c r1 _ M1 7164 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_back_h M1 (cv_S v) _ s1 _ (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM3 : LMEM v (mkW s3 c r1) M3).
    { apply (LMEM_store_scalar v C s2 c r1 _ M2 8 _ HM2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h M2 (cv_S v) _ s2 DIST (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM4' : LMEM v (mkW s4 c r1) M4).
    { apply (LMEM_store_scalar v C s3 c r1 _ M3 7168 _ HM3); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_was_h M3 (cv_S v) _ s3 _ (lm_sc _ _ _ HM3)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    rewrite <- Es4 in HM4'.
    assert (HM4 : LMEM v (mkW (lx_s s r1) c (lx_r s r1)) M4) by (apply (LMEM_regs v (lx_s s r1) c r1 c (lx_r s r1) M4 HM4'); reflexivity).
    assert (HRC4 : RETC v (mkW (lx_s s r1) c (lx_r s r1)) M4).
    { subst M4 M3 M2 M1. apply (RETC_regs v (mkW s c r1)); [retc_tower C HRC | reflexivity]. }
    assert (HX4 : LX v (mkW (lx_s s r1) c (lx_r s r1))).
    { rewrite Es4. apply (LX_step0 v s c r1 s4 c (lx_r s r1) HX NH NB); subst s4 s3 s2 s1; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg |].
      cbn [is_mode is_back iset_was iset_mode iset_back iset_length]. rewrite swrap32_smallv by (clear - Hbk Hex; lia).
      unfold bk_ok. cbv [LENEXT DIST]. split; intros HE; clear - Hbk Hex HE; lia. }
    pose proof (hold_drop (ir_hold r1) (ir_bits r1) ex ltac:(lia) Rhold) as HD'.
    assert (RI4 : RINV (cv_NI v) (cv_NO v) (lx_r s r1)).
    { unfold lx_r, RINV in *. cbn. clear - RI HD' Hbx Hex Hex0. subst ex. lia. }
    symex_reg HR1 (25%bv : reg) as Q22. symex_reg HR1 (19%bv : reg) as Q18.
    assert (HF4 : LFIXc v R1) by (lfixc_close Hfr1 HR1).
    assert (HV4 : LVARS v (mkW (lx_s s r1) c (lx_r s r1)) R1).
    { unfold LVARS; cbn [w_r]. unfold lx_r. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
      regs_via Hfr1; first [rewrite Q22; rewrite zalu_srl_small by (clear - Rhold64 Hex; lia); reflexivity
                           | rewrite Q18; rewrite szwrap32_small by (clear - Rbits Hbx Hex; lia); reflexivity
                           | match goal with |- ?G => idtac "LV LEFT" G end]. }
    assert (HD4 : dist_facts v (lx_s s r1) c).
    { unfold lx_s. apply dist_facts_lx; [exact HDD0|]. unfold lx_len. subst ex v1. clear - Hlen3 Hle Hv1. lia. }
    destruct (dist_core v C (lx_s s r1) c (lx_r s r1) R1 M4 ltac:(rewrite Es4; reflexivity) HD4 RI4 HM4 HRC4 HX4 HF4 HV4)
      as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; subst M4 M3 M2 M1; by_run Hms1|].
    apply (arm_post_chain v (mkW s c r1) (mkW (lx_s s r1) c (lx_r s r1)) M M4); [rewrite Es4; subst s4 s3 s2 s1; split; [reflexivity | split; reflexivity] | | exact HPOST].
    cbn [w_r]. unfold lx_r. cbn [ir_put irset_bits irset_hold]. subst M4 M3 M2 M1.
    do 4 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
    apply MFRAME_refl.
  Qed.

  (* [comment removed for export] *)
  Lemma lenext_ztail : forall s c r R M,
    is_mode s = LENEXT -> lenext_facts v s c -> RINV (cv_NI v) (cv_NO v) r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIXc v R ->
    getr R 9 = zw (cv_P0 v + ir_put r) -> getr R 25 = zw (ir_hold r) -> getr R 19 = zw (ir_bits r) ->
    getr R 12 = zw (ir_have r) -> getr R 14 = zw (cv_I0 v + ir_next r) ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1df0))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_DIST ivar_16 (mkW (iset_mode (iset_was s (is_length s)) DIST) c r)) R' M' pc'.
  Proof using C.
    intros s c r R M Hmode HD RI HM HRC HX HF P9 P22 P18 P12 P14. open_lf HD. open_fixc HF.
    pose proof G2 as P2. pose proof G27 as P27. pose proof G8 as P8.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. pose proof RI as RI0. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_length_h _ _ _ _ Msc) as C92.
    hide_disj17.
    arm_symexP (@nil (Z * expr)) ilS 9%nat (@nil bool) [RVal (EAdd (EVar 33%nat) (ELit 7160)); RVal (EVar 45%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat));
       (25, EVar 40%nat); (19, EVar 41%nat); (12, EVar 36%nat); (14, EAdd (EVar 43%nat) (EVar 44%nat))]
      [(45%nat, 512)] v r [is_length s] NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x1df0))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTLZ" G end.
    set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16202)) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 7168)) (Z_to_le_bytes 4 (is_length s))) in *.
    set (s1 := iset_mode s DIST). set (s2 := iset_was s1 (is_length s)).
    assert (Es2 : iset_mode (iset_was s (is_length s)) DIST = s2) by (subst s2 s1; destruct s; reflexivity).
    rewrite Es2.
    assert (HM1 : LMEM v (mkW s1 c r) M1).
    { apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h M (cv_S v) _ s DIST Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM2 : LMEM v (mkW s2 c r) M2).
    { apply (LMEM_store_scalar v C s1 c r _ M1 7168 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_was_h M1 (cv_S v) _ s1 _ (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HRC2 : RETC v (mkW s2 c r) M2) by (subst M2 M1; retc_tower C HRC).
    assert (HX2 : LX v (mkW s2 c r)).
    { apply (LX_step0 v s c r s2 c r HX NH NB); subst s2 s1; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side]. }
    assert (HF2 : LFIXc v R1) by (lfixc_close Hfr1 HR1).
    symex_reg HR1 (23%bv : reg) as Q24. symex_reg HR1 (26%bv : reg) as Q25.
    assert (HV2 : LVARS v (mkW s2 c r) R1) by (unfold LVARS; cbn [w_r]; regs_via Hfr1; first [exact Q24 | exact Q25]).
    assert (HD2 : dist_facts v s2 c).
    { subst s2 s1. replace (iset_was (iset_mode s DIST) (is_length s)) with (iset_mode (iset_was s (is_length s)) DIST) by (destruct s; reflexivity).
      apply dist_facts_lz. exact HDD0. }
    destruct (dist_core v C s2 c r R1 M2 ltac:(subst s2 s1; destruct s; reflexivity) HD2 RI0 HM2 HRC2 HX2 HF2 HV2)
      as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms1|].
    apply (arm_post_chain v (mkW s c r) (mkW s2 c r) M M2); [subst s2 s1; split; [reflexivity | split; reflexivity] | | exact HPOST].
    cbn [w_r]. subst M2 M1.
    do 2 (apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
    apply MFRAME_refl.
  Qed.
End LenextBody.
End FXG.
End InflA_Lenext2.

(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase InflateInvTab.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflA_Distext3. Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Distext3.InflA_Distext2. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflA_Distext3.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflDec6 InflA_Dist3 InflA_Dist7. Import InflA_Lenext1. Import InflA_Lenext2.
Import ListNotations.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ilXLA : cfg := CFG [] [] arm_rets ((addr! (AddrU.f_inflate + 0x288)) :: (addr! (AddrU.f_inflate + 0xeb8)) :: arm_stops) [].

Section LenextCore.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_lf HD :=
    destruct HD as (Hlen3 & Hex & Hle & HDD); pose proof HDD as HDD0;
    destruct HDD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & (ext & TD & Hext) & Hofs).

  Definition nz_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209); (9, EAdd (EVar 37%nat) (EVar 38%nat));
     (25, EVar 40%nat); (19, EVar 41%nat); (11, EVar 45%nat); (12, EVar 36%nat); (14, EAdd (EVar 43%nat) (EVar 44%nat))].

  Lemma lenext_nz : forall s c r R M,
    is_mode s = LENEXT -> lenext_facts v s c -> RINV (cv_NI v) (cv_NO v) r -> is_extra s <> 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIXc v R ->
    getr R 9 = zw (cv_P0 v + ir_put r) -> getr R 25 = zw (ir_hold r) -> getr R 19 = zw (ir_bits r) ->
    getr R 11 = zw (is_extra s) -> getr R 12 = zw (ir_have r) -> getr R 14 = zw (cv_I0 v + ir_next r) ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x264))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) R' M' pc'.
  Proof using C.
    intros s c r R M Hmode HD RI E0 HM HRC HX HF P9 P22 P18 P11 P12 P14. pose proof HD as HD0. open_lf HD.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fixc HF. pose proof RI as RI0. open_rinv RI. pose proof CI as CI0'. open_cinv CI.
    pose proof G2 as P2. pose proof G27 as P27. pose proof G8 as P8.
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    rewrite Z.shiftl_1_l in Hle.
    assert (Hex1 : 1 <= is_extra s <= 15) by (clear - Hex E0; lia).
    assert (P2e : 0 < 2 ^ is_extra s) by (apply Z.pow_pos_nonneg; lia).
    assert (Hl32 : is_length s + 2 ^ is_extra s <= 2 ^ 32) by (clear - Hle Hlen3; lia).
    assert (Hh31 : 0 <= ir_have r < 2 ^ 31) by (clear - Rnh Rnx0 Rhv0 CI0; lia).
    destruct (Z_le_gt_dec (is_extra s) (ir_bits r)) as [GE|LT].
    + (* [comment removed for export] *)
      assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r)) by (unfold NEEDBITS; apply NEEDBITS_k_done; cbn; exact GE).
      rewrite (arm_LENEXT_run s c r c r ltac:(clear - Hex1; lia) ltac:(lia) Hl32 HN ltac:(clear - GE Rbits; lia) Rhold).
      hide_disj17.
      arm_symexP (@nil (Z * expr)) ilXLA 6%nat [true] (@nil (option expr)) nz_pins [(45%nat, 16)] v r [is_extra s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x264))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTNZ1" G end.
      assert (HJ : NJE v (is_extra s) c r R1).
      { symex_reg HR1 (13%bv : reg) as Q13. symex_reg HR1 (23%bv : reg) as Q24. symex_reg HR1 (26%bv : reg) as Q25.
        unfold NJE. split; [lfixc_close Hfr1 HR1|]. repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
                | exact Q13 | exact Q24 | exact Q25 ]. }
      destruct (lenext_body v C s c r R1 M Hmode HD0 RI0 E0 GE HM HRC HX HJ) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
    + (* [comment removed for export] *)
      hide_disj17.
      arm_symexP (@nil (Z * expr)) ilXLA 12%nat [false] (@nil (option expr)) nz_pins [(45%nat, 16)] v r [is_extra s] NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x264))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- ?G => idtac "LEFTNZ2" G end.
      assert (HJ : NJS v (ir_bits r) (ir_have r) (ir_next r) (is_extra s) c r R1).
      { symex_reg HR1 (16%bv : reg) as Q16. symex_reg HR1 (13%bv : reg) as Q13. symex_reg HR1 (15%bv : reg) as Q15. symex_reg HR1 (23%bv : reg) as Q24.
        symex_reg HR1 (5%bv : reg) as Q5. symex_reg HR1 (17%bv : reg) as Q17.
        unfold NJS, NK. split; [split; [lfixc_close Hfr1 HR1|]|]; repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
                | rewrite Q16; rewrite ?Z.mod_small by (clear - Hex1; lia); reflexivity
                | rewrite Q15; rewrite ?Z.mod_small by (clear - Rbits; lia); reflexivity
                | exact Q13 | exact Q24 | exact Q5 | exact Q17 | clear; lia | clear - Rbits; lia
                | match goal with |- ?G => idtac "NJS LEFT" G end ]. }
      pose proof (need_loop v (is_extra s) (addr! (AddrU.f_inflate + 0x288)) (addr! (AddrU.f_inflate + 0xeb8)) (NJS v (ir_bits r) (ir_have r) (ir_next r) (is_extra s)) (NJE v (is_extra s)) C ltac:(lia)
                    (lenext_step_H v C (ir_bits r) (ir_have r) (ir_next r) (is_extra s) Hex1 (proj1 Rbits) Rnx0)
                    (lenext_step_E v C (ir_bits r) (ir_have r) (ir_next r) (is_extra s) Hex1 (proj1 Rbits) Rnx0)
                    (lenext_dry v C (ir_bits r) (ir_have r) (ir_next r) (is_extra s) Hex1 (proj1 Rbits) Rnx0)
                    8%nat s c r R1 M HM HRC HJ RI0 CI0' ltac:(lia) ltac:(cbn; clear - LT Rbits Hex1; lia)) as NL.
      change (NEEDBITS_k 8 (is_extra s)) with (NEEDBITS (is_extra s)) in NL.
      destruct (NEEDBITS (is_extra s) (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct NL].
      * destruct NL as (r1 & R2 & -> & Hms2 & HJE & RI1 & S5 & Hb1 & HM1 & HRC1).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        pose proof RI1 as X. unfold RINV in X. destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rb1 & Rh1).
        rewrite (arm_LENEXT_run s c r c r1 ltac:(clear - Hex1; lia) ltac:(lia) Hl32 EN ltac:(clear - Hb1 Rb1; lia) Rh1).
        assert (HX1 : LX v (mkW s c r1)) by (apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]).
        destruct (lenext_body v C s c r1 R2 M Hmode HD0 RI1 E0 ltac:(clear - Hb1; lia) HM1 HRC1 HX1 HJE) as (R' & M' & pc' & Hms3 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [| eapply msteps_trans; [exact Hms2 | exact Hms3]]; by_run Hms1|].
        apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
      * destruct NL as (r1 & R2 & -> & Hms2 & HL1 & RI1 & S5 & Hz & Hb1 & HM1 & HRC1).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
        rewrite (arm_LENEXT_leave s c r _ E0 EN).
        exists R2, M, pc6_leave. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1|].
        cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
        split; [exact HM1|]. split; [| split; [apply same_blocks_refl | exact HL1]].
        apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.
End LenextCore.

(* [comment removed for export] *)
Theorem arm_LENEXT_sim : arm_stmt LENEXT.
Proof using.
  intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
  rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) LENEXT) with (arm_LENEXT ivar_16).
  pose proof (lenext_facts_of_pinv v s c r Hmode HP) as HD.
  destruct HE as (HM & HRC & HX & (HF & HV & G26)).
  pose proof HM as HM0. pose proof HX as HX0. pose proof HF as HF0. pose proof HV as HV0.
  arm_begin C HM HRC HX HF HV HP.
  pose proof (is6_extra_h _ _ _ _ Msc) as C100.
  pose proof HD as HD'. destruct HD' as (_ & Hex & _).
  change (arm6_pc LENEXT) with (addr! (AddrU.f_inflate + 0x250)).
  destruct (Z.eq_dec (is_extra s) 0) as [E0|E0].
  - rewrite (arm_LENEXT_zero s c r E0).
    hide_disj17.
    arm_symex ilS 6%nat [false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 16)] v r [is_extra s] NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x250))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    symex_reg HR1 (12%bv : reg) as G12. symex_reg HR1 (14%bv : reg) as G14.
    destruct (lenext_ztail v C s c r R1 M Hmode HD RI HM0 HRC HX0 ltac:(lfixc_close Hfr1 HR1)
                ltac:(rewrite (Hfr1 (9%bv : reg) eq_refl); exact G9) ltac:(rewrite (Hfr1 (25%bv : reg) eq_refl); exact G22)
                ltac:(rewrite (Hfr1 (19%bv : reg) eq_refl); exact G18) G12 G14) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
  - hide_disj17. arm_symex ilS 6%nat [true] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 16)] v r [is_extra s] NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x250))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    symex_reg HR1 (11%bv : reg) as G11'. symex_reg HR1 (12%bv : reg) as G12. symex_reg HR1 (14%bv : reg) as G14.
    destruct (lenext_nz v C s c r R1 M Hmode HD RI E0 HM0 HRC HX0 ltac:(lfixc_close Hfr1 HR1)
                ltac:(rewrite (Hfr1 (9%bv : reg) eq_refl); exact G9) ltac:(rewrite (Hfr1 (25%bv : reg) eq_refl); exact G22)
                ltac:(rewrite (Hfr1 (19%bv : reg) eq_refl); exact G18) G11' G12 G14) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
Qed.
End FXG.
