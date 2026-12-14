(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6 InflA_Match2 InflA_Match3 InflA_Match5.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*      step 3,      text-local (         ,               ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_Distext3 () := KReplay.lz_vm "#%FkI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t/t5icall!t#xregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!vuY4D17b3J6U8InflCtx64LMEM00K!wjs2iw01C=!tq^>InflA_Distext3!s5113FXG;!s3&Loop3XJSC!u;f:!u;&Inv4RINVC!w+h5cv_NI!srnO!ubsCINVC56Stdlib6ZArith6BinInt1Z2lt!sB<3addC!yTs7ir_bits!}l>Z!|z?1Z01!tcxhave!}Q25Logic3and00!{W~!{W34XFIX!tY82eq00C8!utVPropExec4getrK!#4SC!#5h,!tM-4True01C9!tOU2E1:SymEx2Expr2zw!|@mP0!x~t6ir_put!trmI0!zryol!}XynextI!}:?0!#3<<mul!sC=sub!#4:=!}792ex00I!{\V6CatSim6msteps00!x>]D6U6Segs6u8s6u_segs!}=amkstC!}=@7Z_to_bv!u'g7s6u_rom!{7`9InflNeed65pull1!|+msp!sri4cv_S!temZP!srmR0!sri6ic_ret!z;W5Hoare6ret_ok!z:A4BvWf!usjic!xNl8IMG6_TO!w^j9INF_FRAME!svi;INF_SCRATCH!#5X<pow!sC<6modulo!w@m!{%k4ic!|hlic!#;UY!sr9P!srnWB!~Pm!srpN!#;_8or0!utj8ic_flush!sujcv!suo7ic_TOT!ubj7cv!stn8ic_hooks!x]mfa!srn!#7ni6cv_opq!ssi9ic_nofastI!#K-<!#;xmo_Z!ssjoffimg!thoS!ssoI!ssoP!ssoW!~hmd_fZ!#Q:Y6SymAux3sep!t^pS!stpI!stpP!stp!x6pZ!vVpZ!vVpZO!stp!vVpS!u`pS!y8pS!u`pI!tjpI!tjpP!stnsp47!sti9ic_Sbelo!#_Ii6lm_rod!sseRod6:rod6_clear!tli5lm_sc!sr`3IS6;is6_scalarsK!#9QU3J6S8ISLayout7is_ptrs!#hwu9iset_hea!#a,t3w_!#FAmhd!|&jlm_lens!#>-ZMemRel5cellsK!#vw:3nat!#n2-!sE7!x:h6ZIface7arr_get!x2t7is!vL%!wBlwork!tux!t#[!tu58lm_codes!tvt8is!t$]!#6H8winC!#sk7not!#34v_wind!#8Yj5lm_in!w,vc_in!#p~Y!#5&Bc!x&mo!tpyr!xfvc_outbuf!xfmz!{kj4izs6!temf!#?-i7iframe6!#68loutc!#:T`4cell!y3t6ir!{0[!#6z8leftc!tut7ir!t$$!tvmmap_f!wXa6mapped!tbqZ!suqS!suqP!suqW!y?t5ir_in!#pa;=pow_lt_mono_r!#Cj;4list01I4!sm&9micromega:ZM!s1';!t&%!u+$!$<v=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!$6S:1!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!v^I3!{qB2K!{qM2!tAD5Psatz06!sOK!tLO1!|w@3!sD@2!|wF8!zrE!#PJ<!$Hb&2!skE7!tZF5!sJF3!#6af!#Q`-le!#Ijt:ic_next!#Jnv;ic_avail!t'{!u/$!#J+v<!u0+!t+w;ic_tota!v6x<!t'+!u1w8ic_adler!$/~<opp!uKxdata_type!}xE3!#6yH!$;@`;InflArmLib6:cells_bm!#eva!sz/4!stp:bmod_rang!v^F4!#6E+5Lists7ListDef6Forall02I!#xE\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!#bW;app!t0d6NoVals!y6mfamA!uneF0'K!x;j1!#B;A2K!$aD?5Instr;branch_!sx&!$QYc4e!#>W$!soj1!u:T5!tIk3!wnk!t`l>!#A<E7!$2x75False!~]\!$W%-ed!#fG78eq_ind_r!$OF_3rdn!#E&C1!$i\:?!s<26BvBase=bytes_le_to_Z!#XX`!sr&read_atC3!$J+$7tactics<f_equal_help!#=I;7add_0!#TC-!#8D81!#7S`9scs!#7Ti=!t`%_of_rev!#Ot73and!u$\!t8,7pins_ok!#Pf<prod00I!|aj!#QW=!t7$1!#NxJ5!sOK7!#>ND5!}]fvv!wRd8vb_goals!wS<3nat!$?Va!#Ak/h!#Ak'!szmw!sz,!vtd3vf!{Ie8f!vu&!|;erg!sp$!#DL`6region00K!smh!#4da7fla!$Y_$!z2;snd!t1a6sok!t0@fs!#61d8!wb&!xTe;symex!#_o$C<!{}^!$p\D3ilX!xta9sym!%%u%!#D{k<!$u+?3!t5k@!#EAF5aluop03!}%bsentry!#:e[!w35!#O?a3run!zge!uK$!t_%!|k<6length!#3'aregs_ok!~fc_reg!}We6reg_i!v^e7changed!soesr_pi!$8K\!so%5sr_i!#6ibinv!wnd4s_pc!sia9mem!#G2_!v2+_log!$x0=N00!$m9@;bv_unsigned!sPA5bv_eq!#q19x01!#NE76!#NE$!#Na;tra!y-c6s!$<s$!#6udzalu!sme6szwrap!#D`k8bmod!uX[3J6S7InflMem>zalu_sll_sma!$-PX!to8<pull_hold_!%3L=7le_ref!%#:<>pow_pos_nonneg!$#0Ae!$#0%!yR^Aux>!wr%32!v1%!#MJJ4!#MJ=3Pol01!%<\s!%AH%!$KQt6ir_ret!%=_~!%=_4E".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
(*      step 2 (         ,               ): hide the context disjunctions from a symbolic run's lia calls *)
Local Ltac hide_disj17 := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.

Module InflA_Distext1.
(* [comment removed for export] *)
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
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6b OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflNeed6.
Import ListNotations.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ilX : cfg := ilSx [(addr! (AddrU.f_inflate + 0x2098)); (addr! (AddrU.f_inflate + 0x20ec))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section DistextLoop.
  Variable v : icv.
  Hypothesis C : ictx v.
  (* [comment removed for export] *)
  Variables (b0 h0 n0 ex : Z).
  Hypothesis Hex : 1 <= ex <= 15.
  Hypothesis Hb0 : 0 <= b0.
  Hypothesis Hn0 : 0 <= n0.

  (* [comment removed for export] *)
  Definition XFIX (R : bvmap 5 word) : Prop :=
    getr R 2 = zw (cv_sp v - INF_FRAME) /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v)
    /\ getr R 1 = zw 16209 /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.
  Lemma LFIX_XFIX : forall R, LFIX v R -> XFIX R.
  Proof using. intros R HF. unfold LFIX in HF. destruct HF as (G2 & G27 & G13 & G8 & G11 & G1 & G3 & G4). unfold XFIX. repeat split; assumption. Qed.

  (* [comment removed for export] *)
  Definition XK (r : iregs) (R : bvmap 5 word) : Prop :=
    XFIX R /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 14 = zw ex /\ getr R 19 = zw b0 /\ getr R 12 = zw h0 /\ getr R 26 = zw (cv_I0 v + n0).
  (* [comment removed for export] *)
  Definition XJS (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    XK r R /\ getr R 16 = zw ex /\ getr R 25 = zw (ir_hold r) /\ getr R 15 = zw (ir_bits r) /\ getr R 11 = zw (ir_bits r) /\ getr R 23 = zw (ir_have r)
    /\ getr R 5 = zw (cv_I0 v + ir_next r) /\ getr R 17 = zw (cv_I0 v + ir_next r)
    /\ b0 + 8 * (h0 - ir_have r) = ir_bits r /\ n0 + (h0 - ir_have r) = ir_next r /\ 0 <= h0 - ir_have r.
  (* [comment removed for export] *)
  Definition XJE (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    XK r R /\ getr R 25 = zw (ir_hold r) /\ getr R 11 = zw (ir_bits r) /\ getr R 23 = zw (ir_have r) /\ getr R 13 = zw (cv_I0 v + ir_next r).

  Ltac open_xfix HF :=
    let X := fresh in pose proof HF as X; unfold XFIX, INF_FRAME in X; destruct X as (G2 & G27 & G8 & G1 & G3 & G4).
  Ltac open_xjs HJ :=
    let X := fresh in pose proof HJ as X; unfold XJS, XK in X;
    destruct X as ((HF & G9 & G14 & G18 & G12 & G25) & G16 & G22 & G15 & G11 & G24 & G5 & G17 & Ib & In & Ih); open_xfix HF.

  Definition xpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (15, EVar 41%nat); (11, EVar 41%nat); (23, EVar 36%nat); (5, EAdd (EVar 43%nat) (EVar 44%nat)); (17, EAdd (EVar 43%nat) (EVar 44%nat));
     (14, EVar 45%nat); (16, EVar 45%nat); (19, EVar 46%nat); (12, EVar 47%nat); (26, EAdd (EVar 43%nat) (EVar 48%nat))].

  Ltac xfix_close Hfr HR :=
    unfold XFIX, INF_FRAME;
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      first [ rewrite (Hfr n eq_refl); assumption
            | let G := fresh "G" in symex_reg HR n as G; rewrite G; first [ reflexivity | assumption | apply zw_neg_mod | f_equal; lia ]
            | match goal with |- ?G => idtac "XFIX LEFT" G end ]
    end.

  Ltac xje_close HR Hfr c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 :=
    let Q22 := fresh in let Q15 := fresh in let Q11 := fresh in let Q24 := fresh in let Q5 := fresh in let Q17 := fresh in let Q13 := fresh in
    symex_reg HR (25%bv : reg) as Q22; symex_reg HR (15%bv : reg) as Q15; symex_reg HR (11%bv : reg) as Q11; symex_reg HR (23%bv : reg) as Q24;
    symex_reg HR (5%bv : reg) as Q5; symex_reg HR (17%bv : reg) as Q17; symex_reg HR (13%bv : reg) as Q13;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold XJS, XJE, XK, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ assumption
          | lazymatch goal with |- XFIX _ => xfix_close Hfr HR end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite Q22; f_equal; lia
          | rewrite Q15; f_equal; lia
          | rewrite Q11; f_equal; lia
          | rewrite Q24; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia); f_equal; lia
          | rewrite Q5; f_equal; lia
          | rewrite Q17; f_equal; lia
          | rewrite Q13; f_equal; lia
          | lia
          | match goal with |- ?G => idtac "XJ LEFT" G end ].

  Lemma distext_step_H : forall s c r R M,
    LMEM v (mkW s c r) M -> XJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < ex -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2098))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2098))) M s6u_rom)
               /\ XJS c (pull1 c r) R1.
  Proof using C Hb0 Hex Hn0.
    ltac2:(KReplay.run1z (kr_t_InflA_Distext3 ()) [] "#1r/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&8!sd%@O1pB1!tv%8Ap,1vg009NS1Af4f3f2O3f0O3g00:dS1B!s:'g00<SS1Cg00=gS1Dp,1vO1g00?3S1E!s4%f4!sN$@?S1FQ!sI'Q!sD+6!sD$ASS1Gg00AoS1Hg00BLS1If6!sr$CeS1J!tw$S1KO2p,2exO2Q!sV$DCS1Lg00DaS1Mf7O1O2f4Q1Bf9f8f7!t%$F:S1NQ1Ng00FUS1Of8O1!s5%HES1P!v1%H_S1Qf8g00IaS1RQ15Q1JQ11Q!vu%SO1S1Tg00JDS1UO3S1VO2g00J`S1WQ!u$$KeS1X!uv+M1S1Yf9O1O2O1O3Q1NQ!t9$Q1Qf8Q!t/,2!t2$1!x3+ZO1S1[O1S1\Q!t7%]O2Q1W!uk%!sp?1Q1S!sj%^!s`&_!s`'b0!tRC2!tR/`O1S1aO1S1b!sp&c!sp'h!sp&!uA=!sc$dO1S1eO1S1f!sh&g!sh$!vH%NIS1h!vH%p,2n0O2O1S1iO3O2!s$'!tz<!{A$j!s{&k!v9M!uE$lO1S1m!sc&n!sc$g00OUS1o!wq$!sjB!wb$pO1S1q!sj&r!uL&I!se%S1s!shA!~,$tO1S1u!sh&vO2Q!s\C!sW$wO1S1x!s\&y!tF&M!u,D!t@$z!s]&{!wK'Q!wF'g00PnS1|!zh'S1}!tZA!};$~O1S20!s{%21O2Q!s\,g00RGS22Q1H!z7$g00ReS23Q1Kg00SBS24!y]$!u2'2S25!x_%!vb%!tK'!sh'n0Q25O2Q!tq&3g00S_S26Q1L!s?$!s$5g00T;S27Q1>!s%$Ng00TUS28g00UYS29g00VfS2:p,2fxf:g00WhQ1<!{q11!s/-1!s;1!s%%SO1S2;!xd$2<!wK$!s$6S2=O2S2>f9g00XNS2?O5Q!tH'0Q2>f9Q2?O5O3Q1Bf<g00YZS2@f<f;O2f0O3O2i202R1pB0120O2f0!v>$Of:O1!wm0:Q1V!xL,!#46%Q1Yf;!#417:Q!#3^?:Q!#3C?:Q!~p=:Q!~J%!~,5Of;!u'2;!u';<!u'8;!u'A;!u'A;!u'>;!u'5!sb0<Q!#3r?<Q!#3T%Q1of=!}H6<Q!#31,!sG$S2A!sJ5vO2Q!s>7!~M,!t':!~75Q1|!sS$2O1S2B!sX4!}l$!s>-!}g,Q!}b$Q!}]-!sm$S2C!v4%!u6%!}]7CO2!tD'3Q!}X&C!}V5O2Q!}S-Q28Q29!{z+>Q2>f=Q!|65=!|6-@Q2@f@f?!|1'!|''!#@N$f0Q1Of=!z%2>!z%;?!z%8>!z%A>!z%A>!z%>>!z%B?!tw;@!tw8?!twA?!twA?!tw>?!tw3!s`0@!{xA@!{x/A!zs6@!{x/!sG$S2D!sJ5!{x$!s>6!{x,!t':!{x9A!{x'E!sX4!{x%EO!{xG!sm$S2F!{x'A!{x:FO2!tD'!{x+F!{xRBQ2>fA!{x6A!{x-DQ2@fDfC!{x=!u_'A!yu;B!yu8B!yuAB!yuAB!yu>B!yu@C!tFAC!tFAC!tF>C!tF1!s^0D!{;AD!{;/E!z66D!{;/!sG$S2G!sJ5!{;$!s>6!{;,!t':!{;9E!{;'H!sX4!{;%H!{;H!sm$S2I!{;'E!{;:IO2!tD'!{;+I!{;RFQ2>fE!{;6E!{;-HQ2@fHfG!{;EE!yDAF!yDAF!yD>F!yD>G!s}AG!s}>G!s}/!s\0H!zAAH!zA$S2J!zD&I!y?6H!zD/!sG$S2K!sJ5!zD$!s>6!zD,!t':!zD9I!zD'L!sX4!zD%L!zDH!sm$S2M!zD'I!zD:M!zD%I!zD/M!zDRJQ2>fI!zD6I!zD-LQ2@fLfK!zDEI!x~AJ!x~$S2N!y%/S2O!sH0gO2S2P!y/$S2QO2S2R!sk0K!yk>K!yk,!sZ0L!yiAL!#5+-M!xa6L!yf/!sG$S2S!sJ5!yf$!s>6!yf,!t':!yf9M!yf'T!sX4!yf%T!yfH!sm$S2U!yf'M!yf:U!yf%M!yf/U!yfRNQ2>fM!yf6M!yf-PQ2@fPfO!yfEM!xZ>N!xZ:O!xZAO!xZ/P!wU6O!xZ/!sG$S2V!sJ5!xZ$!s>6!xZ,!t':!xZ9P!xZ'W!sX4!xZ%W!xZH!sm$S2X!xZ'P!xZ:X!xZ%P!xZ/X!xZ8!tZ/P!vyAP!vy/Q!ut6P!vy/!sG$S2Y!sJ5!vy$!s>6!vy,!t':!vy9Q!vy'Z!sX4!vy%Z!vyH!sm$S2[!vy'Q!vy:[!vy%Q!vy/[O!|SORQ2>fQ!|S6Q!|S-TQ2@fTfS!|S3!|M/R!wvAS!wv/T!vq6S!wv/!sG$S2\!sJ5!wv$!s>6!wv,!t':!wv9T!wv']!sX4!wv%]!wvH!sm$S2^!wv'T!wv:^!wv%T!wv/^O!{oAT!vX/U!uS6T!vX/!sG$S2_!sJ5!vX$!s>6!vX,!t':!vX9U!vX'`!sX4!vX%`!vXH!sm$S2a!vX'U!vX:a!vX%U!vX/aO!{NMVQ2>fU!{N6U!{N-XQ2@fXfW!{N?V!wU/W!vP6W!wU/X!wU%b!sJ5!wU$!s>6!wU,X!t'9!wU9X!wU'c!sX4!wU%c!wUH!sm$S2d!wU'X!wU:d!wU%X!wU/d!{,@X!v5/Y!v5%e!tz2X!v5&!s>6!v5,Y!v56X!v5;Y!v5'f!sX4!v5%f!v5H!sm$S2g!v5'Y!v5:g!v5%Y!v5/g!zbLZQ2>fY!zb6Y!zb-\Q2@f\f[!zb?Z!w2/[!vN6[!w/%!sG%\!sG9!w8,!sG:!w89\!w8'h!sX4!w8%h!w8H!sm$S2i!w8'\!w8:i!w8%\!w8/i!zE>\!up/]!uO6\!up/!sG:!up9]!up'j!sX4!up%j!upH!sm$S2k!up']!up:k!up%]!up/k!z$J^Q2>f]!z$6]!z$-`Q2@f`f_!z$?^!vm/_!vL6_!vm/`!sG9!vm9`!vm'l!sX4!vm%l!vmH!sm$S2m!vm'`!vm:m!vm%`!vm/m!y]<`!uM/a!uM6`!uM;a!uM'n!sX4!uM%n!uMH!sm$S2o!uM'a!uM:o!uM%a!uM/o!y:HbQ2>fa!y:6a!y:-dQ2@fdfc!y:?b!vJ/c!vJ6c!vJ;d!vJ'p!sX4!vJ%p!vJH!sm$S2q!vJ'd!vJ:q!vJ%d!vJ/q!xo:d!u&;e!u&'r!u&2d!u&&r!u&H!sm$S2s!u&'e!u&:s!u&%e!u&/s!xLFfQ2>fe!xL6e!xL-hQ2@fhfg!xL?f!v#;gO!#iX6g!u|%!sU5h!sU2!v;?!sR$S2t!v;'h!v;:t!v;%h!v;/t!x=8h!te;i!teN!sR$S2u!te'i!te:u!te%i!te/u!wxDjQ2>fi!wx6i!wx-lQ2@flfk!wx?j!ub;k!ubNl!ub%v!ub'l!ub:v!ub%l!ub/v!wG0!t4?m!t4%w!t4'm!t4:w!t4%m!t4/w!vnBnQ2>fm!vn6m!vn-pQ2@fpfo!vn9!u1?o!vk$!u-&o!u-:!sU,p!u`%x!u?%p!u?/x!vK6!sc1q!sc%y!sc%q!sc/y!uz@rQ2>fq!uz6q!uz-tQ2@ftfs!uzA!t`1s!ut%Q1|!s1$!t]+!sH,t!sH%ffQ1OftO!#~}0u!$:F0!$;/$2!$5n%2!#3v%24g00ZgS2|!{%'!$2p'!$2G%}O1S2~O2S30O1S3!#4:2!t4+K!t#%3!u$$Wg00\3S33!s|%O1S34!s_;JQ2;O1S35!sg&6!sg']>S37!sg,8!sg=13O1!sd&9!}L&J!$4i01!s+11Q1pO1S3:O1S3!u_$!s$1S3<O1S3=!tA>!$>z&!tF&>O2Q1Qg00^JS3?!vk&3>O2S3@O3!si97O1S3A!sg&B!sg$Q!sb,BO2S3CO!$&Q+!zA=wQ2>fv!zA6v!zA-yQ2@fyfx!#5,>wQ!y/$!xT4xQ!xF$!x34xQ!wu$!wb4xQ!wO$!v_4x!v1$Q!v11x!ub$Q!ub0!s[/y!tK:y!tK:y!tK:y!tK7y!tK3!w,>{Q2>fz!w,6z!w,-}Q2@f}f|!w,?{!uH:|!uH:|!uH:|!uH7|!uH4!sY/}!t1:}!t1:}!t17}!t11!vQ=p+01@Q2>f~!vT6~!vT,p+01BQ2@!s-$p+01A!v]>!s{%!u=8!sa$!u@9!sA&!uC4!s>&!uF0!s]2B!sx=B!sx:B!sx/!v>ADQ2>p+01C!vA5!s=,!vD+F!vD&Fp+01E!vDBD!u/=E!u/:E!u/0!s[2F!s[:F!s[,!ubAH!uK&G!ub9G!ub1J!ub&Jp+01I!ubBH!tj:I!tj,g00_Vp,1vp,1CO2g00`c!#6r/!#9G2g00adS3D!s<-O2d!y;$1g00bG!ss,!ue$6Q1H!$OV$cSg00dbS3E!t6$f2S3FO2Q!#<U&!vy&G!s7+g00gDS3GQ2zQ1JQ3;O1S3HO2S3IO2Q1PQ22g00gaS3J!sZ+Q1jO2Q1LO3S3KO2S3L!t:$hA!td11GQ1LQ!#<8'2S3M!s='H!s=+!#>6,2Q1[O1S3N!#;O$OO1S3PO2Q!tX,Q3J!s_-K!tS+QO2S3R!tS$iM!tS83!tS,S!tS-3!tS7!#=U&3O!tW%T!#=5-UO2S3V!tb33!v75WO2S3X!tb$jX!tb7!#I3&O2S3Y!tb,!#IJ+D!wy+3IO2S3Z!xY&3A!sB-S3[!s_$!$[1&!x8,:!sE%\O2S3]O2S3^O2S3_!t`$kd!t`8X!s|,`!t`-!$:X'E!t`2a!z;'L!sB-S3b!s_$!s7&Q!tP%cO2O2S3d!tM$m0p!z~4Lg00n<S3e!t2+!wm,!s:&g00oHS3f!tT0g010T!#36%22Q!sD'!wL&g!s='e!s=-!t&&!y3+!sw,26!sg,!vh&x!#:j,!sU%!tp-!xo+!t,+!xo'!#?7&!to%n!uf812=S3!xt-i!tN$!xn+J!$[#$3jO2S3k!so$3L!so94ZS3l!te,GQ!s4'!x~,1!~8$mO2S3n!te&5h!st1!sw-77S3o!sw0!s4&Q!sd%!sU28CS3p!sU0p!sU4!sR'9OS3q!sR0q!sR0!tk&:\!tk,g01;lS3rg01<H!s=0=US3s!~r,3P!s<$>b!uO-3s!}V,3U!sF$?o!uo/!{b%!|`-tQ3s!}>7!$f2&1A<!sf5!{f-u!sf$!|D5!sf+BI!tn2!yU'!zI,g01C!#9%/1DdS3vQ24!s%$!#70&3EO2S3wQ3FO2S3x!|<$E!s4&y!v604g01Ef!tF/vQ3xQ3y!v<04g01G4!sL/t!sO,!v154!uI+HB!s[/u!s[-!u~4!s[,IP!t^8!v+44g01J^!sR2!uR,!u84Kl!sR=!u;6g01M:!sX>!u85g01NH!t^>!u88O!x>-!vv'!u/,!v|@P!#7V-!v|&!sa/!w&>R2!tv2!s^-!tv9S@!sX1!tg4!v0:TNp!uV3!sa5!tA6!ty+U!~Q-!u\&!t84!sg@Vj!sg-26!|5-!#5\'1Q1wO1O1!#3l%X8!sX13VQ3x!s@$Y!xN$Q1Ap+01np+01mp+01lO3p+01jp+01i!um$ZU!s7$O1g01[f!s[-o!s`,O3S3zp+01k!sR%4g01]2!s7$!wW+g01^?!y]-!#9]'g01_Jg01`eS3{Q3z!sQ$b:!sE'!ss$cF!tG,20!tL,O3S3|!u-$!t;$!sR$dTS3}Q29!s=$!#A=B4O1S3~O1S40!#A='2Q2zg01eXS41Q41g01f7S42O1O1S43!sl1!#B$$~!#Ay+!u4$fVS44Q22g01giS45Q3{Q3|!w^&7g01iB!uF-1!uK,O3S46p!wS,4Q!uA+m!uACl!tS/!u;$Q!t|/!$h$&Q!th'jPQ3{Q46!te-ki!te-2!tj,O3S47!x]-!te-n!teC1Q!vy-!tj'3AQ!vz$Q43O1S48O1S49!sd-1!s/1tO1S4:!sl1!u>+m8S4;!uA$7!uA-nR!uA-3!uF,!{F%!yT&4g01o_S4<Q3gO1S4=!uN+20!#A',!#K~%41Q42!}P-!tP'208Q3{!t9&4!t>,O3S4>!ta'!}{'21S!tg$4>!xd-4!tF/1h!tF:!#3k'!tF'2_S4?g0249S4@Q!t:,g025N!uu-5!tg,O3S4!z3-!tH/!#5N-!tH3Yg026[S4BQ4A!wC/280S4CQ4@!s>&!tL&9K!tL-6!tQ,O3S4Dp!wR,4g02:Wp,1v!s;$!sn$DO1O3g02;b!sj-7!so,!x/$!w$'4g02<n!sg'3O2g02><!s_-8!sd,O3S4Ep!v$,4g02?JS4F!uv&4!{0$w!zD,!z0+2!zk'!s%%9O1S4GO1S4HO1S4IO1S4Jg02@MS4KQ4BQ4!$Yj$5g02Ae!t[-9!t`,O3S4Lp!v7,4Q!tV+5!tV&3PO2Q!t#$C4S4M!t#$L!t#+DM!t#-:!t+,!v=%!vI&4g02E\S4N!s:$!#?f$!v{$Fa!sd-;!si,!sd%!vN&4Q!s_%7!#BG/3g02H0!se-<!sj,!se%!uX&!se'8!#@N/3g02I?!se-=!sj,!se%!u>&!se'9!#<}53g02J!{H/>!sp,!sk%!uE&4Q4=!sn&;!#<I53!}L%!tt%1C!%,$4!s}$!#['$!#On%|!t=$O1!#Ik,Q1M!s;0!#n7&!sS,!sH1!#A6&!s}/Y!s}64!s};!sS'!sH1E!s}/!#X$%2K]S4O!tT+!tH0!t6%!si+Q4K!ss,26!s5,!#IX,!tl+24!sF-!tT0!u?1!uW,I!s>-G!s5,Q3m!#MW/Q1o!sO1!s5'!#@r&!sn,!s$9!#^f?2?!#^O$2>!#^f7!s=&!#^f&2A!#^f$2!yy$@!#^f5!y&/@!y&7A!y&:A!y&+A!y&BA!y&7A!y&:A!wT+A!y&;Q!x}%A!x}@A!x}+A!x}1A!x}B!tO4!u:1!x}2A!x}1A!x}<A!x}1A!x}2A!x}>!wW2B!wW:B!wW+B!wWBB!wW7B!wW:B!v-+B!wWBB!wW@B!wW+B!wW1B!wWB!tO4!u:1!wW2B!wW1B!wW<B!wW1B!wW2B!wW;!}TAC!}=&B!}T9B!}T1E!}T&Ep+02D!}T=!ut$D!xf:E!xf+E!xfBE!xf7E!xf:E!w=+E!xfBE!xf@E!xf+E!xf1E!xfB!tO4!u:1!xf2E!xf1E!xf<E!xf1E!xf2E!xf<!w@5F!w@+F!w@BF!w@7F!w@:F!uo+F!w@BF!w@@F!w@+F!w@1F!w@B!tO4!u:1!w@2F!w@1F!w@<F!w@1F!w@2F!w@9!|~AG!|g&F!|~9F!|~1I!|~&!t>$H!$0?=!xO&H!xO+H!xOBI!xO7I!xO:I!v~+I!xOBI!xO@I!xO+I!xO1I!xOB!tO4!u:1!xO2I!xO1I!xO<I!xO1I!xO2I!xO:!vi2J!vi7J!vi:J!u@+J!viBJ!vi@J!vi+J!vi1J!viB!tO4!u:1!vi2J!vi1J!vi<J!vi1J!vi2J!vi7!|8AK!{y&J!|89J!|81M!|8&!uP$L!#:8<!ud$L!wx7M!wx:M!vO+M!wxBM!wx@M!wx+M!wx1M!wxB!tO4Y!t}1!wx1M!wx1M!wx<M!wx1M!wx2M!wx8!vR2N!vR:N!u%+N!vRBN!vR@N!vR+N!vR1N!vRB!tO4Y!t}1!vR1N!vR1N!vR<N!vR1N!vR2N!vR5!{JAO!{3&N!{J9N!{J1Q!{J&Qp+02P!{J<!un%P!wa:Q!v8+Q!waBQ!wa@Q!wa+Q!wa1Q!waB!tO4Y!s2-!wa4Q!wa1Q!wa<Q!wa1Q!wa2Q!wa6!v;5R!tj+R!v;BR!v;@R!v;+R!v;1R!v;B!tO4Y!s2-!v;4R!v;1R!v;<R!v;1R!v;2R!v;3!ztAS!z]&R!zt9R!zt1U!zt&Up+02T!#@R?!uc$T!uy+T!wJBU!wJ@U!wJ+U!wJ1U!wJBU!tO+U!wJ-U!wJ:U!wJ1U!wJ<U!wJ1U!wJ2U!wJ4!ud2V!ud@V!ud+V!ud1V!udBV!ud+V!ud-V!ud:V!ud1V!ud<V!ud1V!ud2V!ud1!z-AW!yo&V!z-9V!z-1Y!z-&!u>$X!z-<!vs%X!vs@Y!vs+Y!vs1Y!vsBY!vs+Y!vs-Y!vs:Y!vs1Y!vs<Y!vs1Y!vs2Y!vs2!uD2Z!uD+Z!uD1Z!uDBZ!uD+Z!uD-Z!uD:Z!uD1Z!uD<Z!uD1Z!uD2Z!uD/!y7A[!xx&Z!y79Z!y71]!y7&]p+02\!y77!vS-\!vS+\!vS1\!vSB]!vS+]!vS-]!vS:]!vS1]!vS<]!vS1]!vS2]!vS0!ta2^!ta+^!ta-^!ta:^!ta1^!ta<^!ta1^!ta2^!ta,!x4A_!wu&^!x49^!x41a!x4&ap+02`!#AC8!up+`!up+`!up-`!up:a!up1a!up<a!up1a!up2a!up-!t45b!t41b!t4<b!t41b!t42b!t4'!v|Ac!ve&b!v|9b!v|1e!v|&ep+02d!|2<!uC+d!uC1d!uC<e!uC1e!uC2e!uC'g02M4!s>,f!sw$Q1UQ3rg02M[S4Pg02N;S4QO1g02NgS4RQ!s3&OGS4SQ22!s3%eS4T!s3'PCS4Ug02PgS4V!s;'QRS4Wg02R1S4XQ4Xg02RQS4Yg02S1S4Z!#r5$S\S4[Q22!#}@&O2S4\g02T?S4]Q!sA%2zO2S4^O4g02TfS4_O7g02UFQ!t;&Q4YO2S4`g02Uhf0f2g02VZS4ag02W4S4bg02WTS4cO2S4dQ1PQ!s9$X4f0f2O2Q4cO3dg02X`!tW$Lf1O3O4S4ei214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!wG$!$#W%2zO2f0i247__arith!sI$4i257liafas!sZ%5!wC%Q4P!w+$Q!w4&Q!w/&Q!w&&Q4U!uc,WQ!vn$Q4YQ!vd$!vD&1LO2S4fg02Y?S4g!s<&3mO2S4hO4Q4_O7Q4`Q4e!uE%!u9%!u0&!yc%3mO2f0!tx%!tm%O5!z=,!yD%!y~%!yt/g!z;$3n!$A-&p-0!w|$2!xP%YfS4iQ4Qg02ZFS4jg02[2S4k!sD%[[S4l!u;$9O2S4mQ!s?$Q!s:&3O2S4n!s4'2O2S4oO3S4pO3g02\DS4qO2S4!v^+O3Q!zn,]0S4s!t4%]NS4tQ22f!si$uf1Q!s5%!t-$vO4S4wQ!{5,]lS4x!w69!s=:!wd>g02^PS4y!wi$2!{J+zQ4]Q!w^+S4{g02_3S4|Q4X!x^D!ss%1!ss+}Q4]g02_US4~!sG$^Q1<O3S50!t-&O8Q!t$+!u98g02`8S51!uUTQ4fQ4g!ta'3O2S52!uK'53!saA52!u{$}!ts'7!tsBQ!tn9g02`\S54!sB7f5O6S55Q4{!t+-!u]:!t}I!vr+S56O7O8O8O8!|e;i264__x!%y_$6i274__x!#8>$7i284__x3!s4$8i294__p!sP%9!|P/Q1Gf!}-%S57Q1Gf3!|y$S58!||%!#8Y'f1O2S59!sV$f!$bD&f5!sY&!#9,0!{_$5:Q58!}k+!s+1126!s+$7!s+$8!s+$9!#`~+!~V$h!~V%!~h-!s8%!s2+!#:+%hO1f1f2f3O7!#5[&:1H!s1$:!#:g2f!#:g0fO!$P;&p+02aQ!&4Z6!t1%!#Q}+g02a@S5;!z[$?p+02i!s{%D!#RP4!sL&C!sL-!#Rv/!ti$g02bSS5<!sK-!s@,coS5=!s@0!#T#'!sX+Q!sH0D!t/7eLS5>!t/8fiS5?!t/:!sX'Q!sH0!u81!xc-0O2S5@Q1Gf0!tU,2O2S5A!wN,44!vW,kO1f1O3S5B!w[%5BQ2~!wT$!y>$i2;1i!y1$;!t9,!t/+!#I<,S5C!t/4C!t/0D!t/&D!t/0!t&,!v/-hGS5E!ue-GQ!s5+!$WZ72idS5F!sW1F!sW@kBS5G!sW1G!sW526g02l\Q3\O1S5Hg02m9S5I!s^1!s5'Q3\O2!s$=!#E;@i!#D|%h!#E;8h!#E;0k!#E;%kp+02j!#TX;!|//k!|/Hl!|/;!{P&l!zy0!{[&l!{}:l!{}+l!{};!{F&!s}3?!s}:!sS'!sH1!{s3!{Q;n!zH'J!x$&J!zH:22Q!{4;!sj+K!sj&K!{4B!zx&l!{/1l!zV8!zs&l!{&1!sR;G!sR1G!sR526Q5H!z_&l!zn1l!znE!y78m!y7Bm!y77m!y7:m!y7+m!y7Bm!y77m!y7:m!y7+m!y7Qo!xK'L!vI&L!y7U!sj+M!sj&M!y7Im!y71m!y7?m!y71m!y7?m!y71m!y7<m!y71m!y7B!#4}@m!#4f%l!#4}8l!#4}0o!#4}%op!|p$!#4}A!w,'!zF?30!zF6!s;,!zF130!zF'!sH'!zF;!s}4?!s}:!sS'!sH1!zFJ32!yZ'N!wX&N!zFT!sj,O!sj&O!zFH!ty'G!s5,!zF<!sR-F!sR?G!sR1G!sR5!zF-!sO-!s5'!zFA!xg21!xg71!xg:1!xg+1!xgB1!xg71!xg:1!xg+1!xgQ3!w{'P!uy&P!xgU!sj+Q!sj&Q!xgI1!xg11!xg?1!xg11!xg?1!xg11!xg<1!xg11!xg@!#4,?31!#3n$30!#4,7!s=&!#4,&33!#4,$33p!|F$!#~\:!yI%3!yv74!yv:4!yv+4!yvB4!yv74!yv:4!yv+4!yvQ6!y2'R!w0&R!yvU!sj+S!sj&S!yvI4!yv14!yv?4!yv14!yv?4!yv14!yv<4!yv14!yvA!xP25!xP:5!xP+5!xPB5!xP75!xP:5!xP+5!xPQ7!wd'T!ub&T!xPU!sj+U!sj&U!xPI5!xP15!xP?5!xP15!xP?5!xP15!xP<5!xP15!xP>!#3F@5!#3/%4!#3F84!#3F07!#3F%7p!|,$!#3F;=!v{&!y_88!y_+8!y_B8!y_78!y_:8!y_+8!y_Q:!xs'V!vq&V!y_U!sj+W!sj&W!y_I8!y_18!y_?8!y_18!y_?8!y_18!y_<8!y_18!y_?!x959!x9+9!x9B9!x979!x9:9!x9+9!x9Q;!wM'X!uK&X!x9U!sj+Y!sj&Y!x9I9!x919!x9?9!x919!x9?9!x919!x9<9!x919!x9<!~pA9!~Y&8!~p98!~p1;!~p&;p!{l$!$6x=!yH%;!yH+;!yHB<!yH7<!yH:<!yH+<!yHQ>!x\'Z!vZ&Z!yHU!sj+[!sj&[!yHI<!yH1<!yH?<!yH1<!yH?<!yH1<!yH<<!yH1<!yH=!wb2=!wb7=!wb:=!wb+=!wbQ?!vv'\!tt&\!wbU!sj+]!sj&]!wbI=!wb1=!wb?=!wb1=!wb?=!wb1=!wb<=!wb1=!wb:!~&A=!}k&<!~&9<!~&1?!~&&!|#&!#=t;>!vw&!xq5@!xq:@!xq+@!xqQB!x,'^!v'&^!xqU!sj+_!sj&_!xqI@!xq1@!xq?@!xq1@!xq?@!xq1@!xq<@!xq1@!xq;!wK2A!wK:A!wK+A!wKQC!v_'`!t]&`!wKU!sj+a!sj&a!wKIA!wK1A!wK?A!wK1A!wK?A!wK1A!wK<A!wK1A!wK8!}<AA!|}&@!}<9@!}<1C!}<&!zz&!}<<!wa'!xZ8D!xZ+D!xZQF!wn'b!ul&b!xZU!sj+c!sj&c!xZID!xZ1D!xZ?D!xZ1D!xZ?D!xZ1D!xZ<D!xZ1D!xZ9!w45E!w4+E!w4QG!vH'd!tF&d!w4U!sj+e!sj&e!w4IE!w41E!w4?E!w41E!w4?E!w41E!w4<E!w41E!w46!|fAE!|O&D!|f9D!|f1G!|f&!td$F!#F$?>!vv&!xC&G!xCQJ!wW'f!uU&f!xCU!sj+g!sj&g!xCIH!xC1H!xC?H!xC1H!xC?H!xC1H!xC<H!xC1H!xC7!v]AK!uq'h!so&h!v]U!sj+i!sj&i!v]II!v]1I!v]?I!v]1I!v]?I!v]1I!v]<I!v]1I!v]4!{xAI!{a&H!{x9H!{x1K!{x&Kp!z0$!#9`5!wl=M!w$'j!t~&j!wlUN!sj'k!sj&k!wlIL!wl1L!wl?L!wl1L!wl?L!wl1L!wl<L!wl1L!wl5!uoAO!uo'l!sm&l!uoIM!uo1M!uo?M!uo1M!uo?M!uo1M!uo<M!uo1M!uo2!z[AM!zD&L!z[9L!z[1O!z[&Op!y@$!z[9!v~:Q!v~'!$Hn%5m!v~IP!v~1P!v~?P!v~1P!v~?P!v~1P!v~<P!v~1P!v~3!u%5Q!u%1Q!u%?Q!u%1Q!u%?Q!u%1Q!u%<Q!u%1Q!u%0!y#AQ!xh&P!y#9P!y#1S!y#&Sp+03RO!$V,=!v%%S!v81S!v8?T!v81T!v8?T!v81T!v8<T!v81T!v81!tS5U!tS1U!tS?U!tS1U!tS<U!tS1U!tS-!wcAU!wL&T!wc9T!wc1W!wc&Wp+03V!wc@!uS$W!ub1W!ub?X!ub1X!ub<X!ub1X!ub/!s}5Y!s}1Y!s}<Y!s}1Y!s}+!v_AY!vH&X!v_9X!v_1[!v_&[p+03Z!v_@!t}$[!u41[!u4<\!u41\!u4+fA!%77$!s9$!$Yn$!$M|'4iQ4QQ4j!$V~08O2S5n!s:1!%[P$O2S5oQ4oO3S5pO3S5qQ4qO2!$W/+S5r!$Zl+!$V\'!$V@YnWS5sQ2!$Q:$}O3g02o:S5tQ4z!$Zx'!$SAA3!sHC!$U<C!$TY,S5u!$STh!u6+!$SQB!y-$6!s+$7!s+$8!x&,!#L5&!$`]$!#;N$vQ59Q1GQ1Lf4O2S5wQ1NQ5:Q1Gf3f4O!#;`-!s+/!$RV1f0!%=O$3^!$u$,!y[&^O1p!&5=&Np!~c$6!$R>&<;!$`s%_de!$ab$<!zf+!#E,1]!sw+\!yM%!'_+$Q5x!#=X%g02oa!|?%!%pt4!sp/^!zT%yp+01[fBO6!%cX'!sa0!%dz9g0315S5zQ5yO1O7!wi$Ag032CS5{!t60!&]'$5|f1!}e$000i2=1j!w\$=Q!#Gh15zQ!sP%S5}!uO&}!#@%4=!}E%p-0!s%%!xJ,!}T0r!}]:HO2!s71GO2S5~Q5qO3O3!}O2!$aZ+Q4!|b$!s+&tQ22!yB$60f!s5'5O2S61O4f1Q4vO4!}|_Q!}w%!$^g%7O2S6!~&%Q5t!s<'`O2S63!~0K!}-:!$^F87O6S64!s[R8O6S65!s[R9O6S66!v&A63!~[$!$c3'0!&44$3S67!#3h&68!~s$7!#4ecgg033WS69Q!#6>+S6:!w+J!xAGzQ6:!x6%62!x'Ku!uNe!#6;+S6;!#75h!wE-<!#78&!#7>Ri2>4__x4!s4$>i2?4__x5!s4$?!s+$9i2@4__p!#>&$@i2A4__p!sp%A!~a<!#83'3f2O2f!&K_$f6Q1Nf7Q1Nf8Q1Gf5!#EF,S6=!#42%24f!~8$O!sl-4Q24f3f5O2O2f6O!$qr$Lf6!%#s$!s0%S6>Q1NQ6>Q1Gf6!t%&!#9,7!#9?C!s+$>!s+$?!s+$9!s+$@!s+$Af0Q3[Q3ZQ3Y!#9\2aO!%PJ%3a!'k_%p,2h0p+0!$e=$Bp+02\p!%&W%3Yp,3Hn0O>!$q{,<!#74'!sa$O2S6?Q1G!&ZB$3\O2S6@O2g034:S6Ag034[S6Bg035dS6C!#98%^g036kS6Dp+03_g0380S6E!zJ$iQ22Q30!s/'!%oI&!s5&7!s51h!s50!uP%`!s6,X!sE1Y!sE14!sU3o!s62I!sV2K!sF2!tL2|!sE0p,2ex!s1+b0!s1+h!s1,n0Q4P!|R$O3!s$%S6F!s1'!s$5g038MS6G!s0$9US6H!x8$p+03b!w9$:cS6IO4S6JO3S6Kg03;hS6Lg03=1S6Mg03=Qg03>CS6N!%vz0!s%kJO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kg03?LS6lQ1LO1O4S6mQ4iQ6BQ6LQ!v1$@US6ng03AGS6oQ6oQ!v:;!sw%pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6w!si&!s4%xO1S6yO2S6zQ6l!%$$'1O2S6{Q6lQ2zO1S6|O4S6}!tj/Q6nQ6lQ3HO1S6~Q6NQ!t7$70O4S7!y|$!|f$BPQ6zQ1L!tt$2O1g03CYQ42Q!tC$72O4S73!s~,4c!s~$oQ70!t]$K!tX$74!u&'xO1S75O1S76O4S77Q4PQ6BO1O3S78O3S79O3S7:O3S7;!#Le+!%#X3tQ22f!t$$<!#@v_!#JI$!$xT+7=!#::&g03Db!#<TU2Q5tQ4f!#JH&6!#:+B!~:$G!$oX&7>!#8D$f!&IJ$g03EF!#7S4!#I`'bO1p!#QG$!#6A/4<!sl%g03EcS7?Q6JQ6kO2Q!s1&!zl&2O3O1eQ!#65+!sC$mO4eQ6A!x>$KQ6}Q7:!#Fo'Q!#Q68nQ5pO3S7@!#Pe27A!#F=2uf!%+^'O4S7B!x+C!#>k,!#E1P7=!#Cz:4O6S7C!#A,-!y8@^Q4g!#As%!#R5+zO3S7DQ4\O3S7E!%$G'!#?aM!${~,59Q1!&NF%f1O2f3!#=n$2zQ1HQ1Hf!s8%!%3:'!#=m3!#=U09f0Q3_!#8~%bO1!#9?'p+01Rp+02CO5!yE026!y/'|!y:,{O2O2!y34}!y3071Q79!y30!}_3!}UE!#H~P3O6S7F!#T[G!%-,'7GO7S7H!x]I52Q!%3U+HO!~w'!xGH!xA'1Nf1!$yN$3mO2S7IO2S7JQ26f1!sz$!x#4!%$;13!%=E%!s2'fmO3!ww970!ww,~!ww771!ww13Q78g03FhS7K!ty$!&|]/!#?H%O2S7L!zZ$7Q4RQ1@O1S7MQ7!&^#$PQ1?Q7MO1S7Ng03GFS7O!tA&`Q1Wf1O1!#8z&O4g03HGQ7M!#53$PO3!#4G'HiS7Qf0O1Q!#?N$cp+03dQ42!zx,O4O3O2i2B2bs!w#$BO2i2C1z!s3$Cg03If!uc+!#Vm45zQ5|O1S7RQ24Q7!&]2/7SQ7LQ!#@p-!tH,`O1O4f2!#_[222Q!#^d-!#T<-!s+$60f4!#51+f2!s2-!#T?lz!#T+&8O2S7T!#T?%}!#O/I!#6KD!#;sE7T!t<3!%6H\!#RF$7DQ52O3S7U!t$+!sa?7U!%6H1!#O[R!#OS$Q!#No71f3O2f2!&~]&f2O2S7V!#7C%5O2S7W!#[v+24!#OJ$4O2S7Xf3O2S7!$Pe%7Y!#Nm$!#N-L!#=k-!#Mo2!#7m2J!#7r&3Z!%3n&!~y%S7Zf1Q7SQ7ZO!{$1!#7@3B!%BNH7DQ5t!#;@+7UO!#[:+!w7E!v}30!#C;$[!s2$!}M$[f0O2O2O3!v6/f0!uo6!#@s0g03K2S7\!t0&!~%2O3Q7R!#MJ,7SQ4a!sQ%!wL%Q7R!v?j!#Cx$!#ZP%!}\'52O3Q4z!vJ\!v;%!zN$0O2f1!v?7h!y93!v?1O8O=Q1HQ7LQ1LO2g03KOS7]Q7LO1O6Q27Q!#7z-7NQ!#7m'_!'6G%7?Q!#SI$`Q!#SDjaO!#SD?!sE,4!sU3o!s62I!sV2K!sF2!#SD6aO1Q!#R`>Q6GO3!ya&bp+03cO2Q6IO4S7^Q6zO!%K>$O!#:~,Q!#:r+Q!#:m%7?Q7^Q7!{:$!#s%%B!#=/53!#=/0!#Lw'p+03YQ1G!#=x&4!#=x'76!#=x77O4eg03L0!sq%O2O6!s$'g03LQS7_!sV/!#Nh%mQ7;O3O4S7`eQ7`g03MY!s?$!t''_Q7^O!#O?&77!s/'!s8+!#P0%Q!#Pc+m!#O2+!s$'S7af0O4Q!tQ+_!v:$aO4S7beQ7bg03NhS7cQ!&yZ,3aQ2{O2S7d!'/`3!sD%32O2S7eQ34O3S7f!sG66O2S7gQ38O3S7h!sG69O2S7iQ3=O3S7j!sG51VO2S7k!'?8&!+-d+p!|y'!#LN$l!sa6nO2S7m!sa$o!sU'!sS$n!sS6rO2S7o!sS$!#D%'1S7pO3S7q!sV6vO2S7rQ!sG%s!sG6yO2S7t!'Ka$!tL0u!sS6!w,$v!'An4!u\-S7wO3S7x!sd521O2S7yQ!sG%z!t,6]O2S7{!'j_-S7|!sN6kO2S7}!sN1~!sN6_O2S80!'{f-S81!sN6cO2S82!'{l/8!y^61gO2S84!'{r$85Q3rO2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8C!%I7$YQ7cQ7fQ8Cp+02U!s4$hQ8Bp+02Q!s4$jQ8Ap+02M!s4$lQ8!$5h$!s4$nQ8?p+03:!s4$qQ8>p+036!s4$sQ8=p+032!s4$uQ8<p+02n!s4$xQ8;p+02j!s4$zQ8:p+02f!s4$|Q8!};$K!s4$~Q88p+03>Q7cQ81Q87p+03G!s4$3Q86p+03C!s4$5Q3rp+03BQ1UO4!s$A!w+,7dQ1W!#9:+a!#9:kb!#9:@b!#9:1b!#9:1b!#9:1b!#9:1b!#9:@b!#9:M!#LB$!#9:&8DQ6NQ6fO1S8E!'PV27e!vL&!sL&gO1S8F!sL4g!sL1hO1S8G!sL4i!sL-lQ3<O1S8H!sL4k!sL-o!su$pO1!s-$!'HK$8I!sY4m!tM1sO1S8J!sL4o!sL,7!+YQ$8!+2D/7rQ!s72t!s~-k!sv4v!sD-z!sv%!+2A/7yQ!s72{!tP-6!sX%M!sG0}Q!s7180!uP041Q75O1S8NO1S8O!t`382!sT3!sO%PO1S8Q!sT44!w/1!#f>&!sU%R!w2%S!s\&3r!#rq&!s$;S8TeQ8Teg03OCQ8!|k&4ig03PLS8U!#Se$PlS8VO2S8Wg03R5S8XQ22Q8VQ2zQ8EO4Q4iQ8WQ!s=+1KQ8F!s=535Q8G!sT6!$&v%8H!sB6TQ8I!s=6mQ8J!s=6qQ70!s=6u!s=9xQ6k!s=6zQ6z!s=520!s=81\Q76!s=6j!s=9^Q8O!s=6bQ8Q!s=6fQ8SO4Q4PQ8WO1!#3,<!s$%S8YO3S8ZeQ8ZQ7cQ!#Ph'30O2S8[Q1GQ30!&t&5!s%~!s%^2}!&q]&!s$'S8\!s93!sG3]O1S8^!sLA!s$CS8_O1S8`O2S8aO!$>M0!#9X&O2S8b!vo$!#9i&!sV%cO2S8d!sY1!'=4+8e!sY$7!sY0fO2S8g!sY&3i!sH$!$3y-ZO1S8hO2S8iO2S8j!t'0!#:c$c!t+%kQ1G!s8,Q1JQ!v-%lO2S8mO2S8n!sc1!':'+8o!sb$X!th0pO2S8q!sY1Y!t>-r!sZ$!s8'Q!t6%sO2S8t!s[04!ts/uQ1G!s8,!s[&vO2S8w!t81o!s[-xQ!%c_&!uP'12Q8_!wt%yO2S8zO2S8{!sh1I!sh-|Q!%qD&!sh$3!v,$}O2S8~!tz1K!s[,90!tz$K!tz09!s@$!y+1!#aB,9!$&-$h!vg/94O2S95!sY1|!t6-6!sZ$|!t617O2S98!s[/!#FO$2S99!$$S$exQ1jO2S9:O2S9;!sQ2b0O2S9<!sQ%b0!tY&=O2S9>!sQ&!$%D,!tB%?O2S9@!so2n!so$A!sQ%n!sQ'BO2S9C!#Fe$9DO2S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9NO2S9OO2S9PO2S9QO2S9RO2Q7cQ8[Q8a!#lwx!#dDE!#Yl%!%|H'!#4R?!'F7-!#3I/9SO!sk'2~O2S9TO3!s{7e!sX,UO2O3Q4g!#y7+Q7F!#s_K!#d0,52Q9TO3S9VO!#n-W!xg$HQ1HQ9!%E[$Q9UO2S9W!#\+&!{%&24f1!uT&X!#nF93L!'3#'p+02I!#n91!$@I,!xUp7F!xoY2!$<J3;O1O3S9Y!wX+C!$<H0!su?9VQ!&&g'!}3%Z!wWQB012@!v=,!#rh$N!#rk%IO2f2O2!#gG$9X!t0$!wJ5!s+$@f0Q3KQ26Q9W!'Q]-!wa14!#`~/4!}@$dQ9R!s/$bQ8c!}Iy7=!{M153!v<IS9[!zp,7>!zV$59!ux5S9\f0Q3X!#=@'p+02G!zG~!zGg!#~Y'!#y1$!~y&]Q!zGY!{>%!z<+S9]!z?c!#k8$3UO2!zG1f!#;8&^!zI?WQ3S!wU2!z;7gQ9Q!s/$eQ8f!#j|%9[Q!x>%R!#A}'p+02H!x>~!x>vP!x>D!wilP!wi1!w_AQQ3M!vv2!w_7jQ9PQ7cQ3iQ8i!$'8y3!~t[_!~t,5@!~t>`f0Q3k!#H9'!$-I$!y\9!yYs!$+bLj!$+b+!~JP!#9k%h!$,I]26f0!tO%!~7'h!#={:i!vd?!yJ&nQ9O!s/$kQ8mp+01O!$7n2!$7E4!s+%!$%/$f2Q4uO4S9a!$7Z-!wJ[CQ68!$S#f!#BP%63Q52O!$V}4!woLlO2S9b!#7F'c!$7cZ1Nf!wt&!$hD&!#C0&!#xE$!sC$!t>'d!$7`C6?!+#u&p+03eO1f5p+02`!$7Y0!xP&qQ9N!s/$oQ8p!#7U2d!#Pj'p+02E!#7U@!x{8!xu&!$/S64u!$/G/!s2-S9e!s5/!yG_!#8F`!$06$~O2S9f!#8I2!$-p\9!$C`&Q55!$[:1!#97I7!#9=8!ya+NQ1GQ7[!'h[$9gQ1NQ59f!'ys&!#9D57!#9J2cQ3`!%4~'!xt2!y]7tQ9M!s/$rQ8sp+01G!y5/!tn,2!$D$35nQ7@O3S9h!$D$29i!#3a?3!yd33!yd-!s2-!$6;$!sa?!s<,vO4S9j!sd1O4S9k!$6we5!&E_-!+B[$9l!$d=-2;O2S9m!#4>3!#5=[9l!srJ!#=e:!$d9R6O6S9n!s[;64!#N8Am!$_y/!|%3cO8S9oO8S9p!$7PS!|9'B!$_Y95vQ5:!&D,%!$_K+Gf3!$[v$9!+Fn%S9r!s<%!#71$s!#71-S9t!$7C?!$^?3bQ3aQ3`!#_<%eO!&C$+!#`+%e!$7O$Ap+01E!}1%9!}16wQ9L!s/$uQ8vp+01C!}1<!|`-!{9h9l!$4T$5tQ!zv5!wmv!$8R'2!#W{%3S9uQ!w?[!w++!w?,!wR+!w?+I!w?={Q9K!s/$xQ8z!#<%&_Q9`f0!#d#+!&\I13!&\I%!sD,fo!#F>~!#F>,56!#@sWy!$L/cn!#Ed,y!$L%@!v3'!v?0n!#Eq7~Q9J!s/$|Q8}!wD6!w4'!&Yy%!s5'fp!w5p!$Oz,7G!v?P7JQ57!v&?!yE,!u4=!v&%92Q9I!s/$0Q91!#HpJ!#;B/2Q9aO4S9v!$K;2!#I&a!#:D@yQ22Q3NO2S9w!#dr1C!#;Hhw!#4D253!#Ht\Q26!$B'%2O2Q7VQ7V!#H[C!&q`&!#3n/O2!#8D,!sE+fxp+01!#B>1!#7r1!#N7M9e!x0h7C!#RXF!#8M'!#8O-o!#FKUB012Ai2D4__p!$vQ$D!us61Nf2Q26!$J&$O!s6$4!#=U-Gf2!%<8-!#MKB!#8p-!s+$D!#8v-!&w+&!wt1O!%UF+!x122EO8!}[65Q9H!s/$3Q94!#N$2_!$NZ-2F!#N$^9v!#MG~!#MGFpO2S9x!#MG1S9y!#3'X!#YJ$AO!y~%x!#MR~!#MR$!#MG$26Q3A!$dz&!#MNK]!$zq0!xB0!#MN598Q9G!s/$6Q97p+01S!#CCF!#L+9u!#LY79j!#SIF!xOI63!#Ct%x!#Jxz!#J]]x!%'X09z!%/wi]Q!%3j4!#[3$!#F_y7[f2O3!#5'2!#KK&Q!$\7$3O2S9{Q!#KK0!#G/P!%&a4!#KQ+|!s0&p+0!'Yb%p+03]!#G/69;Q9F!s/$9Q9:!#F>x!wkA\!#|o=!#hRJ!#F6'Q26!$:;&!#|%'!#h[6f0Q26!$'V%q!,ww%p,3Hex!#h_~!#h_V1qO2S9|!#=84!#I|K1j!#hbb1q!#I|+1j!#I|=!w@%!$/['}!vv<!z;&>Q9E!s/$<Q9=p,3Hb0!#G$2!s%+!#\i0g03R!$@y%S>!t|$KO2Q4mO3Q9h!%A=3!#6{8vf2Q!%A#&!s8$60f5!#cAN!#FCE!#h|'!#<M%4O2S9~O3S:!&vY':1!#5<_!#8-&g03SgS:!vJ%[!v1'S:3Q:0O3!%=IQ!t@F62Q:3O3S:4Q!%LJ-!#9KY!#8oB4zQ4gQ!{n+S:5!#>|1!$lsX!s+$?!{]0!s%0!#l:&4!#?/$S:6!#Wn+1!+p0'f5f4O2S:7O2O2f3O!$9G$Hf4!wI&8!$}W$Nf8Q26f4!|^-4!$+s0!#8ZH!%<I/f0Q!|v$!#mJ-!#Q&+!}7&2b0p+02`p!'6N%3^!}K&:!}K6@Q9DQ7cQ6?Q9?!#TK16@!t9$f5!#5}~!#5},6<!#=N1!#WlX\!#Wl,l!#4n9!#q0%!uQ3!v3&CQ3r!s/$AQ9B!%?^$!#Cs;!#4^6Q5~!%/T&mQ9hO3S:9!#4UI!#D;%5Q4v!#DR-uf5!sH24Q6!#ik%!#D_e!#4^%ZO2S::Q9~!#Djh!%NT<!%N9<66Q!#D=J!#6IiQ:0!ue%:!%MPg!#E^$9~!#E^:!#4gcB!#En?!s%%!%Jq,1!%Jq%6=Q!#4~-3Q:7!%J>%7WQ1Gf5!|;1!#4Q[!s+$!%ItD!#4]$!#4v-!%Iy$!#FC-!#4q$a!#FM$=!}^2!$b|D!$b~%!$GO%g03TJS:;!$c$%b!$c$kcO!$c$?!sE,4!sU3o!s62I!sV2K!sF2!$c$6c!$c$Md!w0%!$c$%:<Q6fO2S:=!#Kp$:=Q8`!#ZB%!vT+Q:;Q:<Q6gO2S:>!sO&>!sO>hO2S:?!sO&?!sO>iO2S:@!sO&@!$/r$!sO8jO2S:A!sO&A!zd$!sO9pO2S:!'1F%:B!tI>qO2S:C!sO&C!sx>rO2S:!'17%:D!sO>sO2S:E!sO&E!#kQ$!sO8tO2S:F!sO&F!'9s,!sO3uO2S:G!sO&G!tI>vO2S:H!sO&H!ul>xO2S:I!sO&I!sx=75O2S:!'+[%:J!#Jp$!sO78NO2S:!'+@%:K!tI=8PO2S:!'#D%:L!tI=8RO2S:!'#%%:M!sO'!$dUDO2S:NeQ:Neg03UOQ:<Q4iQ8Ug03VYS:OQ2!sI$PQ8XQ!s4$Q6fQ8`O4S:QQ4iQ!s@0g!s@&R!s@4h!s@&S!s@4iQ8hO4S:T!s@4jQ8lO4S:U!s@4p!st&V!s@4q!sZ&W!s@4r!s@&X!s@4sQ8yO4S:Y!s@4tQ3mO4S:Z!s@4u!st&[!s@4v!tj&\!s@4x!sZ&]!s@375Q1jO4S:^!s@38N!st&_!s@4P!st&`!s@4R!s@&aQ4PQ:PO1S:b!#5=<!s$'S:cO2S:deQ:dQ7cQ22!yz,!#5[$fp+03gQ42f0O4S:!&A_%:!&A_&S:fi2E1xpB112E!sc$!si<!%+F$!sn%!&=2%:gQ1JQ8\O1S:h!sv%!'>F$ES:j!stA3!so%!&5V%:k!so$^O1S:!{l$S:m!so'n!$Zt$:oO2Q22Q!%o'1fO1O2f0O2Q:fepB012EQ7cQ:jQ:o!#SJ$W8!sW'5!tJ$!sW,i!sW/n!%5E$g03X!%r7';!sW2m!sW'!#<}&!uZ2g03Y`S:p!#<d%d!#<dke!#<d@e!#<d1e!#<d1e!#<d1e!#<d1e!#<d@e!#<dM!xN%!#<d'q!z9%3S:r!xX&r!%s<+!z16:pQ:q!z&-3S:s!s_&sQ!yz%!s_@3!sZ%t!sZ&tQ!ye%!sZ&!#6Y&S:ueQ:ueg03Zf!ws&c!wsld!wsAd!ws2d!ws2d!ws2d!ws2d!wsAd!wsNe!wx$!ws&Q!#4B142Q2~!s=6!%yf%:h!sB63Q:lO4Q!#4j'2S:veQ:vQ7cg03\0!%5A%cQ:qQ8Xg03]9S:wQ4bg03^@!%_4%!%T|&3S:xQ6MO4S:yO4S:zQ3rQ!%NZ:!,SH$:{!sD$NQ5@!y-$H!sP6!'Pi%!%V1&!$+6%!~7$CQ7c!yf'{!$F-%HQ:{!sT2!#`VD:9!#R]G!#\[$1!#`$-!$$v2!#`]&5Q60O!$Da]=Q64!#ORe!%K^'TQ::O3S:|!#_\l9~Q:|!$>w%z!#QSjg!#QS5!s[F7D!s[&!#_dy!$a\$5!$M&':7O!%u'26!%u'%3!%N/'!sU,1Hf4!%M[=!#_FL3_!#QN-g!#QN%!|8&g!#xy1Hp+02bp+02c!%tM%:!#^h7!uf3!#xp4u!#x^34!#xn3!{V%!#[7hz!zl$!#[+f!#xV<9y!|q$!#YGg!#Z;5!s[?7EQ4g!'bp+!zp^!$#f6!#Y[11f!#g0'!#xR$Q!#g8$1f4!$`l&6O2O2Q5w!#6?%7X!#6?1!zmR!$$V,^!#xf5g!#8%'!zo21O!zt'3_!#xo3!#8#%LO2Q7]Q:{O1O6!#?5+!%OI$:qQ6zO2S:}!%LL$!#8`'}!#963eg03_GS:~Q:qQ:xO2eQ4bp-0g03`MQ:wQ4bQ:yO3g03`j!#;M,g03ao!sF-S;0O4Q!sm%;0O2n010!s#$20101eQ:zeQ1UO4g03bL!#<=-4iQ8U!so%O2S;1Q:yQ4PQ;1O1O3S;2O4S;3eQ;3g03cVp,2fxQ29g03dcS;4Q6ZQ4iQ4bQ6M!s/<4cQ4PQ4b!%1s+S;5Q4PQ1?Q8VO1O1S;6Q8YQ:cQ;2p+03eQ!#B,dfO!#B,?!sE,4!sU3o!s62I!sV2K!sF2!#B,6f!#B,AS;7Q6G!#B-%gp+03hO2Q6IQ2!&yx&dQ2?g03fFQ6lQ2=O1S;8Q4iQ8VQ6N!#B&$!s4%8H!s/'E!sF-8!sF+6NQ49!s4,{!s/&72!sF-I!st,F!s/'I!sF,6P!sF+74!sF'Q!sx46!sJ3!s8+!sJ+8G!s/'O!t,-Z!t{/6[!s40\!s4'g03gP!|O$:O1S;9Q6oQ6kQ6lg03hYS;:!%}='O!uQ-6^!st,og03i7g03j@S;;Q72Q70O3Q8J!sW+8S!s`-a!tV0b!s40c!s40d!s40eO1Q4P!{A%3!s$aS;<Q4Pg03jlS;=O1Q41Q8R!t<%:PQ!#Z6'!#Y}'!#Yl'!#Y['!#YJ'!#Y9'!#Y$'!#Xo'!#X^'!#XM'!#X<'!#X''!#Wr'!#Wa'!#WP'!#W?':a!s/&!#J+-8y!#J+<!sB83!s=98!s=99!s=9G!s=9H!s=9I!s=9J!s=86O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=%!#_KF!s$c!tJ$wQ:xQ4PQ:w!#Ot$P!#=C%:w!%dc$!s@%Q4iQ8U!s%'VQ22O2S;>Q:OO2S;?Q8VO2S;@Q8XQ!s4$!s/$>Q:OQ8X!sV%!#SI$O4!%e]-2O4Q4PQ;@O1O3O9S;AQ7aQ4a!#gX$l3S;BQ4R!%b}$2S;C!s|$!s9+Q!sU$O4S;D!#Ki$;Cg03m=Q29Q!#>v%cQ;5Q;6g03n?Q2=!#>@$g03oLQ22Q;7O2Q;2O5Q!%d2&8Q;DO3dQ4dQ4aQ1=Q1W!#;_%EO2!/4'$f1f0OL!&\U-g03olS;F!#ZM%f!#ZMkg!s6,!#?F6!sE,4!sU3o!s62I!sV2K!sF2!#?F6g!#ZMMhp+03i!#_B&;Gg0412Q;AO1S;Hf0!%S_%6Q15O1S;IQ!+:?%427S;Jf0g043?g044HQ8Yg045QO2Q;HO2O2Q6MO3S;K!%TE%1Q!$wH$S;L!%aH%h!%pv'000i2F1rpB112F!w_$46US;M!#Ec%eQ;GQ;AO4!&aN4f!#AH%!-,_3!%UZ$!uG$7Z!uG&NO2O1g048]S;OQ;G!s_$g049e!sG&PO3!&b#%!#`c$i2G1RpB012G!&c#1!yK+g!yKlh!yKAh!yK2h!yK2h!yK2h!yK2h!yKAh!yKNip+03j!yK+QQ!yA,;IQ!xa+!xX+i!xX/!xS+Q!xN+fQ;Q!xN:g!xN&f!xN:QQ!xD%Q;OQ;Q!ss&!x53!x0%!&h/@h!t7&g!&h/8g!&h/0j!&h/%j!uU$!&h/6!y<1i!y<lj!y<Aj!y<2j!y<2j!y<2j!y<2j!y<Aj!y<Nkp+03l!y<+R!y<Ck!y<BhQ;R!y<:!+-D%3h!y<:R!y</R!ss&!y<3!ww0j!wwlk!wwAk!ww2k!ww2k!ww2k!ww2k!wwAk!wwNlp+03m!ww+SQ;Hf1!ww51Q!$5'$!w}&l!w}BiQ;S!w}:j!w}&!-9J11!w}'S!w}/S!ss&!w}1!~3Al!t/&k!~39k!~31n!~3&n!u~&!~34!y4+l!y4lm!y4Am!y42m!y42m!y42m!y42m!y4Am!y4N!v4$o!#r7&;H!#`=%!y136!y1-o!y1Bl!vm&m!vmln!vmAn!vm2n!vm2n!vm2n!vm2n!vmAn!vmNop+040!|{+T!|1:!+-O%3!+-O1!%oJ&;T!|1/T!sP%!|13!wk57!wk,40!wkBm!wk&n!wklo!wkAo!wk2o!wk2o!wk2o!wk2o!wkAo!wkM40p+041!wk+U!wk:n!wk&!-CR15!wk'U!wk/U!sP%!wk0!#4t?4!#4]&o!#4t8o!#4t/42!#4t$42!u2&!#4t4!xz19!xz-2!xzA40!xz%41!xzk!#c1&!xz:!sE-4!sU3o!s62I!sV2K!sF2!xz6!sE$!xzK3p+044!xz+V!xz94!++1%4!++118!xz'V!xz/V!sP%!xz1!w7/1!w7&2!w7l3!w7A3!w723!w723!w723!w723!w7A3!w7N4p+045!w7+W!w7:2!w7&1!w719!w7'W!w7/W!sP%!w7-!}1A4!t'&3!}1843!}116!}1&6!u0&!}15!xF'3!xF&4!xFl5!xFA5!xF25!xF25!xF25!xF25!xFA5!xFN!v<$7!#?/'!xC8!+%?%4!+%?1<!xC&!v[%5!v[l6!v[A6!v[26!v[26!v[26!v[26!v[A6!v[N7p+048!{{+X!{C/X!vP%!{C0!vw36!vw&5!sH$S;Y!vz+=Q;E!s@,O3S;Zf0!zz$E!sm&!sS0!wO/6!wOl7!wOA7!wO27!wO27!wO27!wO27!wOA7!wON8p+049!wO+[Q;8!wO+[!vf%4PQ;!/X'%!wT:7!wT&6!{M1>!wQ&!s=%!#<~&ef0O1Q;Zg04:iS;\Q16!s8$16f1O!&B6'6f2O1f1!#Sp$!&`K$4;GS;]!'$k$Q!s/$1O2O3S;!%''%!$&f%;]!#`0$!s/%0O2!sh%16f3O1!sA$!tW&S;_Q;^!sB&4O1!/r8$!sB%g04<1!#eB%3f0n20!$#S&12!s-%0i2H2b!#5l$Hi2I2b!+h$$Ii2J1n!s1$JQ!uT4;_pB112H!s+$I!s+$Jf0Q1<Q1RQ1<Q2=!-U`$;`Q;E!&V;&=!$4o';]Q1<Q;`O!s1+EO2O3d!%f<%:S;a!#AH&!su,Q3D!s2%O2dO3Q;EO3S;bQ7KQ1=Q;EQ1=!x@5!+'6%4!+&w$S;c!xC+@f0!s?,O3i2K1b!ud$Kf1Q;`f0O6!su58!su&7!y71?Q;`!s=,O3g04<U!#:e=:!sm&9!#:e89!#:e0<!#:e%<p+04;!#:e0f@Q7c!~n'!uS-!um0!sp+!+,f%4;!tS$O2f@O3Q;aQ;bg04<oS;d!vi$`!vi8;!vO%:!u&1B!s</O!$3@$K!sz%!w`A<!s_%;!su1C!vh&;!sv0f2!wX<;!sW&!te3!s=0O3f0i2L3Hms!yv$L!y|%Q;Ef0!'Bh%:!%Dj=!&vfD!$jvI3O3S;e!$y#f7CQ!$xR/!tO@!tA&!&r1';f!%D7[!%q\%1KO2S;g!#Kq$Nf3Q26f2!$x#+Q1Hf!%#z%3m!$7r3!$7l0!$wi'ex!#8t%<O1p+045!$wK%!%DB1!-J]$!sO$:O1!t3,g04=KS;h!#M]%A!-R^&m!#3@&5Q1m!#3@%IeS;iO2S;j!#;~/:!#;~k;O!#;~?!sE,4!sU3o!s62I!sV2K!sF2!#;~6;!#;~M<p+04=!#;~%g04=iS;kQ;<Q;!//[$1Q1WQ1Hg04>nS;lQ;;!s_0!&rV'4;O1O4!t~,O3!uB,O2O1S;mf=Q;iO1!#x_%;mO2O6!#hC&jQ;mO3Q!x,+B!x,'q!x,-q!x,-nO2S;o!x,0;!x,l<!x,A<!x,2<!x,2<!x,2<!x,2<!x,A<!x,N=p+04>!#I3'!x$%n!x$/!tR-1K!wP%pf>Q;n!wP,p!wP/oQ;p!wP/C!wP'u!wP-u!wP-qO2S;r!wP0<!wPl=!wPA=!wP2=!wP2=!wP2=!wP2=!wPA=!wPN>p+04?!wP2q!wP6=!wP-sf?Q;q!wP,s!wP/rQ;s!wP/D!wP'x!wP-x!wP-tO2S;u!wP0=!wPl>!wPA>!wP2>!wP2>!wP2>!wP2>!wPA>!wPN?p+04@!wP2t!wP+g04@5S;vQ;9!w[$!t}+!$?<&!sO$S;wf@Q;t!wb,w!wb/uQ;w!wb/E!wb'z!wb-z!wb-xO2S;y!wb0>!wbl?!wbA?!wb2?!wb2?!wb2?!wb2?!wbA?!wbN@p+04A!wb2x!|41!$_u24?!$_u0O1S;zfAQ;x!wc,z!wc/yQ;z!wc/F!wc&20!wc,20!wc-{O2S;|!wc0?!wcl@!wcA@!wc2@!wc2@!wc2@!wc2@!wcA@!wcNAp+04B!wc2{!wcB@!wc5}fBQ;{!wc,}!wc/|Q;}!wc/G!-ng,dO1S;~!wk,;~!wk,<0O2S<1!wk0@!wklA!wkAA!wk2A!wk2A!wk2A!wk2A!wkAA!wkNBp+04C!wk1<0!wkBA!wk4<2fCQ<0!wk+<2!wk-<1Q<2O3Q;dQ22Q5z!$vM-4CO1O2S<3!t%&!-5r%2!#o$+I!&wk$<4!t]&;lQ;;f0!v9&C!#DJ,!sq$O1!#OM%Cf6!t73!t2-3S<5g04A>Q!tI/fUO3!u,+!/vT%!t@&Q<5!tA&B!tA-B!tA'!uS&!sQ%!tE/D!tE+!ty$S<6!u00!u`/J!u`&7!tF%f0!t3&D!uN20Q23Q<6!%ud-!ve'8O2S<9g04BPQ!t8/!%r/-!tl/E!tl+D!tl%:!&Qh$<:fW!%BY&!sT$!&@#nGO7S<!':\+<;!#PLB!vD$NQ5@Q7I!#pQ$59Q57!%Dj0!y%+D!$_q$PO!sj%4g04C_Q1L!v/1!$q-'1!%/_%1LQ<8O2g04E5Q1LO1g04EV!w$0!%HN%!v'3!$gh%!v0,!$eED4^!#T_'!uo9!t`&!,T;$!#Qi,5S<<!%wD3!y{$!%wD+!ux,!x0&S<=O4O4Q<=fV!$bR11LQ<9O2S<!%93%<>!ym'H!un/K!$5[$!v=$F>!sF0D!sF&S<?Q3mQ<<!yFY;f!#V|Lg!#V|+!yQHGQ;g!v>%26!%P;$!#VK4!yX/EO1f:!yU'O5Q2!|z'<?!$gv&!$hz-!%sG:!%xQ[!uw@62!$kA/!#[8Y55!$o,GfQ!%Wj$5!'S,%<@!%nK$6!&G~R<@Q!,Q9-!%fpW!$m6/6f!${a&Nf4!#Zf&LQ23!$mE$!%n+&Q1GQ23!'S|%!$lx5!$lr6!%~y,!sz&!#62/G!#62'F!#62$A!#70/F!#70$B!|>%!|\3F!|\+Q<BQ<A!t|$!'}T'M2H!~K%M!s+$:O5!#<3+!#;F&<9!#;52Q!&t[$1OfJO!/E~0J!'5R$<CQ!'5R6!#9O+S<D!s^3]O2S<E!'1}/<F!sK3_O2S<G!'1z/<HQ2RO2S<IO2S<JO2S<K!#7Z$!s_/kO2S<L!t+1!'QH'=Q!#;I&!#;G+Q23Q<:!w/0!u4%2S<NO2S<O!sk%P!t83rO2S<QQ1WQ<?O1S<RO3S<S!sL3vO2S<TQ!sD%U!sD3yO2S<VQ1WQ24!#Ch%DO!+$_'O2S<WO1S<XO3S<Y!sc3{O2S<ZQ!'7=2H!#<f+!so/[O2S<\O1S<]O3S<^!st22!sK$_Q!sD%!//$$!$u}%!/ON6<WO2S<!/tk$<?O3S<b!sY2n0Q<aO2Q<[O3S<!#;Z&<aO2S<dO2S<eO2S<fO2S<gO2S<hO2S<iO2S<jO2S<!x6$l!&n6$!z>&<KQ!'>A,fJ!'>>$<m!/Fx4J!'>;$<n!'>;$<o!sD36O2S<p!'>8$<q!sD39O2S<r!'>5$<s!sD3>O2S<tQ3@O3S<u!sA0BO2S<vQ3CO3S<wO2S<xO2S<!xT$zO2!#n#%!$5J$C!/I+$1=!sh%f0!u=$!#m^$p+03;Q<mfBQ2{Q4aQ4bQ;J!s2$iQ;IQ1!s/+RQ15Q3!0bF$!s:'v!sC0;~!sC0r!s/&21!s8'y!s/'nQ4PQ;IO!$m83S<!#Ms$2O6Q7cQ<oQ<z!uB2!/PP$!uB-4!uB/7Q<nfBQ32!uB,32Q!s|2qQ<y!s|36!s|28!s|/3Q<pfBQ36!s|-6!s|3sQ<x!s|39!s|2=!s|-2oQ<rfBQ39!s|-9!s|3uQ<w!s|3>!s|2@!s|/kQ<tfBQ3>!s|->!s|0!ss1B!ss2C!ss/jQ<vfBQ3B!ss-B!ss-!%XV-!|I$e!u'$DQ<J!t62!0Mz$!t6,!#7s7E!#JD/Kp+041Q<CfBQ1V!tP,1V!vC3FQ<I!t>3]!t>3!#7M'!t'%S<|!$@6$<EfBQ1]!t--]!t-3HQ2R!t-3_!t-6!#96$!yN,iQ<GfBQ1_!t'-_!t'22OQ2Q!t'3c!t'6h!t'2eQ2NfBQ1c!t'-c!xW=!0;d$!sz-i!ss/dQ2PfBQ1g!ss-g!xW97cQ<MQ<l!t-3kO2Q!vr%`Q<LfBQ1k!ss-k!vr3PQ<k!si'!#>S$N!#P:-S<}O1!yG6o!y>&!#@`2F!#@`'EO1O3!#<T/!-[V+!v_+Q!'ZG$!tK&WQ<}Q<OQ!$&t$1=!$,L&WO2S<!#Yt$!+F+-!#MR2w!#MMH!#Ef$<@!+9o'!#Ew%}Q<@!'Z7O!#E$$Q!%3+3Q23!']g%=!,|J$1Hf2Q=0!'ZK2!#DV$!#TJ'FO1!#CO$O!%ng08Q<7f0!wu&SQ<jf7!s1$UQ<if!s<%YQ<h!x3,!#gh1D!#gh-S=!s'$2!xC4!#?u'E!#?+-O1S=3!ws,KQ22Q=1Q!#Vi+Wf0O1Q!sJ+C!#ZS&XO2Q=2g04FeQ=1!%pa;!'y$2m!&\/+4pO3!%~/K3!#M40uO!%<$f62!&Rh'!'jiK!%DsF2!#N-c!&6fs4}!&ZE>!tn:!+%K+!&2@X[Q22Q;:!':y$=4!&>K$!&?^+!sE'!zH&3S=5!vW+!s~?=5Q4]Q!&l2'!%FE[!%q6B9uQ5:Q9rQ9{Q!#XV$=4!%F?$!||-6!#PF$=6!%ch%!#PB1!#PNC!s+$!%pr6!#PD&!%>O14F!#ZO$np!/'~&gp+04>!%~P12O6Q<Vf5!#3\%^Q<g!#8S/!#f#4!+{k%!#J}'=7O1S=8!#8i5!#K^3!#3X0!#8L,S=9!#8O2=7Q<\Q!#8;1!#[I3!'nbJE!'nb/!%G6'4\O3!'nm^Q7[!%A:,!#e5$Hf!u[1!'nv7!ww%!v?&!#[\&!#85&S=:Q<Zf4!wZ&`Q<f!wZ&=8Q=9Q=:Q<_f3!sE&bQ<e!#;X2!#6O3g04H2!s-&!|]1Q5oO3Q4o!#6`3S=;!#6c7!+Ow$!#6c-vO4S=<!$97i!u3$:3!%Sh%4z!+Kh$==O3!&4P;!t#Z!s/&}!xt&S=>!t2':4!#a@I!#313!'y'9!#SJ+!#\8$S=?O!%J^'!&3552Q24f3!y]/S=@O2O2Q:8O3!#3/?>!#bP'F!~i0,2h0!&2F&3!&Ku1!y^$cQ<d!y^6!xt-!xRk==!x9a=>!#C5-62!x/%!wxs=?!wg5=@!~E%4!wa-!wUF|!wU<n!wU$B!&[\6Q!#5ID!#?`\!+UU'z!'%YQ!sf2!}\,!#6H-!wKI!w<'6Q!&<1$!&[5&!s7+1!{q%!#6K-!&7@47f0!vu3+03!#Ga2!&+W<!#ch2!#c^6g04I<Q<[Q<W!#cl+!#|V%DO1Q<OQ<?!-ZL$!s@%K!s0&g04JU!#;{&9S=!/3X$1O3Q<JO!$p7%!#c&5oQ!sP$!#]r/!#bN$1I!sA$S=BO1S=C!sG0TQ!s72V!sX$M!sX&D!sv2!#au4|!sP&E!#Ie$F!sU0_Q!s7-!#aS;=DO2S=G!uR$=!1124n0Q=GO2Q=E!%`]&!s6$!s$7e!$O7%!/1E%4E!ve%2fJO3!yo%!#@W$:i2N2H!|N%Ni2O2H!xb%Oi2P2H!xt%Pi2Q2H!zA%Qi2R2H!zS%R!s+$!#j6%i2S3Hb'!s3$SO4!$TV%!$M^%i2T4__rc!s4$T!z~$Li2U4Hinv!s4$U!&gb$n211100001012!$W,%!sF$:i2V3Hfr!s3$V!sSEW3H!1;Y%W!sSC!s+$0!sL'0!sL-12E000i2X1!vP%Xi2Y4Hsok!s4$Yi2Z3Hfb!s3$Zi2[3Hv!s3%[i2\5Hpin!$PZ$\i2]4Hsc!#m]$]i2^3Hs!v%%^i2_3Hh!s@%_i2`4Hinr!s4$`i2a4Hin!sB%ai2b3Hby!s3$b!%%z@\!$sm%[!$V:7!s=&!$UH&3^!%%z%^p+03]!$iy2ei2c3Cdt!s6$ci2d3Cad!s3$d!vP+0!wK;e3Cto!s3$e!v}7!sS1f3Cti!s3$f!sSEg5Cout!$Z+$g!sUEh4Cin!sT%h!sTEi4Cna!u-%i!sTEj4Cao!s4%j!sTEk4Cn!sT&k!sTEl4Cna!v3%l!sTEm4Cai!s4%m!sTEn4Cn!sT&n!sTEo3Col!s3$o!sSEp3Ci!sS%p!sS?!~w%q7Rhold6!#36$qi2r5!s7$!sf$ri2s5Rbit!+E6$s!z2Et5Routp!s5$t!sUEu4!sU$B012u!uOEv3Ri!$cw$v!sSEw3Rp!u|%w!sSEx4Rl!$l'%x!sTEy4Rpt!s4%y!sTEz3Rnh!s3$z!sSE{4Rhv!s4%{!sTE|4Rnx!s4%|!xYE}6Mmap_W!s6$}i2~!s6%P!s6$~i30!s6%SpB2130i31!s6%Z!s6$1i32!s6%f!s6$2i336Mleftc!s6$3i345Mou!s5&4i353Mfr!s3$5i363Mzs!s3$6i374M!xd$2137i384Minp!s4$8i394Mwin!s4$9i3:6Mcode!s`%:i3;5Mwork!s5$;i3<5Mle!#85$3<i3=3M!#8#$3=i3>4Mrod!s4$>i3?3CSb!s3$?i3@5Csp47!s5$@i3A3CP!v3$3Ai3B3CI!s3%Bi3C3CI!v=$3Ci3D3CS!s@%Di3E3CS!s@%Ei3F3CSI!s3$Fi3G3CZ!sM%Gi3H3CZO!s3$Hi3I3CZ!sM%Ii3J3CZ!w0%Ji3K3Cf!sZ%Ki3L3Cf!t%%Li3M3Cf!sZ%Mi3N3Cf!sZ%Ni3O3Cf!wa%Oi3P3Co!sg%Pi3Q3Co!sg%Qi3R3Co!sg%Ri3S3Co!sg%Si3T3Co!sg%Ti3U7Cno!-bh&3Ui3V6Chook!vz%Vi3W5CTOT!yb$3Wi3X6Cflush!s6$Xi3Y3CWB!s3$Yi3Z3CP!sP%Zi3[3CI!s3%[i3\2C!tN%\i3]3CZ!tu%]i3^3Cs!xr%^i3_4Cre!tX%_i3`2G4pB013`i3a2G3!s2$a!#3bC3b2G1!sR$b!sR'!#@>;3c2G8!sR$c!}'D3d3G!#NA$3d!sSEe2G2!sR$e!}VD3f2Ih!sR$fi3g2In!s2$g!u_Eh2Ib!sR$h!sREi3G1!u3%i!sSEj2G5!sR$!#<HD3k3G2!wm%!#<GD3l3G1!wb%!#<FD3m3G1!tU%!#<ED3n3G2!w7%!#<DD3o3G16!sS$!#<DD3p3G2!tU%pi3q3G1!t5%q!veEr3G1!yt%r!t5Es3G1!vf%s!sSEt2G9!sR$t!sREu2HF!sR$!#<WC!sF'1!zh<v2H!zh%vi3w2H!z<%wi3x2CI!s2$xi3y2R!s2%yi3z2HJ!s2$zi3{2HM!s2${i3|1!s1%|!tG$G!s+$Fi3}1c!s=$}i3~1s!s1$~o").
Qed.

  Lemma distext_step_E : forall s c r R M,
    LMEM v (mkW s c r) M -> XJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < ex -> ex <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2098))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x20ec))) M s6u_rom)
               /\ XJE c (pull1 c r) R1.
  Proof using C Hb0 Hex Hn0.
    ltac2:(KReplay.run1z (kr_t_InflA_Distext3 ()) [] "#1]%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4g0000g001Qg002jg004Cg004oS10g005MS11g0062S12g006WS13O1O1S14O1S15g007<S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007_S1?Q!sv&8!sd%@O1pB1!tv%8Ap,1vg009NS1Af4f3f2O3f0O3g00:dS1B!s:'g00<SS1Cg00=gS1Dp,1vO1g00?3S1E!s4%f4!sN$@?S1FQ!sI'Q!sD+6!sD$ASS1Gg00BLS1Hf6O1p,2exO2g00S_S1I!s5$g00AoS1JQ1Hf7!t5$CeS1K!u:$S1LO2O2Q!sl$DCS1Mg00DaS1Nf8O1O2f5Q1Bf:f9f8!t?$F:S1OQ1Og00FUS1Pf9O1!s5%HES1Q!vG%H_S1Rf9g00IaS1SQ15Q1KQ11Q!w3%TO1S1Ug00JDS1VO3S1W!u$$J`S1XQ1Jg00KeS1Y!v4+M1S1Zf:O1O2O1O3Q1OQ!t9$Q1Rf9Q!t/,2!t2$1!xI+[O1S1\O1S1]Q!t7%^O2Q1X!vC%!sp?1Q1T!sj%_!s`&`!s`'b0!tRC2!tR/aO1S1bO1S1c!sp&d!sp'h!sp&!uA=!sc$eO1S1fO1S1g!sh&h!sh$!vH%NIS1i!vH%p,2n0O2O1S1jO3O2!s$'!tz<!{W$k!s{&l!v9M!uE$mO1S1n!sc&o!sc$g00OUS1p!wq$!sjB!wb$qO1S1r!sj&s!uL&H!se%S1t!shA!~C$uO1S1v!sh&wO2Q!s\C!sW$xO1S1y!s\&z!tF&N!u,D!t@${!s]&|!wK'Q!wF'g00PnS1}!zh'S1~!tZA8O1S20O1S21!s{%2!wt$!s\+g00RGS23Q1J!z7$g00ReS24Q1Lg00SBS25!y]$!u2'2S26!x_%!vb%!tK'!sh'n0Q26O2Q!tq&3Q1IQ1M!s:$!s$5g00T;S27Q1>!s%$Og00TUS28g00UYS29g00VfS2:p,2fxf;g00WhS2;Q1<!{o11!s/-1!s;1!s%%TO1S2<!xb$2=!s,%>!wP$!s$2S2?O2S2@f:g00XNS2AO5Q!tN'0Q!tI3!s%/!tF'!t#;BO2S2Cf:Q2AO5O3g04KmS2Df=g00YZS2Ef=f<O2f0O3O2i202R1pB0120O2f0!w+$Pf;O1!x[0;Q1W!y:,!#4|%Q1Zf<!#4w7;Q!#4L?;Q!#41?;Q!#3^<;Q!#38$!~s5Pf<!u'2<!u';=!u'8<!u'A<!u'A<!u'><!u'5!sb0=Q!#4`?=Q!#4B%Q1pf!xc%!sG4!#3w+!sG$S2F!sJ5wO2Q!s>7!#3;+!t':!~}5Q1}!sS$2O1S2G!sX4!~Z$!s>-!~U,Q!~P$Q!~K-!sm$S2H!v4%!u6%!~K7HO2!tD'!~K+H!~I5O2Q!~F-Q28Q29!|g+?Q2@f>Q!|{3C!s:&O3Q2DfAQ2EfAf@!|1'!|''!#AR$f0Q1Pf>!z%2?!z%;@!z%8?!z%A?!z%A?!z%>?!z%B@!tw;A!tw8@!twA@!twA@!tw>@!tw3!s`0A!{xAA!{x/B!zs6A!{x/!sG$S2I!sJ5!{x$!s>6!{x,!t':!{x9B!{x'J!sX4!{x%JO!{xG!sm$S2K!{x'B!{x:KO2!tD'!{x+K!{xRCQ2@fB!{x6B!{x-EQ2EfEfD!{x=!u_'B!yu;C!yu8C!yuAC!yuAC!yu>C!yu@D!tFAD!tFAD!tF>D!tF1!s^0E!{;AE!{;/F!z66E!{;/!sG$S2L!sJ5!{;$!s>6!{;,!t':!{;9F!{;'M!sX4!{;%M!{;H!sm$S2N!{;'F!{;:NO2!tD'!{;+N!{;RGQ2@fF!{;6F!{;-IQ2EfIfH!{;EF!yDAG!yDAG!yD>G!yD>H!s}AH!s}>H!s}/!s\0I!zAAI!zA$S2O!zD&J!y?6I!zD/!sG$S2P!sJ5!zD$!s>6!zD,!t':!zD9J!zD'Q!sX4!zD%Q!zDH!sm$S2R!zD'J!zD:R!zD%J!zD/R!zDRKQ2@fJ!zD6J!zD-MQ2EfMfL!zDEJ!x~$S2S!y%/S2T!v+0K!y+>K!y+<L!s\>L!s\,!sZ0M!y`AM!#4{-N!xX6M!y]/!sG$S2U!sJ5!y]$!s>6!y],!t':!y]9N!y]'V!sX4!y]%V!y]H!sm$S2W!y]'N!y]:W!y]%N!y]/W!y]ROQ2@fN!y]6N!y]-QQ2EfQfP!y]EN!xZ>O!xZ:P!xZAP!xZ/Q!wU6P!xZ/!sG$S2X!sJ5!xZ$!s>6!xZ,!t':!xZ9Q!xZ'Y!sX4!xZ%Y!xZH!sm$S2Z!xZ'Q!xZ:Z!xZ%Q!xZ/Z!xZ8!tZ/Q!vyAQ!vy/R!ut6Q!vy/!sG$S2[!sJ5!vy$!s>6!vy,!t':!vy9R!vy'\!sX4!vy%\!vyH!sm$S2]!vy'R!vy:]!vy%R!vy/]O!|SOSQ2@fR!|S6R!|S-UQ2EfUfT!|S3!|M/S!wvAT!wv/U!vq6T!wv/!sG$S2^!sJ5!wv$!s>6!wv,!t':!wv9U!wv'_!sX4!wv%_!wvH!sm$S2`!wv'U!wv:`!wv%U!wv/`O!{oAU!vX/V!uS6U!vX/!sG$S2a!sJ5!vX$!s>6!vX,!t':!vX9V!vX'b!sX4!vX%b!vXH!sm$S2c!vX'V!vX:c!vX%V!vX/cO!{NMWQ2@fV!{N6V!{N-YQ2EfYfX!{N?W!wU/X!vP6X!wU/Y!wU%d!sJ5!wU$!s>6!wU,Y!t'9!wU9Y!wU'e!sX4!wU%e!wUH!sm$S2f!wU'Y!wU:f!wU%Y!wU/f!{,@Y!v5/Z!v5%g!tz2Y!v5&!s>6!v5,Z!v56Y!v5;Z!v5'h!sX4!v5%h!v5H!sm$S2i!v5'Z!v5:i!v5%Z!v5/i!zbL[Q2@fZ!zb6Z!zb-]Q2Ef]f\!zb?[!w2/\!vN6\!w/%!sG%]!sG9!w8,!sG:!w89]!w8'!#Ab2\!w8&j!w8H!sm$S2k!w8']!w8:k!w8%]!w8/k!zE>]!up/^!uO6]!up/!sG:!up9^!up'l!sX4!up%l!upH!sm$S2m!up'^!up:m!up%^!up/m!z$J_Q2@f^!z$6^!z$-aQ2Efaf`!z$?_!vm/`!vL6`!vm/a!sG9!vm9a!vm'n!sX4!vm%n!vmH!sm$S2o!vm'a!vm:o!vm%a!vm/o!y]<a!uM/b!uM6a!uM;b!uM'p!sX4!uM%p!uMH!sm$S2q!uM'b!uM:q!uM%b!uM/q!y:HcQ2@fb!y:6b!y:-eQ2Efefd!y:?c!vJ/d!vJ6d!vJ;e!vJ'r!sX4!vJ%r!vJH!sm$S2s!vJ'e!vJ:s!vJ%e!vJ/s!xo:e!u&;f!u&'!$$12e!u&&t!u&H!sm$S2u!u&'f!u&:u!u&%f!u&/u!xLFgQ2@ff!xL6f!xL-iQ2Efifh!xL?g!v#;hO!#iO6h!u|%!sU5i!sU2!v;?!sR$S2v!v;'i!v;:v!v;%i!v;/v!x=8i!te;j!teN!sR$S2w!te'j!te:w!te%j!te/w!wxDkQ2@fj!wx6j!wx-mQ2Efmfl!wx?k!ub;l!ubNm!ub%x!ub'm!ub:x!ub%m!ub/x!wG0!t4?n!t4%y!t4'n!t4:y!t4%n!t4/y!vnBoQ2@fn!vn6n!vn-qQ2Efqfp!vn9!u1?p!vk$!u-&p!u-:!sU,q!u`%z!u?%q!u?/z!vK6!sc1r!sc%{!sc%r!sc/{!uz@sQ2@fr!uz6r!uz-uQ2Efuft!uzA!t`1t!ut%Q1}!s1$!t]+!sH,u!sH%ffQ1PfuO!#~t0v!$;'0!$;l$2|!$5V%}!z|%25g00ZgS2~!{%'!$24';!sW$30O1S31O2S32O1S33!#4:1!t4+L!t#%34!t#$g00\3S35!s|%O1S36!s_;KQ2<O1S37!sg&8!sg']>S39!sg,:!sg=13O!$7~%3;!}L&K!$5P01!s+11Q1qO1S3!tG$=O1!s$3S3>O1S3?!tA>!$?_&!tF&@O2Q1Rg00^JS3A!vk&3@O2S3BO3!si97O1S3C!sg&D!sg$Q!sb,DO2S3EO!$&H+!zA=xQ2@fw!zA6w!zA-zQ2Efzfy!#5,>xQ!y/$!xT4yQ!xF$!x34yQ!wu$!wb4yQ!wO$!v_4y!v1$Q!v11y!ub$Q!ub0!s[/z!tK:z!tK:z!tK:z!tK7z!tK3!w,>|Q2@f{!w,6{!w,-~Q2Ef~f}!w,?|!uH:}!uH:}!uH:}!uH7}!uH4!sY/~!t1:~!t1:~!t17~!t11!vQ=p+01AQ2@p+01@!vW5!s=,!vZ$p+01CQ2E!s-$p+01B!vc>!t%%!uC8!sa$!uF9!sA&!uI4!s>&!uL0!s]2C!sx=C!sx:C!sx/!vDAE!vD&D!vD9D!vD1G!vD&Gp+01F!vDBE!u/=F!u/:F!u/0!s[2G!s[:G!s[,!ubAI!ub&H!ub9H!ub1K!ub&Kp+01J!ubBI!tj:J!tj,g00_Vp,1vp,1CO2g00`c!#6x/!#9M2g00adS3F!s<-O2d!y;$1g00bG!ss,!vI$IQ1J!$PA$cSg00dbS3G!t6$f2S3HO2Q!#<[&!sV&G!s7+g00gDS3IQ2|Q1KQ3=O1S3JO2S3KO2Q1QQ23g00gaS3L!sZ+Q1kO2Q1MO3S3MO2S3N!t:$hA!td2GQ1MQ!#<>'2S3O!s='J!s=+!$IJ0\O1S3P!#;U$QO1S3RO2Q!tX,Q3L!s_-L!tS+SO2S3T!tS$iM!tS85!tS,U!tS-5!tS7!#=[&3!#x$$3V!#=;-WO2S3X!tb35!v75YO2S3Z!tb$jX!tb7!#I9&O2S3[!tb,!#IP+D!wy+3KO2S3\!xY&3C!sB-S3]!s_$!$\2&!x8,<!sE%^O2S3_O2S3`O2S3a!t`$kd!t`8Y!s|,b!t`-!$:U'E!t`2c!z;'M!sB-S3d!s_$!s7&Q!tP%eO2O2S3f!tM$m0p!z~4Mg00n<S3g!t2+!wm,!s:&g00oHS3h!tT0g010!$+b&23Q!sD'!wL&i!s='g!s=-!t&&!y3+!sw,1I!sg,!vh&y!#:p,!sU%!tp-!xo+!t,+!xo'!#?=&!to%n!uf812=S3j!vV,k!tN$!s7&!zR$aO1S3lO2S3m!so$3L!so94ZS3n!te,GQ!s4'!x~,1;O1S3oO2S3p!te&5h!st2!sw,77S3q!sw0!s4&Q!sd%!sU28CS3r!sU0r!sU5!sR&9OS3s!sR0s!sR0!tk&:\!tk,g01;lS3tg01<H!s=0=US3u!~r,3R!s<$>b!uO-3u!}V,3W!sF$?o!uo/!{b%!|`-vQ3u!}>7!$g3&1A<!sf5!{f-w!sf$!|D5!sf+BI!tn2!yU'!zI,g01C!#9%/1DdS3xQ25!s%$!#70&3GO2S3yQ3HO2S3z!|<$G!s4&{!v604g01Ef!tF/xQ3zQ3{!v<04g01G4!sL/v!sO,!v154!uI+HB!s[/w!s[-!u~4!s[,IP!t^8!v+44g01J^!sR2!uR,!u84Kl!sR=!u;6g01M:!sX>!u85g01NH!t^>!u88O!x>-!vv'!u/,!v|@P!#7V-!v|&!sa/!w&>R2!tv2!s^-!tv9S@!sX1!tg4!v0:TNp!uV3!sa5!tA6!ty+U!~Q-!u\&!t84!sg@Vj!sg-1I!|5-!#5\'1Q1xO1O1!#3l%X8!sX13XQ3z!s@$Y!xN$Q1Ap+01op+01np+01mO3p+01kp+01j!um$ZU!s7$O1g01[f!s[,20!s`,O3S3|p+01l!sR%4g01]2!s7$!wW+g01^?!y]-!#9]'g01_Jg01`eS3}Q3|!sQ$b:!sE'!ss$cF!tG-1!tL,O3S3~!u-$!t;$!sR$dTS40Q29!s=$!#A=B4O1S41O1S42!#A='2Q2|g01eXS43Q43g01f7S44O!sM$5Q!$e|44!#X8/g01fVS46Q23g01giS47Q3}Q3~!w^&7g01iB!uF-2!uK,O3S48!wS-4Q!uA+n!uACm!tS/!u;$Q!t|/!$hm$O1Q!th'jPQ3}Q48!te-ki!te-3!tj,O3S49!x]-!te-o!teC1Q!vy-!tj'3CQ!vz$Q45O1S4:O1S4;!sd-1!s/1uO1S4<!sl1!u>+m8S4=!uA$9!uA-nR!uA-4!uF,!{F$!yT'4g01o_S4>Q3iO1S4?!uN+2!}@-!#K~&43Q44!}P-!tP'208Q3}!t9&5!t>,O3S4@!ta'!}{'21S!tg$4@!xd-4!tF/!#3[+!tF2!#3k'!tF'2_S4Ag0249S4BQ!t:,g025N!uu-6!tg,O3S4C!xG-!tH-2!#4<,!tH3Zg026[S4DQ4C!wC/280S4EQ4B!s>&!tL&9K!tL-7!tQ,O3S4Fp!wR,4g02:Wp,1v!s;$!sn$FO1O3g02;b!sj-8!so,!x/%!w$&4g02<n!sg'4O2g02><!s_-9!sd,O3S4Gp!v$,4g02?JS4H!uv&5!{0$y!zD,!z0+2!zk'!s%%;O1S4IO1S4JO1S4KO1S4Lg02@MS4MQ4DQ4G!s]$5g02Ae!t[-:!t`,O3S4Np!v7,4Q!tV+6!tV&3RO2Q!t#$C4S4O!t#$N!t#+DM!t#-;!t+,!v=%!vI&4g02E\S4P!s:$!#?f$!v{$Fa!sd-<!si,!sd%!vN&4Q!s_%8!#BG/3g02H0!se-=!sj,!se%!uX&!se'9!#@N/3g02I?!se->!sj,!se%!u>&!se':!#<}53g02J!{H/?!sp,!sk%!uE&4Q4?!sn&<!#<I53!}L%!tt%1C!%-%4!s}$!#['%!#On$}!t=$O1!#Ik,Q1N!s;1!#n=%!sS,!sH1!#A6&!s}/Z!s}64O!s}:!sS'!sH1E!s}0!#X$$2K]S4Q!tT+!tH1!t6$!si+Q4M!ss-I!s5,!#IX,!tl+25!sF-!tT0!u?2!uW+H!s>-G!s5,Q3o!#MW/Q1p!sO1!s5'!#@r&!sn,!s$9!#^f?2@!#^f$2?!#^f7!s=&!#^f&2B!#^f$2Bp+02A!#^f6!y&-A!y&7B!y&:B!y&+B!y&BB!y&7B!y&:B!wT+B!y&;Q!x}%B!x}@B!x}+B!x}1B!x}B!tO4!u:2!x}1B!x}1B!x}<B!x}1B!x}2B!x}>!wW2C!wW:C!wW+C!wWBC!wW7C!wW:C!v-+C!wWBC!wW@C!wW+C!wW1C!wWB!tO4!u:2!wW1C!wW1C!wW<C!wW1C!wW2C!wW;!}TAD!}T&C!}T9C!}T1F!}T&Fp+02E!}T=!xD$E!xf:F!xf+F!xfBF!xf7F!xf:F!w=+F!xfBF!xf@F!xf+F!xf1F!xfB!tO4!u:2!xf1F!xf1F!xf<F!xf1F!xf2F!xf<!w@5G!w@+G!w@BG!w@7G!w@:G!uo+G!w@BG!w@@G!w@+G!w@1G!w@B!tO4!u:2!w@1G!w@1G!w@<G!w@1G!w@2G!w@9!|~AH!|~&G!|~9G!|~1J!|~&Jp+02I!$0E=!xO&I!xO+I!xOBJ!xO7J!xO:J!v~+J!xOBJ!xO@J!xO+J!xO1J!xOB!tO4!u:2!xO1J!xO1J!xO<J!xO1J!xO2J!xO:!vi2K!vi7K!vi:K!u@+K!viBK!vi@K!vi+K!vi1K!viB!tO4!u:2!vi1K!vi1K!vi<K!vi1K!vi2K!vi7!|8AL!|8&K!|89K!|81N!|8&!{c$M!#:8<!ud$M!wx7N!wx:N!vO+N!wxBN!wx@N!wx+N!wx1N!wxB!tO4Z!t}1!wx1N!wx1N!wx<N!wx1N!wx2N!wx8!vR2O!vR:O!u%+O!vRBO!vR@O!vR+O!vR1O!vRB!tO4Z!t}1!vR1O!vR1O!vR<O!vR1O!vR2O!vR5!{JAP!{J&O!{J9O!{J1R!{J&Rp+02Q!{J<!un%Q!wa:R!v8+R!waBR!wa@R!wa+R!wa1R!waB!tO4Z!s2-!wa4R!wa1R!wa<R!wa1R!wa2R!wa6!v;5S!tj+S!v;BS!v;@S!v;+S!v;1S!v;B!tO4Z!s2-!v;4S!v;1S!v;<S!v;1S!v;2S!v;3!ztAT!zt&S!zt9S!zt1V!zt&Vp+02U!#@R?!uc$U!uy+U!wJBV!wJ@V!wJ+V!wJ1V!wJBV!tO+V!wJ-V!wJ:V!wJ1V!wJ<V!wJ1V!wJ2V!wJ4!ud2W!ud@W!ud+W!ud1W!udBW!ud+W!ud-W!ud:W!ud1W!ud<W!ud1W!ud2W!ud1!z-AX!z-&W!z-9W!z-1Z!z-&!u>$Y!z-<!vs%Y!vs@Z!vs+Z!vs1Z!vsBZ!vs+Z!vs-Z!vs:Z!vs1Z!vs<Z!vs1Z!vs2Z!vs2!uD2[!uD+[!uD1[!uDB[!uD+[!uD-[!uD:[!uD1[!uD<[!uD1[!uD2[!uD/!y7A\!y7&[!y79[!y71^!y7&^p+02]!y77!vS-]!vS+]!vS1]!vSB^!vS+^!vS-^!vS:^!vS1^!vS<^!vS1^!vS2^!vS0!ta2_!ta+_!ta-_!ta:_!ta1_!ta<_!ta1_!ta2_!ta,!x4A`!x4&_!x49_!x41b!x4&bp+02a!#AC8!up+a!up+a!up-a!up:b!up1b!up<b!up1b!up2b!up-!t45c!t41c!t4<c!t41c!t42c!t4'!v|Ad!v|&c!v|9c!v|1f!v|&fp+02e!|2<!uC+e!uC1e!uC<f!uC1f!uC2f!uC'g02M4!s>,g!sw$Q1VQ3tg02M[S4Rg02N;S4SO1g02NgS4TQ!s3&OGS4UQ23!s3%eS4V!s3'PCS4Wg02PgS4X!s;'QRS4Yg02R1S4ZQ4Zg02RQS4[g02S1S4\!#r5$S\S4]Q23!#}@&O2S4^g02T?S4_Q!sA%2|O2S4`O4g02TfS4aO7g02UFQ!t;&Q4[O2S4bg02Uhf0f2g02VZS4cg02W4S4dg02WTS4eO2S4fQ1QQ!s9$X4f0f2O2Q4eO3!s7$`!tW$Mf1O3O4S4gi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!wG$!$#W%2|O2f0i247__arith!sI$4i257liafas!sZ%5!wC%Q4R!w+$Q!w4&Q!w/&Q!w&&Q4W!uc,YQ!vn$Q4[Q!vd$!vD&1MO2S4hg02Y?S4i!s<&3oO2S4jO4Q4aO7Q4bQ4g!uE%!u9%!u0'!yc$3oO2f0!tx%!tm%O5!z=,!yD%!y~%!yt/h!z;$3p!$A-&p-0!w|$3!xP%YfS4kQ4Sg02ZFS4lg02[2S4m!sD%[[S4n!u;$;O2S4oQ!s?$Q!s:&5O2S4p!s4'4O2S4qO3S4rO3g02\DS4sO2S4!v^+O3Q!zn,]0S4u!t4%]NS4vQ23f2O2S4wf1Q!s5%3O2S4xO4S4yQ!{5,]lS4z!w69!s=:!wd>g02^PS4{!wi$2!{J+|Q4_Q!w^+S4}g02_3S4~Q4Z!x^D!ss%!$gL%2S50Q4_g02_US51!sG$`Q1<O3S52!t-&O8Q!t$+!u98g02`8S53!uUTQ4hQ4i!ta'3O2S54!uK'55!saA54Q4_Q50!ts'7!tsBQ!tn9g02`\S56!sB7f5O6S57Q4}!t+-!u]:!t}J!vr'S58O7O8O8O8!|e;i264__x!%y\$6i274__x!#8>$7i284__x3!s4$8i294__p!sP%9!|P/Q1Gf!}-%S59Q1Gf3!|y$S5:!||%!#8Y'f!xy$;!sV$f!$bD&f5!sY&!#9,0!{_$5<Q5:!}k+!s+1126!s+$7!s+$8!s+$9!#`~+!~V$i!~V%!~h-!s8%!s2+!#:+%iO1f1f2f3O7!#5[&:1H!s1$:!#:g2g!#:g0gO!$P;&p+02bQ!&5[6!t1%!#Q}+g02a@S5=!z[$Ap+02j!s{%D!#RP4!sL&E!sL-!#Rv0IQ1Mg02bSS5>!sK-!s@,coS5?!s@1!#T#&!sX+Q!sH0D!t/7eLS5@!t/8fiS5A!t/:!sX'Q!sH0!u802!t5,f0O2S5BQ1Gf0!tU,2O2S5C!wN,46!vW,lO1f1O3S5D!w[%5DQ3!sX$!y>%i2;1i!y1$;!t9,!t/+!#I<,S5E!t/4E!t/0F!t/&F!t/0!t&,!v/-hGS5G!ue-GQ!s5+!$WZ72idS5H!sW1H!sW@kBS5I!sW1I!sW6Ig02l\Q3^O1S5Jg02m9S5K!s^1!s5'Q3^O2!s$=!#E;@j!#E;%i!#E;8i!#E;0l!#E;%lp+02k!#TX;!|//l!|/Hm!|/;!{P&m!zy0!{[&m!{}:m!{}+m!{};!{F&!s}3A!s}:!sS'!sH1!{s3!{Q;o!zH'L!x$&L!zH:23Q!{4;!sj+M!sj&M!{4B!zx&m!{/1m!zV8!zs&m!{&1!sR;I!sR1I!sR6IQ5J!z_&m!zn1m!znE!y78n!y7Bn!y77n!y7:n!y7+n!y7Bn!y77n!y7:n!y7+n!y7P30!xK'N!vI&N!y7T!sj,O!sj&O!y7In!y71n!y7?n!y71n!y7?n!y71n!y7<n!y71n!y7B!#4}@n!#4}%m!#4}8m!#4}/30!#4}$30p!|p$!#4}A!w,'!zF?31!zF6!s;-!zF031!zF'!sH'!zF;!s}4A!s}:!sS'!sH1!zFK3!yZ'P!wX&P!zFU!sj+Q!sj&Q!zFH!ty'G!s5,!zF<!sR-H!sR?I!sR1I!sR6!zF,!sO-!s5'!zFA!xg22!xg72!xg:2!xg+2!xgB2!xg72!xg:2!xg+2!xgQ4!w{'R!uy&R!xgU!sj+S!sj&S!xgI2!xg12!xg?2!xg12!xg?2!xg12!xg<2!xg12!xg@!#4,?32!#4,$31!#4,7!s=&!#4,'4!#4,%4p!|F$!#~\:!yI%4!yv75!yv:5!yv+5!yvB5!yv75!yv:5!yv+5!yvQ7!y2'T!w0&T!yvU!sj+U!sj&U!yvI5!yv15!yv?5!yv15!yv?5!yv15!yv<5!yv15!yvA!xP26!xP:6!xP+6!xPB6!xP76!xP:6!xP+6!xPQ8!wd'V!ub&V!xPU!sj+W!sj&W!xPI6!xP16!xP?6!xP16!xP?6!xP16!xP<6!xP16!xP>!#3F@6!#3F%5!#3F85!#3F08!#3F%8p!|,$!#3F;?!v{&!y_89!y_+9!y_B9!y_79!y_:9!y_+9!y_Q;!xs'X!vq&X!y_U!sj+Y!sj&Y!y_I9!y_19!y_?9!y_19!y_?9!y_19!y_<9!y_19!y_?!x95:!x9+:!x9B:!x97:!x9::!x9+:!x9Q<!wM'Z!uK&Z!x9U!sj+[!sj&[!x9I:!x91:!x9?:!x91:!x9?:!x91:!x9<:!x91:!x9<!~pA:!~p&9!~p99!~p1<!~p&<p!{l$!$6x=!yH%<!yH+<!yHB=!yH7=!yH:=!yH+=!yHQ?!x\'\!vZ&\!yHU!sj+]!sj&]!yHI=!yH1=!yH?=!yH1=!yH?=!yH1=!yH<=!yH1=!yH=!wb2>!wb7>!wb:>!wb+>!wbQ@!vv'^!tt&^!wbU!sj+_!sj&_!wbI>!wb1>!wb?>!wb1>!wb?>!wb1>!wb<>!wb1>!wb:!~&A>!~&&=!~&9=!~&1@!~&&!sY$?!#=t<@!vw&!xq5A!xq:A!xq+A!xqQC!x,'`!v'&`!xqU!sj+a!sj&a!xqIA!xq1A!xq?A!xq1A!xq?A!xq1A!xq<A!xq1A!xq;!wK2B!wK:B!wK+B!wKQD!v_'b!t]&b!wKU!sj+c!sj&c!wKIB!wK1B!wK?B!wK1B!wK?B!wK1B!wK<B!wK1B!wK8!}<AB!}<&A!}<9A!}<1D!}<&!s3$C!}<=!wa'!xZ8E!xZ+E!xZQG!wn'd!ul&d!xZU!sj+e!sj&e!xZIE!xZ1E!xZ?E!xZ1E!xZ?E!xZ1E!xZ<E!xZ1E!xZ9!w45F!w4+F!w4QH!vH'f!tF&f!w4U!sj+g!sj&g!w4IF!w41F!w4?F!w41F!w4?F!w41F!w4<F!w41F!w46!|fAF!|f&E!|f9E!|f1H!|f&!u8$G!#F$?@!vv&!xC&H!xCQK!wW'h!uU&h!xCU!sj+i!sj&i!xCII!xC1I!xC?I!xC1I!xC?I!xC1I!xC<I!xC1I!xC7!v]AL!uq'j!so&j!v]U!sj+k!sj&k!v]IJ!v]1J!v]?J!v]1J!v]?J!v]1J!v]<J!v]1J!v]4!{xAJ!{x&I!{x9I!{x1L!{x&Lp!z0$!{x5!wl>N!w$'l!t~&l!wlUO!sj'm!sj&m!wlIM!wl1M!wl?M!wl1M!wl?M!wl1M!wl<M!wl1M!wl5!uoAP!uo'n!sm&n!uoIN!uo1N!uo?N!uo1N!uo?N!uo1N!uo<N!uo1N!uo2!z[AN!z[&M!z[9M!z[1P!z[&Pp!y@$!z[9!v~:R!v~'!$Hn%5o!v~IQ!v~1Q!v~?Q!v~1Q!v~?Q!v~1Q!v~<Q!v~1Q!v~3!u%5R!u%1R!u%?R!u%1R!u%?R!u%1R!u%<R!u%1R!u%0!y#AR!y#&Q!y#9Q!y#1T!y#&Tp+03SO!$V,=!v%%T!v81T!v8?U!v81U!v8?U!v81U!v8<U!v81U!v81!tS5V!tS1V!tS?V!tS1V!tS<V!tS1V!tS-!wcAV!wc&U!wc9U!wc1X!wc&Xp+03W!wc@!uS$X!ub1X!ub?Y!ub1Y!ub<Y!ub1Y!ub/!s}5Z!s}1Z!s}<Z!s}1Z!s}+!v_AZ!v_&Y!v_9Y!v_1\!v_&\p+03[!v_@!t}$\!u41\!u4<]!u41]!u4+fA!%77$!s9$!$Yn$!$M|'4kQ4SQ4l!$V~0:O2S5p!s:1!%[P$O2Q4qO3S5!s'$rQ4sO2!$W++S5s!$Zi+!$VY'!$V=YnWS5!tx$54Q50O3g02o:S5uQ4|!$Zu'!$S>A5!sHC!$U9C!$TV,S5v!$SQh!u6+S5w!$SQB!y-$6!s+$7!s+$8!x&,!#L5&!$`]$!#;N$xQ5;Q1GQ1Mf4O2S5yQ1OQ5<Q1Gf3f4O!#;`-!s+/!$RV1f0!%=O$3_!$u$,!y[&_O1p+01Fp+0!sJ%VO6!$R>&<;!$`s%_de!$ab$<!zf+!#E,1^!sw+]!yP%z!z{&z!#=X%g02oa!|?%!%pt4!sp/_O1O2S5{p+01[fBO6!%cX'!sa0!%dz9g0315S5|Q5{O1O7!wl$Cg032CS5}!t60!&]1$5~f1!}e$000i2=1j!w\$=Q!#Gh15|Q!sP%S60!uO%60!#@%4=!}E%p-0!s%%!xJ,!}T0t!}]:JO2!s71IO2Q5rO3O3!}O2!$aW+Q4u!sQ$!s+%vQ2!y,$S61f2!s5&5O2S62O4f1Q4xO4!}|_Q!}w%!$^d%7O2S63!~&$Q5u!s<'aO2S64!~0K!}-:!$^C87O6S65!s[R8O6S66!s[R9O6S67!v&A6!$_-$!$c0'0!&41$3S68!$a@'!$aDF!$buDg033WS69Q!#6;+S6:!w%J!x>G|Q6:!x3%63!x$Kv!uNe!#68,6;!#72h!wB+S6<!#72&!#78Ri2>4__x4!s4$>i2?4__x5!s4$?!s+$9i2@4__p!#=|$@i2A4__p!sp%A!~[<!#8,'3f2O2f4O3Q1Of6Q1Of7Q1Of8Q1Gf5!#E@/IQ1MQ25f2!#89$!si,4Q25f!~9$O2f6O!$qi$Mf6!s['f6O2S6=Q1OQ6=Q1Gf6!s~$S6>!#9#9!#99C!s+$>!s+$?!s+$9!s+$@!s+$Af0Q3]Q3\Q3[!#9V2bO!%PD%3b!'lD%p,2h0p+01Ip+!%eb%\p+02]p+03Yp,3Hn0O>!$qu,<!#7-'!sa$O2S6?Q1G!&ZB$!uN%@O2g034:S6Ag034[S6Bg035dS6C!#92%_g036kS6Dp+03`g0380S6E!zJ$kQ23Q32!s/'!%oC&!s5&9!s51j!s50!uP%a!s6,Y!sE1Z!sE14O!sU2p!s62H!sV2M!sF2i!t,1}!sE0p,2ex!s1+b0!s1+h!s1,n0Q4R!|R$O3!s$%S6F!s1'!s$5g038MS6G!s0$9US6!to$bp+03c!w9$:cS6IO4S6JO3S6Kg03;hS6Lg03=1S6Mg03=Qg03>CS6N!%vt0!s%kLO1S6OO1S6PO1S6QO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kg03?LS6lQ1MO1O4S6mQ4kQ6BQ6LQ!v1$@US6ng03AGS6oQ6oQ!v:;!sw%pO1S6qO1S6rO1S6sO1S6tO1S6uO1S6vO1S6w!si&!s4%xO1S6yO2S6zQ6l!%#z'1O2S6{Q6lQ2|O1S6|O4S6}!tj/Q6nQ6lQ3JO1S6~Q6NQ!t7$70O4S7!y|$!|f$BPQ6zQ1M!tt$4O1g03CYQ44Q!tC$72O4S73!s~4oQ70!t]$L!tX$74!u&'xO1S75O1S76O4S77Q4RQ6BO1O3S78O3S79O3S7:O3S7;!#L_+!%#R3vQ23f!t$$<!#@s_!#JF%!$xN'7=!#::&g03Db!#<TU4Q5uQ4h!#>U&6!#:+B!~:$G!$oR&7>!#8G$f!&ID$g03EF!#7S4!#IZ'cO1p+03ZO2!#6A/4!sl&g03EcS7?Q6JQ6kO2Q!s1&!zl&2O3O1eQ!#65+!sC$mO4eQ6A!x>$KQ6}Q7:!#Fi'Q!#Q08pQ5qO3S7@!#Pb27A!#F:2wf!%+X'O4S7B!x+C!#>k,!#E-P7=!#Cw:4O6S7CO7S7DQ!%$KH`Q4i!#Av%!#R5'4|O3S7EQ4^O3S7F!%$D'!#?dM!${{,5!#cp$G!${[%f3O2S7GQ1!$zH$JQ1Jf!s;&H!%3=+!#=v3!#=^09f0Q3a!#9/%cO!&3c+p+01Rp+02CO5!#<i0I!y8'|!yC,{O2O2!y<4}!y<071Q79!y<0!}h3!}^E!#I+P3O6S7I!#TaG!%-0'7JO7S7K!xcI54Q!%3X+JO!%,m-!xMD!xG'1Of1!$yQ$3oO2S7LO2S7MQ1If1!sz$!x#4!%$>13!%=H%!s2'fmO3!ww970!ww,~!ww771!ww13Q78g03FhS7N!ty$!&|f/!#?Q%O2S7O!z`$7Q4TQ1@O1S7PQ7P!zk$QQ1?Q7PO1S7Qg03GFS7R!tA&aQ1Xf1O!#Ta'O4g03HGQ7P!#5<$SO3!#4P'HiS7Tf0O1Q!#?W$dp+03eQ44!zx,O4O3O2i2B2bs!w#$BO2i2C1z!s3$Cg03If!uc+!#Vp45|Q5~O1S7UQ25Q7O!&]5-7VQ7OQ!#@y-!tH,aO1O4f2!#_^223Q!#^j-!#TB-!s+$61f4!#5:+f2!s2-!#TEl|!#T2&8O2S7W!#O8$!#^-'!#62B!#6TD!#;|E7W!t<3!%6K\!#RO$7EQ54O3S7X!t$+!sa?7X!%6K1!#OdR!#O\$Q!#Nx71f3O2f2O!%>g%f2O2S7Y!#7I%5!#^Y-25!#OP$4O2S7Z!#7L$!$Pe%7[!#Nv$!#N4L!#=q-!#Mu2!#7j2J!#7o&3Z!%3n&!~v%S7\f1Q7VQ7\O!z}1!#7=3B!%BNH7E!yv$!#;C&7XO!#V;+!w4E!vz30!#CA$]!s2$!}J$]f0O2O2O3!v6/f0!uo6!#@y0g03K2S7^!t0&!}~2O3Q7U!#MP,7VQ4c!sQ%!wL%Q7U!v?j!#C~$!#ZV%!}Y'54O3Q4|!vJ\!v;%!zK$0O2S7_f1!vB7i!y<3!vB1O8O=Q1JQ7OQ1MO2g03KOS7`Q7OO1O6Q27Q!#7z-7QQ!#7m'`!'6P%7?Q!#SR$aQ!#SMjbO!#SM?!sE,!#SM$!sU-p!s62H!sV2M!sF2!#SM6bO1Q!#Ri>Q6GO!yd'cp+03dO2Q6IO4S7aQ6zO2!vh$O!#:~,Q!#:r+Q!#:m%7?Q7aQ7!{=$!#s+%B!#=/53!#=/0!#M$'p+03Y!#=x,6!#=x'74!#=x77O4eg03L0!sq%O2O6!s$'g03LQS7b!sV/!#Nq%mQ7;O3O4S7ceQ7cg03MY!s?$!t''`Q7aO!#OH&77!s/'!s8+!#P9%Q!#Pl+m!#O;+!s$'S7df0O4Q!tQ+`!v:$dO4S7eeQ7eg03NhS7fQ!&y],3bQ2}O2S7g!'/i3!sD%34O2S7hQ36O3S7i!sG68O2S7jQ3:O3S7k!sG6;O2S7lQ3?O3S7m!sG51WO2S7n!'?A&!+-d+p!|y'!#LW$o!sa6oO2S7p!sa$p!sU'!sS$q!sS6sO2S7r!sS$!#D%'1S7sO3S7t!sV6wO2S7uQ!sG%v!sG6zO2S7w!'Kj$!tL0x!sS6|O2S7y!'Aw4!u\-S7zO3S7{!sd522O2S7|Q!sG%}!t,6^O2S7~!'jh-S80!sN6lO2S81!sN12!sN6`O2S83!'{c/84!sN6dO2S85!'uW-S86!sN6hO2S87Q1jO3S88Q3tO2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8CO2S8DO2S8EO2S8F!%I:$YQ7fQ7iQ8Fp+02U!s4$kQ8Ep+02Q!s4$mQ8Dp+02M!s4$oQ8Cp+03O!s4$qQ8Bp+03:!s4$tQ8Ap+036!s4$vQ8@p+032!s4$xQ8!%93$!s4${Q8!%H[$!s4$}Q8=p+02fQ7fQ80Q8<p+03K!s4$2Q8;p+03>!s4$4Q8:p+03G!s4$6Q8!}e$C!s4$8Q3tp+03BQ1VO4!s$A!w+,7gQ1X!#9:+b!#9:kc!#9:@c!#9:1c!#9:1c!#9:1c!#9:1c!#9:@c!#9:M!#LB$!#9:&8GQ6NQ6fO1S8H!'P_27h!vL&!sL&gO1S8I!sL4j!sL1hO1S8J!sL4l!sL-lQ3>O1S8K!sL4n!sL-o!su$pO1!s-$!'I9$8L!sY4p!tM1sO1S8M!sL4r!sL,7!+Z?$8N!sG0uQ!s72w!s~-k!sv4y!sD-z!sv%O!sG0|Q!s72~!tP-6!sX%!+3n/81Q!s723!uP043Q75O1S8QO1S8R!t`385!sT3!sO%SO1S8T!sT47!w/1!#fG&!sU%!'vo$8V!s\&3t!#rz&!s$;S8WeQ8Weg03OCQ8G!|k%4kg03PLS8X!#Se$PlS8YO2S8Zg03R5S8[Q23Q8YQ2|Q8HO4Q4kQ8ZQ!s=+1LQ8I!s=537Q8J!sT6!$&y%8K!sB6UQ8L!s=6nQ8M!s=6rQ70!s=6v!s=9yQ6k!s=6{Q6z!s=521!s=81]Q76!s=6k!s=9_Q8R!s=6cQ8T!s=6gQ8VO4Q4RQ8ZO1!#3,<!s$%S8\O3S8]eQ8]Q7f!yJ$IQ1MQ3!xW$^Q1GQ32!&t,5!s%~!s%^30!&q`&!s$'S8_!s93!sG3`O1S8a!sLA!s$CS8bO1S8cO2S8dO!$>P0!#9X&O2S8e!vo$!#9i&!sV%fO2S8g!sY1!'=7+8h!sY$9!sY0iO2S8j!sY&3k!sH$!'4R-[O1S8kO2S8lO2S8m!t'0!#:c$d!t+%nQ1G!s8,Q1KQ!v-%oO2S8pO2S8q!sc1!':-+8r!sb$Y!th0sO2S8t!sY1Z!t>-u!sZ$!s8'Q!t6%vO2S8w!s[0!#<%$!s[&xQ1G!s8,!s[&yO2S8z!t81p!s[-{Q!%cb&!uP'12Q8b!wt%|O2S8}O2S8~!sh1H!sh,90Q!%qG&!sh$3oO2S9!s@$!xO1!#=M$!s[&3!tz$M!tz094O2S95!t81!#aB+96!t7$i!vg/97O2S98!sY1}!t6-9!sZ$}!t61:O2S9!$Q3/!#FO$2S9<!$$\$exQ1kO2S9=O2S9>!sQ2b0O2S9!$%/%b0!tY&@O2S9A!sQ&!$%M,!tB%BO2S9C!so2n!so$D!sQ%n!sQ'EO2S9F!#Fe$9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9NO2S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2Q7fQ8^Q8d!#lwx!#dDE!#Yo%!%|K'!#4R@V!#3I99VO2!#lg&!xQ$WO!s{8f!sX,XO2O3Q4i!#y@+Q7I!#e]-!#d0J54Q9WO3S9YO!#n-W!xg$JQ1JQ9!%@x$Q9XO2S9Zf0O2f1!$3/-1!uT&[!#nF93N!'3&'p+02I!#n92!$@L+!xUp7I!xoY!$<P4=O1O3S9\!wX+C!$<Q0!su?9YQ!&&j'!}3%]!wWQB012@!v=,!#rh$O!#rk%KO2f2O2!#gJ$9[!t0$!wJ5!s+$@f0Q3MQ1IQ9Z!'Q`-!wa14!#`~/4!}@$gQ9U!s/$eQ8f!}Iy7=!{M155!v<IS9^!zp,7>!zV$5;!ux5S9_f0Q3Z!#=@'p+02G!zG~!zGg!#~_'!#3H$W!~y%_Q!zGY!{>%!z<+S9`!z?c!#k;$3WO2!zG1f!#;8&a!zI?YQ3U!wU2!z;7jQ9T!s/$hQ8i!#k#%9^Q!x>%T!#A}'p+02H!x>~!x>vR!x>D!wilR!wi1!w_ASQ3O!vv2!w_7mQ9SQ7fQ3kQ8l!$'8y5!~t[b!~t,5B!~t>cf0Q3m!#H9'!$-I$!y\9!yYs!$+bLl!$+b+!~JP!#9k%k!$,I^If0!tO%!~7'k!#={:k!vd?!yJ&qQ9R!s/$nQ8pp+01O!$Wb;!$8$15pQ7@O3S9d!$8$29e!$%x2!$%[$f!s633!s622Q4x!#b@%!$WDk[O2S9f!#wU$!$WD+qO2S9gO!$&0H!#ChE9f!srJ!|f;7!$5:Q6O6S9h!s[;6!$S'A9g!$S'09i!$WJ$S9j!{5VoO2S9k!sr+l!$'1W!#61&B!$SC9!#v}%_f2O3Q7Y!&7s%!$S?+Gf4!$S:/Gf!th'm!$'$K!$R&Jf!$R&'f!$'4$Mp+01Up+02FO9!|t6tQ9Q!s/$rQ8s!#;y2f!#U6'p+02E!#;y@23Q!$Ao4!|m3!s+/w!$3k/!s2-S9n!s5/!}&E!#67:C!#<ja!}H$20O2S9o!#<m2!$3<\9o!sj+!$_g2!#=[I7!#=a8!#7/$!#WD$GQ7]!'m&$9pQ1OQ5;f!'~H&!#=h57!#=n2eQ3b!%9M'!xt25!y]6wQ9P!s/$uQ8vp+01G!#7S;!#7&4!#6x8!y;'3!y;-!s2-!$:6$!sa?!s<,xO4S9q!sd1O4S9r!#7se!y>+11Q1!+F_$9s!#7x-2<O2S9t!#7xms!#7xz!#7]]t!#7]/!{=3lO8S9uO8S9v!#6}s5xQ5<!#6s53!$__$9!+CW%S9xQ!#6o0S9y!#6rPdQ3cQ3b!#bj%fO!&FY+!#cZ%!#6r%Ap+01E!|;%!#6r6zQ9O!s/$xQ8yp+01C!|;G!zlh9s!#?V'!zQ5!wcv!$<''2!#[Q%3S9zQ!w?[!w++!w?,!wR+!w?+I!w?=~Q9N!s/${Q8}!#;3&bQ9cf0!#gU+!&_z13!&_z%!sD,fo!#Il~!#Il,58!#I:W|!$O]cp!#I:,|!$OW@!v3'!v?0n!#IG692Q9M!s/$0Q91!wD6!w4'!&]R%!s5'fp!w5p!$SP,7J!v?P7MQ59!v&?!yE,!u4=!v&&5Q9L!s/$3Q94!uH0!#A}7!#:u52!s65w!#:t${!$N{2!s2'!#iyv!#;&$3PO2S9|!#hZ1C!#;5h!%0K355!$]GZ1OQ1I!$En$f2O2Q7YQ7Y!#HM?!xM&!#r1$!#4$-O2!#8V,!sE+fxp+01!#AZ1!#8+1!xWE!xA+9n!x0h7C!#V@F!#8_'!#8a-u!#EgUB012Ai2D4__p!$zB$D!us6!#F%$I!$Mm$O2Q1Of4!#=]-Gf2!#MM12Q8o!$atB!#91-!s+$D!#97/I!w{7O!%Y8+!x822EO8!}t68Q9K!s/$6Q97!#MK2a!$RL-2F!#MK^9{!#Lj~!#Lj?9g!#L_1S9}!#3#X!#]-$CO2!yz$g!#Lj~!#Lj$!#L_$1IQ3C!$hd&!#LfK_!#SZ0!x70!#Lf59;Q9J!s/$9Q9:p+01S!#Lf]w!#LB79q!#\ei54Q6!#D&&!#\OJ!#Yl-!#7hY_Q!%6'4!#Z$~Q7]!$^?$!#3V0!#I~&Q!$^J$3O2S9~Q!#Yyp!#Yo&!#Z'+!#Yy&2Fp+03]!#El69>Q9I!s/$<Q9=!#D{x!wkA^!$#&=!#jeJ!#Ds'Q1I!$<N&!#~<'!#jn6f0Q!,{7%Q1rO2!s0$p,3Hex!#jr~!#jrV1rO2S:!&uS6!#HaJ1!#juc1r!#Ha+1k!#Ha=!w@%!$1n&:1!vv<!z;&AQ9H!s/$?Q9@p,3Hb0!#Ee2!s%+!#k,0g03RU!s-%S>!t|$LO2Q4oO3Q9d!%CV3!#5R8xf2Q!%C@&!s8$61f5!#a0N!#DnE!$-a$6!#ZE'4O2S:2O3S:!%>HJ!#6ZGg03SgS:4Q!#;:'1LO2S:5Q:!$Mo$!%?bN!t@@63Q!%NR-!#[LY!#ZpB4|Q4iQ!{]+S:6!#=B1!$nuX!s+$?!{L0!s%/!$2F'4!&{`&!$o@'!+r8'f5f!x2$7O2O2f3O3Q1G!sV%Q!%?K$If4!|?-4!$-g0!#8;H!%>F/f0Q!|W$h0!#81-!#OH&!|p&2b0p+02`p+02ep+03_!}+&:!}+6CQ9GQ7fQ6?Q9B!#Ri16@!t9$f5!#5^~!#5^,6<!#=/1!#V2X^!#V2,o!#4O96?!uQ8!v3&FQ3t!s/$DQ9E!%A[$!#MP;!#4B9Q4o!#4'L!#B@%5Q4x!#BW-wf5!sH24Q62!#xKH!#m'\!#AZ+65!#4@g9fQ:2!#CtQ!#31:!%Pk;6!#xkR:O6Q!#wy&!#6ugQ:!#6Z%!#{-4!#E;&!#4SaB!#EI,B!#R&9!#4n+OQ7Y!$|W$!%L8'f2O2f5!#Eh$8Q1Of9Q1Of:Q6>!#Eh&!%MN'Q:7!%L]'f4!#RM6!#4gO!s+$!#Rk3!#F6&6@!#y45!#5=1p,2n0f5!#FE/2aO=!}u2!$e/D!$e1%!$IZ%g03TJS:8!$e3%c!$e3kdO!$e3?!sE,!$Ov+!$e3-!s6-H!sV2M!sF2!$e36d!$e3Me!w$%!$e3%:9Q6fO2S::!#Kh$::Q8!,SQ%!$O%,:8Q:9Q6gO2S:;!sO&;!sO>hO2S:<!sO&<!sO>iO2S:=!sO&=!$1}$!sO8jO2S:>!sO&>!z_$!sO9pO2S:?!sO&?!tI>qO2S:@!sO&@!sx>rO2S:A!sO&A!sO>sO2S:B!sO&B!#j-$!sO8tO2S:C!sO&C!'<%-!sO2uO2S:!'5q%:D!tI>vO2S:E!sO&E!ul>xO2S:!'5b%:F!sx=75O2S:G!sO&G!#Jh$!sO78QO2S:H!sO&H!tI=8SO2S:I!sO&I!tI=8UO2S:J!sO&J!sO'!$f`DO2S:KeQ:Keg03UOQ:9Q4kQ8Xg03VYS:LQ23O2S:MQ8[Q!s4$Q6fQ8cO4S:NQ4kQ!s@0g!s@&O!s@4h!s@&P!s@4iQ8kO4S:Q!s@4jQ8oO4S:R!s@4p!st&S!s@4q!sZ&T!s@4r!s@&U!s@4sQ8|O4S:V!s@4tQ3!sZ$W!s@4u!st&X!s@4v!tj&Y!s@4x!sZ&Z!s@375Q1!uz$[!s@38Q!st&\!s@4S!st&]!s@4U!s@&^Q4RQ:MO1S:_!#5=<!s$'S:`O2S:aeQ:aQ7fQ2!#Uv'M!#5[%gp+03hQ44f0O4S:!&NC%:!&NC&S:ci2E1xpB112EQ!&4$$!si:!%-Q$!sn%!&IW%:dQ1KQ8_O1S:!+t\$:f!sq%S:g!stA5!so%!&@u%:h!so$aO1S:i!so%j!so'k!$]#$:lO2Q23Q!%q91gO1O2f0O2Q:cepB012EQ7fQ:gQ:l!#SB$W8!sW'7!tJ$!sW,f!sW/k!%7S$g03XL!sW'=!sW2j!sW'!#<}&!uZ2g03Y`S:m!#<d%e!#<dkf!#<d@f!#<d1f!#<d1f!#<d1f!#<d1f!#<d@f!#<dM!xN%!#<d'n!z9%3S:!&6M%:!&6M,!z16:mQ:n!z&-3S:p!s_&pQ!yz%!s_@5!sZ%q!sZ&qQ!ye%!sZ&!#6Y&S:reQ:reg03Zf!ws&d!wsle!wsAe!ws2e!ws2e!ws2e!ws2e!wsAe!wsNf!wx$!ws&Q!#4B144Q31!s=6!%{t%:e!sB65Q:iO4Q!#4j'2S:seQ:sQ7fg03\!%|s&dQ:nQ8[g03]9S:tQ4dg03^@!%aH%!%W/&3S:uQ6MO4S:vO4S:wQ3tQ!%Pe:!,U\$:x!sD$!'MR$!$cy&!sP2!'Rw%!%X<&!$&k%!~7$CQ7f!yf'xO!$dC$JQ:x!sT2!$#5=!%\hf!%\-KhQ4iQ7E!#d#'!#}IX5;Q!%[Y$1MQ7HO!%[CMh!#qx01W!$V^$!#}1;Q!#O/-!#qd4w!#qR34!#qb36!$>Y%!$OKf|Q9f!#Tnh!$=,<9}Q65O!%}Yf_!$P76!s[?7FQ4i!'_K+!#TW]!#xZ6!#T<%!%R5+!#aa'!#ro$Q!$]E$1f4!$]D&!-_1$5y!|d&7Z!|d2!#T0Q!#yJ,`!#s'5h!~N+!zd3O!zd$p+03_!#s43!~L&MO2Q7`Q:xO1O6!#9Z+!%Ky$:nQ6zO2S:y!%H|$!#3,'y!#3[3eg03_GS:zQ:nQ:uO2eQ4dp-0g03`MQ:tQ4dQ:vO3g03`j!#5r,g03ao!sF-S:{O4Q!sm&{O2n010!s#$20101eQ:weQ1VO4g03bL!#6b-4kQ8X!so%O2S:|Q:vQ4RQ:|!#6]$}O4S:~eQ:~g03cVp,2fxQ29g03dcS;0Q6ZQ4kQ4dQ6M!s/@RQ4d!%-K+S;1Q4RQ1?Q8!,}k$;2Q8\Q:`Q:!#7Q$Q!#<RdgO!#<R?!sE,!#<R$!sU-p!s62H!sV2M!sF2!#<R6g!#<RAS;3Q6G!#<S%hp+03iO2Q6IQ2?!&C_%eQ2Ag03fFQ6lQ2BO1S;!%2J$YQ6N!#<O$!s4%8K!s/'H!sF-:!sF+6NQ4;!s4,{!s/&72!sF-K!st,I!s/'L!sF,6P!sF+7!tS'8T!sx46!sJ3!s8+!sJ+8J!s/'R!t,-Z!t{/6[!s40\!s4'g03gP!|O$:O1S;5Q6oQ6kQ6lg03hYS;6!%yv'O!uQ-6^!st,og03i7g03j@S;7Q72Q70O3Q8M!sW+8V!s`-a!tV0b!s40c!s40d!s40eO!{D$!{A$3!s$aS;8Q4Rg03jlS;9O1Q43Q8U!t<%:MQ!#T['!#TJ'!#T9'!#T$'!#So'!#S^'!#SM'!#S<'!#S''!#Rr'!#Ra'!#RP'!#R?'!#R-'!#Qu'!#Qd':^!s/&!#DQ-8|!#DQ<!sB85!s=9:!s=9;!s=9I!s=9J!s=9K!s=9L!s=86O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=%!#YpF!s$c!tJ$tQ:uQ4RQ:!,lg$4R!#=C%:t!%a;$!s@%Q4kQ8X!s%'Y!#`k$;:Q:LO2S;;Q8YO2S;<Q8[Q!s4$!s/$:Q:LQ8[!sV%!#Mn$O4!%b5-2O4Q4RQ;<O1O3O9S;=Q7dQ4c!#a}$l3S;>Q4T!%_U$2S;?!s|$!s9+Q!sU$O4S;@O2Q1QQ;?g03m=Q29Q!#>v%eQ;1Q;2g03n?Q2?!#>@$g03o!w2$;3O2Q:}O5Q!%`b&8Q;@O3dQ4fQ4cQ1=Q1XQ2?O1S;AO2!/1_$f1f0OL!&Y0-g03olS;B!#Tr%g!#Trkh!s6,!#?F6!sE,!#?F$!sU-p!s62H!sV2M!sF2!#?F6h!#TrMip+03j!#Yg&;Cg0412Q;=O1S;Df0!%P7%6Q15O1S;EQ!+6r%427S;Ff0g043?g044HQ8\g045QO2Q;DO2O2Q6MO3S;G!%Pu%1Rf2f!x{$H!%]x%i!%mN'000i2F1rpB112F!w_$46US;I!#Ec%fQ;CQ;=O4!&^%4g!#AH%!-&@3!%R2$!uG$7Z!uG&JO2O1g048]S;KQ;C!s_$g049e!sG&LO3!&^Z%!#[0$i2G1RpB012G!&_Z1!yK+h!yKli!yKAi!yK2i!yK2i!yK2i!yK2i!yKAi!yKNjp+03k!yK+MQ!yA,;EQ!xa+!xX+j!xX/!xS+Q!xN+gQ;M!xN:h!xN&g!xN:MQ!xD%Q;KQ;!#HK$Q!x54!x0%!&db@i!t7&h!&db8h!&db0k!&db%k!uU$!&db6!y<1j!y<lk!y<Ak!y<2k!y<2k!y<2k!y<2k!y<Ak!y<Nlp+03m!y<+N!y<Cl!y<BiQ;N!y<:!+&w%3i!y<:N!y</!|{%!y<5!ww0k!wwll!wwAl!ww2l!ww2l!ww2l!ww2l!wwAl!wwNmp+03n!ww+OQ;Df1!ww51Rf3!%I'$!w}$m!w}BjQ;O!w}:k!w}&!-6'11!w}'O!w}/O!ss&!w}1!~3Am!t/&l!~39l!~31o!~3&o!u~&!~34!y4+m!y4ln!y4An!y42n!y42n!y42n!y42n!y4An!y4Nop+040!#l\&;D!#`=%!y136!y1,40!y1B!#u@&n!vmlo!vmAo!vm2o!vm2o!vm2o!vm2o!vmAo!vmM40p+041!|{+P!|1:!+'&%3!+'&14!|1'P!|1/P!sP%!|13!wk57!wk-1!wkBn!wk&o!wkk40!wk@!sE-!wk$!sU/p!s62H!sV2M!sF2!wk6!sE$!wkK1p+042!wk+Q!wk:o!wk&!-@31!%q=&;Q!wk/Q!sP%!wk0!#4t?41!t,%40!#4t7!s=&!#4t&43!#4t$43!u2&!#4t4!xz19!xz-3!xzA41!xz%42!xzl3!xzA3!xz23!xz23!xz23!xz23!xzA3!xzN4p+045!xz+R!xz94!+$d%4!+$d18!xz'R!xz/!}7%!xz2!w7/2!w7&3!w7l4!w7A4!w724!w724!w724!w724!w7A4!w7N5p+046!w7+S!w7:3!w7&2!w719!w7'S!w7/S!sP%!w7-!}1A5!t'&4!}194!}117!}1&7!u0&!}15!xF'4!xF&5!xFl6!xFA6!xF26!xF26!xF26!xF26!xFA6!xFN!v<$8!#?/'!xC8!'}r%4!'}r1<!xC&!v[%6!v[l7!v[A7!v[27!v[27!v[27!v[27!v[A7!v[N8p+049!{{+T!{C/T!vP%!{C0!vw37!vw&6!sH$S;U!vz+!#^q$BO1S;V!sH,O3S;Wf0!{&$E!su&!s[3!wW+7!wWl8!wWA8!wW28!wW28!wW28!wW28!wWA8!wWN!~,$:!wW+XQ;4!wW+X!vf%4RQ;9O1!w\>8!w\&7!{U1>Q!wQ%!s=%!#=-&ef0O1Q;Wg04:iS;YQ16!s8$16f1O!-TM'6f2O1f1!#Sx$!&]'$4;GS;Z!&}T$Q!s/$1O2O3S;[!t#%!$&n%;Z!#`8$!s/%0O2!sh%16f3O1!sA$!tW&S;\Q;[!sB&4O1!/ot$!sB%g04<1!#eJ%3f0n20!$#[&12!s-%0i2H2b!#5t$Hi2I2b!+dc$Ii2J1n!s1$JS;]Q!uW4;\pB112H!s+$I!s+$JS;^f0Q1<Q1SQ1<Q2B!-RO$;_Q;!&R|'BO!$Z%&;ZQ1<Q;_!uZ$!s1$VO2O3d!%bz%:S;`!#AV&!su,Q3F!s2%O2dO3Q;!t-$aQ7NQ1=Q;VQ1=!xF5!+#w%4!+#`$S;b!xI+@f0!s?,O3i2K1b!uj$Kf1Q;_f0O6!su59!su&8!y=1?Q;_!s=,O3g04<U!#:s=;!sm&:!#:s8:!#:s0=!#:s%=p+04<!#:s0f@Q7f!~t'!uS-!sp&!+&O04!+&O%4<!tS$O2f@O3Q;]Q!x&2?!x&&cQ;A!x&'?!x&3c!x&,A!x&2d!x&1?!x&-?!x&&AO3S;eg04<oS;f!x/$c!x/8<!wm%;!vH1B!}N&;!}N+012KQ;`Q;aQ!sv&_!sv8=Q;c!v%&!y#$g!sz+C!t8%<!sy2dQ;e!yz'A!sy8>!s_%!'{n1D!y&&=!sv0f3Q;c!yr-!tN/!sW&!tO'f0i2L3Hms!vu$L!v{%Q;Vf0!'AT%:Q;A!s3-!$?{^5w!$;@Y7CQ!$tf/!$gyI5O3S;hQ!&pU/;i!%>s[G!%:B$Q1Of3Q1If2!$tL+Q1Jf2!$|$$3o!$@kE!$}g%!#:U%=O1p+046!$sp%!$@h1!-Hy$!sO$;O1!t3,g04=KS;j!#OF%A!-Pz&n!{o'5Q1n!{o&EeS;kO2S;l!#=_/;!#=_k<O!#=_?!sE,!#=_$!sU-p!s62H!sV2M!sF2!#=_6<!#=_M=!|[$!#=_%g04=iS;mQ;8Q;!/,}$1Q1XQ1Jg04>nS;nQ;7!s_0!&po'4<O1O4!t~,O!uB-O2O1S;of=Q;kO1!#zH%;oO2O6!#j+&lQ;oO3Q!x,+B!x,'r!x,-r!x,-pO2S;q!x,0<!x,l=!x,A=!x,2=!x,2=!x,2=!x,2=!x,A=!x,N>p+04?!#Jt'!x$%p!x$/!tR-1L!wP%rf>Q;p!wP,r!wP/qQ;r!wP/C!wP'v!wP-v!wP-sO2S;t!wP0=!wPl>!wPA>!wP2>!wP2>!wP2>!wP2>!wPA>!wPN?p+04@!wP2s!wP6>!wP-uf?Q;s!wP,u!wP/tQ;u!wP/D!wP'y!wP-y!wP-vO2S;w!wP0>!wPl?!wPA?!wP2?!wP2?!wP2?!wP2?!wPA?!wPN@p+04A!wP2v!wP+g04@5S;xQ;5!w[$!uT+!$@}&!sO$S;yf@Q;v!wb,y!wb/wQ;y!wb/E!wb'{!wb-{!wb-zO2S;{!wb0?!wbl@!wbA@!wb2@!wb2@!wb2@!wb2@!wbA@!wbNAp+04B!wb2z!|41!$\'24@!$\'0O1S;|fAQ;z!wc,|!wc/{Q;|!wc/F!wc&21!wc,21!wc-}O2S;~!wc0@!wclA!wcAA!wc2A!wc2A!wc2A!wc2A!wcAA!wcNBp+04C!wc2}!wcBA!wc4<0fBQ;}!wc+<0!wc/~Q<0!wc/G!-m',eO1S<!wk-<!wk-<2O2S<3!wk0A!wklB!wkAB!wk2B!wk2B!wk2B!wk2B!wkAB!wkNCp+04D!wk1<2!wkBB!wk54fCQ<2!wk,4!wk-<3Q<4O3Q;fQ23Q5|!$r[-4DO1O2S<5!t%&!-2`$2!-rr&!/sI%JQ;nQ;7f0!v/&D!#D@,!sg$O1!#N\%Cf6!t,3!t$-3S<6g04A>Q!t?/fUO3!t{+!/uN$!/W[&!tG&Q<6!tH&C!tH-C!tH'!uP&!sQ%!tL/E!tL+!u$$S<7!u70!u]+!/qN$oO2S<8!tF%f0!t3&E!uU20Q24Q<7!%pL-!vb'9O2S<:g04BPQ!t8/!%lo-!tl/F!tl+E!tl%;!&O~$<;fW!%>{&!sT$!&>=nJO7S<<!#P{'<<!#P>B!vD$OQ5BQ7L!#r7$5;Q59!%A40!y0+E!$aW$PO!sj%4g04C_Q1M!v/1!$m9'1!,3c%1MQ<9O2g04E5Q1MO1g04EV!w$0!%Dp%!v'3!$iN%!v0,!$g'D4`!#S6%!uo;!t`&!,RT$!#Qf,5S<=!%r+3!y{$!%r++!ux,!x0&S<>O4O4Q<>fV!$d811MQ<:O2S<!%3J%<?!ym'J!un/L!$7A$!v=$F>!sF0E!sF&S<@Q3oQ<=!yFY;i!#V|H;!'fn$!#Vn&!yQH!&GY%!#U0'!$fi$f1!#VO5!y_/FO1f:!y\'O5Q1I!v:&<@!$ic&!$jg-!%m|:x!%s-Z!%QTC!$m-,!#[?Y57!$prGhQ!%Sw$!'QP&<A!%i+$!%So'!#\&J<AQ!,OY-!%bzW!w:/1If!$ws&Of4!#Zj&MQ24!$o2$!%he&Q1GQ24!'RD$!$ne6!$n_6!%yh,!sz&!#69/H!#69'G!#69$B!#77/G!#77$C!|E%!|c3G!|c+Q<CQ<B!t|$!'{t'M2H!~R%M!s+$:O5!#::'!#;T'<:!#;C2Q!&rx%PfJO!/DL0J!'3o$<DQ!'3o6!#9V+S<E!s^3^O2S<F!'0B/<GQ1OQ!0+]1J!'/u$<H!'/u/<I!sH0hO2S<J!'/o$<KO2S<LO2S<MO2S<NO2S<O!#8+$!#>r%!#;N%!#;L+Q24Q<;!w,0!u2%2S<PO2S<Q!tD%R!ti3wO2S<SQ1XQ<@!sI%!u44zO2S<UQ1XQ25!#CI%EO!'~\'O2S<VO1S<WO3S<X!s`0S!#E/$!#k4$<YO2S<ZQ!'5B2J!#<U+!sz/[O2S<\!ta%]O2S<!w6$_!&jM$!x8&<OQ!':X,fJ!':U$<`!/C@4J!':R$<a!':R$<b!sD38O2S<c!':O$<d!sD3;O2S<e!':L$<f!sD3@O2S<gQ3BO3S<h!sA0DO2S<iQ3EO3S<jO2S<kO2S<lO2S<mO2!#k>%!$51$D!/EL$1=!sh%f0!u=$!#ju$p+03;Q<`fBQ2}Q4cQ4dQ;F!s2$kQ;EQ1|!s/'!w:$3l!w:$!s:'w!s/&<Y!s8's!s/&22!s8'z!s/'oQ4RQ;EO!$ll3S<n!#;2%6Q7fQ<bQ<m!u72!/Le$!u7-6!u7/7Q<afBQ34!u7,34Q!s|2dQ<l!s|38!s|2:!s|/3Q<cfBQ38!s|-8!s|3fQ<k!s|3;!s|2?!s|-2oQ<efBQ3;!s|-;!s|3hQ<j!s|3@!s|2B!s|/kQ<gfBQ3@!s|-@!s|0!ss1D!ss2E!ss/jQ<ifBQ3D!ss-D!ss-!%RW-!|>$e!u'$EQ<N!t62!0J-$!t6,!#5b7F!#H:/Kp+041Q<DfBQ1W!tP,1W!vC3GQ<M!t>3^!t>3!#6B'!xF,mQ<FfBQ1^!t'-^!t'22TQ<L!t'3`!t'6!'@;$!t',iQ2SfBQ1`!t'-`!u03IQ<K!t'3d!t'6h!t'2eQ<HfBQ1d!t'-d!xT=!07v$!sz-j!ss/dQ<JfBQ1h!ss-h!xT97fQ<RQ<_!t-'!#;T$P!#MB-S<oO1!xY6p!xP&!#=a2G!#=a'FO1O3!#9W/!-Vw+!ut+Q!'Uh$!tK&XQ<oQ<QQ!#|P$1=!$+2&XO2S<p!#JQ%!#@?'!#JZ3y!#JUH!#Bg$<A!+5;'!#w+%0Q<A!'UXO!#B%$Q!%1r3Q24!'Y0%<qf2O2!#vp$<q!'Ui2!#AW$!#QR'GO1!#@P$O!%h908Q<8f0!yy&TQ<^f!s1%XQ<]!x$,!#db1E!#db-S<rO2S<s!x84!#=6'F!#<:-O1S<t!wh,N!vM$rQ!#Sf+Xf0O1Q!sJ+C!#WM&WO2Q<sg04FeQ<r!%j$1!x#-!%iw3!&cK'4!+;_6!#J&:3!#J&0wO!%:cf63!&JM'!'e|K!%jKF3!#J|c!%;qS!%v-B50!&Qx>!%B&:!'|g'!%mQX]Q23Q;6!'64$<u!&5z$!&rZ1!#l[+3S<v!vW+!#L|?vQ4_Q!&d#'!+8u+!&0~q9zQ5<Q9xQ9!'5^$IQ<uQ1Jf4!||/w!#M<$<w!%\p%!#M81!#MDC!s+$!&1,6!#M:&!%=214G!#WL$np!/$:&gp+04>!%wo12O6Q<Uf5!#9G+!#bp9!+vx%!#H&+x!#8R7!#H`3!#3L0!#85>xQ<\Q!#7y1!#X73!'iiJF!'ii/!%Eb'4^O3!'it^Q7]!%?f,!#XE$Jf!uX1!'i}7!wh%!v<&!#XC&!#7s+Zf!#<t,!y[$!#Px4!#Pn6g04I<Q<[Q<V!#P|+!#ij%EO1Q<QQ<@!-E|$!s@%M!s0&g04JU!xF'9S<y!#Bw&Q<!0`H%!#P61pQ!sJ$!'M&/!#OZ$1H!sA7U!sA$N!sA-!s>%!#Nz4}Q!tL,!#>J%2e!$<:%!-s1%4F!ty%2fJO3e!#Td$!s+%i2N2H!$38$Ni2O2H!vs%Oi2P2H!#;z$Pi2Q2H!w9%Qi2R2H!x\%R!s+$!#UZ%i2S3Hb'!s3$SO4!$<U%!$8^%i2T4__rc!s4$T!y/$Li2U4Hinv!s4$U!&Mc$n211100001012!$D6%!sF$:i2V3Hfr!s3$V!sSEW3H!0}B%W!sSC!s+$0!sL'0!sL-12E000i2X1!vP%Xi2Y4Hsok!s4$Yi2Z3Hfb!s3$Zi2[3Hv!s3%[i2\5Hpin!$;Z$\i2]4Hsc!#Y%$]i2^3Hs!v%%^i2_3Hh!s@%_i2`4Hinr!s4$`i2a4Hin!sB%ai2b3Hby!s3$b!$o3@]!$bD%\!$C=7!s=&!$o3'_!$o3%_p+03^!$W22ei2c3Cdt!s6$ci2d3Cad!s3$d!vP+0!wK;e3Cto!s3$e!v}7!sS1f3Cti!s3$f!sSEg5Cout!$G/$g!sUEh4Cin!sT%h!sTEi4Cna!u-%i!sTEj4Cao!s4%j!sTEk4Cn!sT&k!sTEl4Cna!v3%l!sTEm4Cai!s4%m!sTEn4Cn!sT&n!sTEo3Col!s3$o!sSEp3Ci!sS%p!sS?!~w%q7Rhold6!#36$qi2r5!s7$!sf$ri2s5Rbit!+-w$s!z2Et5Routp!s5$t!sUEu4!sU$B012u!uOEv3Ri!$Q$$v!sSEw3Rp!u|%w!sSEx4Rl!$Y4%x!sTEy4Rpt!s4%y!sTEz3Rnh!s3$z!sSE{4Rhv!s4%{!sTE|4Rnx!s4%|!xYE}6Mmap_W!s6$}i2~!s6%P!s6$~i30!s6%SpB2130i31!s6%Z!s6$1i32!s6%f!s6$2i336Mleftc!s6$3i345Mou!s5&4i353Mfr!s3$5i363Mzs!s3$6i374M!xd$2137i384Minp!s4$8i394Mwin!s4$9i3:6Mcode!s`%:i3;5Mwork!s5$;i3<5Mle!#85$3<i3=3M!#8#$3=i3>4Mrod!s4$>i3?3CSb!s3$?i3@5Csp47!s5$@i3A3CP!v3$3Ai3B3CI!s3%Bi3C3CI!v=$3Ci3D3CS!s@%Di3E3CS!s@%Ei3F3CSI!s3$Fi3G3CZ!sM%Gi3H3CZO!s3$Hi3I3CZ!sM%Ii3J3CZ!w0%Ji3K3Cf!sZ%Ki3L3Cf!t%%Li3M3Cf!sZ%Mi3N3Cf!sZ%Ni3O3Cf!wa%Oi3P3Co!sg%Pi3Q3Co!sg%Qi3R3Co!sg%Ri3S3Co!sg%Si3T3Co!sg%Ti3U7Cno!-LT&3Ui3V6Chook!vz%Vi3W5CTOT!yb$3Wi3X6Cflush!s6$Xi3Y3CWB!s3$Yi3Z3CP!sP%Zi3[3CI!s3%[i3\2C!tN%\i3]3CZ!tu%]i3^3Cs!xr%^i3_4Cre!tX%_i3`2G4pB013`i3a2G3!s2$a!#3bC3b2G1!sR$b!sR'!#@>;3c2G8!sR$c!}'D3d3G!#Mt$3d!sSEe2G2!sR$e!}VD3f2Ih!sR$fi3g2In!s2$g!u_Eh2Ib!sR$h!sREi3G1!u3%i!sSEj2G5!sR$!#<HD3k3G2!wm%!#<GD3l3G1!wb%!#<FD3m3G1!tU%!#<ED3n3G2!w7%!#<DD3o3G16!sS$!#<DD3p3G2!tU%pi3q3G1!t5%q!veEr3G1!yt%r!t5Es3G1!vf%s!sSEt2G9!sR$t!sREu2HF!sR$!#<WC!sF'1!zh<v2H!zh%vi3w3Hb!uT%wi3x2H!zI%xi3y2CI!s2$yi3z2R!s2%zi3{2HJ!s2${i3|2HM!s2$|i3}1!s1%}!tT$G!s+$Fi3~1c!s=$~i401spB0140o").
Qed.

  Lemma distext_dry : forall s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> XJS c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < ex -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2098))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof using C Hb0 Hex Hn0.
    intros s c r R M HM HRC HJ RI CI Hb Hh. open_xjs HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hh0 : 0 <= h0 < 2 ^ 31) by (clear - Ih In Hn0 Hh Rnh Rnx0 Rhv0 CI0; lia).
    hide_disj17.
    arm_symexP (@nil (Z * expr)) ilX 16%nat [true] [RVal (EVar 49%nat); RVal (EVar 35%nat)] xpins
      [(45%nat, 16); (46%nat, 2 ^ 63); (47%nat, 2 ^ 31); (48%nat, 2 ^ 31); (49%nat, 2 ^ 64)] v r [ex; b0; h0; n0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2098))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTXD" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as Q26. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (23%bv : reg) as Q24. symex_reg HR1 (26%bv : reg) as Q25.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. regs_via Hfr.
    all: first [ rewrite Q24; rewrite Hh; reflexivity
               | rewrite Q18; f_equal; clear - Ib Hh; lia
               | rewrite Q25; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - In Hh; lia
               | rewrite Q26; apply zw_neg_mod
               | lazymatch goal with |- getr _ ?n = _ => let G := fresh in symex_reg HR1 n as G; rewrite G; first [reflexivity | assumption] end
               | match goal with |- ?G => idtac "DRY LEFT" G end ].
  Qed.
End DistextLoop.
End FXG.
End InflA_Distext1.

Module InflA_Distext2.
(* [comment removed for export] *)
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
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6b OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflNeed6 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Match2 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Match3 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflA_Match5 InflA_Distext1.
Import ListNotations.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
Local Open Scope Z_scope.
(* [comment removed for export] *)
#[local] Transparent bkv sbv.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition dx_s (s : inflate_state) (r1 : iregs) : inflate_state :=
  iset_mode (iset_back (iset_offset s (is_offset s + ir_hold r1 mod 2 ^ is_extra s)) (swrap32 (is_back s + is_extra s))) MATCH.
Definition dx_r (s : inflate_state) (r1 : iregs) : iregs :=
  irset_bits (irset_hold r1 (ir_hold r1 / 2 ^ is_extra s)) (ir_bits r1 - is_extra s).

Lemma arm_DISTEXT_run : forall s c r c1 r1,
  0 < is_extra s <= 15 -> 0 <= is_offset s -> is_offset s + 2 ^ is_extra s <= 2 ^ 32 ->
  NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c1 r1) ->
  is_extra s <= ir_bits r1 < 64 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
  arm_DISTEXT ivar_16 (mkW s c r) = arm_MATCH ivar_16 (mkW (dx_s s r1) c1 (dx_r s r1)).
Proof using.
  intros s c r c1 r1 Hex Hoff Hoe HN Hb Hh.
  assert (Hv : 0 <= ir_hold r1 mod 2 ^ is_extra s < 2 ^ is_extra s) by (apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia).
  unfold arm_DISTEXT. mstep1 (@gs_eq inflate_state). replace (is_extra s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
  rewrite abind_run. rewrite abind_run, HN. mstep1 BITS_eq. mstep1 us_eq. mstep1 DROPBITS_eq. rewrite add_back_eq. cbv beta iota.
  mstep1 set_mode_eq. unfold dx_s, dx_r, bkv. cbn [iv_aux ivar_16]. irnorm.
  rewrite (BITSv_land (ir_hold r1) (is_extra s)), Z.land_ones by lia.
  rewrite wrap32_id by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
  reflexivity.
Qed.

Lemma arm_DISTEXT_zero : forall s c r,
  is_extra s = 0 -> arm_DISTEXT ivar_16 (mkW s c r) = arm_MATCH ivar_16 (mkW (iset_mode s MATCH) c r).
Proof using.
  intros s c r H0. unfold arm_DISTEXT. mstep1 (@gs_eq inflate_state). rewrite H0. cbn [Z.eqb negb].
  mstep1 (@aret_eq unit). mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_DISTEXT_leave : forall s c r w1,
  is_extra s <> 0 -> NEEDBITS (is_extra s) (mkW s c r) = ALeave w1 -> arm_DISTEXT ivar_16 (mkW s c r) = ALeave w1.
Proof using.
  intros s c r w1 H0 HN. unfold arm_DISTEXT. mstep1 (@gs_eq inflate_state). replace (is_extra s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
  rewrite abind_run. rewrite abind_run, HN. reflexivity.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma testbit_high64 : forall h m, 0 <= h < 2 ^ 64 -> 64 <= m -> Z.testbit h m = false.
Proof using.
  intros h m Hh Hm. destruct (Z.eq_dec h 0) as [->|NZ]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ 64); [| lia]. apply (proj1 (Z.log2_lt_pow2 h 64 ltac:(lia))). lia.
Qed.
Lemma mask_exec : forall h e, 0 <= h < 2 ^ 64 -> 0 <= e < 32 ->
  Z.land h (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h mod 2 ^ e.
Proof using.
  intros h e Hh He. rewrite zaluw_sll_m1 by lia.
  replace (2 ^ 64 - 2 ^ e) with (Z.ldiff (Z.ones 64) (Z.ones e)).
  2:{ rewrite <- Z.sub_nocarry_ldiff.
      - unfold Z.ones. rewrite !Z.shiftl_1_l. lia.
      - apply Z.bits_inj'. intros m Hm. rewrite Z.ldiff_spec, Z.bits_0.
        destruct (Z_lt_le_dec m e); [| rewrite (Z.ones_spec_high e m) by lia; reflexivity].
        rewrite (Z.ones_spec_low e m), (Z.ones_spec_low 64 m) by lia. reflexivity. }
  rewrite Z.lxor_m1_r. rewrite <- Z.ldiff_land.
  rewrite <- (Z.land_ones h e) by lia.
  apply Z.bits_inj'. intros m Hm. rewrite Z.ldiff_spec, Z.ldiff_spec, Z.land_spec.
  destruct (Z_lt_le_dec m e).
  - rewrite (Z.ones_spec_low e m), (Z.ones_spec_low 64 m) by lia. cbn. rewrite andb_true_r. reflexivity.
  - rewrite (Z.ones_spec_high e m) by lia. destruct (Z_lt_le_dec m 64).
    + rewrite (Z.ones_spec_low 64 m) by lia. cbn. rewrite andb_false_r. reflexivity.
    + rewrite (Z.ones_spec_high 64 m) by lia. rewrite (testbit_high64 h m) by lia. reflexivity.
Qed.

Lemma le4_swrap32 : forall x, Z_to_le_bytes 4 (swrap32 x) = Z_to_le_bytes 4 x.
Proof using. intros x. apply le4_eqm. unfold swrap32, two31. rewrite wrap32_mod. rewrite Zminus_mod_idemp_l. f_equal. lia. Qed.

(* [comment removed for export] *)
Definition distext_facts (v : icv) (s : inflate_state) (c : icall) (r : iregs) : Prop :=
  is_sane s = 1 /\ 3 <= is_length s <= 258 /\ 1 <= is_offset s /\ 0 <= is_extra s <= 15
  /\ is_offset s + Z.shiftl 1 (is_extra s) - 1 <= 32768 /\ - 2 ^ 31 <= is_back s < 2 ^ 31
  /\ 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
  /\ arr_len (is_window s) = cv_WN v /\ (is_wsize s = 0 \/ is_wsize s = cv_WN v)
  /\ (forall i, 0 <= i < cv_WN v -> 0 <= arr_get (is_window s) i < 256)
  /\ RINV (cv_NI v) (cv_NO v) r /\ CINV (cv_NI v) (cv_NO v) c.

Lemma sinv_distext : forall s, sinv s -> is_mode s = DISTEXT ->
  3 <= is_length s <= 258 /\ 1 <= is_offset s /\ 0 <= is_extra s <= 15 /\ is_offset s + Z.shiftl 1 (is_extra s) - 1 <= 32768.
Proof using. intros s H Hm. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & Q & _). exact (Q Hm). Qed.
Lemma sr_back : forall s, SRNGq s -> - 2 ^ 31 <= is_back s < 2 ^ 31.
Proof using. intros s H. do 28 (destruct H as [_ H]). destruct H as [H _]. exact H. Qed.

Lemma distext_facts_of_pinv : forall v s c r,
  is_mode s = DISTEXT -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) (mkW s c r) -> distext_facts v s c r.
Proof using.
  intros v s c r Hmode HP. open_pinv HP.
  pose proof (sr_sane s SR) as Hsane. pose proof (sinv_distext s PS Hmode) as (Hlen & Hoff & Hex & Hoe). pose proof (sinv_wcur s PS) as [Hwh Hwn].
  pose proof (sr_back s SR) as Hback.
  pose proof WI as WI'. unfold WINV in WI'. cbn [w_s] in WI'. destruct WI' as (Hwl & _ & _ & Hws).
  pose proof (sr_winb s SR) as Hwb. rewrite Hwl in Hwb.
  unfold distext_facts. repeat (split; [assumption|]). exact CI.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ilXA : cfg := CFG [] [] arm_rets ((addr! (AddrU.f_inflate + 0x2098)) :: (addr! (AddrU.f_inflate + 0x20ec)) :: arm_stops) [].

Section DistextBody.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_df HD :=
    destruct HD as (Hsane & Hlen & Hoff & Hex & Hoe & Hback & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).

  (* [comment removed for export] *)
  Lemma distext_body : forall s c r1 R M b0 h0 n0,
    is_mode s = DISTEXT -> distext_facts v s c r1 -> is_extra s <> 0 -> is_extra s <= ir_bits r1 ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> XJE v b0 h0 n0 (is_extra s) c r1 R ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x20ec))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (arm_MATCH ivar_16 (mkW (dx_s s r1) c (dx_r s r1))) R' M' pc'.
  Proof using C.
    intros s c r1 R M b0 h0 n0 Hmode HD Hex0 Hbx HM HRC HX HJ. open_df HD.
    destruct HJ as ((HF & G9 & G14 & G18 & G12 & G25) & G22 & G11 & G24 & G13).
    pose proof HF as HF'. unfold XFIX, INF_FRAME in HF'. destruct HF' as (G2 & G27 & G8 & G1 & G3 & G4).
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. open_frame Mfr. unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    pose proof (is6_offset_h _ _ _ _ Msc) as C96. pose proof (is6_back_h _ _ _ _ Msc) as C7148.
    replace (cv_S v + 7164) with (cv_S v + 7160 + 4) in C7148 by lia.
    assert (Hbm : 0 <= is_back s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (P2e : 0 < 2 ^ is_extra s <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
    rewrite Z.shiftl_1_l in Hoe.
    set (ex := is_extra s) in *.
    hide_disj17.
    arm_symexP (@nil (Z * expr)) ilS 24%nat [false] [RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 35%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (1, ELit 16209);
       (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
       (11, EVar 41%nat); (23, EVar 36%nat); (13, EAdd (EVar 43%nat) (EVar 44%nat)); (14, EVar 45%nat)]
      [(45%nat, 16); (46%nat, 32769); (47%nat, 2 ^ 63); (48%nat, 2 ^ 32)] v r1
      [ex; is_offset s; cv_S v + 7160; is_back s mod 2 ^ 32] NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x20ec))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    rewrite (mask_exec (ir_hold r1) ex Rhold64 ltac:(lia)) in Hms1.
    rewrite (szwrap32_of_mod32 (is_back s) Hback) in Hms1.
    rewrite <- (le4_swrap32 (is_back s + ex)) in Hms1.
    replace (cv_S v + 7160 + 4) with (cv_S v + 7164) in Hms1 by lia.
    set (v1 := ir_hold r1 mod 2 ^ ex) in *.
    assert (Hv1 : 0 <= v1 < 2 ^ ex) by (subst v1; apply Z.mod_pos_bound; lia).
    set (M1 := wbytes M (zw (cv_S v + 112)) (Z_to_le_bytes 4 (is_offset s + v1))) in *.
    set (M2 := wbytes M1 (zw (cv_S v + 7164)) (Z_to_le_bytes 4 (swrap32 (is_back s + ex)))) in *.
    set (M3 := wbytes M2 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16204)) in *.
    set (s1 := iset_offset s (is_offset s + v1)). set (s2 := iset_back s1 (swrap32 (is_back s + ex))). set (s3 := iset_mode s2 MATCH).
    assert (Es3 : dx_s s r1 = s3) by (subst s3 s2 s1 v1 ex; reflexivity).
    assert (HM1 : LMEM v (mkW s1 c r1) M1).
    { apply (LMEM_store_scalar v C s c r1 _ M 112 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_offset_h M (cv_S v) _ s _ Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM2 : LMEM v (mkW s2 c r1) M2).
    { apply (LMEM_store_scalar v C s1 c r1 _ M1 7164 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_back_h M1 (cv_S v) _ s1 _ (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM3' : LMEM v (mkW s3 c r1) M3).
    { apply (LMEM_store_scalar v C s2 c r1 _ M2 8 _ HM2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h M2 (cv_S v) _ s2 MATCH (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HM3 : LMEM v (mkW (dx_s s r1) c (dx_r s r1)) M3).
    { rewrite Es3. apply (LMEM_regs v s3 c r1 c (dx_r s r1) M3 HM3'); reflexivity. }
    assert (HRC3 : RETC v (mkW (dx_s s r1) c (dx_r s r1)) M3).
    { subst M3 M2 M1. apply (RETC_regs v (mkW s c r1)); [retc_tower C HRC | reflexivity]. }
    assert (HX3 : LX v (mkW (dx_s s r1) c (dx_r s r1))).
    { rewrite Es3. apply (LX_step0 v s c r1 s3 c (dx_r s r1) HX NH NB); subst s3 s2 s1; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side]. }
    pose proof (hold_drop (ir_hold r1) (ir_bits r1) ex ltac:(lia) Rhold) as HD'.
    assert (HE3 : ENTRY v (mkW (dx_s s r1) c (dx_r s r1)) R1 M3).
    { split; [exact HM3|]. split; [exact HRC3|]. split; [exact HX3|].
      symex_reg HR1 (23%bv : reg) as Q24. symex_reg HR1 (25%bv : reg) as Q22. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (26%bv : reg) as Q25.
      unfold LREG_arm, LVARS; cbn [w_r w_s]. unfold dx_r. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
      split; [| split; [| rewrite Es3; subst s3; cbn; intros Hb; exfalso; cbv in Hb; discriminate]].
      - lfix_close Hfr1 HR1.
      - regs_via Hfr1; first [exact Q24 | rewrite Q22; rewrite zalu_srl_small by (clear - Rhold64 Hex; lia); reflexivity
                             | rewrite Q18; rewrite szwrap32_small by (clear - Rbits Hbx Hex; lia); reflexivity | exact Q25 | match goal with |- ?G => idtac "DXREG LEFT" G end]. }
    assert (MF3 : match_facts v (dx_s s r1) c (dx_r s r1)).
    { rewrite Es3. unfold match_facts. subst s3 s2 s1. cbn. unfold dx_r. unfold RINV in *. cbn.
      refine (conj Hsane (conj _ (conj _ (conj Hwh (conj Hwn (conj Hwl (conj Hws (conj Hwb (conj _ CI)))))))));
        [clear - Hlen; lia | clear - Hoff Hoe Hv1; subst ex v1; lia | clear - RI HD' Hbx Hex; subst ex; lia]. }
    destruct (match_core v C (dx_s s r1) c (dx_r s r1) R1 M3 ltac:(rewrite Es3; reflexivity) HE3 MF3) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; subst M3 M2 M1; by_run Hms1|].
    apply (arm_post_chain v (mkW s c r1) (mkW (dx_s s r1) c (dx_r s r1)) M M3); [rewrite Es3; subst s3 s2 s1; split; [reflexivity | split; reflexivity] | | exact HPOST].
    cbn [w_r]. unfold dx_r. cbn [ir_put irset_bits irset_hold]. subst M3 M2 M1.
    do 3 (apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]).
    apply MFRAME_refl.
  Qed.
End DistextBody.
End FXG.
End InflA_Distext2.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6 InflA_Match2 InflA_Match3 InflA_Match5. Import InflA_Distext1. Import InflA_Distext2.
Import ListNotations.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3,      text-local (         ,               ) *)
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ilXE : cfg := CFG [] [] arm_rets ((addr! (AddrU.f_inflate + 0x2070)) :: arm_stops) [].

(* [comment removed for export] *)
Definition LVX (v : icv) (w : iw) (R : bvmap 5 word) : Prop :=
  let r := w_r w in
  getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 26 = zw (cv_I0 v + ir_next r).
(* [comment removed for export] *)
Definition xe_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat); (1, ELit 16209);
   (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat))].

Section DistextCore.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_df HD :=
    destruct HD as (Hsane & Hlen & Hoff & Hex & Hoe & Hback & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).

  Lemma distext_core : forall s c r R M,
    is_mode s = DISTEXT -> distext_facts v s c r ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> LFIX v R -> LVX v (mkW s c r) R ->
    getr R 14 = zw (is_extra s) -> getr R 12 = zw (ir_have r) ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2070))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_DISTEXT ivar_16 (mkW s c r)) R' M' pc'.
  Proof using C.
    intros s c r R M Hmode HD HM HRC HX HF HV G14 G12. pose proof HD as HD0. open_df HD.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF.
    pose proof HV as XV. unfold LVX in XV. cbn [w_r] in XV. destruct XV as (G9 & G22 & G18 & G25). open_rinv RI. open_cinv CI.
    pose proof HF as XF. unfold LFIX, INF_FRAME in XF. destruct XF as (P2 & P27 & P13 & P8 & P11 & P1 & _ & _).
    pose proof G9 as P9. pose proof G22 as P22. pose proof G18 as P18. pose proof G25 as P25.
    pose proof (LFIX_XFIX v R HF) as HXF.
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    rewrite Z.shiftl_1_l in Hoe.
    destruct (Z.eq_dec (is_extra s) 0) as [E0|E0].
    - (* [comment removed for export] *)
      rewrite (arm_DISTEXT_zero s c r E0). rewrite E0 in G14.
      hide_disj17.
      arm_symexP xe_pins ilXA 8%nat [true] (@nil (option expr)) [(14, ELit 0); (12, EVar 36%nat)] (@nil (nat * Z)) v r (@nil Z) NoVals F0
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2070))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16204)) in *.
      assert (HM1 : LMEM v (mkW (iset_mode s MATCH) c r) M1).
      { apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M (cv_S v) _ s MATCH Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HE1 : ENTRY v (mkW (iset_mode s MATCH) c r) R1 M1).
      { split; [exact HM1|]. split; [subst M1; retc_tower C HRC|]. split.
        - apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side].
        - unfold LREG_arm. split; [lfix_close Hfr1 HR1|]. split; [unfold LVARS; cbn [w_r]; regs_via Hfr1; symex_reg HR1 (23%bv : reg) as Q24; exact Q24 | cbn; intros Hb; exfalso; cbv in Hb; discriminate]. }
      assert (MF1 : match_facts v (iset_mode s MATCH) c r).
      { unfold match_facts. cbn. rewrite E0 in Hoe. refine (conj Hsane (conj _ (conj _ (conj Hwh (conj Hwn (conj Hwl (conj Hws (conj Hwb (conj RI CI))))))))); [clear - Hlen; lia | clear - Hoff Hoe; cbn in Hoe; lia]. }
      destruct (match_core v C (iset_mode s MATCH) c r R1 M1 ltac:(reflexivity) HE1 MF1) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms1|].
      apply (arm_post_chain v (mkW s c r) (mkW (iset_mode s MATCH) c r) M M1); [apply same_blocks_mode | | exact HPOST].
      cbn [w_r]. subst M1. apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    - (* [comment removed for export] *)
      assert (Hex1 : 1 <= is_extra s <= 15) by (clear - Hex E0; lia).
      assert (P2e : 0 < 2 ^ is_extra s) by (apply Z.pow_pos_nonneg; lia).
      destruct (Z_le_gt_dec (is_extra s) (ir_bits r)) as [GE|LT].
      + (* [comment removed for export] *)
        assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r)) by (unfold NEEDBITS; apply NEEDBITS_k_done; cbn; exact GE).
        rewrite (arm_DISTEXT_run s c r c r ltac:(lia) ltac:(lia) ltac:(clear - Hoe P2e Hoff; lia) HN ltac:(clear - GE Rbits; lia) Rhold).
        hide_disj17.
        arm_symexP xe_pins ilXA 10%nat [false; true] (@nil (option expr)) [(14, EVar 45%nat); (12, EVar 36%nat)] [(45%nat, 16)] v r [is_extra s] NoVals F0
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2070))) M s6u_rom) R1 HR1 Hfr1 Hms1.
        all: try arm_side.
        assert (HJ : XJE v (ir_bits r) (ir_have r) (ir_next r) (is_extra s) c r R1).
        { symex_reg HR1 (13%bv : reg) as Q13. symex_reg HR1 (23%bv : reg) as Q24. symex_reg HR1 (11%bv : reg) as Q11.
          unfold XJE, XK. repeat match goal with |- _ /\ _ => split end;
            first [ lazymatch goal with |- XFIX _ _ => unfold XFIX, INF_FRAME; regs_via Hfr1 end
                  | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
                  | exact Q13 | exact Q24 | exact Q11
                  | match goal with |- ?G => idtac "XJE LEFT" G end ]. }
        destruct (distext_body v C s c r R1 M (ir_bits r) (ir_have r) (ir_next r) Hmode HD0 E0 GE HM HRC HX HJ) as (R' & M' & pc' & Hms2 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
      + (* [comment removed for export] *)
        hide_disj17.
        arm_symexP xe_pins ilXA 14%nat [false; false] (@nil (option expr)) [(14, EVar 45%nat); (12, EVar 36%nat)] [(45%nat, 16)] v r [is_extra s] NoVals F0
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2070))) M s6u_rom) R1 HR1 Hfr1 Hms1.
        all: try arm_side.
        assert (HJ : XJS v (ir_bits r) (ir_have r) (ir_next r) (is_extra s) c r R1).
        { symex_reg HR1 (16%bv : reg) as Q16. symex_reg HR1 (15%bv : reg) as Q15. symex_reg HR1 (11%bv : reg) as Q11. symex_reg HR1 (23%bv : reg) as Q24.
          symex_reg HR1 (5%bv : reg) as Q5. symex_reg HR1 (17%bv : reg) as Q17.
          unfold XJS, XK. repeat match goal with |- _ /\ _ => split end;
            first [ lazymatch goal with |- XFIX _ _ => unfold XFIX, INF_FRAME; regs_via Hfr1 end
                  | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
                  | rewrite Q16; rewrite ?Z.mod_small by (clear - Hex1; lia); reflexivity
                  | rewrite Q15; rewrite ?Z.mod_small by (clear - Rbits; lia); reflexivity
                  | exact Q11 | exact Q24 | exact Q5 | exact Q17 | clear; lia | clear - Rbits; lia
                  | match goal with |- ?G => idtac "XJS LEFT" G end ]. }
        pose proof (need_loop v (is_extra s) (addr! (AddrU.f_inflate + 0x2098)) (addr! (AddrU.f_inflate + 0x20ec)) (XJS v (ir_bits r) (ir_have r) (ir_next r) (is_extra s)) (XJE v (ir_bits r) (ir_have r) (ir_next r) (is_extra s)) C ltac:(lia)
                      (distext_step_H v C (ir_bits r) (ir_have r) (ir_next r) (is_extra s) Hex1 (proj1 Rbits) Rnx0)
                      (distext_step_E v C (ir_bits r) (ir_have r) (ir_next r) (is_extra s) Hex1 (proj1 Rbits) Rnx0)
                      (distext_dry v C (ir_bits r) (ir_have r) (ir_next r) (is_extra s) Hex1 (proj1 Rbits) Rnx0)
                      8%nat s c r R1 M HM HRC HJ RI CI ltac:(lia) ltac:(cbn; clear - LT Rbits Hex1; lia)) as NL.
        change (NEEDBITS_k 8 (is_extra s)) with (NEEDBITS (is_extra s)) in NL.
        destruct (NEEDBITS (is_extra s) (mkW s c r)) as [[] w1 | w1 | rc w1] eqn:EN; [| | destruct NL].
        * destruct NL as (r1 & R2 & -> & Hms2 & HJE & RI1 & S5 & Hb1 & HM1 & HRC1).
          destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
          pose proof RI1 as X. unfold RINV in X. destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Rb1 & Rh1).
          rewrite (arm_DISTEXT_run s c r c r1 ltac:(lia) ltac:(lia) ltac:(clear - Hoe P2e Hoff; lia) EN ltac:(clear - Hb1 Rb1; lia) Rh1).
          assert (HX1 : LX v (mkW s c r1)) by (apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]).
          assert (HD1 : distext_facts v s c r1) by (unfold distext_facts; rewrite Z.shiftl_1_l; exact (conj Hsane (conj Hlen (conj Hoff (conj Hex (conj Hoe (conj Hback (conj Hwh (conj Hwn (conj Hwl (conj Hws (conj Hwb (conj RI1 CI))))))))))))).
          destruct (distext_body v C s c r1 R2 M (ir_bits r) (ir_have r) (ir_next r) Hmode HD1 E0 ltac:(clear - Hb1; lia) HM1 HRC1 HX1 HJE) as (R' & M' & pc' & Hms3 & HPOST).
          exists R', M', pc'. split; [eapply msteps_trans; [| eapply msteps_trans; [exact Hms2 | exact Hms3]]; by_run Hms1|].
          apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
        * destruct NL as (r1 & R2 & -> & Hms2 & HL1 & RI1 & S5 & Hz & Hb1 & HM1 & HRC1).
          destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5).
          rewrite (arm_DISTEXT_leave s c r _ E0 EN).
          exists R2, M, pc6_leave. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1|].
          cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
          split; [exact HM1|]. split; [| split; [apply same_blocks_refl | exact HL1]].
          apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.
End DistextCore.

Theorem arm_DISTEXT_sim : arm_stmt DISTEXT.
Proof using.
  intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
  rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) DISTEXT) with (arm_DISTEXT ivar_16).
  pose proof (distext_facts_of_pinv v s c r Hmode HP) as HD.
  destruct HE as (HM & HRC & HX & (HF & HV & G26)).
  pose proof HM as HM0. pose proof HX as HX0. pose proof HF as HF0. pose proof HV as HV0.
  arm_begin C HM HRC HX HF HV HP.
  pose proof (is6_extra_h _ _ _ _ Msc) as C100.
  pose proof HD as HD'. destruct HD' as (_ & _ & _ & Hex & _).
  change (arm6_pc DISTEXT) with (addr! (AddrU.f_inflate + 0x2e4)).
  hide_disj17.
  arm_symex ilXE 6%nat (@nil bool) [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 16)] v r [is_extra s] NoVals F0
    (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x2e4))) M s6u_rom) R1 HR1 Hfr1 Hms1.
  all: try arm_side.
  symex_reg HR1 (14%bv : reg) as G14. symex_reg HR1 (12%bv : reg) as G12.
  destruct (distext_core v C s c r R1 M Hmode HD HM0 HRC HX0 (LFIX_frame v R R1 _ HF0 Hfr1 eq_refl)
              ltac:(unfold LVX; cbn [w_r]; regs_via Hfr1) G14 G12) as (R' & M' & pc' & Hms2 & HPOST).
  exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
Qed.
End FXG.
