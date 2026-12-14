(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
(*                (         ,              ): an unused Require Import of an old-image module was dropped here *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import AgentLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SumWalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzZ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzCk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzMem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6Adler_code. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzAdlerLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_U6AdlerB () := KReplay.lz_vm "#%?AC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tpD!v,>1Z!u~/!tp-4True01C!t'@4BvWf!sIA7Z_to_bv!t382ex01!v?83and00I!v@[6CatSim6msteps00C:!soZ5WorldMTgt_checksum_fuzzer_dsl!sQ%1M?loaded_segments!xHfmkstC9!smZ4D17b8U6AdlerA4CK16!ta\7FuzzLib6lkeeps!tbiB3UCK!vDe6regupdK!yX<1K!yXj2!zd29Datatypes4bool00!#57H6bv_eqb!}F@1!v6fv_addi!}PA9bv_signe!v^92eq!}R4!ul,6option00K!sHC2!uEe9step!uH%!z<`<!z<&_code@W_adler32_z_x324!t&oF!t&3!y4:?!s<2>!yD$!sE+8is_ecall!tjoD!tj2!#:]=N00!yZA;bv_un!y\%!sPA5!{`$C!z$76eq_ind!sB88!sB%_rC56Stdlib6ZArith6BinInt1Z3sub!yy\5FuzzZ5zv_eq!}K@3!tN<6modulo!zX~8!zX~8!yp~8!v2~c!v2~c!v2~c!v2}30!v2}!t&qD!t&~!v22!#7|}!t&qD!t&~!v22!#3V}3!#3V}3!#3V}3!#3V}3!#3V}3!#3V}4!#3V}4!#3V}4!#3V}4!#3V}4!#3V}4!#3V}4!#3V}4!#3V}4!#3V}4!#3V}4!#3V}4!#3V}5!#3V}5!#3V}5!#3V}5!#3V}5!#3V}5!#3V}5!#3V}5!#3V}5!#3V}5!#3V}5!#3V}5!#3V}6!#3V}6!#3V}6!#3V}6!#3V}6!#3V}64!#Z~<add!#fDj1!#[oa7z!#e/%!#jk[SeqExec9getr_zero!sq]WalkTacA!sq$!#j#$s_miss!#ei;4list!#iA>prod!#fQ=!sF%1!t-B!w'c;!w'&_!#`g^!v<'@!v<0hitK!#l6@2!#iFC1!#pXc:!#pX$_upd!srd;!sr&refl!ss\<RefMemcpyLib?not_in_regs_dec!vOB1!}o<2le!#37[3cks7CkModel4NMAX!~}=div!sC=pow!sC<Bdiv_le_lower_boundI4!sR&9micromega:ZM!s1';!sg%!u>$!#}n3!{l30K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kin!~n$!tXK!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!|D>t!yP@2!y2F8!vbI3!wTE2!sIE5!}4=mul!#pE<shift!#r5<?!sF%_div_pow2!}}Bt_upp!}}'K!wn@!}}02!vID5Psatz06!sOK!#98<3nat!sEC1!u2N1!y?@!xLF3!#CW`!$'S'7NEG5552!suj4ULH1!#EBm?!#GJ/a!#FEn?F!t%}D!t%2!#AAb?step_bgeu_tk_pc!w$}8!w$}8!w$}8!$-#d5c_ltu!#5g<ltb!#5g<ltb_ge!#Gca<mod_small_64!#8yE5!t>b:z!ui$_mod!v]e4btgt!$4lgsrli!$3>j!sr$!#T`z1!#t$}1!#t$}1!#t$}1!#t$}1!#t$}140!#7Kjltu_ft!#7Kp!w'3!#[q|1!#ty}144!#7Nev_lui!#ErAl!t6e8!x<$lu!#3F}!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}1!#v|}!t&r!v22!#3V}6!#3V}6!#3V}6!#3V}6!#3V}6!#3V}7!#3V}7!#3V}7!#3V}7!#3V}7!#3V}7!#3V}7!#3V}7!#3V}7!#3V}7!#3V}7!#3V}7!#3V}8!#3V}8!#3V}8!#3V}8!#3V}8!#3V}8!#3V}8!#3V}8!#3V}8!#3V}8!#3V}8!#3V}8c!#`Ad7v_auip!spf:!$yl$!ss$!wq|9!#5=}9!#5=}90!wqiddiw!wql!ss$!wq}!#6|}9!#6|}94!#xra4sx32!#zvb!$C[%w_!$}Ed6z!#lm$!sla7z!#y]$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold adler_blocks csub lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition UKP : list reg := [2; 3; 4]%bv.
(* [comment removed for export] *)
Definition ULK : list reg := [2; 3; 4; 5; 6; 7; 8; 9; 10; 15; 16; 17; 18; 19; 20; 23; 24; 28; 29; 30; 31]%bv.
(* [comment removed for export] *)
Definition UCK : list reg := [1; 2; 3; 4; 11; 12; 13; 14; 22; 23; 24; 25; 26; 27]%bv.
(* [comment removed for export] *)
Definition ULH1 : list reg := [1; 2; 3; 4; 11; 12; 13; 14; 24; 25; 26; 27]%bv.
(* [comment removed for export] *)
Definition AMAGICv : Z := 4223091239536077.
Definition NEG5552 : Z := 18446744073709546064.   (* [comment removed for export] *)

End FXG.
#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma zv_not : forall a, 0 <= a < two64 -> Z_to_bv 64 (Z.lxor a (-1)) = Z_to_bv 64 (two64 - 1 - a).
Proof.
  intros a Ha. apply zv_eq. rewrite Z.lxor_m1_r. unfold Z.lnot.
  replace (Z.pred (- a)) with ((two64 - 1 - a) + (-1) * two64) by lia.
  rewrite Z_mod_plus_full. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma CKR_ULE : incl CKR ULE. Proof. incl_dec. Qed.
Lemma CKR_ULB' : incl CKR ULB. Proof. incl_dec. Qed.

Section UADLB.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.
  Hypothesis Hl0 : 0 <= len0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at USEGS m).
  #[local] Abbreviation BS := (bytes_at USEGS m).
  (* [comment removed for export] *)
  #[local] Abbreviation PL := (bytes_at USEGS m adr0 (Z.to_nat len0)).

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].
  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.
  (* [comment removed for export] *)
  Ltac negz :=
    match goal with |- context [regupd _ _ (Z_to_bv 64 (Zneg ?p))] =>
      let v := eval cbv in (18446744073709551616 - Zpos p) in
      replace (Z_to_bv 64 (Zneg p) : word) with (Z_to_bv 64 v : word) by (apply zv_eq; reflexivity) end.
  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG; lia) end;
        apply rd_amag; exact Himg
      | exact amag_bs_v ]
    | step_simpl; gres ].
  (* [comment removed for export] *)
  Ltac ld_slot F D vv E :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of E with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact E
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  (* [comment removed for export] *)
  Ltac kept K H r := rewrite (K r) by (cbv; tauto); exact H.
  Ltac ck16 H := pose proof H as CK; unfold CK16, NEG in CK;
    destruct CK as (C10 & C15 & C16 & C17 & C5 & C6 & C7 & C28 & C29 & C30 & C31 & C8 & C9 & C18 & C19 & C20).

  (* [comment removed for export] *)
  Lemma lkeeps_UKP : forall l r1 r2, lkeeps l r1 r2 -> incl UKP l -> lkeeps UKP r1 r2.
  Proof. intros l r1 r2 H Hi x Hx. apply H, Hi, Hx. Qed.
  Ltac toKP H := apply (lkeeps_UKP _ _ _ H); incl_dec.
  Ltac kp_chain := repeat match goal with
    | |- lkeeps UKP ?a ?a => apply lkeeps_refl
    | |- lkeeps UKP _ (regupd _ _ _) => solve_lkeeps
    | H : lkeeps _ ?a ?b |- lkeeps UKP ?a ?c =>
        first [ constr_eq b c; toKP H
              | apply (lkeeps_trans UKP a b c); [toKP H|] ] end.
  Ltac postK := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka | kp_chain ].

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma uck_run : forall regs (p c A B : Z),
    getr regs 11 = Z_to_bv 64 p -> getr regs 12 = Z_to_bv 64 c ->
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x324)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom)
      /\ CK16 r /\ getr r 21 = Z_to_bv 64 15
      /\ getr r 11 = Z_to_bv 64 p /\ getr r 12 = Z_to_bv 64 c
      /\ getr r 14 = Z_to_bv 64 A /\ getr r 13 = Z_to_bv 64 B
      /\ lkeeps UCK regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U6AdlerB ()) [] "#'+3p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q!s%'g003jS1?Q1<g004DS1@f4g005KS1AQ!tF$5nS1BQ11Q!tY%CO1S1Dg006LS1Eg006hS1FQ15Q1DO2dO3O2g007KS1GQ1;f3O2S1HO3Q!t2$Q1@f5Q!t$$Q1B!u4'1!u7+IO1S1JO1S1KQ1EQ!s~&K!s~&Q!so16!so11!so/LO1S1MO1S1N!so-N!so97!so-1Q!tS%OO1S1P!sb-P!sb/g0081Q1=Q!vq$8KS1Qg008fS1Rg009oS1Sg00;^S1Tp,2fxf9!t1$;!uk12!s2-1!s8-!s2%OO1!uB%U!s/%O1S1VO1S1WO1S1X!s;'O1S1YQ1EO3S1Zp,1mp,3romO5Q!tJ'0!tJ4!tM2!s8+!t8+!s}%[!s3/\!t2&]!t2/O3Q!up$<eS1^f0O1Q1Q!vv,0!vv12!yX&_!sw%`!sw&aO2Q!yB$!sN'!x&$bO1S1cO2S1d!t3$!s|6D!sg&e!sg'f8O2S1f!sV;K!sV&g!sV+7O2S1h!sV;N!sV&i!sV+6O2S1j!sV;P!sV&k!sV+5O2S1l!yE$>1S1mg00?9S1nf9f0O3O2!s$/i201rpB0120g00@DS1oQ!s%Rf8!w7-_O1S1p!ta&q!w$1!s%~!s%y!x|$r!yN%sO1S1tO1S1uO1S1v!s<%w!zy/!s$uS1xO1S1yO1S1zO1S1{!s>'|O2S1}O3S1~!wD'c!w<%20!w<12Q1{O1S2!s_%22O2S23O3S24!w}-9O1S25!sg&6!sg-2Q!s_'7O2S28O3S29!|o18O1S2:O1S2;!sg&<!xf42Q!u6$2=O1S2>!sw%?O2S2@O3S2A!sw-4O1S2B!so&C!tX1!s_&DO2S2!sF$F!s_-IO1S2G!s_&H!uz3!tH%I!sg%JO2S2KO3S2L!sg-LO1S2M!sg&N!tH1!s_&OO2S2PO3S2Q!#8T0M!sF%R!sd&S!{_72Q!x7$2TO1S2UO1S2V!s\%WO2S2XO3S2Y!vx1!s|&Z!s|&[!tb1!sd&\O2S2]O3S2^!tb1b!sF%_!sd&`!v14!tR$a!sL%bO2S2cO3S2d!sl-rO1S2e!sg&f!tM1!s_&gO2S2hO3S2i!s_-!y&$j!s_&k!x}6!u|%lO1S2m!so%nO2S2oO3S2p!u|17O1S2qO1S2r!sw&s!tX1!sg&tO2S2uO3S2v!v#02q!sF%w!sd&x!v#4!tU$y!sL%zO2S2{O3S2|!tU0!sl'}!sl&~!tR1!sd%30O2S31O3S32!wS1!#9t$33!sd%34!#5p92Q1xO!~_/35O2S36O3S37Q1aQ1dO3S38g00AMS39Q1RQ1S!#<b'8Q!#<{0S3:!sB'Q38Q!#<40S3;!#9J%^Q38!#<30!sT$aO2S3<!tA&=!sE4eO2S3>Q1hO3S3?!sE4gO2S3@Q1jO3S3A!sE4iO2S3BQ1lO3S3C!sE4kO2S3D!vD%f4O2S3!vV$FQ1mQ1nf8Q38O3S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3Mg00AhS3NQ1SQ!v%,g00C1S3O!#A}$CQS3P!wp$!wv%p!#B\,pO2!us$!~L&g00D>S3R!sH,3R!sH&SO3f8!#;S$3Qg00D\S3TQ1@f8Q3SO2g00EeS3UQ10Q1JO1S3VQ1AQ3V!xp$wO1S3W!s|&3VQ3W!s|&XO2O2O3n010!s#$20001Q3T!t]$;Q1Y!tX';Q1Y!sZ&Y!sy$7O1S3ZO2S3[!#B|/3;g00FMS3\g00FgQ1<O1S3]g00GI!s3$O2S3^g00GkS3_!yP%1Sf8Q3Y!sn,g00I7S3`Q3QQ3SQ3Xg00JSQ3\Q3Og00KoS3aQ3`O1!uo$LoO=g00NKS3bQ16!#C6$6f1!z0,6f2O1f1f0!#GE%>g00NiS3cf3f2O2Q!s/$1O2O3S3dpB1000!sN%Q3cf2f1!sI%2f0O2!sh&6f3O1!sA$3!sV%S3eQ3d!sB&4O1!t$$!sB&g00OSf2!tO%f0n20!w6'12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S3fQ!uW43epB1121!s+$2!s+$3S3gf0!wy$!#GF7XO1S3h!~_,i!#39%j!xf$ZQ!xD%kQ3\!uw$iO2!v&+Q1;Q3j!v+$!s1$kO2O3dO4i241HpB2124!|t'!tI$!t&$!yV&3i!yV&lQ3[O3g00P7S3mQ1<Q3j!sY$!#3p-Q1of:Q1q!tb$@f:!|K&3!#;G%3nO2Q3UQ!{L+!{D$O3O2S3oO2O3f0!#JR6Q!#ESU!tT$1}O3S3pQ20Q23O3Q26Q28O3Q2<Q2@O3Q2CQ2EO3Q2HQ2KO3Q2NQ2PO3Q2SQ2XO3Q2[Q2]O3Q2`Q2cO3Q2fQ2hO3Q2kQ2oO3Q2sQ2uO3Q2xQ2{O3Q2~Q31O3Q34Q36O3!#7?&!#6_3qO3i251b!y8$5g00PSS3r!vl$G!w;$RO2S3s!v}?f0Q!vQ%Q3j!~$1qO3!s~%Q!sy-g00Q1S3t!wQ$B!#QO$2O2!t0<!}&$!t$<g00QNS3uQ1|g00RSS3v!sy$!z;%g00S1S3wQ!s<'!{10!s%~!s%m:O1!s$~!s$<S3x!#8$$!}E'}Q1<e!y''!vl%O2S3yQ1<eO3Q!}>%!sL$!x55;!x5:!|c^;!|c,z!|c~!|cW!{[,N!u~/3p!uu;3OQ1=Q!#=y/c!#=y,c!#5M%{Q3SO3Q3pQ1o!st${!#52$!s2$S!#4}1!#Di'1vO1S3|!xB%}!#=X,}!s}&~!#=X31!#=X$3l!#7p$4!#5`03qQ3^Q!#<h+!tM$l!#<i/SQS41!tn$SQ3~g00Tm!#<i$Q3aQ41!#<d%VIO=Q3fQ!#9c:1Q!#9[,42!#7^$43!ti$j!ti&4!#9[%42!#9[143!#9['44!#9[%!#9V5!s}$!#9V%42!v0%45Q40!{9+43!{97Q1of<!zA+46Q20!wS&46Q!#9R4}!#9R&47!#9Rm!tE%23O3S48!#9H~!#9HN49!#8C2@f;!v1$S4:!vi8!v\'f0Q!v=%Q43!v>0!sy,S4;!s|&3sQ!s2+!#4C%!#9H'!#ct'4<!#9P:!tC%f0!t;?Q3uQ22Q3v!sx/=!#@d&wQ4=Q!#5{123!#5{,4=O2S4>!#5v/2!yc<=!yc,?!th:!y=\?!y=,@!#5z~!#5zd48!uk;!#5z425!#5z+25!}q&A!#5z$48!uo$8Q4A!}M'8!#5z82Q!#5r%4B!#5r+4B!su&C!#5r:45!#4/%D!yS2!#5r148Q45!#5r/WeS4E!tf$SQ4Cg00YA!#5r,E!#5r%Z]!#5r@!#5x&1WO1S4FO1S4G!#6&+H!#6&%I!ty$3!ty&J!#6&&H!#6&2I!#6&+J!#6&=H!#6&,H!v@&KQ4D!#6&+I!{E:Q1of>!{H'!zL,LQ26!wf'L!#654!wY$!#65$M!#65j!tB%28O3S4N!#6&~!#6&GO!#6&4=!#6&%P!#4e8!vQ&f0Q!v2%Q4I!z@1!sy+S4Q!#6&,Q!#6&53Z!#5u<LQ26!#43$!t-;Q3uQ27Q3v!#Ty$4R!#5p,R!#5p38!#5p-RO2S4S!#5p08!yQ>?!yQ5T!tn:!y'YT!y',U!#5p~!#5p]N!u`;!#5p5;!#5p,;!}_&V!#5p%N!ug$NQ4V!}0'N!#Dl;!#Do$uO1S4WO1S4X!#3e$Y!#6$,!#Zr%4Z!#6$;K!#4,%!#[+04O!#6$2NQ4K!#6$/\9S4\!tv$SQ4Zg00]U!#6$,\!#6$%_1!#DtB!#5p-]!#5p%^!ti$I!ti&_!#5p&]!#5p2^!#5p+_!#5p=]!#5p,]!v0&`Q4[!#5p+^!{E=Q1of@!{H3!zO,aQ2<!wq'a!#5{5Y!#5{'b!#5{g!t?%2@O3S4c!#5p~!#5p?d!#5p4?!#5p%e!#4`8!vF&f0Q!v#%Q4^!z01!sy+S4f!#5p,f!#5p52B!#5p<aQ2<!#4$$!t-;Q3uQ2?Q3v!#s2$4g!#5p,g!#5p3@!#5p-gO2S4h!#5p0@!yQAA!yQ=i!ty:!y'Vi!y',j!#5p~!#5pUc!uU;!#5p5B!#5p,!#Ck&k!#5p%c!u_$cQ4k!|}'c!#Db:!#5`&l!#5`,l!su&m!#5`;`!#3u%n!yN2!#5`2cQ4`!#5`/`MS4o!tf$SQ4mg00ai!#5`,o!#5`%cE!#DbC1Q!#DZ$p!#5h+q!#5h%r!tq$^!tq&s!#5h&q!#5h2r!#5h+s!#5h=q!#5h,q!v8&tQ4n!#5h+r!{=@Q1ofB!{@;!zJ,uQ2C!wt'u!#5s5l!#5s'v!#5sd!t<%2!vM$w!#5h~!#5h7x!#5h4A!#5h%y!#4X8!v;&f0Q!ut%Q4r!z81!sy+S4z!#5h,z!#5h6G!#5h<uQ2C!#3m$!t-;Q3uQ2DQ3v!$%;$4{!#5h,{!#5h3E!#5h-{O2S4|!#5h0E!yQDC!yQE}!u+:!y'S}!y',~!#5h~!#5hMw!uJ;!#5h5G!#5h,G!}_%50!#5h%w!uW$wQ5!#]s'w!#bH=4WO1S5!#3]$52!#5p+5!#_>%53!#5p;t!#3}$54!yV2!#5p2wQ4t!#5p/daS55!tn$SQ53g00f=!#5p+55!#5p%gY!#DRC!#5h+56!#5h$57!ti$r!ti&8!zq&56!#5h157!#5h'58!#5h<!s}$!#5h%56!v0&9Q54!{=+57!{=CQ1ofD!{@C!zM+5:Q2H!x#&5:!#5s4!wj$O3O2S5;!#5sa!t9%2KO3S5<!#5h~!#5h-5=!#5h4C!#5h$5>!vi8!v0'f0Q!ui%Q57!uj0!sy,S5?!#5h+!s2+!#5h/M!#5h;!t6$f0!t-?Q3uQ2JQ3v!$7<$5@!#5h+5@!#5h3K!#5h,5@O2S5A!#5h0K!yQGE!yQMB!u7:!y'PB!y',C!#5h~!#5hD5<!u?;!#5h5M!#5h,M!}_&D!#5h$5<!uO$<Q5D!|g'<!#DR:!#5`&E!#5`,E!su&F!#5`:59!#3u%G!yN2!#5`15<Q59!#5`/i5S5H!tf$SQ5Fg00jQ!#5`,H!#5`%km!#b6F!#b9$VO1S5IO1S5JO1S5K!#5x+L!#5x%M!u%$7!u%&N!#5x&L!#5x2M!#5x+N!#5x=L!#5x,L!vH&OQ5G!#5x+M!{MFQ1ofF!{PK!z`,PQ2N!xB'P!#6'5E!#6''Q!#6'^!t6%2PO3S5R!#5x~mO5S5S!#5x4E!#5x%T!#4h8!u}&f0Q!u^%Q5M!zH1!sy+S5U!#5x,U!#5x6j!#5x<PQ2N!#3g$!t-;Q3uQ2OQ3v!$BJ$5V!#5x,V!#5x3P!#5x-VO2S5W!#5x0P!yQJG!yQUX!uB:!y'MX!y',Y!#5x~!#5x=R!u4;!#5x5!$>],2!$>]%5Z!#5x%R!uG$RQ5Z!|\'R!#b>>!#bA$tO1S5[O1S5\O1S5]!#3m$^!#68,^!t5&_!#68;O!#45%`!yf2!#682RQ5O!#68/mIS5a!t~$SQ5_g00ne!#68,a!#68$10A!#DrB!#5x-b!#5x%c!ti$M!ti&d!#5x&b!#5x2c!#5x+d!#5x=b!#5x,b!v0&eQ5`!#5x+c!{MIQ1ofH!{PS!zc,fQ2S!xM'f!#6'5^!#6''g!#6'[!t3%2XO3S5h!#5x{i!#5x4G!#5x%!$>R7!te&!#5x$!uS$Q5c!z01!sy+S5k!#5x,k!#5x6r!#5x<fQ2S!#3\$!t-;Q3uQ2WQ3vQ2qO1S5l!#5x,l!#5x3X!#5x-lO2S5m!#5x0X!yQMI!yQ]n!uM:!y'Jn!y',o!#5x~!#5x5h!u%;!#5x5Z!#5x,Z!}_&p!#5x%h!u?$hQ5p!|Q'h!#Dr;!#5`%q!#5`,!#_4%5r!#5`;e!#3u%s!yN2!#5`2hQ5e!#5`-11]S5t!tf$SQ5rg0139!#5`,t!#5`%4U!#bFE!#Db$u!#5h+v!#5h%w!tq$c!tq&x!#5h&v!#5h2w!#5h+x!#5h=v!#5h,v!v8&yQ5s!#5h+w!{=LQ1ofJ!{@[!zV,zQ2[!xH'z!#5s5q!#5s'{!#5sX!t0%2]O3S5|!#5hs}!#5h4I!#5h%~!#4X8!ug&f0Q!uH%Q5w!z81!sy+S60!#5h+!s2+!$6~/p!#5h<zQ2[!#3A$!t-;Q3uQ2\Q3v!$km$61!#5h+61!#5h3]!#5h,61O2S62!#5h0]!yQPK!yQd63!uX:!y'F6!#D_'S64!#5h~!#5h,|!tv;!#5h5_!#5h,_!}_%65!#5h%|Q1oQ5|Q65!|F'|!#bF=5\O1S66O1O1S67!#5p+67!s}&8!#5p;y!#3}$69!yV2!#5p2|Q5y!#5p/61S6:!tn$SQ68g017M!#5p+6:!#5p%8i!#DRC!#5h+6!$mb%6<!ti$w!ti&!$>_&6;!#5h16<!#5h'6=!#5h<6!$+'';!sj$!v0$>Q69!{=+6<!{=OQ1ofL!{@c!zY,?Q2`!xS&6?!#5s4!x>$O3O2S6@!#5sU!t,%2cO3S6A!#5hj6B!#5h4K!#5h$6C!vi8!u\'f0Q!u=%Q6<!u>0!sy,S6D!#5h,D!#5h6D!#5h;!t6$f0!t-?Q3uQ2bQ3vQ1CO1S6E!#5h,E!#5h3c!#5h-EO2S6F!#5h0c!yQSM!yQmG!uc:!y'DG!y',H!#5h~xQ6A!tk;!#5h5e!#5h,e!}_&I!#5h$6A!u/$AQ6I!|;'A!#DR:!#5`&J!#5`,J!su&K!#5`:6>!#3u%L!yN2!#5`16AQ6>!#5`/:ES6M!tf$SQ6Kg01;a!#5`,M!#5`%==!$EVH5IO1S6NO1S6O!#5p+!%'w%6Q!ty$<!ty&!$>_&6P!#5p2Q!#5p+R!#5p=P!#5p,!%3<$S6SQ6L!#5p+Q!{ERQ1ofN!{Hk!zd,TQ2f!xf'T!#5{5J!#5{'U!#5{R!t&%2hO3S6V!#5pcW!#5p4M!#5p%!#P\8!uQ'f0Q!u2%Q6Q!z@1!sy+S6Y!#5p,Y!#5p6K!#5p<TQ2f!#33$!t-;Q3uQ2gQ3v!$t]$6Z!#5p,Z!#5p3h!#5p-!zM$[!#5p0h!yQVO!yQu\!un:!y'A\!y',]!#5pyV!t`;!#5p5j!#5p,j!}_&^!#5p%V!u#$VQ6^!|0'V!$EV@5[O1S6_O1S6`!#3e$a!#6$,a!t,&b!#6$;S!#4,%!#UR06W!#6$2VQ6S!#6$/>YS6d!tv$SQ6bg01@5!#6$,d!#6$%AQ!#DbB!#5p-!%-$%6!~}$6Q!ti&!$>_&6e!#5p2f!#5p+g!#5p=e!#5p,!#:%&hQ6c!#5p+f!{EUQ1ofP!{Hs!zg,iQ2!$<W&6i!#5{5a!#5{'j!#5{O!t#%2oO3S6k!#5p[l!#5p4O!#5p%m!#4`8!uF&f0Q!u#%Q6f!z01!sy+S6n!#5p,n!#5p6P!#5p<iQ2k!#3$$!t-;Q3uQ2nQ3vQ1OO1S6o!#5p,o!#5p3o!#5p-oO2S6p!#5p0o!yQYQ!yQ}q!uy:!y'>q!y',r!#5pqk!tU;!#5p5r!#5p,r!}_&s!#5p%k!tw$kQ6s!{}'k!#Db;!#5`%t!#5`,t!su&u!#5`;h!#3u%v!yN2!#5`2kQ6h!#5`/BmS6w!tf$SQ6ug01DI!#5`,w!#5`%Ee!#b6E!#DZ$!%8P'S6y!#5h%z!tq$f!tq&!$>_&6y!#5h2z!#5h+{!#5h=y!#5h,y!v8&|Q6v!#5h+z!{=XQ1ofR!{@{!zb,}Q2!xt+}!#5s5t!#5s'~!#5sL!s|%2uO3S70!#5hR71!#5h4Q!#5h$7!#4X9!u;&f0Q!tt%Q6z!tu0!sy,S73!#5h+!s2+!#5h/N!#5h<}Q2s!~m%!t-;Q3uQ2tQ3vQ1MO1S74!#5h+74!#5h3u!#5h,74O2S75!#5h0u!yQ\S!yQ~!yQ%76!v+:!tx:!sV$!y'&7!#5hh70!tJ;!#5h5w!#5h,w!}_%78!#5h$70!to$0Q78!{r&70!#b6=6_O1S7!%`/$7:!#5p+7:!s}&;!#5p;|!#3}$7!#UR071!#5p170Q6|!#5p/GAS7=!tn$SQ7;g01H]!#5p+7=!#5p%J9!#DRC!#5h+7>!#5h$7?!ti$z!ti&!$>_&7>!#5h17?!#5h'7@!#5h<!s}$!#5h%7>!v0&AQ7<!{=+7?!{=[Q1ofT!{@~!{@$!ze,BQ2x!y#'B!#5s4!xj$O3O2S7C!#5sI!sy%2{O3S7D!#5hKE!#5h4S!#5h%F!vi8!u0'f0Q!ti%Q7?!z01!sy+S7G!#5h,G!#5h6c!#5h;!t6$!~b$!t-<Q3uQ2zQ3v!%[J$7H!#5h,H!#5h3{!#5h-HO2S7I!#5h0{!yQ_U!yQ~!yQ2J!v7:!y'8J!y',K!#5haD!t?;!#5h5}!#5h,!%6c%7L!#5h%D!tg$DQ7L!{g'D!#DR:!#5`&M!#5`,!$FM%7N!#5`:7A!#3u%O!yN2!#5`2DQ7A!#5`/KUS7P!tf$SQ7Ng01M1!#5`,P!#5`%NM!#b6F[O1S7Q!#5h+!%HB%7S!tq$?!tq&T!#5h&R!#5h2S!#5h+T!#5h=R!#5h,!$:e%7UQ7O!#5h+S!{=^Q1ofV!{@~!{@0!zh,V!zh$!y2%V!#5s5M!#5s'W!#5sF!sv&1O3S7X!#5hCY!#5h4U!#5h%Z!#4X8!t}&f0Q!t^%Q7S!z81!sy+S7[!#5h,[!#5h525!#5h<VQ2~!~W%!t-;Q3uQ30Q3v!%gR$7\!#5h,\!#5h231!#5h-\O2S7]!#5h/!sG$!yQ_W!yQ~!yQ:^!vB:!y'5^!y',_!#5hYX!t4;!#5h433!#5h+33!}_&`!#5h%X!t_$XQ7!#z5&7X!$EFA!$EI$s!#3e&!#3i$!#b2,7!#b2%7!#b2;7U!#41%!#b207Y!#5|2XQ7U!#5|/OiS7d!tz$SQ7bg01QE!#5|,!#b2&Ra!#D^B!#5t-!#b2%7f!ti$!#cu%7!#b2&7!#b227!#b2+7!#b2=7!#b2,7!#b2%7hQ7!#b2+7f!{IaQ1ofX!{L~!{L8!zw,i!zw$!yI%!#b^57!#b^'7!#b^D!ss&6O3S7k!#5t;!#b25W!#5t%!#b28!tr'f0Q!tS%Q7!#\X0!sy,S7!#b2,7!#b262;!#5t<iQ34!~X%!t-;Q3uQ35Q3vQ2:O1S7!#b2,7!#b2336!#5t-oO2S7!#b20!sG$!yQbY!yQ~!yQBq!vM:!y'2q!y',r!y'<s!#5w:k!t+;!%UE5`!#5w+1`!}b&t!#5w%k!tZ$kQ7t!{T'!#b56c!#5V+!%V/&7!#b$;7!#b$%7!#b$07!#b$27kQ7!#b$0T=S7w!tY$SQ7ug01UY!#5V,!#b$&W5!#5V1]!tD$!#aS%7!$Dc&1\!#5111]!#51+!$Dc=1\!#51+1\!uc$Q7!#aP+1]!z[dQ1ofZ!z^~!z^@!z4,yQ1a!xc'y!#594!&&-%O2S7z!#59@!sp%!z~8{!#5'4Y!#5'%|!#3s8!td&f0Q!tE%!sy2Q!sy,S7}!#5',}!#5'-g01XQS7~!#RhByQ1a!}a$!t3<g01Xn!zl$sO2Q3TQ3s!sx$g01Z7!t,+6Q7|g01[>S80fYO1O6!vt$r!ua$g01\IS81fYg01]\S82g01^<Q16Q15O1S83Q1<O2S84g01^\S85Q!s9$!wp&4Q82Q84Q!s=+!x7%!s=5!xV$!s=5!xu$!s=5!y<$!s=5!y[$!s=5!yz$!s=5!zA$!s=5!z`$!s=5!{#$!s=5!{F$!s=5!{e$!s=5!|+$!s=5!|K$!s=5!|j$!s=4!}1%4g01_<Q84O1O3S86O3S87O3S88O3S89O3S8:O3S8;O3S8<O3S8=O3S8>O3S8?O3S8@O3S8AO3S8BO3S8CO3S8DO3S8EQ3nQ3^O4O6Q7xf0O6!#3n$O7Q7p!s5,!ye&7o!y:$_\S8FQ3RQ7oQ2;!#B~&~!s5%O2O2!su%mQ80fW!yy+_!}o%81fWQ8D!tF/g!tF1]!tF5\O2Q!tA&\Q25!tA-\!#MD%!sp%ZQ80fU!tA+K!tA+UQ8C!tA/T!tA1I!tA5H!tA,HQ1c!tA-H!}_&!sp%FQ80fS!tA+7!tA+SQ8B!tA/@!tA15!tA54!tA,4Q1N!tA-4!#mN%!sp%2Q80fQ!tA'6r!tA+QQ8A!tA-6{!tA06!x?56o!tA+6oQ1P!tA,!s5$!tA+6!x:$O!tA+]!tA+OQ8@!tA/!x:16[!tA5Z!tA,ZQ1K!tA-Z!$5`%!sp%XQ80fM!tA+H!tA+MQ8?!tA/R!tA1F!tA5E!tA,EQ1D!tA-E!$Em%!sp%CQ80fK!tA+4!tA+KQ8>!tA/=!tA12!tA51!tA,1Q1p!tA-1!$Ur%!sp$5~Q80fI!tA'5o!tA+IQ8=!tA-5!}S15m!tA45l!tA+5lQ2r!tA,!s5$!tA,jQ80fG!tA+Y!tA+GQ8<!tA/d!tA1W!tA5V!tA,VQ2j!tA-V!$v4%!sp%TQ80fE!tA+C!tA+EQ8;!tA/N!tA1A!tA5@!tA,@Q2M!tA-@!%-I%!sp%>Q80fC!tA'4~!tA+CQ8:!tA/8!tA04|!tA44{!tA+4{Q2G!tA,!s5$!tA+4yQ80fA!tA+j!tA+AQ89!tA-4s!tA1h!tA5g!tA,gQ2B!tA-g!%NS%!sp%eQ80f?!tA+U!tA+?Q88!tA/_!tA1S!tA5R!tA,RQ3Z!tA-!%^`&!sp%PQ80f=!tA+@!tA+=Q87!tA/J!tA1>!tA5=!tA,=Q4<!tA-=Q!%nr$!sp%:Q80f;!tA'3z!tA+;Q86!tA/4!tA03y!tA4!%}H'!tF&!&%F-!&%d'Q7~!s?3!tZ+1@f9!tM&0f9!ta$3k!tD19!&;%3qO2S8G!#Q|,x!s~/S8HO3S8I!s]320O2S8J!s]0!v4%S8KO3S8L!sX46O2S8M!sX0!x%%S8NO3S8O!sX4<O2S8P!sX0!yv%S8QO3S8R!sX4CO2S8S!sX1!{k$S8TO3S8U!sX4HO2S8V!sX1!}`$S8WO3S8X!sX4NO2S8Y!sX1j!sX%ZO3S8[!sX4SO2S8\!sX1r!sX%]O3S8^!sX4[O2S8_!w[1p!sX%`O3S8a!sX4`O2S8b!sX1D!sX%cO3S8d!sX4fO2S8e!sX1K!sX%fO3S8g!sX4kO2S8h!sX1P!sX%iO3S8j!sX4sO2S8k!sX1N!sX%lO3S8m!sX4xO2S8n!sX1c!sX%oO3S8p!sX4~O2S8q!v|15!sX%rO3S8s!sU034O2S8t!sU1;!sU%uO3S8vO2S8wO2S8!tY$yO2S8zO2S8{O2S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2Q3LQ39Q8IQ9!#Nv'!&0I$?Q1<f0Q8H!#O=+\Q1<Q8HO2Q8Gg01`gS96f8!#H@3aQ1dO4Q8EO3S97!#HP$Q3\Q3Og01b9O2S98!s6$]g01bYS99!tE%O2O2O6O6!t_$LQ94!t_&!%{2%!t_'K!t_3KO2Q8JQ!tZ$97!#J#$Q!t1'Q!t+%23!t+0OQ9!$2z&!%mF%!t+'N!t+3NO2Q8M!t+,6Q28!t+48!t+0RQ92!t+'@!t+0Q!t+3QO2Q8P!t+,!sX$!t+3@!t+0UQ91!t+'E!t+0T!t+3TO2Q8S!t+,CQ2E!t+4E!t+0XQ9!$qD&!%D:%!t+'W!t+3WO2Q8V!t+,HQ2K!t+4K!t+0[Q8~!t+'P!t+0Z!t+3ZO2Q8Y!t+,NQ2P!t+4P!t+0^Q8!#Uq&!%$R%!t+']!t+3]O2Q8\!t+,SQ2X!t+4X!t+0aQ8|!t+']!t+0`!t+3`O2Q8_!t+,[Q2]!t+4]!t+0dQ8{!t+'c!t+0c!t+3cO2Q8b!t+,`Q2c!t+4c!t+0gQ8!%Z&&!$WF%!t+'f!t+3fO2Q8e!t+,fQ2h!t+4h!t+0jQ8y!t+'o!t+0i!t+3iO2Q8h!t+,kQ2o!t+4o!t+0mQ8x!t+'u!t+0l!t+3lO2Q8k!t+,sQ2u!t+4u!t+0pQ8w!t+'{!t+0o!t+3oO2Q8n!t+,xQ2{!t+4{!t+0sQ8v!#]O&1!t+0r!t+3rO2Q8q!t+,~Q31!t+331!t+,!s{%6!s{0u!s{3uO2Q8t!s{+34Q36!s{46!s{'O4!s$?Q39Q3=Q3K!#8v&d!tJ/1d!tJ21dO2Q3<!tJ+1aQ1d!tJ31d!vM/3?Q3J!t+'@f!&Y-%9:!t60!zo+S9!&6u'hQ9;!tE'hO2Q9:f3O6Q3>Q81!tL&e!#Fa&39Q3AQ3I!t60gO2S9<!t60h!t6,=!sR'jQ9=!t6'jO2Q9<f2O6Q3@!t6,g!t6/CQ3H!t60iO2S9>!t60j!t6,!%Us'lQ9?!t6'lO2Q9>f1O6Q3B!t6,i!t6/FQ3G!t60kO2S9!#9q/1!#s#+9A!yT'EQ9A!t6&3EO2Q9@f0O6Q3D!t6,k!t6&g01c;S9B!&\@%!x>+!s7'2!ys'!s7&2|!{%'!s7'v!|@'!s7'p!}W'!s7'!$Yf%!s7,d!#4,&!s7'^!#5D&!s7'Y!#6[&!s7'Q!#7r&!s7'L!#91&!s7'F!#:H&!s7'A!#;_&!s7'9!#<v&!s7'4!#>5&!s7&1~!#?L&!s7%f8!#@t$g01dG!s8$O2g01eTS9!%gf$n!{\$Og01fjO2S9DO3O7Q9CQ20Q1nQ!s6-6!s62<!s62C!s62H!s62N!s62S!s62[!s62`!s62f!s62k!s62s!s62x!s62~!s6134!s611a!s6,!#3c0MeO4O4i263R1!zh%6i273R14!s3$7i283R1!&\F$8i293R1!&\G$9i2:1B!s1$:i2;1A!s1$;i2<1c!s1$<i2=1p!s1$=i2>4regs!s4$>o").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (*             (   ): ULK lies inside ULB and ULE (ublk_loop's lkeeps_trans side goals, which ran `revert Hx; cbv;
     tauto` per use: 5.4 s user per sentence); proved once here by case on ULK's 21 registers *)
  Lemma ULK_ULB : forall x : reg, In x ULK -> In x ULB.
  Proof.
    intros x Hx. cbn [ULK In] in Hx.
    repeat destruct Hx as [<-|Hx]; try contradiction; cbn [ULB In]; repeat (first [left; reflexivity| right]).
  Qed.
  Lemma ULK_ULE : forall x : reg, In x ULK -> In x ULE.
  Proof.
    intros x Hx. cbn [ULK In] in Hx.
    repeat destruct Hx as [<-|Hx]; try contradiction; cbn [ULE In]; repeat (first [left; reflexivity| right]).
  Qed.

  Section BLK.
    Variable spv : Z.
    Hypothesis Hspv : 0 <= spv /\ spv + 24 <= two64.
    Hypothesis Hs16 : rdn USEGS m (Z_to_bv 64 (spv + 16)) 8 = Some (W8 (Z_to_bv 64 NEG5552)).
    Hypothesis Hs8 : rdn USEGS m (Z_to_bv 64 (spv + 8)) 8 = Some (W8 (Z_to_bv 64 5552)).

    Lemma ublk_loop : forall (c : nat) regs (i : nat) (ab : Z * Z) (rem : Z),
      CK16 regs -> getr regs 2 = Z_to_bv 64 spv ->
      getr regs 23 = Z_to_bv 64 AMAGICv -> getr regs 24 = Z_to_bv 64 65521 ->
      getr regs 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat i) -> getr regs 12 = Z_to_bv 64 rem ->
      getr regs 14 = Z_to_bv 64 (fst (adler_blocks i ab PL)) ->
      getr regs 13 = Z_to_bv 64 (snd (adler_blocks i ab PL)) ->
      0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 ->
      rem = len0 - 5552 * Z.of_nat i -> 5552 * Z.of_nat (S c) <= rem < 5552 * Z.of_nat (S c) + 5552 ->
      exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1b0)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x318)) : word) m rom)
        /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks (i + S c) ab PL))
        /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks (i + S c) ab PL))
        /\ getr r 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat (i + S c))
        /\ getr r 12 = Z_to_bv 64 (rem - 5552 * Z.of_nat (S c))
        /\ lkeeps ULK regs r.
    Proof.
      induction c as [|c IH]; intros regs i ab rem HCK R2 R23 R24 R11 R12 R14 R13 Hab1 Hab2 Hrem Hc; ck16 HCK.
      - (* [comment removed for export] *)
        set (q := adr0 + 5552 * Z.of_nat i) in *.
        set (ab1 := adler_blocks i ab PL) in *.
        pose proof (adler_blocks_bound16 i (fst ab) (snd ab) PL Hab1 Hab2) as Hb16.
        rewrite <- surjective_pairing in Hb16. fold ab1 in Hb16. destruct Hb16 as [HbA HbB].
        (* [comment removed for export] *)
        eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom)
                 (fun r => getr r 26 = Z_to_bv 64 (q + Z.of_nat 0)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS q 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS q 0)))
                           /\ getr r 27 = Z_to_bv 64 (two64 - Z.of_nat 347)
                           /\ getr r 12 = Z_to_bv 64 (rem - 5552)
                           /\ getr r 11 = Z_to_bv 64 (q + 5552)
                           /\ getr r 2 = Z_to_bv 64 spv /\ getr r 23 = Z_to_bv 64 AMAGICv /\ getr r 24 = Z_to_bv 64 65521
                           /\ CK16 r
                           /\ lkeeps ULK regs r)).
        { eexists. split.
          - stepz F_adler32_z_x1b0 D_adler32_z_x1b0.
            ld_slot F_adler32_z_x1b4 D_adler32_z_x1b4 (Z_to_bv 64 NEG5552 : word) Hs16.
            stepz F_adler32_z_x1b8 D_adler32_z_x1b8.
            match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
              replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
                by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
            ld_slot F_adler32_z_x1bc D_adler32_z_x1bc (Z_to_bv 64 5552 : word) Hs8.
            stepz F_adler32_z_x1c0 D_adler32_z_x1c0.
            stepz F_adler32_z_x1c4 D_adler32_z_x1c4. negz.
            apply mst_refl.
          - rewrite adler_fold_bytes_0. unfold CK16, NEG. post. }
        cbv beta. intros r1 (S26 & S14 & S13 & S27 & S12 & S11 & S2 & S23 & S24 & HCK1 & K1).
        destruct (ub16_loop m rom adr0 len0 Hrd Hnw Ha0 346 r1 ab1 q 0 HCK1 S26 S14 S13 S27 ltac:(lia) ltac:(lia) ltac:(lia))
          as (r2 & M2 & A2 & B2 & C2 & K2).
        change (0 + 16 * 347)%nat with (Z.to_nat NMAX) in A2, B2.
        pose proof (sums_range64' ab1 (BS q (Z.to_nat NMAX)) HbA HbB (bytes_at_bytes _ _ _ _)
                      ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [HA HB].
        destruct (ubmod_run m rom r2 _ _ (rem - 5552) A2 B2
                    ltac:(kept K2 S23 (23%bv : reg)) ltac:(kept K2 S24 (24%bv : reg)) ltac:(kept K2 S12 (12%bv : reg))
                    HA HB ltac:(lia))
          as (r3 & M3 & A3 & B3 & T3 & U3 & K3).
        assert (E12 : getr r3 12 = Z_to_bv 64 (rem - 5552)) by (rewrite (K3 (12%bv : reg)), (K2 (12%bv : reg)) by (cbv; tauto); exact S12).
        assert (E11 : getr r3 11 = Z_to_bv 64 (q + 5552)) by (rewrite (K3 (11%bv : reg)), (K2 (11%bv : reg)) by (cbv; tauto); exact S11).
        assert (Hsh : Z.shiftr (rem - 5552) 4 < 347).
        { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
        assert (Hsh0 : 0 <= Z.shiftr (rem - 5552) 4) by (apply Z.shiftr_nonneg; lia).
        eexists. split; [|split; [|split; [|split; [|split]]]].
        + eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          stepb_ft F_adler32_z_x314 D_adler32_z_x314 ltac:(condZ).
          apply mst_refl.
        + gres. rewrite A3. replace (i + 1)%nat with (S i) by lia.
          rewrite (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity.
        + gres. rewrite B3. replace (i + 1)%nat with (S i) by lia.
          rewrite (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity.
        + gres. rewrite E11. zbv.
        + gres. rewrite E12. zbv.
        + eapply lkeeps_trans; [exact K1|].
          intros x Hx. rewrite (K3 x (ULK_ULE x Hx)), (K2 x (ULK_ULB x Hx)). reflexivity.
      - (* [comment removed for export] *)
        set (q := adr0 + 5552 * Z.of_nat i) in *.
        set (ab1 := adler_blocks i ab PL) in *.
        pose proof (adler_blocks_bound16 i (fst ab) (snd ab) PL Hab1 Hab2) as Hb16.
        rewrite <- surjective_pairing in Hb16. fold ab1 in Hb16. destruct Hb16 as [HbA HbB].
        eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom)
                 (fun r => getr r 26 = Z_to_bv 64 (q + Z.of_nat 0)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS q 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS q 0)))
                           /\ getr r 27 = Z_to_bv 64 (two64 - Z.of_nat 347)
                           /\ getr r 12 = Z_to_bv 64 (rem - 5552)
                           /\ getr r 11 = Z_to_bv 64 (q + 5552)
                           /\ getr r 2 = Z_to_bv 64 spv /\ getr r 23 = Z_to_bv 64 AMAGICv /\ getr r 24 = Z_to_bv 64 65521
                           /\ CK16 r
                           /\ lkeeps ULK regs r)).
        { eexists. split.
          - stepz F_adler32_z_x1b0 D_adler32_z_x1b0.
            ld_slot F_adler32_z_x1b4 D_adler32_z_x1b4 (Z_to_bv 64 NEG5552 : word) Hs16.
            stepz F_adler32_z_x1b8 D_adler32_z_x1b8.
            match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
              replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
                by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
            ld_slot F_adler32_z_x1bc D_adler32_z_x1bc (Z_to_bv 64 5552 : word) Hs8.
            stepz F_adler32_z_x1c0 D_adler32_z_x1c0.
            stepz F_adler32_z_x1c4 D_adler32_z_x1c4. negz.
            apply mst_refl.
          - rewrite adler_fold_bytes_0. unfold CK16, NEG. post. }
        cbv beta. intros r1 (S26 & S14 & S13 & S27 & S12 & S11 & S2 & S23 & S24 & HCK1 & K1).
        destruct (ub16_loop m rom adr0 len0 Hrd Hnw Ha0 346 r1 ab1 q 0 HCK1 S26 S14 S13 S27 ltac:(lia) ltac:(lia) ltac:(lia))
          as (r2 & M2 & A2 & B2 & C2 & K2).
        change (0 + 16 * 347)%nat with (Z.to_nat NMAX) in A2, B2.
        pose proof (sums_range64' ab1 (BS q (Z.to_nat NMAX)) HbA HbB (bytes_at_bytes _ _ _ _)
                      ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [HA HB].
        destruct (ubmod_run m rom r2 _ _ (rem - 5552) A2 B2
                    ltac:(kept K2 S23 (23%bv : reg)) ltac:(kept K2 S24 (24%bv : reg)) ltac:(kept K2 S12 (12%bv : reg))
                    HA HB ltac:(lia))
          as (r3 & M3 & A3 & B3 & T3 & U3 & K3).
        assert (K13 : lkeeps ULK regs r3).
        { eapply lkeeps_trans; [exact K1|].
          intros x Hx. rewrite (K3 x (ULK_ULE x Hx)), (K2 x (ULK_ULB x Hx)). reflexivity. }
        assert (E12 : getr r3 12 = Z_to_bv 64 (rem - 5552)) by (rewrite (K3 (12%bv : reg)), (K2 (12%bv : reg)) by (cbv; tauto); exact S12).
        assert (E11 : getr r3 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat (S i))).
        { rewrite (K3 (11%bv : reg)), (K2 (11%bv : reg)) by (cbv; tauto). rewrite S11. zbv. }
        assert (HCK3 : CK16 r3).
        { apply (CK16_kept ULE r2 r3); [| exact K3 | exact CKR_ULE].
          apply (CK16_kept ULB r1 r2); [exact HCK1 | exact K2 | exact CKR_ULB']. }
        assert (Hsh : 347 <= Z.shiftr (rem - 5552) 4).
        { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_le_lower_bound; lia. }
        assert (Hsh2 : Z.shiftr (rem - 5552) 4 < two64).
        { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
        assert (A3' : getr r3 14 = Z_to_bv 64 (fst (adler_blocks (S i) ab PL))).
        { rewrite A3, (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity. }
        assert (B3' : getr r3 13 = Z_to_bv 64 (snd (adler_blocks (S i) ab PL))).
        { rewrite B3, (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity. }
        destruct (IH r3 (S i) ab (rem - 5552) HCK3
                    ltac:(kept K13 R2 (2%bv : reg)) ltac:(kept K13 R23 (23%bv : reg)) ltac:(kept K13 R24 (24%bv : reg))
                    E11 E12 A3' B3' Hab1 Hab2 ltac:(lia) ltac:(lia))
          as (r4 & M4 & A4 & B4 & C4 & T4 & K4).
        eexists. split; [|split; [|split; [|split; [|split]]]].
        + eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          stepb_tk F_adler32_z_x314 D_adler32_z_x314 ltac:(condZ).
          exact M4.
        + rewrite A4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
        + rewrite B4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
        + rewrite C4. zbv.
        + rewrite T4. zbv.
        + eapply lkeeps_trans; [exact K13 | exact K4].
    Qed.
  End BLK.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma utail8_run : forall regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) -> getr regs 12 = Z_to_bv 64 rest ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    0 < rest < 16 -> adr0 <= q -> q + Z.of_nat n + rest <= adr0 + len0 ->
    0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 -> Z.of_nat n + rest <= NMAX ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x480)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps UKP regs r.
  Proof.
    intros regs ab q n rest R11 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x484)) : word) m rom)
             (fun r => getr r 10 = Z_to_bv 64 (NEG 1)
                       /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat n)
                       /\ getr r 12 = Z_to_bv 64 (Z.of_nat (S (Z.to_nat (rest - 1))))
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n)))
                       /\ lkeeps UKP regs r)).
    { eexists. split.
      - stepz F_adler32_z_x480 D_adler32_z_x480. negz. apply mst_refl.
      - unfold NEG. post. }
    cbv beta. intros r1 (S10 & S11 & S12 & S14 & S13 & K1).
    destruct (utb_loop m rom adr0 len0 Hrd Hnw Ha0 (Z.to_nat (rest - 1)) r1 ab q n S10 S11 S12 S14 S13 Hq ltac:(lia))
      as (r2 & M2 & A2 & B2 & K2).
    pose proof (sums_range64' ab (BS q (n + S (Z.to_nat (rest - 1)))) Hab1 Hab2 (bytes_at_bytes _ _ _ _)
                  ltac:(rewrite Zlen_bytes_at; lia)) as [HA HB].
    destruct (utmod_run m rom Himg r2 _ _ A2 B2 HA HB) as (r3 & M3 & A3 & B3 & K3).
    destruct (ucomb_run m rom r3 _ _ A3 B3) as (r4 & M4 & V4 & K4).
    exists r4. split; [|split].
    - eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3 | exact M4].
    - rewrite V4. replace (n + Z.to_nat rest)%nat with (n + S (Z.to_nat (rest - 1)))%nat by lia. reflexivity.
    - kp_chain.
  Qed.

  (* [comment removed for export] *)
  Lemma utail_run : forall regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 22 = Z_to_bv 64 (q + Z.of_nat n) -> getr regs 12 = Z_to_bv 64 rest ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + rest <= adr0 + len0 ->
    0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 -> Z.of_nat n + rest <= NMAX ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x478)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps UKP regs r.
  Proof.
    intros regs ab q n rest R22 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    destruct (Z.eq_dec rest 0) as [-> | Hne].
    - pose proof (sums_range64' ab (BS q n) Hab1 Hab2 (bytes_at_bytes _ _ _ _)
                    ltac:(rewrite Zlen_bytes_at; lia)) as [HA HB].
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x4a0)) : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_adler32_z_x478 D_adler32_z_x478.
          stepb_tk F_adler32_z_x47c D_adler32_z_x47c ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S14 & S13 & K1).
      destruct (utmod_run m rom Himg r1 _ _ S14 S13 HA HB) as (r3 & M3 & A3 & B3 & K3).
      destruct (ucomb_run m rom r3 _ _ A3 B3) as (r4 & M4 & V4 & K4).
      exists r4. split; [|split].
      + eapply msteps_trans; [exact M3 | exact M4].
      + rewrite V4. replace (n + Z.to_nat 0)%nat with n by lia. reflexivity.
      + kp_chain.
    - eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x480)) : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (q + Z.of_nat n)
                         /\ getr r 12 = Z_to_bv 64 rest
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_adler32_z_x478 D_adler32_z_x478.
          stepb_ft F_adler32_z_x47c D_adler32_z_x47c ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S11 & S12 & S14 & S13 & K1).
      destruct (utail8_run r1 ab q n rest S11 S12 S14 S13 ltac:(lia) Hq Hfit Hab1 Hab2 Hn) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma ushort_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    len0 < 16 -> len0 <> 1 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 H16 H1.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    rewrite <- (adler_short_exit a PL) by (rewrite Zlen_bytes_at; lia). cbv zeta.
    pose proof (short_a_range (lo16 a) (hi16 a) PL Hlo (bytes_at_bytes _ _ _ _) ltac:(rewrite Zlen_bytes_at; lia)) as HA.
    pose proof (sums_range64 (lo16 a) (hi16 a) PL Hlo Hhi (bytes_at_bytes _ _ _ _)
                  ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [_ HB].
    set (ab := (lo16 a, hi16 a)) in *.
    destruct (Z.eq_dec len0 0) as [Hz | Hnz].
    - (* [comment removed for export] *)
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0xe8)) : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst (adler_fold ab PL))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab PL)) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_adler32_z_xa4 D_adler32_z_xa4.
          stepb_ft F_adler32_z_xa8 D_adler32_z_xa8 ltac:(condZ).
          stepb_tk F_adler32_z_xac D_adler32_z_xac ltac:(condZ).
          apply mst_refl.
        - rewrite Hz. change (Z.to_nat 0) with 0%nat. rewrite adler_fold_bytes_0. subst ab. post. }
      cbv beta. intros r1 (S14 & S13 & K1).
      destruct (usmod_run m rom Himg r1 _ _ S14 S13 ltac:(lia) HB) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
    - eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0xcc)) : word) m rom)
               (fun r => getr r 12 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                         /\ getr r 10 = Z_to_bv 64 (adr0 + Z.of_nat 0 + Z.of_nat (S (Z.to_nat (len0 - 1))))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0))) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_adler32_z_xa4 D_adler32_z_xa4.
          stepb_ft F_adler32_z_xa8 D_adler32_z_xa8 ltac:(condZ).
          stepb_ft F_adler32_z_xac D_adler32_z_xac ltac:(condZ).
          stepz F_adler32_z_xb0 D_adler32_z_xb0. rewrite (zv_not adr0) by lia.
          stepz F_adler32_z_xb4 D_adler32_z_xb4.
          stepb_ft F_adler32_z_xb8 D_adler32_z_xb8 ltac:(condZ).
          stepz F_adler32_z_xbc D_adler32_z_xbc.
          stepz F_adler32_z_xc0 D_adler32_z_xc0.
          stepz F_adler32_z_xc4 D_adler32_z_xc4.
          stepz F_adler32_z_xc8 D_adler32_z_xc8. negz.
          apply mst_refl.
        - rewrite adler_fold_bytes_0. subst ab. unfold NEG. post. }
      cbv beta. intros r1 (S12 & S11 & S10 & S14 & S13 & K1).
      destruct (usb_loop m rom adr0 len0 Hrd Hnw Ha0 (Z.to_nat (len0 - 1)) r1 ab adr0 0 S12 S11 S10 S14 S13 ltac:(lia) ltac:(lia))
        as (r2 & M2 & A2 & B2 & K2).
      replace (0 + S (Z.to_nat (len0 - 1)))%nat with (Z.to_nat len0) in A2, B2 by lia.
      destruct (usmod_run m rom Himg r2 _ _ A2 B2 ltac:(lia) HB) as (r3 & M3 & V3 & K3).
      exists r3. split; [|split].
      + eapply msteps_trans; [exact M2 | exact M3].
      + exact V3.
      + kp_chain.
  Qed.

  (* [comment removed for export] *)
  Lemma umid_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    16 <= len0 < NMAX ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 Hlen. unfold NMAX in Hlen.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    assert (Hnil : PL <> []).
    { intros E. apply (f_equal (@length Z)) in E. rewrite bytes_at_length in E. cbn in E. lia. }
    rewrite <- (adler_long_exit_cons a PL PL); cycle 1.
    { rewrite Zlen_bytes_at. lia. }
    { rewrite Zlen_bytes_at. replace (Z.of_nat (Z.to_nat len0) / NMAX) with 0 by (unfold NMAX; symmetry; apply Z.div_small; lia).
      reflexivity. }
    { exact Hnil. }
    cbv zeta. rewrite Zlen_bytes_at.
    replace (Z.of_nat (Z.to_nat len0) / NMAX) with 0 by (unfold NMAX; symmetry; apply Z.div_small; lia).
    change (Z.to_nat 0) with 0%nat. rewrite adler_blocks_0.
    set (ab := (lo16 a, hi16 a)).
    pose proof (Z.div_mod len0 16 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound len0 16 ltac:(lia)) as Hmb.
    assert (Hq : 1 <= len0 / 16) by (apply Z.div_le_lower_bound; lia).
    set (k := Z.to_nat (len0 / 16 - 1)).
    assert (Hk : Z.of_nat (S k) = len0 / 16) by (subst k; lia).
    assert (Hsh : Z.shiftr len0 4 < 347).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
    assert (Hsh0 : 0 <= Z.shiftr len0 4) by (apply Z.shiftr_nonneg; lia).
    (* [comment removed for export] *)
    eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x324)) : word) m rom)
             (fun r => getr r 11 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                       /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + len0 mod 16)
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0)))
                       /\ lkeeps UKP regs r)).
    { eexists. split.
      - stepz F_adler32_z_xa4 D_adler32_z_xa4.
        stepb_tk F_adler32_z_xa8 D_adler32_z_xa8 ltac:(condZ).
        stepi F_adler32_z_x13c D_adler32_z_x13c; znorm. rewrite (zv_srli len0 4) by lia.
        stepz F_adler32_z_x140 D_adler32_z_x140.
        stepb_tk F_adler32_z_x144 D_adler32_z_x144 ltac:(condZ).
        apply mst_refl.
      - rewrite adler_fold_bytes_0. subst ab. post. }
    cbv beta. intros r0 (T11 & T12 & T14 & T13 & K0).
    destruct (uck_run r0 _ _ _ _ T11 T12 T14 T13) as (r1 & M1 & HCK1 & S21 & S11 & S12 & S14 & S13 & K1).
    destruct (ud16_loop m rom adr0 len0 Hrd Hnw Ha0 k r1 ab adr0 0 (len0 mod 16) HCK1 S11 S14 S13 S12 S21
                ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & D2 & N2 & E2 & K2).
    destruct (utail_run r2 ab adr0 (0 + 16 * S k) (len0 mod 16)
                ltac:(rewrite D2; zbv) N2 A2 B2 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(subst ab; cbn [fst]; lia) ltac:(subst ab; cbn [snd]; lia) ltac:(unfold NMAX; lia))
      as (r3 & M3 & V3 & K3).
    exists r3. split; [|split].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
    - rewrite V3. replace (0 + 16 * S k + Z.to_nat (len0 mod 16))%nat with (Z.to_nat len0) by lia. reflexivity.
    - kp_chain.
  Qed.

  (* [comment removed for export] *)
  Theorem ubody_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    len0 <> 1 -> len0 < NMAX ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 H1 Hn.
    destruct (Z.lt_ge_cases len0 16) as [Hs | Hl].
    - exact (ushort_run regs a R11 R12 R14 R13 Hs H1).
    - exact (umid_run regs a R11 R12 R14 R13 ltac:(lia)).
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma ulong_head : forall regs,
    getr regs 12 = Z_to_bv 64 len0 -> NMAX <= len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x198)) : word) m rom)
      /\ CK16 r /\ getr r 21 = Z_to_bv 64 NEG5552 /\ getr r 22 = Z_to_bv 64 4096 /\ getr r 23 = Z_to_bv 64 AddrU.p_adler32_z__190
      /\ lkeeps ULH1 regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U6AdlerB ()) [] "#+t&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003jS1>Q1<g004DS1?f0g005KS1@Q!t5$5nS1A!s~'1!t%+BO1S1CO1S1Dg006LS1Eg006hS1FQ15Q1DO2dO3S1GO2g007KS1HQ1;p,4len0O2S1IO3g01gJS1Jg01gf!sA+g00PSS1Kg003LS1Lg01i0!sD&g01iMQ!t^&!tX$!s3$!u^$MO2O2S1NQ1LQ1J!s>$1!s%$2!s/-!v\$OO1S1PO1!s$%S1QO1S1Rf!te$Si201zpB012!t<$j!tH&!sv$9O1S1TQ1Rg01_<S1Ug01jVS1VO1g01kBS1WQ!s3'bS1XQ1L!s3$l@S1Y!s3+^S1Zg01mBS1[!s;'mmS1\g01nLS1]Q1]g01nlS1^g01oLS1_Q1Lg0207S1`!s1$0D>S1aO2S1bg020ZS1cQ!sA$Q1TO2S1dO4g021AS1eO7g021aQ!t;&Q1^O2S1fg022Cf0f2g00FMS1gg00C1S1hg01fjS1iO2S1jQ1>Q1hg0235f0f2O2Q1iO3dg023a!t<$af1O3O4S1ki214__ffpB2121i228__varmap!s8$2i235__wit!s5$3g024@S1lQ1a!u&$f0i247__arith!sI$4S1m!t2$U!vs$Q!v{+24\S1nQ1Lf1O2S1oQ!v{+25:S1p!ua,\Q!vl$Q1^Q1Z!s=9_!t1$!vY%A!|T1Q!y9'O1S1qO2g025^S1rg026ES1s!sZ$3O2S1tO4Q1eO7S1ug00GIS1vQ1]O1!tD@g026hS1w!sm$d!tR'RO2S1xO3Q1rQ!s~+O8Q1fQ1k!vz%!vn%!ve%i254__x1!zp$5!{b'q!{3%yQ1Jg027KS1zQ!zw$O2f1O2pB1000pB1125f!|j'!s?%2124O5g027h!{`+MO2S1{g028H!s:,!w]3Q!{U&!wS'!w7Bb!uV$!ui%MO2!u^&!u\;!uK$a!sP$f0!ts&3S1|O6!s@$RQ1{O2Q1K!su$!~`%lf0!x?4!s%~!s%j:!z1,O1S1}!s5/!s$?S1~!sKE!s$CS20O2S21!#5T&291!x^+TQ20Q!}F&Lg01]\S22Q1Vg029]g02:IS23!{;%;2S24!s1&[S25Q25g02<:S26!t6$2Q!sP$Q!sK$Q25Q!s>$2!s6'6O2O3O3g02<YO2!y}'O3S27!~a-=E!tY$!~d$2O2f!z>+O4S28!zC,!~kW!zZ%!~=%!#9^%2S29!~B'2:Q!~=+!t,Ug02=c!u_$9Q1tO3Q!#7`'!wD%;!t5+<Q!#3LFQ1t!si$!#3M&2;O3!#3<'!#3><!#36$i264__x2!s4$6!xK%!|z%f1O2Q1lg01XQS2=f2!s7$20!s<$f2Q!#3W$20O2!#3U,!#3['!s+$6f0p,4adr!#3h&p,3Ha!s+$nwO4!#3r&Q1{Q!~$%lQ1{!sy$g0081Q1=Q1=g008KS2>g008fS2?g009oS2@g00;^S2Ap,2fxf5Q1@Q1;Q!#@8/2!s211!#>N3BO1S2!s'$C!{i,D!s1,E!|%/FQ1EO3S2Gp,1mp,3romO5Q!tO'0!tO4!t@2!s%/1Q!t?,!t'%HO1S2IO1S2J!s=/K!tB&L!tB/O3Q!v,$<eS2Mf0O1Q2>Q1>Q1<Q1?!tW&5!tW$PO1S2N!sj&OO2Q1HQ1;g02>FO2S2P!sp$!sa9!u4%4O1S2QO1S2RO1S2S!sq&T!sq'!sQ$}!|,%U!st>1Q2Q!uH%V!si&W!si02!vS42!s;78O1S2X!vX/!s$1S2YO2S2ZO3g00>1S2[g02?US2\f5f0O3O2!s$'i271r!{[$7g00@DS2]Q!s%df4!ui-OO1S2^!ud&_!ub'TO2S2`O3S2aQ!s<,{O2S2bO3S2c!vS0!s%&!#H@$2dO1S2eO1S2f!s}&g!sg'RO2S2hO3S2iQ2O!vw:!s%;1!s%~!s%V!uY%j!uj%kO1S2lO1S2mO1S2n!s<%o!x_,p!s1,qO1!s$_S2rO1S2s!sH?tO2S2uO3S2vQ2TQ2UO3S2w!x8-A!uYI!t32S2xO1S2yO1S2zO1S2{!s>'|O2S2}O3S2~Q!x],!t4%2Q2{O1S30!sQ$31O2S32O3S33!y['T!y>%34!y$0!sW'5O2S36O3S37!z4,2XO1S38!s_&9!uN42Q!tp$3:O1S3;!so%<O2S3=O3S3>!z}-4O1S3?!so&@!tP1!s_&AO2S3BO3S3C!s_-BO1S3D!s_&E!uj3!tH%F!sg%GO2S3HO3S3I!u9-dO1S3J!sg&K!tH1!s_&LO2S3MO3S3N!#5K02!se&O!sN%P!sl&Q!xO72Q!wy$3RO1S3SO1S3T!s\%UO2S3VO3S3W!~-0!s|'X!s|&Y!tj1!sd&ZO2S3[O3S3\!tj0!|#$3]O1S3!#3^%3_!v<4!tU$`!so%aO2S3bO3S3!#3],2jO1S3d!sg&e!tP1!s_&fO2S3gO3S3h!tP-8O1S3i!s_&j!y06!v#%kO1S3l!so%mO2S3nO3S3o!#5/07O1S3pO1S3q!sw&r!tX1!sg&sO2S3tO3S3u!v&0!sb%vO1S3w!sg&x!v&4!tX$y!so%zO2S3{O3S3|!wY1p!sF%}!sl&~!tU1!sd%40O2S41O3S42!yE1OO1S43O1S44!sg%45!~i:2Q2xO!~R/46O2S47O3S48Q2WQ2ZO3S49!#7f<1!s+-!s512rO1!s$>2S4:O3S4;g00AMS4<Q2?Q2@!#@J'4Q!#@c0S4=!sB'Q4;Q!#?d0S4>!#>#$2MQ4;!#?c0!sT$OO2S4?Q!#?D2!sB$TO2S4@!#66$4A!sE4WO2S4B!v$&CQ2[Q2\f4Q4;O3S4DO2S4EO2S4FO2O2S4Gg00AhS4HQ2@Q!u%-1h!#De$CQS4I!wr$!wx$2^Q1EQ!#]4$2^!#]4$4J!x='a!sC,1a!sC&KO3S4Lf4!#=q$4Jg00D\S4MQ1?f4Q4KO2g00EeS4NQ10Q1CO1S4OQ1@Q4O!#6z$Q1F!s2%!sw&PO2O2O3n010!s#$20001Q4M!tS$;Q2F!tS';Q2F!sZ&Q!#T,$4R!#EM/4>Q1gg00FgQ1<O1S4SQ1v!s1$O2S4Tg00GkS4U!v/%2@f4Q4Q!sg,g02@aS4VQ4JQ4KQ4Pg02B<Q1gQ1hg00KoS4WQ4VO1O2g02CWO=g00NKS4XQ16f0O1Q16f1!xj,6f2O1f1f0O3!s6$Lg00NiS4Yf3f2O2Q!s/$1O2O3S4Z!#JE$!sN%Q4Y!#Jw%!s/$0O2!sh&6f3O1!sA$3!sV%S4[Q4Z!sB&4O1!t$$!sB&g00OSf2!tO%f0n20!w#'12!s-%0i282b!#LT$8i292b!#RB$9i2:1n!s1$:S4\Q!uW44[pB1128!s+$9!s+$:S4]f0!}W$!#Ih6!#JS/4!#7O%4_Q4MQ2G!x:&`!w1$LQ4^O2!v#+Q1;Q4_!v%$!s1$`O2O3dO4i2;1HpB212;!|<'!tF$4!{6+;!so$dO3Q4RO3g00P7S4aQ1<Q4_Q1!~L2Q2]f6Q2!t_$1?f6!{g/O3S4bO2Q4NQ!{/1O3O2S4cO2O3f0!#Ln6!#GTU!s%5!tf%2`O3S4d!s1$bO3S4eQ2gQ2hO3Q2OQ2uO3!#BY&!sI$}O3Q2gQ32O3Q34Q36O3Q39Q3=O3Q3@Q3BO3Q3EQ3HO3Q3KQ3MO3Q3QQ3VO3Q3YQ3[O3Q3_Q3bO3Q3eQ3gO3Q3jQ3nO3Q3rQ3tO3Q3xQ3{O3Q3~Q41O3Q45Q47O3!#7\&Q2OQ4:O3!#6$3fO3i2<1b!yw$<Q1K!x+$!#8'$aO2S4g!we?f0Q!w9%Q4_!~[1fO3!sy62=!#dy&O2!s~<!}Z$!sv=!#6K$!sZ-5!wY,h!s^3!#8r'h!{q4!#;=,!s/%!#S]$S4i!#::0S4j!{+-j!#5J%k!yyz4h!yl'!yi~!yi~5S4lQ4Tg02E2!#8%&Q!w^2g02FCQ1GQ!#:z%0Q2BO1S4m!wd03v!wH,n!#:H&mQ4n!#3N%kg02G^!#8`&1b9S4oO2S4pg02I9!z5'?!#Yn%5Q1!#H~%4qO2S4r!sD$!#mO%JTS4sf0Q1?Q!~4$!z]$4o!{%22`!sZ+Q4s!#4H$!ss%tf0!sW71I!sW/f0Q2`!sM5hg02K\S4ug00S1S4v!#cU&20O2S4wQ4v!#]\&S4xO2Q1h!sy%f0!sq-S4y!#h%$!#d;'L!tG'uf0Q!s_$!sT+0!#hT&T!sM/!#k%&0!sQ2LQ1L!#<4&!su$1!sI+Q1Jf1f2O2S4z!#;z&Jf0!#_~$!sU'!#<'%o!#;m+{Q4z!sF,!#<n%!sF+g02L9!t3%!#;o:=1y!tl$=i2>1x!s1$>S4|!tz&4{pB112=!s+$>S4}!#mU'!uh'!#m+2o!#ebCu!#cnId!#oyI!u&$!#oq$yQ1JQ1T!#oZ<5!#oZ'3!#<R%4xg02LYS4~!uH$!#oK@g02MeS50!#h3[d!#o_'!uqCcQ!#gA'!#p6=2>!#p9&TO2Q1l!#e{+!#pF'2O6Q4wQ4~!{5/LQ!#j|+Q!#j^h!#uj'51!#jNB!#jpD!#j',!w4:5!#jEG!#j}+52O7S53O8!#jDD!s+$!#j<00O2!s0&2O2S54Q1lQ2=!|~&20O2!wP+f3!#jQ$3!#jK8!#jQEl!#jW05!x6%S55!x9%sQ1IQ2`O2g02NIS56!}G,!sG%rf4O6Q1?!#;F$O2g01`gS57f5Q22g01^<Q16Q15O1S58Q1<O2S59g01^\S5:Q!s9$!#>D%4Q1UQ59O1O3S5;!s;%Q4pQ1gQ4Sg01bYS5<!#7u$O2O2O6!tF+4q!tF$\IS5=f5Q5;Q4qQ4TO4O6Q4\Q!#Gy%g02OSQ4_Q4NQ4mQ1@!#:3$!#EX%O2S5>!#F|&j!#9g$5?!#Gr&j!#Gr15>!#Gr'5?!#Gr%!~A%O@!#@v14hQ5?!#?Z71hQ1=Q4L!vY$]!u?$Jg02PZS5@!uP&1G!t6&0!#]Q$5AQ1@Q5AQ1M!#<G%!s2$!#@i$5B!#Oi:4k!#J;$5C!#Bz0!#>/%Qc!#>//k!#>//RoS5DQ4JQ1GQ5Bg02TK!#=Q$Q4WQ5D!#O-%UgO=!w2-!#L,6!#>]&4iO1S5EO1S5FO1S5G!#>l'5H!w>&IQ4MQ5?!u'&J!wL&5H!wL3I!wL,J!wL0!#L;/!s}$!#D5%5H!vJ&KQ5CO3Q!#L9$5I!#FR6Q2]f7!#Ey'5LQ2_Q!w`%5L!z2$Q4YQ!wX1O3O2S5M!#L:~Q!tW%2bO3S5N!#EB&S5O!#EE~!#EEv5P!#BT14t!wL8!w?'f0Q!vx%Q5I!vy0!so41I!soC1!soI2b!so=f0!sg@!~c2e!sQ3!~c2!#\:-f!#\:,f!zm&QQ4KO3S5RQ4eQ2]!sw$Q!#Sm$Q4eQ4K!#S`2R!#[i,R!sk&S!~~41!~~%5K!|y&T!#Nz1Q4TQ!#[0+!tD$K!~|0WCS5U!tY$KQ5Sg02X_!~|-U!~|&Z;!~|A1Q!~d/!#wm%5W!ti$I!ti&X!~d'V!~d3W!~d,X!~d>V!~d-V!#KQ$5T!~a,W!~a:Q2]f8!~d'!}0,YQ2g!wF&5YQ!#X$4R!~l+Z!~l}!tT%!~^%[!~^'S5\!~a~!~aq]!}p3?f7!vk$S5^!}19!w>&f0Q!vw%Q5W!}91!sy+S5_!#3_&gQ!s2+!#Wu/R!#Wu:!t6%!~A%!t-;!~A25O!sQ3!s@-!#`\7!#;E$`!{_,a!z`-!#gN%5b!#3g1!#=H$[W!}J+!tF2g02\hQ4JQ5Q!#@q%!#<s13]!#Xp,5c!#TN+5c!{{&bg02^DQ4pg02_`!#5a/!#Rq,1?Q5[Q2g!#Sy9h!sU/Q2b!#So6hQ4uQ4v!$0g&S5d!s4$R!s4&eO2Q!#R|&Q1{Q!#Rx0!sE%!#Rx3R!sM/Q1{!#Rt24|Q4}f0!sv$!sR%!#PbT!#J$?x!#Kf1f!#Jz+f!#PeGS!$>t$f1O2S5g!#Ph0Q1{f6!#Pd35eQ4~!uE$!$A+A!#PZ]x!#PZHx!#PZTR!#PZ%R!#PZ65d!uQ${!wpY52!#OaB!we/3!#NkDQ1LQ21Q5gQ2>Q54!$9d$!$9^:!wu%4f5!wo&!#R|%sQ2bQ2hO2Q56!zE%!s>$1?Q5O!|^$Q57f7Q22Q59Q!#M:+gQ2hO4!s=4_Q2bO4Q5;O3S5hO3S5i!sR%!#MQ'Q!#ML%h!#ML-5OQ2_!t9'5i!sn%!sY4b!sY+!#=S,4MQ5W!#='%j!#<K&!#lP%5k!#=<&a!#=<2j!#=<+k!#MH@5OQ5k!#AcJN!#Ac,N!#62%l!#Ac%m!u]$]!sw$lg02a<S5ng02bDS5oQ!#vX$43O1S5pQ1@Q5pQ1AQ2qO1S5q!#Mu&pQ5q!s}&rO2Q1DO2O1!#Az7b!v2&s!#7X7bdS5t!#7[/b!#7[/coS5uQ5lQ5rg02e!#Mz-u!#A|%fgO<!#A|A!#9C,v!wX&w!tk$!#Og&x!wf'v!wf3w!wf,x!#A|=v!#:B,v!v7&yQ5s!#B#+w!#B#<Q2]f9!#B&2!#@Q+zQ2OQ5nQ!wc%!w[+!wS$O3!wD-!#B+u!tK%!#MV-S5{!#Av~!#Avg|!#Av2H!}X$vQ5og00RSS5}Q13O1!vX$S5~!#4Z%!#A%8zQ2O!#A%$w!{%1|!#A%:\!sQ3!}_>S!}_-S!yO%60!}_$Q5\!tN$\Q60!xm61A!u9&!}G'!s7&!sj&1!}LAy!{_%62!#CL1Q4TQ!}G/\Q5y!}G0hCS63Q60Q61g02i!#LE,63!}G&k;!}GA!}M+EO1S64O1S65!}W+66!}W%67!tv$w!tv&8!}W&66!}W267!}W+68!}W=!s}$!}W&66!vB&9Q62!}W+67!}W@Q2]f:!}Z;!#K&'6:Q2T!ws@!}g~]Q!tM%!}\$6;!}\~!}\h6<!}\=!vO,DO2S6=!}W?!uk$!}W$67!vm0!t/-!}W2{!sQ3!}W2LQ5{Q2]Q5{Q4J!#R,&{!#VM5AQ2oO1S6>!#VU+6>!yt&?!#VU:69!{;&@!#3V1!#VU15{Q69!}30lWS6A!$2`%6?g02n3!}6-A!}6&oO!#VUB!|~/B!|~&C!ti$7!ti&D!|~'B!|~3C!|~,D!|~>B!|~-B!v0&EQ6@!|~,C!|~CQ2]f;!}%C!{W,FQ!$00&Q6F!#Vy4!wj$O3O2S6G!#Vys!tK%2}O3S6H!}#~!}#aI!#VU4:!#VU$6J!|i9!vr&f0Q!vS%Q6!#jI0!sy,S6K!#VU+!s2+!~1$g00Q1S6LQ1a!#:C+!~';F!#az&!t8<g00QNS6MQ2|Q!#=^'!#nN$v!s7+!#36$!$:8%<Q2}Q1<!$G_&!sJ&O2S6NQ1<e!zQ+!sL$!zQD<!zQMO!uC:!z'bO!z',P!z'~!z'_!#6x96H!v%;!#6x$5RQ6H!uZ$H!#fG+6H!#6x7!$Gn%nO1S6!$]@$6!#f\,6!#f\%6!#f\;6E!#5B%!#f\06I!#7,16HQ6E!#7,-30kS6!#f\&6Sg032G!#7,,!#f\%33c!#rZC1Q!#A5$V!#75+W!#75%X!tq$C!tq&Y!#75&W!#752X!#75+Y!#75=W!#75,W!v8&ZQ6!#fg+6X!{bFQ2]f=!{eK!zc,[!#g;+6[!#7@5!#g;'6\!#7@p!tH%32O3S6]!#75~!#75W^!#754<!#75%!$D27!uE&!#75$!vH$Q6X!zz1!sy+S6`!#75,`!#B@/!#70+!$c/'6a!#78<[!#fq&!t;<Q6MQ31Q5}!sx/b!#7;+6b!#76232!#76,6!ui$c!#71/32!zMJ>!zMUd!uG:!z#_d!z#,e!#71~!#71m]!uv;!#Q\4!$Rx'!s2$!#3E%f!#Q\$6!uw%]Q6f!~B']!#7V82Q!#7N&g!#7N,g!su&h!#7N;Z!#5[%i!z=2!#7N2]Q6Z!#7N/5?S6j!tf$KQ6hg036[!#7N,j!#7N%87!#GUC!#7F,k!#7F%l!ti$X!ti&m!#7F&k!#7F2l!#7F+m!#7F=k!#7F,k!v0&nQ6i!#7F+l!{wIQ2]f?!{zS!z{,oQ34!x5'o!#7Q5g!#7Q'p!#7Qm!tE%36O3S6q!#7F~!#7FOr!#7F4>!#7F%s!#6%8!v\&f0Q!v=%Q6l!zr1!sy+S6t!#7F,t!#7F6M!#79<oQ34!#4p$!t-;Q6MQ35Q5}!$f6$6u!#74,u!#7436!#74-uO2S6v!#7406!z;M@!z;]w!uM:!ym\w!ym,x!#74~!#74eq!uk;!#74438!#74+38!#33%y!#74%q!uo$qQ6y!}}'q!#Gd;!#Gg$mO1S6zO1S6{!#59$|!#7D,|!t,&}!#7D;n!#5Y%~!zH2!#7D2qQ6n!#7D/9SS70!tv$KQ6}g03:o!#7D+70!#7D%<K!$;HI2Q2HO1S71O1S72O1S73!#7\'7!$lX%75!u%$l!u%%76!{{&74!#7\175!#7\'76!#7\<!s}$!#7\%74!vH%77Q6~!|G+75!|GLQ2]fA!|J[!{N+78Q39!xh&78!#7g5|!#7g&79!#7gj!tB%3=O3S7:!#7\~!#7\F7;!#7\4@!#7\$7<!wS8!vQ'f0Q!v2%Q75!v30!sy,S7=!#7\+!s2+!#7\-3?!#7\;!t6$f0!t-?Q6MQ3<Q5}!$|y$7>!#7\+7>!#7\3=!#7\,7>O2S7?!#7\0=!z;PB!z;e@!uX:!ymY@!ym,A!#7\~!#7\\7:!u`;!#7\5?!#7\,?!#33%B!#7\$7:!ug$:Q7B!}r':!#Gj;!#7L$7C!#7L+7C!su&D!#7L:7!#fV%7E!z82!#7L17:Q77!#7L/=gS7F!tf$KQ7Dg03?C!#7L,F!#7L%@_!#GjB!#74-G!#74%H!ti$5!ti&I!#74&G!#742H!#74+I!#74=G!#74,G!v0&JQ7E!#74+H!{wOQ2]fC!{zc!{%,KQ3@!xK'K!#7?4!x>$!#7?$L!#7?g!t?%3BO3S7M!#74~!#74?N!#744B!#74%O!#5|8!vF&f0Q!v#%Q7H!zr1!sy+S7P!#74,P!#746D!#74<KQ3@!#4Z$!t-;Q6MQ3AQ5}!$U{$7Q!#74,Q!#743B!#74-QO2S7R!#740B!z;SD!z;mS!uc:!ymVS!ym,T!#74~!#74UM!uU;!#745D!#74,!%c>%7U!#74%M!u_$MQ7U!}g'M!#hP=6zO1S7V!#51$W!#7<,!#e>%7X!#7<;J!#5Q%Y!z@2!#7<2MQ7J!#7</B;S7Z!tn$KQ7Xg03CW!#7<,Z!#7<%E3!#hPE!#GR$[!#7D+\!#7D%]!tq$H!tq&^!#7D&\!#7D2]!#7D+^!#7D=\!#7D,\!v8&_Q7Y!#7D+]!|/RQ2]fE!|2k!{<,`Q3E!xf'`!#7O5W!#7O'a!#7Od!t<%3HO3S7b!#7D~!#7D7c!#7D4D!#7D%d!#648!v;&f0Q!ut%Q7]!zz1!sy+S7e!#7D,e!#7D6J!#7D<`Q3E!#4_$!t-;Q6MQ3GQ5}!%CD$7f!#7D,f!#7D3H!#7D-fO2S7g!#7D0H!z;VF!z;uh!un:!ymSh!ym,i!#7D~!#7DMb!uJ;!#7D5J!#7D,J!#33%j!#7D%b!uW$bQ7j!}\'b!#GR:!#7<&k!#7<,!#e4%7l!#7<;_!#5I%m!z82!#7<2bQ7!%'K/3FOS7n!tf$KQ7lg03Gk!#7<,n!#7<%IG!#GRC!#74,o!#74%p!ti$]!ti&q!#74&o!#742p!#74+q!#74=o!#74,o!v0&rQ7m!#74+p!{wUQ2]fG!{zs!{/,sQ3K!xa's!#7?5k!#7?'t!#7?a!t9%3MO3S7u!#74~!#74/v!#744!$46$S7!$Is8!v0'f0Q!ui%Q7p!zr1!sy+S7x!#74,x!#746i!#74<sQ3K!#4D$!t-;Q6MQ3LQ5}!%PB$7y!#74,y!#743M!#74-yO2S7z!#740M!z;YH!z;}{!uy:!ymP{!ym,|!#74~!#74Eu!u?;!#745P!#74,P!#33%}!#74%u!uO$uQ7}!}Q'u!#h>>!#hA$lO1S7~O1S80O1S8!#5A$82!#7L+82!t5%83!#7L;r!#5a$84!zP2!#7L2uQ7r!#7L/JcS85!t~$KQ83g03L?!#7L+85!#7L%M[!#hFF1Q7!u1$6O1S87!#7\'8!%_3%89!ty$p!ty&:!{{&88!#7\189!#7\'8:!#7\<8!#lg';!sj$!v@$;Q84!|G+89!|GXQ2]fI!|J{!{Z+8<Q3!$7:&8<!#7g4!xo$O3O2S8=!#7g^!t6%3VO3S8>!#7\~mO5S8?!#7\4H!#7\$8@!wS8!u}'f0Q!u^%Q89!u_0!sy,S8A!#7\+!s2+!#7\/q!#7\;!t6$f0!t-?Q6MQ3UQ5}!%_C$8B!#7\+8B!#7\3V!#7\,8BO2S8C!#7\0V!z;\J!z;~!z;&D!v+:!ymMD!ym,E!#7\~!#7\<8>!u4;!#7\5X!#7\,X!#33%F!#7\$8>!uG$>Q8F!}F'>!#Gj:!#7D&G!#7D,!#e4%8H!#7D:8;!#5I%!%&|08?!#7D18>Q8;!#7D/O7S8J!tf$KQ8Hg03PS!#7D,J!#7D%Qo!#GjB!#74-!%|A%8L!ti$!$SD%8M!#74&K!#742L!#74+M!#74=K!#74,K!v0&NQ8I!#74+L!{w[Q2]fK!{z~!{z$!{5,OQ3Y!xw'O!#7?5G!#7?'P!#7?[!t3%3[O3S8Q!#74{R!#744J!#74%S!#5|8!ur&f0Q!uS%Q8!sy0Q!sy,S8T!#74,T!#7452^!#74<OQ3Y!#4-$!t-;Q6MQ3ZQ5}!%mz$8U!#74,U!#743[!#74-UO2S8V!#740[!z;_L!z;~!z;2W!v7:!ymJW!ym,X!#74~!#745Q!u%;!#745!%nH,3!%nH%8Y!#74%Q!u?$QQ8!};+Q!#h>=!#GZ$Z!#51$[!#7<,[!s}&\!#7<;N!#5Q%!#Y~08R!#7<2QQ8N!#7</SKS8^!tn$KQ8\g03Tg!#7<,^!#7<%VC!#h>E!#GR$_!#7D+`!#7D%a!tq$!&Ca$S8!$Iu&8`!#7D2a!#7D+b!#7D=`!#7D,`!v8&cQ8]!#7D+a!|/^Q2]fM!|2~!|20!{H,dQ3!$c&&8d!#7O5[!#7O'e!#7OX!t0%3bO3S8f!#7Dsg!#7D4L!#7D%h!#648!ug&f0Q!uH%Q8a!zz1!sy+S8i!#7D,i!#7D51AQ2QO1S8j!#7L<dQ3!$_X$!t6<Q6MQ3aQ5}!ss&k!#7L,k!#7L3b!#7L-kO2S8l!#7L0b!zCbN!zC~!zC:m!vB:!yuGm!yu,n!#7L~!#7L,f!tv;!#7L5d!#7L,d!#3;%o!#7L%f!u7$fQ8o!}8'f!#GZ;!#7D%p!#7D,p!su&q!#7D;c!#5Q%r!z82!#7D2fQ8c!#7D/W_S8s!tf$KQ8qg03Y;!#7D,s!#7D%ZW!#GZC!#7<,t!#7<%u!ti$!$Jm$S8v!#7<&t!#7<2u!#7<+v!#7<=t!#7<,t!v0&wQ8r!#7<+u!{waQ2]fO!{z~!{z8!{;,xQ3e!y5'x!#7G5p!#7G'y!#7GU!t,%3gO3S8z!#7<k{!#7<4N!#7<%|!#5|8!u\&f0Q!u=%Q8u!zr1!sy+S8}!#7<,}!#7<6!$0r<!t6$!#3p$!t-;Q6MQ3fQ5}!&0Z$8~!#74,~!#743g!#74-~O2S90!#740g!z;eP!z;~!z;A91!vM:!uAC!s_$!ym%92!#74~xQ8z!tk;!#745i!#74,i!#33$93!#74%zQ2]Q8zQ93!|}'z!$Q^@7~O1S94O1S95O1O1S96!#7D+9!%1I%97!#7D;!%2h%98!zH2!#7D2zQ8w!#7D/\3S99!tv$KQ97g03]O!#7D+99!#7D%^k!$Q^H2IO1S9:O1S9;!#7T'9<!#7T$9=!ty$u!ty&!$Iu&9<!#7T19=!#7T'9>!#7T<!s}$!#7T%9<!v@&?Q98!|?+9=!|?dQ2]fQ!|B~!|B@!{^,@Q3!$#6&9@!#7_4!yC$O3O2S9A!#7_R!t&%3nO3S9B!#7Tb9C!#7T4P!#7T$9D!wS8!uQ'f0Q!u2%Q9=!u30!sy,S9E!#7T+!s2+!#Gj2BO1S9F!#7\;!t>$f0!t6?Q6MQ3mQ5}!ss&G!#7\+9G!#7\3n!#7\,9GO2S9H!#7\0n!zChR!zC~!zCJI!vX:!yuAI!yu,J!#7\x9B!t`;!#7\5q!#7\,!%Nb%9K!#7\$9B!u#$BQ9!$'O&9B!#Gj:!#7L&L!#7L,L!su&M!#7L:9!%tK%9N!z82!#7L19BQ9?!#7L/`GS9O!tf$KQ9Mg03ac!#7L,O!#7L%c?!#GjB!#7<-!&U`%9Q!ti$=!ti&R!#7<&P!#7<2Q!#7<+R!#7<=P!#7<,!#|}%9SQ9N!#7<+Q!{wgQ2]fS!{z~!{zH!{A,TQ3r!yK'T!#7G5L!#7G'U!#7GO!t#%3tO3S9V!#7<[W!#7<4R!#7<%!%/?8!uF'f0Q!u#%Q9Q!zr1!sy+S9Y!#7<,Y!#7<83OO1S9Z!#7<<TQ3r!#3b$!t6;Q6MQ3sQ5}!ss&[!#7<,[!#7<3t!#7<-[O2S9\!#7<0t!zCkT!zC~!zCR]!vc:!yu>]!yu,^!#7<qV!tU;!#7<5w!#7<,w!#3;%_!#7<%V!tw$VQ9!#b:&9V!#hN=!#Gj$!&a,$9a!#7D,!%p&%9b!#7D;S!#5Y%c!z@2!#7D2VQ9S!#7D/d[S9d!tn$KQ9bg03f7!#7D,d!#7D%gS!#hNE!#Gb$e!#7L+!&p$%9g!tq$!&Y2%9h!#7L&f!#7L2g!#7L+h!#7L=f!#7L,!%~m%9iQ9c!#7L+g!|/jQ2]fU!|2~!|2P!{T,jQ3x!yf'j!#7W5a!#7W'k!#7WL!s|%3{O3S9l!#7LSm!#7L4!#9A$S9!#Dr8!u;'f0Q!tt%Q9g!zz1!sy+S9o!#7L,o!#xl6f!#7D<jQ3x!#3_$!t-;Q6MQ3zQ5}!&lC$9p!#7D,p!#7D3{!#7D-pO2S9q!#7D0{!z;nV!z;~!z;Zr!vn:!ym;r!ym,s!#7Dil!tJ;!#7D5}!#7D,}!#33%t!#7D%l!to$lQ9t!|\'l!#GZ;!#7<%u!#7<,u!su&v!#7<;i!#5I%!%gZ09m!#7<2lQ9i!#7</hoS9x!tf$KQ9vg03j!%p-,9x!#7<%kg!#GZC!#74,y!#74%z!ti$g!ti&{!#74&y!#742z!#74+{!#74=y!#74,y!v0&|Q9w!#74+z!{wmQ2]fW!{z~!{zX!{G,}!{G$!ya%}!#7?5u!#7?'~!#7?I!sy&1O3S:0!#74J:1!#744V!#74$:!#5|9!u0&f0Q!ti%Q9z!tj0!sy,S:3!#74+!s2+!#GZ/!&c{;!t6%!#3D$!t-;Q6MQ40Q5}!'N_$:4!#74+:4!#74241!#74,:4O2S:5!#74/!sG$!z;nX!z;~!z;a:6!vy:!um7!sS$!ym&7!#74`:0!t?;!#7444!%6U'5Q4!%6U%:8!#74$:0!tg$0Q:8!|Q&:0!$QfA!$Qi$k!#59&O1O1S:9!#7H+:9!t1&:!#7H;|!#5]$:;!zL2!#7H1:0Q9|!#7H/mCS:<!tz$KQ::g03n!%v/,:<!#7H$40;!#hJE2JO1S:=!u9,!%iF$S:?!tq$z!tq&@!{o&:>!#7P1:?!#7P':@!#7P<:>!#7P+:!%o1%:AQ:;!|;+:?!|;pQ2]fY!|>~!|>`!{f,B!{f$!z0%B!#7[4!yg$O3O2S:C!#7[F!sv&7O3S:D!#7PCE!#7P4X!#7P%F!wS8!t}'f0Q!t^%Q:!&X{0!sy,S:G!#7P,G!#7P538!#7P;!t6$f0!t-?Q6MQ46Q5}!'9^$:H!#7P,H!#7P37!#7P-HO2S:I!#7P07!z;tZ!z;~!z;jJ!w+:!ym5J!#7MaD!t1;!#7M42!&O`'5Q2!&O`$S:!#h7%:D!t\$DQ:Kg041WS:LQ:A!&%L62!#7J,p!#7H-!&_p'pQ:!&_p%:NO!&%r%!#7M7:!&`B$S:O!zI2Q4Tg042a!#7O+DQ:A!#7O-43nS:PQ:KQ:Ng04!&^Z%!#7L$P!#7L%6f!&8vB!#7D-Q!#7D%R!th$!#j5%:S!#7D&Q!#7D2R!#7D+S!#7D=Q!#7D,Q!v4&TQ:O!#7D+R!|/sQ2]f[!|2~!|2h!#6L+UQ2WQ:LQ:?!z,3:!&b%&!yZ+!#7L?!sp%2ZO3S:V!#7A;!#f<+!y1-2Z!tP,8U!t=&S:!&Yb&2Y!xl22Z!xl,!&Yb72ZQ:X!xR+2Z!xRw\!xR~!xRrYQ2W!#5f$R!x/?Y!x/,Z!x/<[!#5a:V!t+;!%zI%mQ:V!t5$VQ5lg048BS:\Q1?!s7%!#Uv7!#d6-!s+%43!#En-!#3A$]!#Er,]!~B&^!#5K;T!#3a%!'1^0:W!#5K$9L!#5K+VQ:T!#5K/:YS:`Q5lQ5lQ:^g04<5!#5N,`!#5N%=Q!#Et02L!tF$R!tF&a!{;'!$_m22!$_m+:a!#5%<2!$_m,2!$_m$Q:_!{R,L!{RvQ2]f]!{U~!{Up!{',bQ2OQ!yz&bQ2O!#EZ2]!#EZ'!'=MA!sp%!{u8d!#EA12!$CV8!tZ'f0Q!t;%!so2Q!so41HQ1;g04>mQ4vQ6LQ2t!{|71Q2R!{u1eO1S:fO2!sT$~O1O2O1!#Ee:b!&H:&!t\<g01Xn!{u$[O2Q:\Q2uQ5}Q!t4%g!{W$@1Q2tQ:gQ:!%9J&2=!s5%!};$!&}/%:Z!wH%57f\!&V=3!wx$!&VT3!x?%!s=4!x^%!s=5!x}$!s=5!yD$!s=5!yc$!s=5!z&$!s=5!zI$!s=5!zh$!s=5!{/$!s=5!{N$!s=5!{m$!s=5!|4$!s=5!|S$!s=5!|r$!&Z64!}9$!&ZM7}!s=6!}w$!s=5!~>$4Q5iO3O3S:hO3S:iO3S:jO3S:kO3S:lO3S:mO3S:nO3S:oO3S:pO3S:qO3S:rO3S:sO3S:tO3S:uO3S:vO3S:w!sx%x!t2%!&[?3u!yW$6O6Q:af0O6!#5e$O7Q:X!s5,Q:S!sB1I!sB-4MQ4gQ:HO2g01_\S:yQ1aQ:HQ38!zj-H!#Nr%!zj$:Fg01[>S:zfXO1!z{&!&l}$Q5=fXQ:wQ4b!''_&:@!tK15!tK54O2Q!tF&4Q1T!tF-4!#`d%!sp%2Q:zfV!tA'9s!tA+VQ:v!tA-9{!tA09q!tA49p!tA+9pQ2!}M-!s5$!tA+9nQ:zfT!tA+^!tA+TQ:u!tA/h!tA1\!tA5[!tA,[Q9Z!tA-[Q!$'n$!sp%XQ:zfR!tA+J!tA+RQ:t!tA/R!tA1H!tA5G!tA,GQ9F!tA-GQ!$=G$!sp%DQ:zfP!tA+2!tA+PQ:s!tA/>!tA10!tA48~!tA+8~Q1D!tA,!s5$!tA+8|Q:zfN!tA'8n!tA+NQ:r!tA-8v!tA08l!tA5k!tA,kQ8j!tA-kQ!$`i$!sp%hQ:zfL!tA+X!tA+LQ:q!tA/b!tA1V!tA5U!tA,UQ2^!tA-U!$rR%!sp%SQ:zfJ!tA+E!tA+JQ:p!tA/M!tA1C!tA5B!tA,BQ3q!tA-B!%'{%!sp%@Q:zfH!tA'7|!tA+HQ:o!tA/:!tA07z!tA47y!tA+7yQ3i!tA,!s5$!tA+7wQ:zfF!tA+i!tA+FQ:n!tA-7q!tA1g!tA5f!tA,fQ3J!tA-f!%OE%!sp%dQ:zfD!tA+T!tA+DQ:m!tA/^!tA1R!tA5Q!tA,QQ3!zp-!s5$!tA,OQ:zfB!tA+A!tA+BQ:l!tA/I!tA1?!tA5>!tA,>Q3?!tA->!%rO%!sp%<Q:zf@!tA'6x!tA+@Q:k!tA/6!tA06v!tA46u!tA+6uQ1M!tA,!s5$!tA+6sQ:zf>!tA+e!tA+>Q:j!tA-6m!tA1c!tA5b!tA,bQ6a!tA-bQ!&=v$!sp%_Q:zf<!tA+P!tA+<Q:i!tA/Y!tA1N!tA4!&M_'!tF&!&NL'A!&NT-2=!s?3!tZ,JQ:zf:!tZ+;!tZ+:Q:h!tZ/D!tZ05nQ6=O1g04A=S:{!s3$O6Q68!sL35~O1Q:{!s-$O6Q5x!sG/O7!u>&1RO2g01Z7S:|Q!'%7&6Q5^Q:zf7!tl'5N!tl+7Q5!tl/5X!tF1@Q1!'0m$g04BC!+<,,55O3O6Q4tf5!sz%4d!';8$5=f6!'B?05J!ty9TO2Q!tt&!'DY$1?f5!tg%:zf5!t{$4`!t^04<!'k|3_O2S:}!#gL+20!wb/S:~O3S;0!s]4gO2S;1!s]0!yp%S;2O3S;!'mT334O2S;4!t71!+I'$;5O3S;6!sX49O2S;7!sX0!}Z%S;8O3S;9!sX4@O2S;:!sX1!#ZP$;;O3S;!uu43EO2S;=!sX1J!sX%>O3S;?!sX4KO2S;@!sX1i!sX%AO3S;B!sX4QO2S;C!sX1q!sX%DO3S;E!sX4YO2S;F!sX0!#:{$S;GO3S;H!sX4_O2S;I!sX0!#<p$S;JO3S;K!sX4eO2S;L!wV1!vJ&MO3S;N!sX4jO2S;O!sX0!#@Z$S;PO3S;Q!sX4rO2S;R!sX1Z!sX%SO3S;T!sX4xO2S;U!up1f!sX%VO3S;W!sX4~O2S;X!u>1T!sX%YO3S;Z!sU045O2S;[!wS18!sU%\O3S;]O2S;^O2S;!vq$`O2S;aO2S;bO2S;cO2S;dO2S;!v]$fO2S;!{q$hO2S;iO2S;!vD$k!'PQ%!tH$4?Q4:O3S;lQ4FO2Q4<Q;0Q;k!#TF&}!tm$>Q1<f0Q:~!#St+gQ1<Q:~O2Q:}Q57f!#Ln64:O4Q:xO3S;m!#MT$!#Kr3!&7X$6O6!tH$3Q;j!tH&!&Mq$!tH';2!tH2;2O2Q;1!tH%;m!#Nq$!t+332!t+06Q;!$~/&!&>i$!t++5!t+35O2Q;4!t++34Q36!t+46!t+09Q;h!t+'=!t+08!t+38O2Q;7!t+,9Q3=!t+4=!t+0<Q;g!t+'B!t+0;!t+3;O2Q;:!t+,@Q3B!t+4B!t+0?Q;f!t+'H!t+0>!t+3>O2Q;=!t+,EQ3H!t+4H!t+0BQ;!%k_&!%Yi$!t++A!t+3AO2Q;@!t+,KQ3M!t+4M!t+0EQ;d!t+'V!t+0D!t+3DO2Q;C!t+,QQ3V!t+4V!t+0HQ;c!t+'[!t+0G!t+3GO2Q;F!t+,YQ3[!t+4[!t+0KQ;b!t+'b!t+0J!t+3JO2Q;I!t+,_Q3!'1i33b!t+0NQ;a!t+'g!t+0M!t+3MO2Q;L!t+,eQ3g!t+4g!t+0QQ;!&ZO&!$e1$!t++P!t+3PO2Q;O!t+,jQ3n!t+4n!t+0TQ;!'C;&!$Uy$!t++S!t+3SO2Q;R!t+,rQ3t!t+4t!t+0WQ;^!t+'{!t+0V!t+3VO2Q;U!t+,xQ3{!t+4{!t+0ZQ;]!t+&!$7Y$!t++Y!t+3YO2Q;X!t+,~Q41!t+341!t++!s{&7!s{0\!s{3\O2Q;[!s{+45Q47!s{47!s{'O4!s$?!uG$lQ4F!tJ':!tJ/4:!tJ24:O2Q4?!#7=+OQ4:!tJ4:!vM/4AQ4!$mZ&2U!t+/2U!t+22UO2Q4!~},2TQ2U!t+32U!t+0CQ4D!t+'Z!t+0Z!t+3ZO2Q4B!t+,WQ2Z!t+4Z!t+'g01c;S;n!+2h%9!ub&!s7+!+69%!s7,2!wP&!s7'3|!x^&!s7+u!yu&!s7+o!{4&!s7+h!|K&!s7+c!}b&!s7+\!~y&!s7+!%F8%!s7,N!#5O%!s7+I!#6f%!s7+C!#7}%!s7+>!#9<%!s7+7!#:S%!s7+!#nn%!s7+!+DD$32!s7,w!#>@%!s7+!+F#%!s7,i!#cV%!s7+c!#p;$!s7,a!#pT$!s7'f4!#pl$g01dG!s8$O2g01eTS;o!s@$\Q1jO3S;pO7Q!s'%o!sy$!s>'q!s9&O!s9,r!s9&T!s9'!sa+!sS&34!s@/oQ39!s62@!s62E!s62K!s62Q!s62Y!s62_!s62e!s62j!s62r!s62x!s62~!s6145!s612W!s6/rO7!~i,GeO4O4i2?4Hsh!'GA$?i2@3Hs!+j5$@i2A4Hle!+4f$Ai2B3R1!+52$Bi2C4regs!s4$Co").
Qed.

  (* [comment removed for export] *)
  Lemma ulong_body : forall regs (a spv : Z),
    CK16 regs -> getr regs 2 = Z_to_bv 64 spv ->
    0 <= spv /\ spv + 24 <= two64 ->
    rdn USEGS m (Z_to_bv 64 (spv + 16)) 8 = Some (W8 (Z_to_bv 64 NEG5552)) ->
    rdn USEGS m (Z_to_bv 64 (spv + 8)) 8 = Some (W8 (Z_to_bv 64 5552)) ->
    getr regs 23 = Z_to_bv 64 AddrU.p_adler32_z__190 ->
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    NMAX <= len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1a4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof.
    intros regs a spv HCK R2 Hspv Hs16 Hs8 R23 R11 R12 R14 R13 Hlen. unfold NMAX in Hlen.
    ck16 HCK.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    set (ab := (lo16 a, hi16 a)).
    pose proof (Z.div_mod len0 5552 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound len0 5552 ltac:(lia)) as Hmb.
    assert (Hq : 1 <= len0 / 5552) by (apply Z.div_le_lower_bound; lia).
    set (nb := len0 / 5552) in *.
    set (c := Z.to_nat (nb - 1)).
    assert (Hc : Z.of_nat (S c) = nb) by (subst c; lia).
    assert (Hnbl : Zlen PL / NMAX = nb) by (rewrite Zlen_bytes_at; unfold NMAX; subst nb; f_equal; lia).
    (* [comment removed for export] *)
    eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x1b0)) : word) m rom)
             (fun r => CK16 r /\ getr r 2 = Z_to_bv 64 spv
                       /\ getr r 23 = Z_to_bv 64 AMAGICv /\ getr r 24 = Z_to_bv 64 65521
                       /\ getr r 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat 0) /\ getr r 12 = Z_to_bv 64 len0
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks 0 ab PL))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks 0 ab PL))
                       /\ lkeeps UKP regs r)).
    { eexists. split.
      - ld_amag F_adler32_z_x1a4 D_adler32_z_x1a4.
        stepz F_adler32_z_x1a8 D_adler32_z_x1a8. stepz F_adler32_z_x1ac D_adler32_z_x1ac.
        apply mst_refl.
      - rewrite adler_blocks_0. subst ab. unfold CK16, NEG, AMAGICv. post. }
    cbv beta. intros r1 (HCK1 & S2 & S23 & S24 & S11 & S12 & S14 & S13 & K1).
    destruct (ublk_loop spv Hspv Hs16 Hs8 c r1 0 ab len0 HCK1 S2 S23 S24 S11 S12 S14 S13
                ltac:(subst ab; cbn [fst]; lia) ltac:(subst ab; cbn [snd]; lia) ltac:(lia) ltac:(lia))
      as (r2 & M2 & A2 & B2 & C2 & N2 & K2).
    cbn [Nat.add] in A2, B2, C2.
    set (ab1 := adler_blocks (S c) ab PL) in *.
    pose proof (adler_blocks_bound16 (S c) (lo16 a) (hi16 a) PL Hlo Hhi) as Hb16. fold ab ab1 in Hb16.
    destruct Hb16 as [Hb1 Hb2].
    set (p := adr0 + 5552 * Z.of_nat (S c)) in *.
    set (rem := len0 - 5552 * Z.of_nat (S c)) in *.
    assert (Hrem : 0 <= rem < 5552) by (subst rem; lia).
    replace (len0 - 5552 * Z.of_nat (S c)) with rem in N2 by reflexivity.
    assert (Hrest : skipn (Z.to_nat (NMAX * nb)) PL = BS p (Z.to_nat rem)).
    { rewrite <- Hc. rewrite (adler_rest_bytes USEGS m adr0 (Z.to_nat len0) (S c)) by lia.
      subst p rem. f_equal. unfold NMAX. lia. }
    destruct (Z.eq_dec rem 0) as [Hz | Hnz].
    - (* [comment removed for export] *)
      rewrite <- (adler_long_exit_nil a PL); cycle 1.
      { rewrite Zlen_bytes_at. lia. }
      { rewrite Hnbl, Hrest, Hz. reflexivity. }
      cbv zeta. rewrite Hnbl, <- Hc, Nat2Z.id. fold ab. fold ab1.
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x4e8)) : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst ab1) /\ getr r 13 = Z_to_bv 64 (snd ab1) /\ lkeeps UKP r1 r)).
      { eexists. split.
        - eapply msteps_trans; [exact M2|].
          stepb_tk F_adler32_z_x318 D_adler32_z_x318 ltac:(condZ). apply mst_refl.
        - postK. }
      cbv beta. intros r3 (T14 & T13 & K3).
      destruct (ucomb_run m rom r3 _ _ T14 T13) as (r4 & M4 & V4 & K4).
      exists r4. split; [exact M4 | split; [exact V4 | kp_chain]].
    - rewrite <- (adler_long_exit_cons a PL (BS p (Z.to_nat rem))); cycle 1.
      { rewrite Zlen_bytes_at. lia. }
      { rewrite Hnbl. exact Hrest. }
      { intros E. apply (f_equal (@length Z)) in E. rewrite bytes_at_length in E. cbn in E. lia. }
      cbv zeta. rewrite Hnbl, <- Hc, Nat2Z.id. fold ab. fold ab1.
      destruct (Z.lt_ge_cases rem 16) as [Hsmall | Hbig].
      + (* [comment removed for export] *)
        eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x480)) : word) m rom)
                 (fun r => getr r 11 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 12 = Z_to_bv 64 rem
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0))) /\ lkeeps UKP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_adler32_z_x318 D_adler32_z_x318 ltac:(condZ).
            stepz F_adler32_z_x31c D_adler32_z_x31c.
            stepb_tk F_adler32_z_x320 D_adler32_z_x320 ltac:(condZ).
            apply mst_refl.
          - rewrite adler_fold_bytes_0. postK. }
        cbv beta. intros r3 (T11 & T12 & T14 & T13 & K3).
        destruct (utail8_run r3 ab1 p 0 rem T11 T12 T14 T13 ltac:(lia) ltac:(lia) ltac:(lia) Hb1 Hb2 ltac:(unfold NMAX; lia))
          as (r4 & M4 & V4 & K4).
        exists r4. split; [exact M4 | split; [rewrite V4; reflexivity | kp_chain]].
      + (* [comment removed for export] *)
        pose proof (Z.div_mod rem 16 ltac:(lia)) as Hdm2. pose proof (Z.mod_pos_bound rem 16 ltac:(lia)) as Hmb2.
        assert (Hq2 : 1 <= rem / 16) by (apply Z.div_le_lower_bound; lia).
        set (k := Z.to_nat (rem / 16 - 1)).
        assert (Hk : Z.of_nat (S k) = rem / 16) by (subst k; lia).
        eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x324)) : word) m rom)
                 (fun r => getr r 11 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rem mod 16)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0))) /\ lkeeps UKP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_adler32_z_x318 D_adler32_z_x318 ltac:(condZ).
            stepz F_adler32_z_x31c D_adler32_z_x31c.
            stepb_ft F_adler32_z_x320 D_adler32_z_x320 ltac:(condZ).
            apply mst_refl.
          - rewrite adler_fold_bytes_0. postK. }
        cbv beta. intros r3 (T11 & T12 & T14 & T13 & K3).
        destruct (uck_run r3 _ _ _ _ T11 T12 T14 T13) as (r4 & M4 & HCK4 & S21 & U11 & U12 & U14 & U13 & K4).
        destruct (ud16_loop m rom adr0 len0 Hrd Hnw Ha0 k r4 ab1 p 0 (rem mod 16) HCK4 U11 U14 U13 U12 S21
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (r5 & M5 & A5 & B5 & P5 & D5 & N5 & E5 & K5).
        destruct (utail_run r5 ab1 p (0 + 16 * S k) (rem mod 16)
                    ltac:(rewrite D5; zbv) N5 A5 B5 ltac:(lia) ltac:(lia) ltac:(lia) Hb1 Hb2 ltac:(unfold NMAX; lia))
          as (r6 & M6 & V6 & K6).
        exists r6. split; [|split].
        * eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5 | exact M6].
        * rewrite V6. replace (0 + 16 * S k + Z.to_nat (rem mod 16))%nat with (Z.to_nat rem) by lia. reflexivity.
        * kp_chain.
  Qed.
End UADLB.
End FXG.
