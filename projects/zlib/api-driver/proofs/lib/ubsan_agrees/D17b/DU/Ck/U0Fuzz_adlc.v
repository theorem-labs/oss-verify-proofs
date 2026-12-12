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
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code U0FuzzIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U0Fuzz_adlc () := KReplay.lz_vm "#%f1C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!tkD!v$>1Z!uy/!tk-4True01C!t'@4BvWf!sIA7Z_to_bv!ux83and00C56Stdlib6ZArith6BinInt1Z2le!u0@1!s`>tI!uL=0!uh29Datatypes4list01I4!s~&9micromega:ZM!s1';!t;%!ws$!xI4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!v]<8B!u'&C!yN@CZ!sT$Checker_soundK!~w;1!wT=bool!{&?!sF$1!tZA=!tZ0C!zD<4findC9!#4RT3cks8CkTables6AMAGIC!uc:x01I!#5\U6CatSim6msteps00C:!sjU5WorldMTgt_checksum_fuzzer_dsl_!sQ$1M?loaded_segments!#7Z`mkstC<!shU4D17b2DU2Ck;U0Fuzz_adlc3FXG2q!#6C<3add!t=r3hi1!syu2!syslo!tttlo2!xkW<RefMemcpyLib8keeps_c!y]a6regupd!xe<6shiftr!sF=modulo!sF<4lan!t+=3div!sC=mulK!#>,;1K!~Je2!#5s;6option!#5u=!sH'!x7X7WalkTac>step_blt_ft_pcC;!y}hcodeDW_adler32_combine_x0!t-oF!t-6!#9BA2!tNoD!uV7!yD78eq_ind_r!|6`5c_l!#7XX5FuzzZ>z!sg$_0_false!#CT?2!#A8E8!#@eD!zXYSeqExec9getr_zero!#KX=N00!#I+@;bv_unsigned!sPA5bv_eq!#4y`v_addi!#P+H6!t>$b!t?`7v_auipc!#6;Al!upA9bv_!v@&!t[_:step!t^&!#3M~_x4!#3M~!t-$!x0:?!s<2>!x@$!sE+8is_ecall!#3m~!tn%!#3m56!#3m$!#Pw?3!#41`v_lui!si`8!y;$lui!y9~ne_x8!y9~!t-tD!t-~!v>:c!v>~!t-t!v>6c!#66bsrliw!#5Fe!sn%!ucmE!ws61!#AnnEF!t/~!t/$D!t/~!t/$!vA74!vA~!vA$4!vA~!vA$4!vA~!vA$8!vA~!vA$8!vA~!vA$8!~Ta!#9r$d!w-~!w-$!#5Rb:!t/%Base7amag_bs!x$~!x$$c!x$~!x$$!#7V`3rdn!#OA;3nat!#lj3!sE21!#SLC1!w{nrd_amag!#Nj\7z!#Jh%!#U0]@getr_!#YS$s_hit!#mBA!#W1<4prod!#e~>!sF$!v_n9!{\&_v!#F,badd!#F,ead!#3:~ne_x2!#=x~!t/uD!t/8!#R$bdd!#Bpg!sn%!wv~e_x2!#?U~!t/u!wv74!#4M\4sx32!#dd<sub!}ndn!}nhn!}n~!}n%!#B2~!t/uD!t/~!t/$!vA7c!vA~!vA$!#@K~!t/u!vA63!#8L~!t/uD!t/~!t/$!vA7!#6o~!t/uD!t/~!t/$!vA7!#4:~!t/u!vA7!#OFav_mulhu!#?&e!sn%!wv~e_x3!#5o~!t/u!wv7cC3!#mo$7tactics<f_equal_help!#ht;sym!#?c\8z!xU&!#|me1!#Mw^A!#Mw/mis!#wC]6z!#Kr[!sg-n!sg^<!#Q%%w_!#CEY!tV,!#m:Y!xM,!#e&$!yT75proj!#yMXFuzzLib6lkeep!wqX!$-{/<callee_sav!#v6X!t_'?!$/l&_!th]!sr':!si%_up!ta`;!sm&refl!vGd?not_in_regs_dec!$48q5q0_le!s{r8tq_rang!s~s2tq!txsq!txzq!txs9prA!tyypr!vst2!vsz!$=qr8pr!txx9s2m!t#x3s2m!tzslo1!u{ylo!xvy9hi!u$zhi!u$zre!x~zre!x~s2S!$Flr2S!}ns4NEGB!#_$<po!#d7`5v_!#_kb!#_$$sub!#Lt~e_x4!#XJ~!t/u!$6L6!#ip`6!#Fn$!sj`9!$,a'!wt~!wt$!#Y}~!t/u!wt7!#in]7!#Kb%K!$\@?!$dD/2!$_9C5Psatz06!sOK2!tLN1!$Ht?3!$HtE3!$HtD!#]n~!wx$!#]n~!t/uD!t/~!t/$!vA7!#\9~!t/u!vA7c!#6Ccl!#6Chl!#6C~!ub$5!#;9~!t/uD!t/~!t/$!vA7!#9^~!t/u!vA74!zKfadd!zK~!zK%!#6\~!t/uD!t/~!t/$!vA7!#6\~!t/uD!t/~!t/$!vA66!#5%~!t/uD!t/8!#N0amul!#N0emul!wr~!wr$!#6Z~!t/uD!t/~!t/$!vA7!#5k~!t/uD!t/~!t/$!vA7!#5k~!t/uD!t/~!t/$!vA67!#5k~!t/uD!t/~!t/$!vA7!#4:~!t/uD!t/~!t/$!vA7!#4:~!t/u!vA7!$x9E5!vd~!vd$!#4]~!t/u!vd7!#S$dubw!#S$fub!$M5~ne_x8!#68~!t/uD!t/8!#bE[:sx32_small!sk]<mod!sj%_32!wu~!wu$!#7l~!t/uD!t/~!t/$!vA7!#7l~!t/uD!t/~!t/$!vA7!#7I~!t/uD!t/~!t/$!vA69!#5n~!t/uD!t/~!t/$!vA7!#4:~!t/u!vA7!#tP]8z!$d6]!si%;!si&!$CN`9zv_zext32!#vma!#lDY!sh-!#A+Y!$Ef+!#ZwY!sg,sub".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : FPState}.

(* ========================================================================= *)
(** ** pure: the value the machine computes, and its identification with the model *)
(* ========================================================================= *)

Definition NEGB : Z := 18446744073709486095.     (* 2^64 - BASE *)
(* DCE: removed Definition NEG2B *)    (* 2^64 - 2 BASE *)
(* DCE: removed Definition NEGB16 *)   (* 2^64 - BASE * 2^16 *)

Section PURE.
  Variables (adler1 adler2 len2 : Z).

  Definition lo1 : Z := Z.land adler1 65535.
  Definition lo2 : Z := Z.land adler2 65535.
  Definition hi1 : Z := Z.shiftr (adler1 mod two32) 16.
  Definition hi2 : Z := Z.shiftr (adler2 mod two32) 16.
  Definition q0 : Z := len2 * AMAGIC / two64.
  Definition tq : Z := Z.shiftr (len2 - q0) 1 + q0.
  Definition qq : Z := Z.shiftr tq 15.
  Definition rem : Z := len2 - qq * 65521.
  Definition pr : Z := rem * lo1.
  Definition q2 : Z := Z.shiftr (pr * 2147975281) 47.
  Definition s2m : Z := pr - q2 * 65521.
  Definition S1 : Z := lo1 + lo2 + 65535 - 15.
  Definition S2 : Z := hi1 + hi2 + 65535 - rem + s2m - 14.
  Definition c1 : Z := if 65520 <? S1 then S1 - 65521 else S1.
  Definition f1 : Z := if 65520 <? c1 then c1 - 65521 else c1.
  Definition c2 : Z := if 131041 <? S2 then S2 - 131042 else S2.
  Definition f2 : Z := if 65520 <? c2 then c2 - 65521 else c2.
  Definition adlc_val : Z := Z.lor (f2 * 2 ^ 16) f1.

  Lemma lo1_range : 0 <= lo1 <= 65535.  Proof. unfold lo1. apply land_range. lia. Qed.
  Lemma lo2_range : 0 <= lo2 <= 65535.  Proof. unfold lo2. apply land_range. lia. Qed.
  Lemma hi1_range : 0 <= hi1 < 65536.
  Proof.
    unfold hi1. pose proof (mod32_range adler1).
    apply (shiftr_range _ 16 16); [lia|lia|]. change (2 ^ (16 + 16)) with two32. lia.
  Qed.
  Lemma hi2_range : 0 <= hi2 < 65536.
  Proof.
    unfold hi2. pose proof (mod32_range adler2).
    apply (shiftr_range _ 16 16); [lia|lia|]. change (2 ^ (16 + 16)) with two32. lia.
  Qed.

  Section HYPS.
  Hypothesis Ha1 : 0 <= adler1 < two64.
  Hypothesis Hn : 0 <= len2 < 9223372036854775808.

  Lemma qq_val : qq = len2 / BASE.
  Proof.
    clear Ha1. unfold qq, tq, q0. change two64 with (2 ^ 64). apply adler_magic_div. lia.
  Qed.

  Lemma rem_val : rem = len2 mod BASE.
  Proof. clear Ha1. unfold rem. rewrite qq_val. change 65521 with BASE. apply mod_BASE_sub. Qed.

  Lemma rem_range : 0 <= rem < 65521.
  Proof. clear Ha1. rewrite rem_val. apply Z.mod_pos_bound. unfold BASE. lia. Qed.

  Lemma pr_range : 0 <= pr < 65521 * 65536.
  Proof. unfold pr. pose proof rem_range. pose proof lo1_range. clear Ha1 Hn. nia. Qed.

  Lemma q2_val : q2 = pr / BASE.
  Proof. unfold q2. change 2147975281 with AMAGIC2. apply adler_magic2_div. pose proof pr_range. lia. Qed.

  Lemma s2m_val : s2m = pr mod BASE.
  Proof. unfold s2m. rewrite q2_val. change 65521 with BASE. apply mod_BASE_sub. Qed.

  Lemma s2m_range : 0 <= s2m < 65521.
  Proof. rewrite s2m_val. apply Z.mod_pos_bound. unfold BASE. lia. Qed.

  (** ranges of the magic intermediates, for the walk *)
  Lemma q0_le : 0 <= q0 <= len2.
  Proof.
    clear Ha1. unfold q0. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R.
    change two64 with (2 ^ 64). lia.
  Qed.
  Lemma tq_range : 0 <= tq < two64.
  Proof.
    clear Ha1. unfold tq, q0. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R.
    change two64 with (2 ^ 64). lia.
  Qed.
  Lemma qq_range : 0 <= qq <= len2 /\ 0 <= qq * 65521 <= len2.
  Proof.
    clear Ha1. rewrite qq_val. pose proof (adler_magic_ranges len2 ltac:(lia)) as R. cbv zeta in R. unfold BASE in *. lia.
  Qed.
  Lemma prA_range : 0 <= pr * 2147975281 < two64.
  Proof. pose proof pr_range. clear Ha1 Hn. nia. Qed.
  Lemma q2_range : 0 <= q2 * 65521 <= pr.
  Proof.
    rewrite q2_val. pose proof pr_range. unfold BASE.
    split; [apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia | lia] |].
    rewrite Z.mul_comm. apply Z.mul_div_le. lia.
  Qed.

  Lemma hi_land : forall a, 0 <= a -> Z.shiftr (a mod two32) 16 = Z.land (Z.shiftr a 16) 65535.
  Proof.
    intros a Ha. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
    rewrite !Z.shiftr_div_pow2 by lia. change two32 with (2 ^ 16 * 2 ^ 16).
    rewrite Z.rem_mul_r by lia.
    rewrite Z.add_comm, Z.mul_comm, Z.div_add_l by lia.
    rewrite (Z.div_small (a mod 2 ^ 16)) by (apply Z.mod_pos_bound; lia). lia.
  Qed.

  Lemma csub_if : forall x, csub x = (if 65520 <? x then x - 65521 else x).
  Proof. intros x. unfold csub, BASE. destruct (Z.leb_spec 65521 x), (Z.ltb_spec 65520 x); lia. Qed.

  Lemma csub2_if : forall x, (if 2 * BASE <=? x then x - 2 * BASE else x) = (if 131041 <? x then x - 131042 else x).
  Proof. intros x. unfold BASE. destruct (Z.leb_spec (2 * 65521) x), (Z.ltb_spec 131041 x); lia. Qed.

  Theorem adlc_val_model : 0 <= adler2 -> adlc_val = adler32_combine_model adler1 adler2 len2.
  Proof.
    intros Ha2.
    unfold adler32_combine_model.
    destruct (Z.ltb_spec len2 0); [lia|].
    cbv zeta. rewrite <- rem_val.
    rewrite <- (hi_land adler1), <- (hi_land adler2) by lia.
    change (Z.land adler1 65535) with lo1. change (Z.land adler2 65535) with lo2.
    change (Z.shiftr (adler1 mod two32) 16) with hi1. change (Z.shiftr (adler2 mod two32) 16) with hi2.
    change (rem * lo1) with pr. rewrite <- s2m_val.
    rewrite !csub_if, csub2_if.
    unfold adlc_val, adler_comb, f1, c1, f2, c2, S1, S2.
    rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.lor_comm. unfold BASE.
    replace (lo1 + (lo2 + 65521 - 1)) with (lo1 + lo2 + 65535 - 15) by lia.
    replace (s2m + (hi1 + hi2 + 65521 - rem)) with (hi1 + hi2 + 65535 - rem + s2m - 14) by lia.
    reflexivity.
  Qed.
  End HYPS.
End PURE.

(** the branch-free conditional subtract: [C + ((0 - flag) & L)] with [L == -k (mod 2^64)] *)
Lemma zv_add_wrap : forall X L k, (L + k) mod two64 = 0 -> Z_to_bv 64 (X + L) = Z_to_bv 64 (X - k).
Proof.
  intros X L k H. apply zv_eq. replace (X + L) with ((X - k) + (L + k)) by lia.
  rewrite Z.add_mod, H, Z.add_0_r, Z.mod_mod by lia. reflexivity.
Qed.

Lemma csel_lemma : forall C (c : bool) L k, (L + k) mod two64 = 0 ->
  Z_to_bv 64 (C + Z.land (0 - (if c then 1 else 0)) L) = Z_to_bv 64 (if c then C - k else C).
Proof.
  intros C c L k H. destruct c.
  - change (0 - 1) with (-1). rewrite Z.land_m1_l. apply zv_add_wrap. exact H.
  - change (0 - 0) with 0. rewrite Z.land_0_l, Z.add_0_r. reflexivity.
Qed.

Section ADLC.
  Variables (m rom : word -> option byte) (retw : word).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Himg : img_ok m.

  Ltac solve_cs := apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps.
  Ltac post := repeat split; gres; rwR;
    first [ reflexivity | assumption | lia | solve_cs ].
  (** the [auipc] result as a [Z_to_bv 64 lit] (FuzzZ.znf1's auipc case is a no-op) *)
  Ltac fix_auipc := match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.
  (** a closed address [Z_to_bv 64 (lit + lit)] folded *)
  Ltac addr_fold := match goal with |- rdn _ _ (Z_to_bv 64 ?e) _ = _ => let v := eval cbv in e in change e with v end.

  (**         ->        : argument splitting, the rodata u64, [mulhu] *)
  Lemma adlc_A : forall regs (a1 a2 n : Z),
    getr regs 10 = Z_to_bv 64 a1 -> getr regs 11 = Z_to_bv 64 a2 -> getr regs 12 = Z_to_bv 64 n ->
    0 <= a1 < two64 -> 0 <= a2 < two64 -> 0 <= n < 9223372036854775808 ->
    exists r, msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_combine) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_combine + 0x40)) : word) m rom)
      /\ getr r 12 = Z_to_bv 64 n
      /\ getr r 10 = Z_to_bv 64 (q0 n)
      /\ getr r 14 = Z_to_bv 64 65536
      /\ getr r 15 = Z_to_bv 64 268496896
      /\ getr r 16 = Z_to_bv 64 (hi1 a1 + hi2 a2 + 65535)
      /\ getr r 17 = Z_to_bv 64 (lo1 a1 + lo2 a2 + 65535)
      /\ getr r 5 = Z_to_bv 64 18446744073709486080
      /\ getr r 6 = Z_to_bv 64 (lo1 a1)
      /\ getr r 1 = getr regs 1
      /\ keeps_cs regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U0Fuzz_adlc ()) [] "#&U$p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q!s%$g003jS1?Q1<g004DS1@f3g005FS1AQ!tC$5iS1B!t1$!tV$CO1S1Dg006GS1Eg006cS1FQ15Q1DO2dO3S1GO2g007FS1HQ1;f2O2S1IO3Q!t5$Q1@f4Q!t'$Q1BQ11!s~&JO1S1KQ1EQ!st&K!st&LO2Q!se15!se-!us%1!uv+MO1S1NO1S1O!sr-O!sr&P!sr&g007lS1Qg008GS1Rg008cS1Sf5O2S1Tg009AS1Uf!t2/!s%~!s%p:O1!s$,S1V!s1,W!s@/!s$7S1X!sIC!s$AS1Y!s,%ZO!xd$[Q1[Q1QQ1TQ!vl+YO1S1\O2O2Q!yV$9]S1]g00:9S1^g00:YS1_O1g00;ES1`Q!s3'eS1aQ1>!s3$<CS1b!s3+aS1cg00=ES1d!s;'>0S1eg00>OS1fQ1fg00>oS1gg00?OS1hQ!sQ&Q1eQ!sG$Q!sB$@3S1i!{~%@^S1j!|4$SO2S1kg00AAS1lQ!s<&!zz%!z;%1!wC'1!s5-1!w[-1!s%42!s\1!sn22!sh4!t'2!s%8!sG+!{s&mO1S1nO1!s$~!s$$S1oO2S1pO4g00AhS1qO7Q!w&9Q!v}$Q1pg00BHS1r!vm'ZO2S1sO4Q1qO7O7g00Bo!sg,gO2S1tg00CQf0f2g00DCS1ug00D]S1vg00E=S1wO2S1xQ1?Q!s9%]f0f!y~$wO3dg00FI!x>%f1O3O4S1yi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2!{1$RQ1SQ1oO2Q1UQ1o!u0$O2f0i237__arith!sT$3i247liafas!se%4!se+g00FhS1z!sj&z!sj&S1{eQ1{g00H0Q1=!s%$Qg00HJS1|g00INS1}g00K8S1~p,2fxf;Q1AQ1;!#5a01!yh1!s55MO1S20!x$$2!x5/22!xF1Q1EO3S23p,1mp,3romO5Q!tI'0!tI@!zU12!yE124O1S25O1S26!s;,7!t=&8!t=/S29O3!vW$!#8L&0!#8L&O!sV&:O2Q!#9`$8O2S2;!sV;D!sV&<!sV'g00L:S2=f8O1O2!s];!uU%m!tr%>!sj&?!sj'!sF$WO1S2@O2S2A!sl>nO1S2B!sg&C!sg02!s%F!x;/!#7{+2D!vx/!s$22S2E!t_>9O1S2F!t_&G!v4-MLS2HQ2Hg00MiS2If:O1g00O<S2Jf9O1O2!#5U&!s%D!#4+3S2K!s1,LO1S2MO2!wD@1Q18O1S2NO1S2!xc'P!v^+!tx'POS2Q!tx&QbS2R!tx&!t-D!zK$S!s~&T!w^T!wj;!s%v2LO1!s$~!s$%2S2U!vL>MO1S2V!vL&W!wL,!wA$!w-@3!#3W'XO2Q1@f;Q2XO2S2YO3g00S5S2Zf;f0!wu$!s$4i251rpB0125g00T?S2[Q!s%Lf:!tV,20O1S2\!tY&]!x\=!wE2!s8%9!vX=S2^O2S2_O3S2`Q2?Q2AO3S2aQ2CQ2!t;$bQ2G!|s+UCS2cg00UcS2df9!tP$XO1S2eO2Q2FO2S2fO2S2gO3S2hQ2P!w0'cQ2df8Q!sN-iO2S2jO3S2kQ2TQ2UO3S2lQ!uS,zO2S2mO3S2n!tQ+!|G$fQ!sc%oO2S2pO3S2q!t8-MO2S2rO3S2sQ2W!u0+VCS2tf9!sF&uO2S2vO3S2wQ2<!sa'tf8!sF&xO2S2yO3S2z!tJ1o!}Q&S2{O3S2|!sd-HQ2uQ!s`%}O2S2~O3S30!th-HQ2}!se'31O3S32!se+g00VaS33g00W>S34f7!uw$!#<S&35O3S36g00W[S37Q1|Q1}!#:t':Q!#;50S38!sB'Q36Q!#:;13!#:;1!sI$:O2S3:!tZ%f7O2S3;O3S3<!sO4<O2S3=!uI'=f7!|O5!sN$?O2S3>!ye%3?!sE4CO2S3@!yy%3A!sE4GO2S3B!vW-HQ2If9O1Q2J!#;@$!#5y7!sb$PO2S3C!sb1Q!sb%R!sbCTO2S3D!zK%3E!sE4WO2S3F!t%'!s{$!sm8XO2S3GQ1@f:!s3&HO3S3IQ2Zf:Q36O2S3JO2S3K!#382S3Lg00X6S3MQ1}Q!x7,!~l&!~S:22O1S3NO1S3OO1S3P!~>+3Q!#Pa&;Q3Q!#Pa$3R!#AS/39Q1ug00Y:S3SQ1<O1S3Tg00Y\S3U!s6$O2S3Vg00Z>!yk%1}!z22g00[IQ1P!#4`&S!#Q~,S!tC&W!sC$0!#4z$3X!#Bb02Q1CO1S3Y!u/,Z!sj&3XQ3Z!sj$Q3Rg00\iQ1u!#GS$^IS3[O2S3\g00^ig00`IS3]!wP$!#3K$SO2S3^!s7$!#H/%`gS3_!#7p%:O2f0O2Q3[O3i261bpB0126Q!si%3;!s^+Q3_f0Q3^!sR&!sM%g00ajf7!tu$]Q1>Q1^Q1_O1Q!#Og+c3Q1>f!v^$`Q!#Od+cQS3a!#K08c!s=9!#K^?kQ1lg00d5!s4$3O2S3b!#K[%S3c!scA3bQ!#L>+\O2!#L;'S3dQ3UQ1fO1Q3dO8Q1tQ1y!#K;$!#K/$!#J~$i274__x1!v2$7!sm$!#JP%f0O2S3eQ1Uf0!t&%2S3f!sE,!v5$gQ1Uf1!sE&pB1000pB1127f0f9f3O2!#K^&8;!#K^%_de!#LX$8!#=$$:!#4l%hf4O6!s7%!zD-O3S3iO2g00dXf:O1O6g00e^S3jQ16f0O1Q16f1O1!}z'6f2O1f1f0!#Z[%>g00f<S3kf3f2O2Q!s/$!~T$S3l!t~%!sN%Q3kf2f1!sI%!ym$!sh&6f3O1!sA$3!sV%S3mQ3l!sB&4O1!t$$!sB&g00fff2!tO%f0n20010!s#$12!s-%0i292b2!w5$9i2:2b!wA%:i2;1n!s1$;S3nQ!uW43m!vw$9!s+$:!s+$;S3of0!#9u$gJS3pQ23!}N$7O1S3qO2S3r!#3}%3Q!vk&s!}4$>Q3QO2!up+!sH$r!ur$!s1$sO2O3dO4i2<1H!ws$<O@Q!#5&$!#5#+3s!#Nc6Q1vQ1=g00hNS3t!x7$!x=$2\!#3[+2\!#3[%uQ3WO3f:!#Af$3ug00i;S3v!#31$j@S3wg00j`S3xQ10Q3YO1S3yQ1AQ3y!#Hw&!#40&2LO1S3z!#40+{!#40&yQ3{!t?&|O2Q1O!#95$n!wb'20001Q3pQ3RQ!vU%}!#6`23Vg00kH!#6>,!#7+-g00lPS3~Q3uQ3|g00n0!#5;'oPS40Q3~O1O2g010PO<Q3nQ!x$&!#8d31Q!#8L,4!#F<%42!tl$s!tl%43!x2&41!x2242!x2+43!x2&!x,%!#;#&!t<$!s}$!#9K%41!v8%44Q3}O3g0120S45Q1<Q42!sY$!#@:-Q2[f<Q2]Q3v!t]$wQ3xQ!wW+!w8$O3!w%-f0!y98!#GnO!t>$2_O3S46!#Fa&!#F^&!#Cd,cQ2df;!#Ey,47O2S48O3!#FF2:!sK/9O2S4:O3!#FC&!t;$m!t$0HQ47Q!sO%;!~u$2PQ2rO3!#Ev'Q2tf!#F9%4<O2S4=O3!#En/:!sC&>O2S4?!t'3;!#@_+!#Ee-4<Q!sW%@!tC'!sA,@!sY633Q34f9!#EO-O3!#Dl24A!#;E&!zC/2_!x?+g012LS4BQ1JO1!x6&S4C!z0&2^!z022_!z0,C!z072_Q4CO3Q!yi%2_!yi8=Q2]f0O3Q42!yFe=!yF'!#L~'4D!yF;<!xy/EO2S4F!w1%!yN%!y%?EQ!yw%G!y%<<!xd&HO2S4I!wq%!y1%!sn/G!xl:HQ!yb%J!xl5J!xl<:!xlBK!xl,!#7s-Q46!wA;1vQ1=Q!#7o/>!#7o,>!#3D%LQ3WO3Q46Q2[!st$Lg012jS4M!#3'22F!#7=+2F!se&N!#3:&1!#7=/1!#7=$44!#5O%O!tq04AQ3Vg013mS4P!#7@&!tK$4!#7A-153S4QQ4LQ4Ng016S!#7A$Q40Q4Q!#7<%83!#7<@!#7?$OO1S4R!#7D+!#@/%4T!ts$2!ts&U!#7D&S!#7D2T!|:,U!#7D=S!#7D,!#HL%4VQ4O!|T+4T!|T7Q2[f>!#6&+WQ2?Q!wE:!#7J+1!#7Je!t9%!#7=-S4X!|x3=!|x/YO2S4Z!|x&F!|xCYQ!}Q%[!|x<=!|x&\O2S4]!|x&I!sn3[!|x:\Q!}Y%^!|x5^!|x<;!|xB_!|x,!#L?,2dQ3w!wJ$OO2S4`!sf&!x=8!vu$!#5l$T!{^1_!}|;D!sQ3!}|>B!}|-B!y|&a!}|&D!tN$DQ4a!yX61BQ2DO1S4b!~#,4b!sh&c!~#AV!|2&d!uG1KQ3VQ!}z/DQ4V!}z09SS4e!t^$cg01;3!}z-e!}z&<S!#B8B!}r/f!}r&g!tf$T!tf&h!}r'f!}r3g!}r,h!}r>f!}r-f!v2&iQ4d!}r,g!}r:Q2[f?!#:Y4jQ2C!wK6!wC$!}}n!t6%!}r%k!}r3>!}r/lO2S4mO3S4n!}u$Z!}uClQ!~N%o!}u<>!}u&pO2S4q!}u&]!sn3o!}u:pQ!~V%r!}u5r!}u<<!}uBs!}u>4b!}u&t!}u@jQ2C!}u%g!{T1s!}u;X!sQ3!}u>F!}u-!#<4&!#Md$S4vQ4X!tQ$XQ4ug01>3S4wQ1@Q4XQ1G!{/&5Q4uO2S4xO2!}a8i!{y&y!#4&1!#<b$?8S4z!}f,XQ4i!}f0@@S4{Q4uQ1G!tR%Aa!}i-{!}i&CBO=!#<eA!#<h$NO1S4|O1S4}!}y,~!}y%50!t~$g!t~%51!}y'~!}y250!}y+51!}y>~!}y-~!vx%52Q4y!}y+50!}y=Q2[f@!}|3!|i+5!{9$!wR%53Q2<!wR+2GO2S54O!#MJ`5!#F_3?!}q-55O2S56O3S57!}q$mO3S58!}t@55Q!~P$59!}t<?!}t%5:O2S5;!}t&q!sn39!}t95:Q!~U$5<!}t45<!}t<=!}tA5=!}t3@f?!#ir$5>!x&8!w_'f0Q54O2S5?O3Q5!wO1!s|5HQ1;f>O2S5@!s|C!wG%A!s|F4m!sr=f0!sgA!#3U0n!sQ3!#3U=!$9p,2!$9p%5B!#3U$5CQ4nQ2[!sw$B!z|&4nQ1LO2Q!#3E:5!#G4%5D!#5R1Q3VQ!#3@-nQ52!#3@/DcS5EQ5BQ1L!#3@$FD!#3@+5E!#3@%Ge!#3@@1Q!#30,5!$#W%5G!ti$0!ti&H!#30%5F!#302G!#30+H!#30<5!#7&';!sj$!vS$IQ5D!#30+G!#30?Q2[fA!#33:!~$3@!~$/JO2S5KO3S5L!~$$!#3X$L!x<&1K!uf&MO2Q!#3[`!t-%56O!#={'S5N!#308JQ!#3g$O!#30;!#W\$S5PO2S5Q!~5%!#38$!sn/O!#309PQ!#3i$R!#304R!#30;>!#30AS!#304@Q5!tt$!#M{8!v/&!~~$G!}?1!sr3!~t;!sh%A!shF!~j;LQ2P!~j%!sg=!~j058!sQ3!~j>!#r\,2!#Q6%5U!#J8$58!tN$8Q5U!#J88!#=L'!#e_,5V!#JG+5V!sw&W!#JG?5I!}Z&X!#5B1!#JG158Q5I!#3E/IFS5YQ5UQ5Wg01Jg!#3B,Y!#3B%LH!#UCE4|O1S5Z!u;,[!|b&\!tn$G!tn&]!#3J&[!#3J2\!#3J+]!#3J=[!#3J,[!#u}$5X!#3G+\!#3GBQ2[fB!#3JJA!#3J-^O2S5!s[$PQ!#3R$`Q2T!xE6!x-$!#K2d!t,%!#?P-S5a!~Y1^Q!#50$b!#3I;A!#3I%cO2S5d!#3I%Q!#3I2b!#3I9cQ!#4&$e!#3I4e!#3I;?!#3IAf!#JI>!$:Q$!#JN$5g!#JN>!v=$!~3%\!{[1f!~3;N!sQ3!~373uQ3iO3Q5N!t4$NQ3u!wC$!}'6\!{;&h!#3[1!#Ii$Mi!},,!tH1g01Nn!t7$u!{=$0Q1NO1S5i!|c3!s+%2N!|d'!|j'j!{k&5iQ5j!{k$g01POS5kQ2mg01QaQ3\g01SB!w&&!#gn%?Q3SQ1`Q!$V`%8!sv'lO1S5mg01TcS5nQ1}p,1mQ3pf0Q3xQ5iQ1A!t:%!{?&!~u$UdS5oQ!s%7g01VC!u&1O1S5pO4g01VbS5qQ5lQ5kO2S5r!x|9HQ2^!uR$!xl&?Q5mQ!ti+f0Q5pO4Q!sd,g01W!#Aq%4HimgO2Q3pQ2_!sj$g01XV!sw+6Q1@!xL$]!s@$YXS5sfAg01ZeS5tg01[E!v?$5O1S5uQ1<O2S5vg01[eS5wQ!s9$!}P&4S5xQ5tQ5vQ!s@,PQ56O4!s=4GQ5K!s=6CQ2E!s=6?Q2A!s=6]Q2_O4Q1^Q5vO1O3O3O3S5y!s/%!sE%Q3\Q1uQ3TQ5q!xi%!}>$6O6g01\EOA!#D5@!#7i-z!#7i%{Q5!#[/&5z!#7^2{!#7^+!#[/=!sr$!#7^&z!#:r%|Q5h!#7a+{!#7aEQ2[fC!#7dJB!#7d-}O2S5~!#7d%!sc$!#6Z160!#7LQ60!#6C0}Q5^O2S61O2S62O3S6!#798B!#79$64O2S65!#79%d!#79161!#79864Q5cO2S66!#79366!#79;@!#79@67!#60:aQ5{!#60=4vQ5aQ2[Q5a!#KB$]YS68!|n$aQ4uO2!s1&5B!tG%!#6B5|!#6B$69!#7j1!#6B$^\S6:!#6E+aQ5|!#6E/_bS6;Q4uQ4uQ5Bg01aC!#@O+6;!#@O%bd!#Y,F2Q24O1S6<O1S6=!{l+6!$Ov%6?!t~${!t~&@!{w&6>!{w26?!{w+6@!{w=6!#rt';!sj$dO3S6AQ69!{w+6?!{wIQ2[fD!{zKC!{z-6BO2S6C!{z&~!{z7DQ2GQ!x@%!s2$!x@%6D!$>u$6EO!#MAT!sz%!zt,BQ!}R$6!t`$GO3S6H!|E'S6I!|H0C!|H&JO2S6K!{M%!|P%!sw/F!|H:JQ!}%%L!|H5L!|H<A!|HBM!#L22~!w{8!vg'f0Q!vS%Q6?!vT0!so5_!so@Q6C!$62%!soC62!so=f0!sgA!~k06!sQ4!~k15CQ63!t%$3!}B%dES6N!yF$3Q4LO2!#?2/1BQ2KO1S6O!#@Z+6!#Y@%6P!#35:6A!}5&Q!u&17!#35$eJ!#32'63Q6A!#32/fRS6RQ5BQ4LQ6Pg01h!#o|,6R!#32%iT!#XwB!~z/!#zp%6T!tk$?!tk&!#zp&6!#zp26!#zp+6!#zp=6!#zp,6!#P`%6VQ6Q!~z,T!~zLQ2[fE!~}KD!~}/WO2S6X!|:%!#3,$!#d#=6WQ!#3V$YO2S6ZO3S6[!s_$!xp%[Q2?!xp2!xh$O3O2S6\!#3NR!t&%!#3&$]!#3&/D!#3&%^O2S6_O3S6`Q2<Q!#35$!t~/Y!#3,9^Q!#3f$a!#3,4a!#3,;B!#3,Ab!}K22A!}K9!vQ&f0Q!v2%Q6!#z>0!so4!tS$g01k5Q2dg01l4Q2@!zm$3!$Ny$eO2!s/$!t=<!~b%!t5=!~b1I!sQ3!~b1!#Xf/V!#Xf,!#Wm%6c!#Xf$6I!tN$IQ6cg01lQS6d!y=$I!#p~$!s1%!#>t<6!#{^%6e!#4i1!~e%mTS6f!~h,IQ6!#{c0nZS6gQ6cQ1GQ5Bg020;!~h-g!~h%21\!#>tC1Q!#>l$h!~p,i!~p&j!tv$!#{n%6k!~p'i!~p3j!~p,k!~p>i!~p-i!vj&lQ6e!~p,j!~pOQ2[fF!~sKE!~s/mO2S6n!~s&X!~sCmQ!#3L$oO2S6pO!#G7'S6qQ2WQ!xd&q!#r8$!s1&PO2S6r!~pP!st%!~b+E!~b&sO2S6tO3S6u!~b$!~m$v!tp1!#{l96sQ!#3I$w!~e5w!~e<C!~eBx!#dl4E!#pv$6y!}X9!vE&f0Q!v1%Q6j!{Y1!sy32r!so@Q1@fF!tA$!#>}&!svB!uU$fDO2S6z!tqC2rO2S6{!s|F6_!sr=!#4?$!sg=!#4?0`!sQ3!#4?7G!#qQ$6|Q6`!t7$`Q1G!z='`!#qQ$!s1%!#3{=l!~'&!$Ks06bQ3VQ!#3v-`Q6l!#3v-23=S6~Q1GQ1L!#3v$4^!#3v,!$Kp%26?!#?`C!#3n+70!#3n$7!ti%j!ti%72!#3n%70!#3n171!#3n'72!#3n<!s}$!#3n%70!#3n$73Q6}!#3n'71!#3nQQ2[fG!#3qJF!#3q,74O2S75!#3q%n!#3qA74Q6mO2S76O2S77O!#T&8!#J:$S78O2S79O3S7:!~x$!xw$7:Q5M!xw%7:!#46$7;!#46L!sq&tO3S7<!tj1!#TH&S7=O3S7>!#3q/78Q6sO2S7?!#3q37?!#3q;D!#3q@7@!#3q4F!#q_$7!#?b8!v$'f0Q!ul%Q71!um0!sy4!#3q9!vq-fG!tA$!#3q%!svC!#3g9!sv&{!shG_!sh=f0!sgA!#3]0v!sQ3!#3]04vQ6vQ2[Q6vQ4u!#S$&v!#XB'6v!#3O=73!}d&B!#5:1Q3VQ!#X=,6vQ7!$g[/27`S7C!#X=,29A!#3O+7C!#3O%:b!#X=E25O1S7!%#@'S7E!#3W%F!tq$1!tq&G!#3W&E!#3W2F!#3W+G!#3W=E!#3W,E!#3W%HQ7B!#3W+F!#3WTQ2[fH!#3ZJG!#3Z-IO2S7J!|u%!#3b$!#3Z>IQ!#43$KO2S7L!#3Z9!$P_$S7!s'$N!}`%!#3b$O!#Y4+!s2$!#3b%O!#3b%P!#3bI!sn%!td,K!#3T'QO3S7R!#3T0MQ!#54$SO2S7TO3S7U!#3Z0S!#3Z;E!#3ZAV!|}277!|}9O!#X;'!uZ%Q7F!},1V!#3PI!v_'7L!#3I&!soB7=!so=!~_%!sg=!~_07>!sQ3!~_16|Q7>!t%$>Q1!xS+>Q6c!xS&>Q1G!~_<H!|l&W!#4<1!~_27>Q7H!~_0<CS7X!t?$cQ1Gg02=d!~_-X!~_&?E!#?0B!~W/Y!~W&Z!ti$F!ti&[!~W'Y!~W3Z!~W,[!~W>Y!~W-Y!~W&\Q7W!~W,Z!~WXQ2[fI!~ZKH!~Z/]O2S7^!~Z&J!~ZC]Q!#33$_O2S7`!~Z:H!~Z&aO2S7b!~Z&N!sq3_!}g+cO3S7dQ2<!yH'dQ!%0/$!s1%<O2S7e!~uG!sk%!t1,aQ!#4-$fO2S7gO3S7h!~T1f!tR+iO3S7j!~Z3F!~ZBk!|x3N!|x9!uS&f0Q!u?%Q7Z!{K1!so49!so@Q7b!~Z'!soCT!so=!~Z%!sg=!~Z1U!sQ3!~Z15CQ7U!t%$UQ5B!x8'U!#Wa'!s=$!~Z<!#~s%7l!#471!~Z3UQ7!#~q/2@fS7mQ5B!#W\'BG!~Z-m!~Z&Ch!#>;B!%B-,7n!~Z&o!ti$Z!ti&p!~Z'n!~Z3o!~Z,p!~Z>n!~Z-n!~Z&qQ7l!~Z,o!~Z[Q2[fJ!~]KI!~]/rO2S7s!~]&^!~]CrQ!#36$tO2S7u!~]:I!~]&vO2S7w!~]&b!sq3t!}1+xO!#Vd07vQ!#3A$yO2S7zO3S7{Q2P!yi'{!#Xf'!s=$O2S7|!~{D!sh%!t1,y!tL+}O3S7~!~W3G!%5P/80O3S81!~]382!|{3!$YM8!u5'f0Q!ty%Q7o!tz0!so4!#>9:!u~'7z!~]'!soB7i!so=!~]%!sg=!~]1j!sQ3!#>94j!t%$j!#<r$EIS83!wl$jQ!%\,$!s1$3u!~b<q!|w%84!#4?1Q3Vg02FN!~d,jQ7q!~d0GVS85Q1GQ1PQ3ug02I7!~d,85!~d&JX!~d128!tF$o!tF&6!~?&27!~?228!~?+86!~?=27!~?,27!$<4$84!~<+28!~<^Q2[fK!~?KJ!~?-87O2S8!$yv%!~G%!~?>87Q!~p$8!$So<!$rU$S8:O2S8!$So%!~D%!sn/!$So98:Q!~u$8!$So48!$So+S8=Q2<Q!yU%8=Q!%Q_$!s1%]O2S8>!~NA!se%!~,/H!#=^0S8?!~&4!#Uq5J!%23$8!#Uq8!ts'f0Q!t_%!sy2Q!sy42m!so@Q1@fK!%8^'!svF!uX$fGO2S8B!tqC2m!syAg02L!#?Z$=Q2[Q7~!#BV$8CQ8CQ80Q83Q8B!sl$S8!$Ri$<Q1=!%4&%8C!|n$LVQ1<Q8DQ80g02M2fGQ1!$4P$!%:86Q!%:++Q!%:#9!%8L,!%:29!%9PI!%^]+S8E!%9=<!v%$7!s^$fQ1QQ!%8g'!#8U%F!%8j1IfC!%8j&!s+$8!u]Y8E!u]+!tlI1QQ!%:q'!$CR$!ti3Q1zfA!tj'O4O4O8Q1?Q1=Q81!xN+Q8DO3!#4N%=Q8!sE$!yZ%29!#4QXL!#4QJK!#4Q-!%$K'8!%$~B8GQ!#5#$H!#4N;!#U^$S8I!#4'&8!$U228H!#4K9IQ!#5+$!%${48!%${<I!#JA?!|m-N5Q1}Q8@O2Q!~S0!}{$HO2!}Y&f0O6!#9S%8AfD!$B7$7~Q2]O2Q5sfJ!$AQ57}!$@d5<Q7z!$Ah77x!sT9b!s=6WQ7w!s=6!w>$4S8K!t,7u!$BA8mO4S8L!s@'!$Ch67^!t~9sO4Q!$Bm&!s$3S8M!t+%!$C$3m!wW$6!v_,:O2g02O9S8NfJQ8MQ2:Q3VO4O6Q86!w=,O7Q68Q7gQ2r!sW$PGS8O!#P9'!st%hQ2P!wU%I!vh7g!u>9c!w>9N!w>9!wU,!w,9`!sF,!vtAJ!t\9^!vt<S8P!xQ%!vr4r!#5^$Q!vu+h!#H[$!v#$8P!us%!s\37g!wP+7p!w-4NQ79O2Q8O!#`3&!t$&R!t$+H!u47Q!vj99!vj9N!vjBL!vjK5!vj9J!vj:S8R!te%!v249!z\0R!#X?$!uc$8R!u%%!sY4N!ve,[!ve47!wc$!ve$6!zh/<!zh+G!vN66t!vN99!vNB7!vNJ6n!vN95!vN8S8S!z6,!y{-<!#gL$!u:$8S!tO%!v<47!v<,G!v<1dQ6z!#|t$8Tg02QH!$4}&8UO6Q7AfA!t6%6u!vJ+F!v36!vJ-!v386p!v3KX!v38!vJ%!v32S8V!v176u!#w;$8NfFQ8VQ5M!#4x&72!us08TQ!u\$6y!u\+]!u\+E!uE@Z!uEKC!uE9X!uE4S8W!uC8]!~I%8NfEQ8WQ2<!uC'6k!x81NQ2AQ4!$7,&g02RIQ2@!s8'!$7G&!#O,&H!s?3!y8$!%TN$Q6H!$<&$5sfD!u47G!utJ5~!ut9C!ut2!#AG$!#6O3A!#6O$X!v&$6U!~535~Q5_!~5%!$Rh%!u4&0!x3+C!tuI_!tu8!u4%!tu+S8Y!sS%!tv35_!#4]-60!}G+CQ8Y!so%!sY4~!sY+6@!uN05h!s504MQ5gO1g02SPS8Z!s3$O6Q5]!sL1wQ5@!#D^%[g02TQf>!%,V&]!#HB3!&-o%!#HG'!%]QC!%\l&2F!%\l'!#HU:Q1UQ1S!sP$f!s?%!#Is$4O3S8\O6Q5Tf;!$^N%7!}]+@!wD76!wD&!}v-5H!}v1[Q!sz%>!sz'4k!|<+?Q5y!|<-51!vv34tO1Q8Z!s-$O6Q4!w?44`!sG&`!sG%!z?14C!#Ec,4!#Ep,O7O7Q37Q!%ka-3=Q35O3S8]Q1QQ!%k4$!%js-3BQ2{O3S8^!s:-CQ31O3S8_!sT$!%ib,3FQ2vO3S8`Q3KO2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2!#Rm%3hQ1!#Z0%f0Q2;!#HJ&S8g!sH';Q8!$qB$<Q3;O2Q!%`>%3:Q8Nf:!wi4<Q3!#>/6PQ31!s=6<Q2!~k92{!sT9y!s=6WQ2vO!#9^?2!#9^J2j!t\9gO!#Gu<O3S8h!#G?,37Q8]Q8f!v_'5!w%/!#Lu-8!#d_0i!#WQ'!w4&5O2Q3=Q5sf:Q8h!vy%!#39235!#39'37Q3?Q8e!#Y0&A!tF/2A!t+22AO2Q3>!t+,!#6j&!#6W%37Q3AQ8d!st'E!st0E!st3EO2Q3@!st,CQ2E!#7`3E!tz/8^Q8c!t+'{!vB5!%r`$49Q2fO2S8j!#hL&8k!tJ3{O2Q3B!tJ,GQ2{!tJ4{!tJ0_Q8b!wf'1!tJ<>Q2uO2S8l!tJ+m!wj31O2Q3C!tJ,PQ31!wj41!wj0EQ8a!un'U!vt0U!uP3UO2Q3D!t+,TQ2U!uP4U!uP0`Q3K!t+'v!t+/4?!t+3vO2Q3F!t+,WQ2v!t+4v!u20IQ3J!vV'H!u20Y!v83HO2Q3G!#3'$8hQ2X!|-&g02UTQ3Jg02UoS8ng02W2S8of;!#Y-P;!#Y->!%`g$PQ2g!#Xl>8j!#Xa2!%`2$!um$!sN$8k!#Wd-8l!#Yl'!sn$<Q8iO3S8pO!%lt%Q8nQ8o!%xy$3Q2Zf;Q8p!%p,&g02X@!%y=%g02YLS8q!sT&2!~;&!s7+0!y`&!s7'!&$?$2~!s7,z!{N&!s7+w!#5v$!s7,s!x@&!s7+q!#Dx%!s7+n!#5r$!s7,l!#Un%!s7+!&'i%!s7,!{I$2j!s7,b!#5v$!s7,!&,Y%!s7,!&,u%!s7'f:!x#%g02ZS!s8$!v,$[[S8rQ2]Q8oQ1xO3S8sO7Q8rQ2?!s9'!s6&C!s62G!sY,t!s9&P!s9,u!s9&T!s\/!t%$!sS$!sE'W!s{2<!sh,v!sS+v!sX+vO7O4!s$5Q3LeO4O4i2=2HMpB212=i2>2H!%r>$>i2?3Ha!#bt$?i2@3Ha!%rc$@i2A3R1!s@%Ai2B3R1!s@%Bi2C3R10!s3$C!s+$;i2D2!sl&Di2E2!sk&Ei2F4regs!s4$Fo").
Qed.

  Section ARGS.
    Variables (av1 av2 n : Z).
    Hypothesis Ha1 : 0 <= av1 < two64.
    Hypothesis Ha2 : 0 <= av2 < two64.
    Hypothesis Hn : 0 <= n < 9223372036854775808.

    (**         ->        : MOD63(len2), rem * sum1 % BASE, the two sums *)
    Lemma adlc_B : forall regs,
      getr regs 12 = Z_to_bv 64 n -> getr regs 10 = Z_to_bv 64 (q0 n) -> getr regs 14 = Z_to_bv 64 65536 ->
      getr regs 15 = Z_to_bv 64 268496896 -> getr regs 16 = Z_to_bv 64 (hi1 av1 + hi2 av2 + 65535) ->
      getr regs 17 = Z_to_bv 64 (lo1 av1 + lo2 av2 + 65535) -> getr regs 5 = Z_to_bv 64 18446744073709486080 ->
      getr regs 6 = Z_to_bv 64 (lo1 av1) ->
      exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_combine + 0x40)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_combine + 0x98)) : word) m rom)
        /\ getr r 10 = Z_to_bv 64 65520
        /\ getr r 13 = Z_to_bv 64 (S1 av1 av2)
        /\ getr r 11 = Z_to_bv 64 (S2 av1 av2 n)
        /\ getr r 12 = Z_to_bv 64 NEGB
        /\ getr r 1 = getr regs 1
        /\ keeps_cs regs r.
    Proof.
      ltac2:(KReplay.run1z (kr_t_U0Fuzz_adlc ()) [] "#'`8p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003jS1?Q1=g004DS1@f0g005FS1AQ!t8$5iS1B!t%'1!t++CO1S1DO1S1Eg006GS1Fg006cS1GQ15Q1EO2dO3S1HO2g007FS1IQ1<p,1nO2S1JO3Q!tD$Q1@f1Q!t:$Q!t5&4!t/%KQ1FQ!ss&K!ss&LO2Q!sn$g00L:S1M!sv$1O2S1N!sx/2!sx11!u//OO1S1PO1S1Q!t0-Q!t0&R!t0'Q!uk,!s%;;O1!s$,S1S!s1,TO1S1UO2S1V!te/3!te-1Q!tX%WO1S1X!tX-X!tX&Y!tXN!s%%1!s%-S!tj/!tv1Z!s1,[O1S1\O2S1]!tv/4!tv-!yR$^!tn-^!tn&_!wR-MLS1`Q1`g00MiS1ap,3av1O1g00O<S1b!s6$2O1O2!ur'!s%DW!tt,c!s1,d!s1,eO1S1fO2S1gO2S1h!u7/5!w/18!sX%i!u<-i!u<&j!w+,!u7&POS1k!u7-QbS1l!u7/!tB$mO2S1n!tB/6!tB-!}]$o!t=-o!t=&p!xCT!xO;!s%weO1!s$yS1q!s3/rO2S1s!v[/7!v[-CO1S1t!v[-t!v[&u!v[,!wg+O2S1vO3g02\lp,1np,2Hn!#3y$lS1wg008GS1xg008cS1yQ!#39+Q1x!s4+!#4E$O2g02^A!sm-Q1w!sM$yg02_YS1z!sc'g009AS1{Q!s9'!x>X!s%~!s%$T!wX=!wO%|O1S1}!sLA!s$CS1~!s,$20!v`&`k!v`3!vc,bCS21!wH/!s4'!wH'!sS-0W>S22!sH+!~''!uT+!~j&S2!#8#$24O2S25!s}&5!sw'!ta$cU!yF%!tg,3!t7+Q22g02dn!sH,O2S26!t=4!|4+Z!ux427O2S28O2Q1{Q28Q!v%+f@!tFCgX!tF19Q!u>%:!u>&:Q26!ss&hj!ss?6!tL&6Q22Q24Q1U!ut+jB!s_=g02k[!tQ1;!sp&;!tY$!sh$l!v<&O1!t@,!}:/!s9$!s6+Q1f!s^&nG!#67&!s^-!#6K/x!s6-!s^,o`!t>6a!t>/{!s6-!ub&g0319!t>6!#9t/{!s6-!s^,2R!~S933kS2<!zn,{Q!s4'!v:+0H0Q1>!s%$wg00HJS2=g00INS2>g00K8S2?p,2fxfEQ1A!#8H0!yi+!}n2!#7:-CO1S2@!z,1AO1S2B!zC3CQ1FO3S2Dp,1mp,3romO5Q!tL'0!tL7!t:-!s{%EO1S2F!sv%G!t%,H!t%&I!t%/!y\&!#7i&0!#7i&K!sS&JO!#;20!}^%O2S2K!sa;BQ2@O1S2L!si&M!si'g035>!ze'!x+$2O2S2N!so=11!#<u$2OO1S2P!sw&Q!sw-6P!sw/!xE$3O2S2R!s{;E!sk&S!sk-7bO2S2T!tV>3O1!s^&UO2Q1@fEQ2UO2S2VO3g00S5S2WfEf0!}e%!s$'i201rpB0120g00T?S2XQ!s%afDQ2Q!u-'1l4S2Yp,1n!#;X,S2ZO2S2[O3S2\!sS-0UCS2]Q2Z!uF'O2S2^O2S2_O3S2`!sQ+!#;T'O2S2aO3S2b!v#-!wO$c!v&&d!sX&!#5D$eO3S2f!sR'X!sJ&g!#Aa6[!zT,hO2S2iO3S2jQ2JQ2KO3S2k!sl'Q!sl&l!t8'7O2S2mO3S2nQ2M!s<'YQ1mQ1X!yf%oO3S2p!uF,!#:J+S2qO3S2r!sB-5O2S2sO3S2tQ2S!s<'!#34'S2uO3S2v!sX-6O2S2wO3S2x!sX-YQ1g!s^0yO2S2zO3S2{Q!u5,8O2S2|O3S2}!s<-9O2S2~O3S30!s<-:O2S31O3S32!tM-;O2S33O3S34!s<-2Q2;g0396S3!#MG'!#<@$3!#;K$:O1S37!zU%S38O3S39Q2QQ!sq%:!xl-`Q2y!t5&!s'$<O3S3=!t:-YQ3;Q1Q!sp%>O3S3?!v#,1!#J81!#Da,O2S3@O3S3Ag00W[S3BQ2=Q2>!#54'DQ!#5M0S3C!sB'Q3AQ!#4g0S3D!}f1!sI$JO2S3E!y\%3F!sE4MO2S3GQ!#3y2!sB$QO2S3HQ!#3@2!sB$SO2S3IQ!#3%2!sB$UO2S3JQ1@fD!s3&!tK$LQ2WfDQ3AO2S3!tF$N!~u'S3Og00X6S3PQ2>Q!u\,g00D]S3QQ1>g00hNS3R!{l$!{r$2P!#Gt+2P!#Gt$3S!|7'y!#H9,y!sC&TO3S3UfD!#3>$3Sg039SS3V!tz%1H!#4x$DQ1L!tf$3n010!s#$20001g00gJS3W!#9i%2C!t0'<Q2C!t0&X!x^$7O1S3YO2S3Z!#:T/3Dg00DCS3[g00Y:Q1=O1S3\g00Y\S3]!s6$O2S3^g03:VS3_!xY%2>fDQ3X!sq,g03;\S3`Q3SQ1HQ1Lg03==Q3[Q3Qg00oPS3aQ3`!#II$3>^O=g00e^S3bQ16f0O1Q16f!#?m&?Q16f2O1f1f0O3Q1?g003LS3cg00f<S3df3f2O2Q!s/$1O2O3S3epB1000Q1?Q3cQ3df2f1!sI%2f0O2!#Lr%6f3O1!sA$3!sV%S3fQ3e!sB&4O1!t$$!sB&g00fff2!tT%f0n20!wC'12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S3gQ!u\43fpB1121!s+$2!s+$3S3hf0!}V$!#>~1!#@=,2BO1S3iO1S3jO1S3k!#7K'3l!#7,$3mQ3WQ2DQ!x\%n!wI$cQ3lO2!v:+Q1<Q3m!v<$!s1$nO2O3dO4i241HpB2124!|N'!tY$!t&$!yn&3l!yn&oQ3ZO3g0120S3pQ1=Q3mQ1=!#360Q2XfFQ2QQ!{8%F!}]$!s0&!~f$qO2O3f0!#B$6!#<iU!s%2!tI%2[O3S3r!s1$_O3S3s!s1$aO3Q2dQ2eO3Q2gQ2iO3!#:{&Q2lQ2mO3Q2MQ2oO3!sV$q!s-&sO3Q2SQ2u!s6&w!s6&z!s^&|!s-&~!s-%31!sN%33!s-&8!s62<!s-&>!sn%3@O3!#6E3tO3i251b!yh$5g00`IS3u!wg$J!w:?f0Q!w$%Q3m!~U1tO3!ss%Q!sn&N!x&AJ!|S&!snC2[!sn<!~&$!sf>P!sZ2E!x',v!s^3!#9i'QQ1>Q3UQ3vQ2XQ3v!#6A$@?S3wQ1@!s7%!{O&0!#IZ$3xQ1AQ3x!#Db,Q1G!s7-!{F&y!#6o6Q3WQ3o!|j&z!ztw3v!zg'!zd~!zdhS3{!zg2Q3^g03ACS3|!#8u&!wH$o!#8v/BJS3}Q3S!s%$yg03Ck!#8v$Q3aQ3}!#8q%ELO=Q3gQ!#5k:1Q!#5S-~!#5S$40!wg$m!wg%41!#5S&~!#5S140!#5S'41!#5S%!#5N6~!#5N,~!y-%42Q3zO3Q!#5I$40!{U7Q2XfG!z|+4!vX%!zN$!s2$!tJ%!zF6O3O2S44!#5i|!tY%2_O3S45Q!#5\~!#5\u46!#3rG!u[&3wf0Q!vj%Q4!vk1!so,g02L9S47!xa$>Q2XQ3r!#E<$48Q48Q2_Q3w!t6$!#NN'49Q3!tF$1>!#?$%4:Q48O2g02LVS4;!y,$9Q2_g03FmS4<!#O6,Q1Fg009]S4=p-0!zN$cg01ZeS4>g00:YS4?g03Gog03H[S4@!sF$3IDS4A!sQ%UdS4BQ!s%$g01VCS4C!#I0&Q!sU$Q!sP$!sH$C!s<%!s6%CO2O3O3g03ImO2g00:9S4DQ4?O1O3g00;ES4E!s5$g03JY!t<$0c3S4FQ3cf2O2f1g00;eS4GQ3cO1O4g00<CS4H!s5$g00cQS4Ig00=ES4J!s;'>0S4Kg00>OS4LQ4Lg00>oS4Mg00<aS4NQ!sQ&Q4KQ!sG$Q!sB$?OS4O!sB:@3S4P!tn%@^S4QQ3cQ1yO2S4Rg00AAS4Sg00d5S4T!sA$2!x%+U!u'$AhS4VO7Q!t/9Q!t&$Q4UQ4SQ!sh&!}M$WO4Q4VO7O7Q3]Q4LO1Q4I!sh9!uL:3K7!s?7f4O6!t[BWg00BHS4XQ!ue&BQ1~O1S4YO2!te6!tN8!t1BRQ4Sg03K[!t?%Q4UO3S4Z!t+&!scBZQ!ti+20O2S4[!td+O8O8g00Bo!sf,MO2S4\g00CQf0f2!#JC'E=S4]O2S4^Q1?!s9&]f0f2O2Q4]O3dg00FI!x]%f1O3O4S4_i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x!#Hu$9i2:4__x!#I7$:i2;4__p!sB%;!}W+!#c,'f!y[$`Q1xf1!#\5$Q1wf3Q1{f1Q!wQ$!#cY+Q2Yf2f!yO$a!#cW$4a!#h}%!#3=$!s++129!s+$:!s+$;f0!sg%!#gK$!#pG/f?!#dg$5i2<7__arith!uL$<i2=;liafast_de!up%=O3O4O8Q1?Q1>Q3s!#54'Q49O3!#:`%>Q45Q1>!#U;10!#602!#H`lH!#;]&!#:#+b!#:#&S4c!#:&~!#:&od!#F6945!vZ;!#F%'45Q2XQ45Q3Sg01]YS4eQ1@!s7%O2!s1&!#UF51!#EU$42!#@l%f!#:s1Q3^g01^\S4g!#B\'45Q42!#B\/L>S4h!#B\%1Lg03M_!#B\+4h!#B\%O@!#B\@!#B_$jO1S4i!#Bd'4j!#Bd%k!tv$0!tv&l!#Bd%4j!#Bd2k!#Bd+l!#Bd<!s}$!#Bd%4j!#Bd%mQ4f!#Bd+k!#Bd9Q2XfI!z05n!{l$!w<%n!#Bo$!s1&JO2S4o!#B_y!tF%!{P%p!{P'S4q!{S~!{Sir!#BW2_!#BW8!vv&f0Q!vb%Q4k!zb1!so31@fH!w;&s!sy@Q2_!#Q7%!sy<S4t!#R&+!s2,!#d_'^!#kG,O2!t<=f0!u/A!~M1c!sQ3!~M2!#aS-c!#aS,c!{-&uQ3TO3Q4c!tN$cQ4ug01dES4v!zQ$cQ1RO2g00j`S4wQ10Q1DO1S4xQ1AQ4x!#fI&!}K+c!}?%yO1S4z!s2%{!tD&4xQ4{!tD&|O2S4}!#3f9!#MT&~!uy1d!#3f$eJS50!#3f+cQ4m!#3f/PaS51Q4uQ1RQ4|g03RB!#3f+51!#3f%Sc!#ODB!#3^,52!#3^$53!tn$k!tn%54!#3^%52!#3^153!#3^'54!#3^<!s}$!#3^%52!v8%55Q4~!#3^'53!#3^<Q2XfJ!#3a2!~>+56Q2dQ!x3%56Q2lO2Q4wQ!w~+!w\$O3O2S57!#3tv!tN%2eO3S58!#3f&S59!#3i~!#3i^5:!~x5I!vU$S5;!wK8!w$'f0Q!va%Q53!vb0!sy5V!soBg012LS5<Q1WO1S5=!s|II!#x6$k5S5>g00UcS5?Q2YQ1UQ1XO!$<6$}O1S5@O!$%Q%!tS;f0!t>A!#4$0q!sQ3!#4$7Y!#3f%qQ2XQ4qQ1Yg03UDS5AQ1@!s7%!#W55!$Bc'5B!#^]+5B!|2&C!#@%:55!}Q&!$%P04r!#[_$VHS5E!#3A+qQ55!#3A/WOS5FQ1YQ1YQ5Cg03Y0!#3A,F!#3A%ZQ!#@%C!#@+$iO1S5GO1S5H!#3Q+I!#3Q%J!t~$3!t~&K!#3Q&I!#3Q2J!#3Q+K!#3Q=I!#3Q,I!vE&LQ5D!#3Q+J!#3Q?Q2XfK!#3T:!~%,MQ2gQ!x%%!s2$!x%2!wt$!#3\$N!#3\s!tK%!#3N$O!#~E'5P!#3Q~!#3QWQ!#3Q4J!vJ$S5R!}39!vu&f0Q!vV%Q5J!};1!sy4]!soDB!soI!#~Y&1\Q35Q36!s_%!#@/:!t/$!#3,$!t#=!#3,/59!sQ3!#3,7L!#3,$59!t4$9Q1L!#:[&9Q1R!#:[1!|z%!#?F%5S!#?F+5S!{a&T!#3$;L!}$&U!#5<1Q3^Q!#?>,59Q5L!~{0\2S5VQ1LQ1RQ5Tg03]S!~{-V!~{&_4!#?>B!~k/W!~k&X!ti$J!ti&Y!~k'W!~k3X!~k,Y!~k>W!~k-W!v0&ZQ5U!~k,X!~kCQ2XfL!~nC!}F,[Q2J!ww'[!#?T4!wj$!~v%\!~vq!tH%!~h%]!~h'S5^!~k~!~kQ_!~k5K!#?>%`!|q9!vj&f0Q!vK%Q5X!zj1_!#?>I!so-<!$TM$5a!swI!~s$5>Q!#?/+^O2Q!#?#@[Q2J!~x%!t+=!~x1P!sQ3!~x8R!~x$S5bQ5P!t7$P!s:$W!z&$P!#>}$!~{3!#KX'P!|z,c!#3,,!#Lk%5d!#3,;Z!}B&e!#5<1!#?/$`US5f!#32+PQ5Z!#32/a\S5gQ1RQ1YQ5dg03c=!#32,g!#32%d^!#X2E!#?#$h!u>,i!#3:%j!tv$X!tv&k!#3:&i!#3:2j!#3:+k!#3:=i!#3:,!$XA%5lQ5e!#3:+j!#3:EQ2XfM!#3=J!}p,m!|}$!xA%m!#?=$!#3E/c!#3E'n!#3Em!tE%!#37$o!#37&S5p!#3:~!#3:Gq!#X=2i!}%9!vU&f0Q!v6%Q5j!zm1q!~781`Q2h!{k$!~&;mQ2l!~&%!sw=!~&1^!sQ3!~&8!#W,$L!#W,,L!z%&r!#>>%^!tN$^Q5r!x~'^Q1jO2Q!#V+:5l!{h&s!#3|1Q3^Q!}[/^Q5l!}[0f?S5tQ5rQ1j!#V#$g`!}[-t!}[&iA!#=gC!}S-u!}S&v!ti$j!ti&w!}S'u!}S3v!}S,w!}S>u!}S-u!vP&xQ5s!}S,v!}SIQ2XfN!}VS!|4,yQ2M!w^'y!x=&1!#4?&zO2Q!#VKl!t:%!}H%{!}H~!}HI|!#=\4MQ5zO2S5}!|Q9!vI&!#Ut,v!z_1!sy4n!soD=!soH2o!so=!~3%!sg=!~31p!sQ3!~32UQ5p!t%$pQ3S!$,7%!s2$!#U$2X!$4R,!$nt%5~!#<j;x!|E%6!y\15qQ3^Q!$1O,5pQ5x!~00jbS61!#mq%5~g03lC!~0,6!#a1&md!#TnF!s%$2EO1S62O1S63O1S64!~H+65!{\%66!u%$v!u%&7!~H&65!~H266!~H+67!~H=!s}$!~H&65!vH%68Q60!~H+66!~HLQ2XfO!~K[!}4+6!$O%$!xK$!s2$!xK7O3O2S6:!~[h!t?%2qO3S6;!~P~!~P@6<!|d3a!w>8!v<'f0Q!uu%Q66!uv0!so-!$1]-5{!$1]$6=Q6!#T4']!$m;,!$Vf$6>Q3w!tJ$XO2S6?Q3[Q4:Q6=O2Q!$1`$6?Q6>Q4<!sa/Q1FQ4=Q3cQ!$0/%Q!$0$%Q!$/s$1O2S6@Q!$/`%!$+tP!$'LEQ!$-%'S6A!$,/BQ4XQ!$'4,S6B!$+u'6BO8Q4\Q4_!$&:$!$&-$!$%}$!vq$9Q!$%S-0O2S6CQ1{f0!$$w%Q1wQ4`!$%U$!$%11129f0!vR+fFO2!$$W$!$$H5!wt'Q6!yF$!s4+?!$$S,!xx+!sJ$!$$^5!y+2!#F1Z!s%4fP!~?c!|{,D!|{'S6E!|~~!|~9F!#9{96;!vZ;!#9{'6;Q2XQ6;!$Ga$oES6GQ1@!s7%!#|H$6;Q4u!#9f:68!#7c%H!}o2Q3^g040HS6I!#9k'6;Q68!#9k-41NS6J!#9k%4ug042o!#9k,J!#9k$44P!#DuB!#9S-!$j7%6L!tn$6!tn&M!#9S&K!#9S2L!#9S+M!#9S=K!#9S,!%/O%6NQ6H!#9S+L!#9SNQ2XfQ!z=mO!|N$!x%%O!$%K'6OQ2dO2S6P!#9Sd!t1%!{H%Q!{H'S6R!{K~!{K1S!#9K2q!#9K8!v%&f0Q!um%Q6L!zZ1!so4e!so@Q2q!$$L%!soDs!so=f0!sgA!}n1E!sQ3!}n2!#Ox$H!#Z|$6TQ6E!t7$E!s:$V!xi$E!$av&Q6E!~&$!}w:N!|/&!#fR06FQ3^Q!$a#+!ta$N!}r061S6VQ1H!tB$Sg047R!}r-!#fR%493!#ZFE!#DO$!%3R+6!$nZ%6Y!tq$!#hE%6Z!}z'X!}z3Y!}z,Z!}z>X!}z-!#Gq%6[Q6!#fZ+6Y!}zRQ2XfR!}}k!|o,\!{l$!x7%\!$^u&!s1$QO2S6]!~,b!t-%!}w%^!}w'S6_!}z~!}z%`!#Oq4Q!$l'$6!#DQ9!v$&f0Q!ul%Q6Y!zg1`!};J!vq,fR!tA$!~3'!svB!$_J8!tg/2s!soI!$qS%p,1nQ25!#\/;!t$$!#35$!sx=!#350R!sQ3!#=}4R!t%$RQ3S!#8u&R!#3#+RQ1!#=x<[!}4&b!#4j1Q3^Q!#=s-RQ6[!#3#/:TS6c!$m%&ug04<5!#3#,c!#3#%=V!#=sC!~w-d!~w&e!ti$Y!ti&f!~w'd!~w3e!~w,f!~w>d!~w-d!~w&gQ6b!~w,e!~wUQ2XfS!~zs!}o,hQ!#>1+h!#3&+h!#\I&t!vI&iO2S6j!#38^!t9%!#3&$k!#3&&S6l!#3,{m!~23u!|89!uy&f0Q!uW%Q6!#n10!so4!~[$!v0%n!sy@Q2u!~~'!sy;S6o!s|'vQ!s2,!$~,'!%41&!%7$-!~Q;h!#>`'!u7=!~Q1_!sQ3!~Q16TQ6_!t%$_!#>R,_Q!%J-$!s1%H!~Q<g!|f&p!#4-1!#>R2_Q6g!~Q0?7S6q!~N$_Q1Hg04@X!~Q-q!~Q&B9!$1{H!#\'$rO1S6s!~a,!{>'u!ty$e!ty&v!~a't!~a3u!~a,v!~a>t!~a-!%FI%6wQ6p!~a,u!~aXQ2XfT!~d{!}N,x!#>p,x!~a'^!vI&y!xc&x!#<Z%z!~l\!t6%!~^%{!~^'S6|!~at}!}p5SQ6yO2S6~!|R9x!#>h+!uV$Q6u!z}1}!#3\I!vi,fT!tA$!~h'!svB1h!tgC2u!tgIz!so=!#3+$!sg=!#3+0l!sQ3!#3+05bQ6l!t%$lQ1R!#9C&l!#UQ+lQ1R!#3+;w!}1%7!y^16m!#>W2lQ6w!#3+/CZS71Q1RQ3SQ1Rg04E;!#3++7!#h9%4F\!#>WC!~t,7!$JD%73!ti$u!ti&!$JD&7!$JD27!$JD+7!$JD=7!$JD,7!$JD%75Q7!#gy+73!~t[Q2XfU!~w~!~w$!}d+76Q2l!xP&76!#Ux'!s=$O2S7!#t&Y!s}%!~c$78!~cs79!|#3w!w38!uR'f0Q!u>%Q7!$GC0!so5m!so@Q2w!~R&!soD|!so=!}a$!sg>!}a1|!sQ3!}a5|Q2XQ6|!|H$!#mi$|!$=6$!$I851Q2O!|&':!#sH+7:!{'&;!~5;7!$I=%7<!#3j1!#sH16|Q7!$I8/4H=S7=Q1RQ1RQ7;g04I^!~5-=!~5&K?!#UgFrO1S7>!~=,?!~=&@!tq$!$I0%7A!~='?!~=3@!~=,A!~=>?!~=-?!v8&BQ7<!~=,@!~=^Q2XfV!~@~!~@0!}>,C!}6$!y7$!s2$!y72!x}$O3O2S7D!~SV!t,%2~O3S7E!~HlF!|fJ!uR&f0Q!u3%Q7@!|n1!so,!#s8-78!#5=%GQ7G!#s8+28!{w$O2S7HQ3wQ2|!s6$S7I!#s2%7G!#s2'7IQ7HQ4<!s[%!#s+<!#rz}g04L`!#rX&!$vn$7O2O3S7J!$wPG7J!#s727K!#s7'7K!#s7NQ22f0!%Nk$7LO2Q1{Q7L!#s@,!sK+1!sK&M!sK&M!#sS826fK!#sM@!#9U$7HO3!s4-I!#sM0!y5%!sJ$!#sM5!yA2!~,W!s%8fW!~B~!~B8!}8,N!}8'S7O!};dP!#::97E!vZ;!#::'7EQ2XQ7E!#Du+!s2$!#?K%E!#sH=7B!#7s%Q!~#2!#Du17EQ7B!#9f/MCS7R!#9f%4ug04Nd!#9f,R!#9f%PE!#DuB!#9^-!$MB$S7T!ti$@!ti&U!#9^&S!#9^2T!#9^+U!#9^=S!#9^,!$S,%7VQ7Q!#9^+T!#9^`Q2XfX!zE~!zEBWQ!#E3+W!#9i$!s1&dO2S7X!#9^R!sw%!{>%Y!{-'S7Z!{A\[!#9V2!#PS8!u?'f0Q!u'%Q7T!zU1!so4e!so@Q2~!#Dx&!soB31!so=!#Dx$!sg=!}d1O!sQ3!}d13UQ7O!t%$O!#qn$QfS7\!wv$O!#O`'7O!#O`=7V!{~&]!t`1P!#~3$Rj!}k,OQ7V!}k0T1S7^!%#h&Rg04U!#s<,7^!}k&W3!$8uH2FO1S7_O1S7`!}{,a!}{&b!t{$T!t{&c!}{'a!}{3b!}{,c!}{>a!}{-a!}{&dQ7]!}{,b!}{dQ2XfY!}~~!}~@!}&,eQ2QQ!y'&e!#P;+e!#A|%f!~-P!st%!}x%g!}x\h!#OrI!u1&f0Q!tu%Q7!#nw0!so4!}/;!uz'!#Or+!soB!$ZX126Q2:!$ZXB!t4$!~=%!t+<!#FG/Y!#xQ$7iQ7iQ33!tC1;!t;$S7jO1O2S7k!#FD&i!#FD+kQ33Q3uQ3cQ2;Q3c!{I'!sm&f0!ty$33O3i2>1z!tQ$>!sW;f0!sR&!sM%S7lQ!%F]$33O2S7mQ5>Q2;O1g04XTQ2;!#G\u!$;'I!#GT$4!%A#,S7n!%A&B!t&O1BQ1|O1S7o!t2-!#GxI!$<#'4!#KR$p!$<&-!sw$!#GU3;fKO2S7q!#GX/2O6Q7jg04YYS7r!w6b!v=q!{k$!v5KS7sQ3cQ!u~1!sh$!u~0S7tQ!ux5!#JT,7Z!|A+Q7k!#JI,7g!#J>7b!#@/L!s%OfZ!#7w~!#7wF!#6~+u!#6~&S7v!#7%Sw!#?X:g!vZ;!#?X+gQ2XQ7gQ3S!$za%!s2$!#WA137!#]@+37!#<Q%xO2S7y!#?p9d!#=s%!%_407hQ3^Q!%#U,7gQ7d!#?n/Z`S7{!#?n%7xg04\A!#?n,{!#?n%]b!#J[C!#?^,|!#?^%}!ti$b!ti&~!#?^&|!#?^2}!#?^+~!#?^=|!#?^,|!v3%80Q7z!#?^+}!#?^fQ2Xf[!zh~!zhQ81Q2Q!yA&!s2$!yA7O3O2S82!#?tL!s|%!{f$8!t:-4!{iK85!#>{2!#lm8!u4'f0Q!tm%Q7}!tn0!so58!so=!#>^$!sg=!}C1v!sQ3!}C5vQ2XQ7v!$\#+7!%i`%!|v;8!%H]%8!$J+07w!#g;17vQ80!|v0_CS87!|v/`!#TS,87!|v&bE!#g;E7_O1S88!|~+89!|~%8:!|~$}!tq&!#sR$cQ89!|~28:!|~+8;!|~=!s}$!|~&89!|~&<Q86!|~+8:!|~jQ2Xf\!}%~!}%P!|$,=!s1$!y/$!s2$O2Q!|sL!sc&!|e$>!|eL?!{tJ!th&!|e,8:!{|1?!#Hb77jO2S8@!sz=!|p$!sr=!#HP-83!#HP$8AQ8AQ33Q8@!#H5%8A!#H5'8@!#H5/7lQ7mQ7jQ!#Bt-7sQ7t!#CR$N!#d%1!#@U084!tF+Q8@!#@U,8>!#@U6!u=2!#@Ul]!zh~!zhX!z$,B!z$'S8C!z'DD!#6898>!vZ;!#68'8!xq%>Q3S!%UY%8>!$A='!s=$!#Y&:8<!#4M%E!y{2Q3^Q!%Yj,8>Q8<!#6@/cfS8F!$A=%3Sg04eG!#6@,!%@g%4fh!#@8B!#68-G!#68%H!ti$:!ti&I!#68&G!#682H!#68+I!#68=G!#68,G!#68%JQ8E!#68+H!#68lQ2Xf^!zQ~!zQbKQ!%[m'8K!$B='!s=$O2S8L!#6NF!sk%!{>%M!{>'S8N!{A<O!#Xs2!$2h8!tk'f0Q!tW%Q8!$_f0!so4!#@v:!u\'2z!#Xs%!soD<!so=!#7+$!sg=!}d1C!sQ3!}d5C!t%$CQ3SQ!$|#$!s2$!%?w711Q4y!|,'!&<7&4xQ8!&<7%8Q!~8<!%>9%8R!u/1D!%%;18CQ8J!~80hIS8!&$W$SQ8Qg04ij!~8-S!~8&kK!#ARB!&O&,8T!~8&U!ti$H!ti&V!~8'T!~83U!~8,V!~8>T!~8-T!v0&WQ8R!~8,U!~8pQ2Xf_!~;~!~;`!}K,X!s1$!yq%X!#A`$!yq/!y_$!#Kk$Y!~ND!ss&!~@$Z!~@<[!|^J!th&f0Q!tI%Q8!$`/0!so5>!so=!}O%!sg=!}O1N!sQ3!}O16TQ8N!t%$NQ1H!%EO%8NQ1p!}O3X!}=,!%$H&8\!}=<W!{R&!#nS08O!%J;18NQ8W!}=0llS8^Q1HQ1pQ8\g04nM!}=-!#nQ&on!}=12I!tD$U!tD&!%on$cQ2H!|p22I!|p,_!|p=2H!|p,2H!uc$Q8!#mq+2I!|msQ2Xf`!|p~!|ph!{x,`Q2S!yB'`!vR$5Q1o!#5C%a!yP7!}-%b!}-A!s~%!|x8c!#Ji2@f_Q8aO2S8d!|99!tr&f0Q!tE%!sy2Q!sy5s!soC1X!soI!#lt,1`Q1r!%at$!#n9?!t4$!~8$!t+<g02N5!|C$[O2!wD$s!t#$g051O!t4'O6Q8dfXO6!wb$Z!vA$g02O9S8ef_Q4>g01[EQ16Q15O1S8fQ1=O2S8gg01[eS8hQ!s9$!xY&4Q4>Q8gQ!s=0<!s=93O4S8i!s@78!sW,!sF5!z9$!sw5!zX$!s=8|!s=6!{>$!td72w!sT9u!sT9s!s=9q!s=6!}%$!to8m!s=6!}g$!s=5!~-$!s=5!~M$!tX8a!s=9_!s=9[O4Q4DQ8gO1O3S8jO3S8kO3S8lO3S8mO3S8nO3S8oO3S8pO3S8qO3S8rO3S8sO3S8tO3S8uO3S8vO3S8wO3S8xO3S8yO3S8zO3S8{O3S8|O3S8}O3S8~Q8aQ3^O4O6Q8_f0O!#mh$4O7Q3WQ3<Q5<Q1PO1S90!zx$2RS91Q3;Q90Q1Q!#7]%1`!s5%O2O2!sp$1@Q8MQ2QO2g01YXS92f^Q8}!zM%!#8m$g00^IO2S93!s6$\g01VbS94Q1=Q3<!sp$6O6Q8V!tb04eQ2zQ33!|3$PGS95!&_5&!tD&B!#?-$92f]Q8|!{O%Q!t2'Q!t,&3O2O2S96!t0$!s\&S!s\/SQ2z!s\32z!tc,I!tc02!#YR&8@O3!s@,Q3wQ38Q37!vW$3XQ2;O1!t?&3!tu+[Q8{!}+%!tu48!t?,;!t?05AQ33!t#'4\S97Q2;!#ln%4=!%5Q4!&>5$!#tb+!%4vEQQ3c!t0$O!$@j&!#sz8!$?R%37O2f0!#Y}$i2?7!&5$%!s7$?O3!ul%7u!ul+ZQ8z!wc,!wP&7~!vu3!$#,%k!vu07\Q2wQ31!ut$5^!#~i&!t2&Y!$5W$92fXQ8y!#4^$!vx41!vx+!sY&Q!sY/QQ2w!xl4w!yJ%8!tx%c!tx06GQ2~Q2e!t`$6`S99Q!&zC%!t0&NQ2d!t0%WQ8x!#37$!t04e!t0%:!tf+N!uA+!s\%lQ2~!s\4~!uA+7U!v]4!$Bp$I!v]01@!$H_&Q92fUQ8w!#7M$!t$4|!t$,A!ue4wQ2mO2Q99!wE$7!u`'6{!t$+TQ8v!#6^$!t$4m!wE/6{!wE+!sY%!wE'!w2'4!#4D0VQ1hQ2u!w2$7aS9;!&m10O6Q6~fN!t&&k!~7+SQ8u!#9A$!t]4u!w?%<!t`+kQ6yO2Q8e!s\%6y!#5x&6v!v#4uQ1v!v#&!$n276Q6nfJ!t#&^Q6i!t#%RQ8tQ6i!t#'!sC%!tz'!sC$!tz+!tg&6f!u~4JQ2sO2Q9;!$zt+6Q6afP!sx&Q!vx+QQ8!&^y$s!ut4s!wS0!$~O$Q8e!sY&S!uq+Z!uq4q!zr$!uq$!',V&!{Z,6D!{Z+PQ8r!{Z,!{G,6D!tn+!sI%QQ2q!tn4q!tn+6M!{G3!%?`%?!{G35!yj,NQ8q!#<y$!t$4a!t$,7!vz1WQ1nQ5=O2Q91Q1mQ5=Q1X!#;3+!s5$!yK%=!v;$5}fG!uJ%5oQ5z!v_%MQ8pQ5z!v_'5w!t232iQ5cO2g01XV!%]-'!sl%]!%aA$92fLQ8o!#?_$!u64i!u6+5k!t&04vQ1VQ5!#Dy$RIS9>Q1UQ5aQ1^!u;-aQ1^O!#=H&5`fH!tJ&O!}y%8efKQ8nQ2l!u8+Y!#9|21]Q5BO2Q97Q1\!%{J$!#9wo5B!#9wJ5B!#9w+!s+$!#9l$5RfF!uM&8!vq%8efJQ8mQ2g!uM+K!v[7!xk$!vV%!xk$!xX';!sw'4p!vF+IQ8l!vF/!#4`04eQ2_Q1NO2Q95!&:k16Q4s!sw+bQ2J!sw%HQ8kQ2J!~|-4b!{8+!sC%QQ2_!y$4_!y$+4l!|:3!&YR$49!|:3!&Y,%Q92fFQ8j!#E_$!t$4[!t$,1!#465!uT%!#46$!uU0!''R$JO2fC!s4+SO2fDO6Q3n!sp1BQ!&yJ-3GQ2oO3S9?!s:-H!#R/$9@!s:-IQ3@O3S9AQ3NO2S9BO2S9CO2!#fD&KQ1=!sR%f0Q2K!#Oc+!&\r$KO2Q3EQ92fD!#K@53@O4Q8~O3S9D!#J5$!v94K!v9+3BQ9?Q9C!tH'o!tH0o!tH3oO2Q3G!tH%9D!#Ki$!t+4o!t+0@Q9B!#\a/!t+'3>!t+23>O2Q3H!t+,QQ3>!t+33>!t+0AQ3N!t+'@!t+0@!t+3@O2Q3I!t+,SQ3@!t+4@!t+/3LQ3M!t+'!wZ1V!t+3!wZ$JQ8e!t+&U!{p&g02UTQ3Mg02UoS9Eg02W2S9FfEQ3{O!&xJ%Q9EQ9F!&~[$3Q2W!sC%!$:[%g02X@!&~w%g02YLS9G!sT&?!u<'!s7'!#S\%!s7,:!s7$<!s7,!''j%!s7,4!#IA&!s7'2!sH30!#Ei&!s7&!'-$$2~!s7,!$}p%!s7,!$~4%!s7,!#A['!s7'!#>l'!s7'r!#>'&!s7'!%r9%!s7,n!z-'!s7'k!#C3&!s7'!'2O%!s7,f!#9~&!s7'b!#=l&!s7'`!#<X&!s7'\!#4W&!s7%f!%So$[g02ZS!s8$!wL$[[S9HQ2QQ9FQ4^O3S9IO7Q!s'-HQ2d!sC'!s6&g!s62J!s62l!ss,J!s9&M!sI/!t'0S!sS,K!s>+!s0$J!s'1I!s';KO7O4!s$,Q3OeO4O4i2@4HrempB212@i2A3Hh!$$<$Ai2B3Hh1!s3$Bi2C3Hl!s@%Ci2D3Hl!s@%Di2E4Hs2!sh%Ei2F3Hpr!s3$Fi2G3Hq!s[%Gi2H4HprA!s4$Hi2I3Hq!$B}$Ii2J3Ht!s3%Ji2K3Hq!#;p$Ki2L2R6!}2$Li2M2R5!s2$Mi2N3R17!s3$Ni2O3R1!sL%Oi2P3R1!sM%Pi2Q3R14!s3$Qi2R3R10!s3$Ri2S3R1!&`'$Si2T4regs!s4$To").
Qed.

    (**         ->        : the first conditional subtract of sum1 (a real branch) *)
    Lemma adlc_C : forall regs (S1v : Z),
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 S1v -> getr regs 12 = Z_to_bv 64 NEGB ->
      65520 <= S1v < two32 ->
      exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_combine + 0x98)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_combine + 0xb4)) : word) m rom)
        /\ getr r 13 = Z_to_bv 64 (if 65520 <? S1v then S1v - 65521 else S1v)
        /\ getr r 10 = Z_to_bv 64 65520 /\ getr r 12 = Z_to_bv 64 NEGB
        /\ getr r 11 = getr regs 11 /\ getr r 1 = getr regs 1
        /\ keeps_cs regs r.
    Proof.
      intros regs S1v R10 R13 R12 HS1.
      destruct (Z.ltb_spec 65520 S1v).
      - eexists. split; [|split].
        + stepb_tk F_adler32_combine_x98 D_adler32_combine_x98 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_lt; lia).
          stepz F_adler32_combine_xb0 D_adler32_combine_xb0.
          apply mst_refl.
        + gres. unfold NEGB. apply zv_add_wrap. reflexivity.
        + post.
      - eexists. split; [|split].
        + stepb_ft F_adler32_combine_x98 D_adler32_combine_x98 ltac:(rwR; rewrite zc_ltu by lia; apply Z.ltb_ge; lia).
          stepz F_adler32_combine_x9c D_adler32_combine_x9c. stepz F_adler32_combine_xa0 D_adler32_combine_xa0.
          apply mst_refl.
        + gres. f_equal. lia.
        + post.
    Qed.

    (**         -> ret: the remaining conditional subtracts (branch-free) and the recombination *)
    Lemma adlc_D : forall regs (C1 S2v : Z),
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 65520 -> getr regs 13 = Z_to_bv 64 C1 -> getr regs 11 = Z_to_bv 64 S2v ->
      getr regs 12 = Z_to_bv 64 NEGB ->
      0 <= C1 < two32 -> 0 <= S2v < two32 ->
      exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_combine + 0xb4)) : word) m rom) (mkst r retw m rom)
        /\ getr r 10 = Z_to_bv 64
             (Z.lor ((let c2 := if 131041 <? S2v then S2v - 131042 else S2v in
                      if 65520 <? c2 then c2 - 65521 else c2) * 2 ^ 16)
                    (if 65520 <? C1 then C1 - 65521 else C1))
        /\ keeps_cs regs r.
    Proof.
      intros regs C1 S2v R1 R10 R13 R11 R12 HC1 HS2.
      remember (if 65520 <? C1 then C1 - 65521 else C1) as F1 eqn:HF1d.
      remember (if 131041 <? S2v then S2v - 131042 else S2v) as C2 eqn:HC2d.
      cbv zeta.
      remember (if 65520 <? C2 then C2 - 65521 else C2) as F2 eqn:HF2d.
      assert (HC2 : 0 <= C2 < two32) by (rewrite HC2d; destruct (Z.ltb_spec 131041 S2v); lia).
      eexists. split; [|split].
      - stepi F_adler32_combine_xb4 D_adler32_combine_xb4; znorm. zval (if 65520 <? C1 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_adler32_combine_xb8 D_adler32_combine_xb8. stepz F_adler32_combine_xbc D_adler32_combine_xbc. stepz F_adler32_combine_xc0 D_adler32_combine_xc0.
        stepz F_adler32_combine_xc4 D_adler32_combine_xc4. zval F1 ltac:(rewrite HF1d; apply csel_lemma; reflexivity).
        stepz F_adler32_combine_xc8 D_adler32_combine_xc8. stepz F_adler32_combine_xcc D_adler32_combine_xcc. stepz F_adler32_combine_xd0 D_adler32_combine_xd0.
        stepi F_adler32_combine_xd4 D_adler32_combine_xd4; znorm. zval (if 131041 <? S2v then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_adler32_combine_xd8 D_adler32_combine_xd8. stepz F_adler32_combine_xdc D_adler32_combine_xdc. stepz F_adler32_combine_xe0 D_adler32_combine_xe0.
        stepz F_adler32_combine_xe4 D_adler32_combine_xe4. zval C2 ltac:(rewrite HC2d; apply csel_lemma; reflexivity).
        stepi F_adler32_combine_xe8 D_adler32_combine_xe8; znorm. zval (if 65520 <? C2 then 1 else 0) ltac:(apply zv_sltu; lia).
        stepz F_adler32_combine_xec D_adler32_combine_xec. stepz F_adler32_combine_xf0 D_adler32_combine_xf0. stepz F_adler32_combine_xf4 D_adler32_combine_xf4. stepz F_adler32_combine_xf8 D_adler32_combine_xf8.
        stepz F_adler32_combine_xfc D_adler32_combine_xfc.
        zval (F2 * 2 ^ 16) ltac:(rewrite (csel_lemma _ _ _ (65521 * 2 ^ 16)) by reflexivity;
                                 rewrite HF2d; destruct (65520 <? C2); f_equal; lia).
        stepz F_adler32_combine_x100 D_adler32_combine_x100.
        stepret F_adler32_combine_x104 D_adler32_combine_x104 retw ltac:(rwR; reflexivity).
        apply mst_refl.
      - gres. reflexivity.
      - solve_cs.
    Qed.

    (** the whole function *)
    Theorem adlc_run : forall regs,
      getr regs 1 = retw ->
      getr regs 10 = Z_to_bv 64 av1 -> getr regs 11 = Z_to_bv 64 av2 -> getr regs 12 = Z_to_bv 64 n ->
      exists r, msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_combine) : word) m rom) (mkst r retw m rom)
        /\ getr r 10 = Z_to_bv 64 (adler32_combine_model av1 av2 n)
        /\ keeps_cs regs r.
    Proof.
      intros regs R1 R10 R11 R12.
      pose proof (lo1_range av1) as Hl1. pose proof (lo2_range av2) as Hl2.
      pose proof (hi1_range av1) as Hh1. pose proof (hi2_range av2) as Hh2.
      pose proof (rem_range n Hn) as Hrem. pose proof (s2m_range av1 n Hn) as Hs2m.
      destruct (adlc_A regs av1 av2 n R10 R11 R12 Ha1 Ha2 Hn) as (r1 & M1 & A12 & A10 & A14 & A15 & A16 & A17 & A5 & A6 & A1 & K1).
      destruct (adlc_B r1 A12 A10 A14 A15 A16 A17 A5 A6) as (r2 & M2 & B10 & B13 & B11 & B12 & B1 & K2).
      destruct (adlc_C r2 (S1 av1 av2) B10 B13 B12 ltac:(unfold S1; lia)) as (r3 & M3 & C13 & C10 & C12 & C11 & C1 & K3).
      rewrite B11 in C11.
      assert (HC1 : 0 <= (if 65520 <? S1 av1 av2 then S1 av1 av2 - 65521 else S1 av1 av2) < two32).
      { unfold S1. destruct (Z.ltb_spec 65520 (lo1 av1 + lo2 av2 + 65535 - 15)); lia. }
      rewrite A1, R1 in B1. rewrite B1 in C1.
      destruct (adlc_D r3 _ (S2 av1 av2 n) C1 C10 C13 C11 C12 HC1 ltac:(unfold S2; lia)) as (r4 & M4 & V4 & K4).
      exists r4. split; [|split].
      - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2|].
        eapply msteps_trans; [exact M3 | exact M4].
      - rewrite V4. rewrite <- (adlc_val_model av1 av2 n Ha1 Hn) by lia. reflexivity.
      - eapply keeps_cs_trans; [exact K1|]. eapply keeps_cs_trans; [exact K2|].
        eapply keeps_cs_trans; [exact K3 | exact K4].
    Qed.
  End ARGS.
End ADLC.

Theorem u0_adler32_combine : U0_adler32_combine_stmt.
Proof.
  intros regs m rom retw a1 a2 len2 R1 Hret R10 R11 R12 Ha1 Ha2 Hn Himg.
  exact (adlc_run m rom retw Hret Himg a1 a2 len2 Ha1 Ha2 Hn regs R1 R10 R11 R12).
Qed.
End FXG.
