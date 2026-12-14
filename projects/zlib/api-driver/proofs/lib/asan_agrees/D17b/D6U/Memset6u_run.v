                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Memset6u_run () := KReplay.lz_vm "#$4oC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C56Stdlib6ZArith6BinInt1Z2le!uB>Z02I!sD+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!u-D!vC-!tL-4True01C!se@4BvWfC9!tqT2E1:SymEx2Expr2zw!sjY6MemRel6mapped!wE<6eq_dec!wI@1!wI26Specif7sumbool00I!sd?0C!va73not!xH:x!sw/!s@$9Datatypes6option!sH4!s{&and00I!y,U6CatSim6msteps00C:!siT4D17b3D6U6Segs6u8s6u_segs!zd`mkst!t[f7s6u_rom!yaY7MemFill6fill!yb>3add!t0a5ms_bb!sja<same_outsideK!y_C2!z%<4!{B%!t[Y9!}x%Tac6reg_inC;!x3]<Memset6u_run3FXG8ms6_clobK!u3A!#7d,5Lists7ListDef6Forall02I!#3bX!uT%8sidecond!vD[!sn+c_denot!w2c3mkEC!v1;3app!vN=list!vN/!sF81!x{dNoVals!smc2F!zUd3F0'K!xki1!zDB1K!#@f?5Instr;branch_!sx&!#;}b4expr!x>>3nat!sEC!tTk1!w-j6!#?3ded!#<{78eq_ind_r!#8%;4land!#@~@;bv_unsigned!#?5?3!zzc9symex_ret!#56B1!#4F_9scs!#4Gh=!t^%_of_revK!#@J;1!#@e7!#EE$!~Qd7pins_ok!#;8<prod00I!{]i0K!t6A1!#J1=t!#?J<pow!sC<>pow_pos_nonneg!sN<:pow!sJ&I4!sJ&9micromega:ZM!s1';!s_%!u{$!#El=!#8l$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!#8@$!t|D5!sJF4K!uHL!tA77EnvRing5PE!#6f$!stC3Op203!spE!#>F=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#3@72eq01!srA=!sr0C!zH<4find!veI5!veE7!#:Odvv!#5Lb8vb_goalsI!#>'?!#6\c8f!t6&!sodrg!u#&!#:Z^6region!uNe;!#<[$!z=%!t`_3cfg01!uK`5aview!#;PeNoReads!uF`9sym_state!uLb6sentry!#<gZ!t]5!#NL`3run!yKd!uH$!t]%!#NO;6length!#\'=N00!#EJ@5bv_eq!ue`7regs_ok!sk`6s_reg!~Yd7changed!sndsr_pins!uJ`5sr_id!v5ainv!vyc4s_pc!sh`9mem!#I=^!v-+_log!#MV76!#MV$!t,Y!#G_-zw_u!#N`;tra!xAb6sr_g!#ML-!#?+/x!#MEZ!#aV'ctower!skcst!#Kk/!#O@8!#H;@3!sD@!#DWI!#EIE3!uba:!#e#$_nil!soa;!w@%_same!spa<!sp&grow!#4~c:!#d&$_sub!#EJ'!#NJ%:!s,%_dec;Z_le_gt_dec!#Oz<gt!#\5S!#KIF7!#Sx75Fals!#Syf!#CR%!#?O_!#CQ&!#\~j3!w'<7add_0_r!#3k_7flat_ok!#e_<sn!#9Masok!t/@fstK!#L~?!#U-/2!~mD5Psatz06!sOK2!tLN1!#~4:?!s<2>!{M$!sE+8store_ok!#x%<to_na!#YA=sub!{Gc>!#J<%!tZ'!un5;ZifyClasses;rew_iff_rev!}-3Peano2le!#Wb7!sk/5mkrel!ul=of!ul74Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!#=N8!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`Eapp!#4B`!#Kz%1!#z|U7CatExec6wbytes!{fK6BvBase=Z_to_le_!sc&!#>e9repeat!#;R`4rep!#AIa=!#<=%!#>#$!#BW8or!$-c:o!#dt4!s@,!#[9+!uq%4List2In!#?0a!#?y%join!#@khsub!#BNH6".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma mulhu_u32 : forall c, 0 <= c -> (c * 2 ^ 56) mod 2 ^ 64 * 4311810304 / 2 ^ 64 = (c mod 2 ^ 8) * 16843009.
Proof using .
  intros c Hc.
  replace (2 ^ 64) with (2 ^ 8 * 2 ^ 56) at 1 by reflexivity.
  rewrite Z.mul_mod_distr_r by lia.
  replace (c mod 2 ^ 8 * 2 ^ 56 * 4311810304) with ((c mod 2 ^ 8 * 16843009) * 2 ^ 64) by lia.
  apply Z.div_mul. lia.
Qed.

Lemma rep4m_r : forall r, 0 <= r < 256 -> Z_to_le_bytes 4 (r * 16843009) = repeat (Z_to_bv 8 r) 4.
Proof using .
  intros r Hr. apply bytes_eqb_eq.
  exact (allb_ok 256 (fun r => bytes_eqb (Z_to_le_bytes 4 (r * 16843009)) (repeat (Z_to_bv 8 r) 4))
           ltac:(vm_compute; reflexivity) r Hr).
Qed.

Lemma rep8m_r : forall r, 0 <= r < 256 ->
  Z_to_le_bytes 8 (Z.lor (r * 16843009 * 2 ^ 32) ((r * 16843009) mod 2 ^ 32)) = repeat (Z_to_bv 8 r) 8.
Proof using .
  intros r Hr. apply bytes_eqb_eq.
  exact (allb_ok 256 (fun r => bytes_eqb (Z_to_le_bytes 8 (Z.lor (r * 16843009 * 2 ^ 32) ((r * 16843009) mod 2 ^ 32))) (repeat (Z_to_bv 8 r) 8))
           ltac:(vm_compute; reflexivity) r Hr).
Qed.

Lemma rep4m : forall c, Z_to_le_bytes 4 (c mod 2 ^ 8 * 16843009) = repeat (ms_bb c) 4.
Proof using . intros c. unfold ms_bb. apply rep4m_r. apply Z.mod_pos_bound. lia. Qed.

Lemma rep8m : forall c,
  Z_to_le_bytes 8 (Z.lor (c mod 2 ^ 8 * 16843009 * 2 ^ 32) ((c mod 2 ^ 8 * 16843009) mod 2 ^ 32)) = repeat (ms_bb c) 8.
Proof using . intros c. unfold ms_bb. apply rep8m_r. apply Z.mod_pos_bound. lia. Qed.

Lemma lor_lt_pow2 : forall a b k, 0 <= a < 2 ^ k -> 0 <= b < 2 ^ k -> 0 <= Z.lor a b < 2 ^ k.
Proof using .
  intros a b k Ha Hb. split; [apply (proj2 (Z.lor_nonneg a b)); lia|].
  destruct (Z.eq_dec a 0) as [->|Ha0]; [rewrite Z.lor_0_l; lia|].
  destruct (Z.eq_dec b 0) as [->|Hb0]; [rewrite Z.lor_0_r; lia|].
  assert (Hp : 0 < Z.lor a b).
  { pose proof (proj2 (Z.lor_nonneg a b) ltac:(lia)) as H0. destruct (Z.eq_dec (Z.lor a b) 0) as [E|E]; [|lia].
    apply Z.lor_eq_0_l in E. lia. }
  apply (proj2 (Z.log2_lt_pow2 (Z.lor a b) k Hp)). rewrite Z.log2_lor by lia.
  apply Z.max_lub_lt; [apply (proj1 (Z.log2_lt_pow2 a k ltac:(lia))) | apply (proj1 (Z.log2_lt_pow2 b k ltac:(lia)))]; lia.
Qed.

(* [comment removed for export] *)
Definition ms6_clob : list reg := [11; 12; 13; 14; 15; 16]%bv.

Section Walk.
Variable mem : word -> option byte.
Variables (s c n : Z) (ra : word).
Hypothesis Hret : ret_ok ra.
Hypothesis Hs : 0 <= s < 2 ^ 64.
Hypothesis Hsn : s + n < 2 ^ 64.
Hypothesis Hn : 0 <= n.
Hypothesis Hc : 0 <= c < 2 ^ 64.
Hypothesis Hmap : mapped mem s n.

(* [comment removed for export] *)
Local Ltac post R HR Hms Hfr HF :=
  let A := fresh "A" in
  symex_reg HR (10%bv : reg) as A;
  rewrite ?mulhu_u32 in Hms by lia;
  rewrite ?rep1, ?rep4m in Hms;
  lazymatch type of Hms with
  | msteps _ _ (mkst _ _ ?T _) =>
      let L := reify_tower T in let b := tower_base T in
      exists R, (ctower b (ms_bb c) L); split; [exact Hms|]; clear Hms HR;
      assert (HF : Forall (cst_ok s (s + n)) L)
        by (repeat first [apply Forall_nil | apply Forall_cons]; unfold cst_ok; cbn [fst snd]; lia);
      split; [ clear Hfr A
             | split; [apply ctower_same; exact HF
             | split; [intros x Hx; apply ctower_grows; exact Hx
             | split; [ exact A
             | intros r Hr; apply Hfr; eapply reg_in_sub; [|exact Hr]; reflexivity ]]]]
  end.

Local Ltac mrun dirs :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs _ _ _] =>
  symex s6u_segs (CFG [] [] [EVar 1%nat] [(addr! (AddrU.f_memset + 0xd8))] []) 70%nat dirs NoReads
    [(10, EVar 32); (11, EVar 33); (12, EVar 34)]
    [(32%nat, 2 ^ 64); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64)] NoRegions
    [s; c; n] NoVals F0 F0' (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) R HR Hfr Hms;
  [ .. | match goal with H1 : getr regs 1 = ra |- _ => rewrite H1 in Hms end;
         let HF := fresh "HF" in post R HR Hms Hfr HF ]
  end.

Lemma ms_small : forall regs, n <= 8 ->
  getr regs 1 = ra -> getr regs 10 = zw s -> getr regs 11 = zw c -> getr regs 12 = zw n ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ filled m' s (s + n) (ms_bb c)
    /\ same_outside mem m' s (s + n)
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ getr R 10 = zw s
    /\ (forall r : reg, reg_in r ms6_clob = false -> getr R r = getr regs r).
Proof using Hc Hmap Hn Hret Hs Hsn.
  ltac2:(KReplay.run1z (kr_t_Memset6u_run ()) [] "#0Cap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1!s4%9O1S1:O1S1;O2S1<g003LS1=p,1ng003hS1>Q18O1S1?O2g004FS1@Q1;g004`S1Af1g005aS1BQ15Q1>!t6$g006DS1Cg006`S1D!sA-O2dO3O2p,2raO3Q!sr$Q1Af2Q!sh,2Q14!tm%EQ1CQ!sf&E!sa$S1F!tV$7CS1Gp,1sO1!sm/3!sm-1!sm+H!sm-H!tP&Q!se$c!se14!tT12!sk$!vW&IO1S1JO1S1K!su-K!su0nO1O3p,4Hmapg008Gp,3memp,1s!sD$3g009K!v{&9kS1L!uC$:IS1MQ1@g00:iS1Np,1nQ1LO3S1Og00;GS1PQ1OO1S1QO2Q1MQ1OQ1Qg00;`S1RQ1<!s%$R!w^%<:Q!xs&!xU$S1SO1S1TpB1000S1UQ1Ug00<\S1Vg00=7S1Wg00>:S1Xg00?FS1Yp,2fxf:!v+$:!v+-!s%51!s211Q1J!yr%!yx'Z!s5/!s;'[Q1CO3S1\!v>%g00@GS1]O5Q!tJ'1!y8$f0Q1]O5S1^O3Q!t}$ARS1_f0p,1sg00BWS1`!v|+2S1ag00C4S1b!xJ&4S1c!s_%D8S1d!t=%!se%Q1aO4S1eQ1V!xl$P!xu$T!sI'!{+$ECS1fQ!v_%gO3O1S1h!sP+f2f1O1Q!s?%!v|%i201xpB1120S1i!t$$!yq'1!yq'E!ur&j!yK'!{%$S1k!w|$5O1S1l!xz%EeS1mg00FES1nf0g00GLS1o!yI$HbS1pO3S1q!{c-f1O2S1rQ1Af<f1O2O3!te'11r!te$1O2!s$'i222m'pB012!s4$31R!s3$3O2f0Q!z7$IBS!w,$IcS1tg00JkS1uQ1X!w|+L1S1vf9g00M5Q1Ng00MRS1wQ!{%$sQ!s0'c!s0+ng00N2S1xQ1NO1O3O3O3S1yg00NRS1zO3S1{g00OYS1|g00P\S1}O4S1~O3S20g00Q`S21g00RhS22g00SHS23g00T:S24g00UBS25Q!s%~!s%&g00UaS26!{6$27O1S28O1S29O1S2:O1S2;O1S2<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2BO1S2CO1S2DO1S2EO1S2FO1S2GO1S2HO1S2IO1S2JO1S2KO1S2LO1S2MO1S2NO1S2OO1S2PO1S2QO1S2RO1S2SO1S2TO1S2UO1S2VO1S2WO1S2Xg00V@S2YQ1L!|%$2Z!w^$tg00WHQ24!uP$!uH&[O1S2\Q1xQ1t!z^$2]f0!z%$Ng00XPS2^Q1~Q2XO2Q!s1&!s~&2O3eQ!y=-!sB$ZO4eQ1sQ1tQ20Q!t#,g00YTS2_Q1;!~O$!{0$!{6%Gg00Z2S2`g00ZPS2aQ1:f0O2S2bg00[:S2c!#:v,2dO2O1Q1GQ2bO1O3i241b!{6$4S2eg00[X!t/$p,4HretO2S2fQ1Af9Q!#:X/!}R%2gO2f7O6!tY+Q2`!u\'[O2S2hQ!t>-hO1!ui7\O4eg00\bS2i!un%O2O6O6g00]CS2j!sT0!wN$Q2ZQ2]O3O4S2keQ2kg00^JS2lQ1t!t,1vf:Q1{Q1|Q!|,$2mO3!si'\!sr,!x'+O3S2nf0O4Q!tE/2mQ2nO4S2oeQ2og00_XS2p!#3U+;Q1jO2S2q!#4U,!#5%/;!vZ'H!vU&rO2S2s!#<H,S2t!sX9K!sX&uO2S2v!#<',S2wg00`3S2xO2S2yO2f8Q2pQ2tQ2yf7!s1$wQ2xf6Q1CO4O4O4!t0,!ty$!wo$vf;!v?0z!{E$!{w${O2!u@1!u$$Q2^Q!sL&!|@$|!sL4v!sL-X!sD&2x!#6J$S2}eQ2}eg00`OS2~Q2zf;Q1wg00aWS30!|D%b7S31O2S32g00c?S33Q1NQ31Q1EQ2{O4Q1wQ32Q!s=,HQ2|!s=6KQ2XO4Q1xQ32!#6C'34O3S35eQ35Q2p!u-$=Q1L!x#$2S36g00c_S37!#<$%d;!#=m&!|N%38!s6$9O1S39O2S3:O2S3;O2S3<!ss$!sv,cO2S3=Q!sq$cQ!sO%>O2S3?!sO2nO2S3@!sO%n!sO&AO2S3B!vW$S3CO2S3DQ2pQ36Q3;g00dXQ38Q!tP%EQ37Q1LQ38O2!sz%!s?$!s<':O2!#:|$!#@g%3F!sK'8O2S3GQ2xg00e@!sw%f1O3pB0000i252Ha!~y$5S3HQ!sP$!sa'!s{/!sF$IQ1Ci266__sat0pB2126i27!s6%1!s6$7S3JQ2xp-0Q1NQ1!tD$dS3KO1g00fPS3LQ!s3&g0S3MQ1Nf!xt$Ng00gNS3OQ1N!sE%lS3Pg00hPS3Q!s;'i;S3Rg00iZS3SQ3Sg00j:S3Tg00jZS3UQ!sQ&Q3RQ!sG$Q!sB$k>S3V!sB;bS3W!zQ%lMS3X!u,$LO2S3Yg00m0S3Zg00mWS3[!sA$3O2S3\O4g00n:S3]O7S3^g00nZS3_!t27f3O6S3`O7S3aQ1fQ3SO1Q3^O8g00o>!sX,TO2S3bg00o`f0f2g010RS3cQ1mQ22O2S3d!}3$mg010lf0f2O2Q22O3dg011!u,&f1O3O4S3ei284__ff!wZ$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xw$;i2<4__p!s4%<S3f!x<'!{4&f0O2S3g!x#%h!s:&!s3$i!yF-;!s+$<S3jf0Q3;!#Eo$2HsO3S3ki2=7__arith!tP$=i2>;liafast_de!tt%>S3lQ!ye1!yS$Q!y[&Q3NQ!yG&Q3P!wB7Q!y%9Q3`Q!y#9Q!xz$Q3\g0!{2$mg012^!s9$!w%$!|]%nQ1:O3S3oO4Q!xp%pO7S3q!xM,pO8Q3bQ3e!wG%!w;%!w2%!w&%!vz'r!vz+f1Q37f0!~y&sO2S3tQ37f1!s8&u!vz7vf0Q36!vz0w!vo%!v`%O4S3xQ2pQ3?Q3C!s/$=Q3>!vt%Q3fQ!wd%>p,1cp,2HcO3!se/!sN'rQ!t8%=!sN:O4S3y!t+$BQ2!t>%@Q3Ap,2Hn!sj&!x,Y!wkAQ3Z!w^&1?O2S3z!wV+{!wQNS3|!si$=f0!sn&}Q!w41S3~f0p,1nf=O2!un1!#<g0!|/&g013AS40Q1vf<!#<i-41Q2UO2S42!#7a$42!xK$O2!sd/Q40Q41Q2VO2S43!sO&3!sO>WO2S44!sO&4!sO'!#<}'45eQ45eg014ES46Q41Q1wQ30g015NS47Q1NO2S48Q33Q!s4$Q2UQ3:!#<Z$!s=0V!s=9W!s=&xQ48O1S49!#<t%4:O2S4;eQ4;Q1CQ2xeQ2xeS4<g015mS4=Q1vf=!v>0>Q49O2S4?eQ4?Q1Cg0176S4@!#Cu/>!sY0A!yn$0g018?S4BQ1mO2S4CO1S4DO4S4EeQ4Eg019ES4Fp,2fxQ1Xg01:QQ49!sb%Q31Q31!#FB$wQ31Q2[!s?$1!#A+$w!y5$>!#U33!s/+!#U,5Q!#O<'Q1xg01;TO1O5S4G!#MrR!s%aWO1S4H!tm5!s$WS4I!v&$mQ22!uU$mO1O3S4Jg01<YS4KQ34Q4:Q4Df?Q1yQ1z!wk%Q1[!#Y2&[!#[s&:Q1[!#]Y$4L!xG']g01=aS4M!wE$!wN%4Q26!w\0!s=+7O1S4N!s7-!z9$O!s7-9O1S4P!s7-:O1S4Q!s7-;O1S4R!s7-<O1S4S!s7-=O1S4T!s7->O1S4U!s7'{!s/'|!s/'X!sR-B!u0,4Q2C!s40D!s40E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s40N!s40O!s40P!s40Q!s40R!s40S!s40TO1!|Q,!s$AS4VO3S4W!sLCX!|X%>jS4YO1Q4HQ!#472U!#`+?!s%~!s%^9!}/E!s$wS4Z!#8/7!s=8W!s=96!s=9!#Y-$!sB97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=%!#@L&!s$cS4[Q1xQ4B!#5_%0Q4BQ4BO2O1S4\!sA2!s%&1Q1NO2Q47O2!#?v%S4]O9S4^Q2nQ3c!#@u$@0S4_Q3L!#]f$2S4`!u<$!s9+Q!sU$O4S4aO2Q1@Q4`g01A9S4bQ1XQ4GQ4IQ22Q4JQ4Kg01B:S4cQ1[!#=U$g01CFQ1NQ1yO2S4dQ4DO5!#^|'8Q4aO3dQ3dg01CfS4eQ16f0O1Q16!#lo$!#[i$6f2O1f1f0!#sW%NQ2af3!#Qj$a!#kb$O3S4f!#H4$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!#l1%S4gQ4f!sB&4O1!t$$!sB&g01DDf2!tJ%f0n20010!s#$12!s-%0i2?2b2pB012?i2@2b!#RH$@i2A1n!s1$AQ!uO44gpB112?!s+$@!s+$Af0Q1:Q1\Q1GQ1[O1S4hQ3c!v[$[!wA%!uL$!sK%!uN$Q1:Q4hO2O3dO4i2B1HpB212BS4if4f3!u-&LQ!#tv+Vg01DhS4jQ1vf@!#Fx/kg01EmS4lQ4^O1S4m!w5%VQ1l!#V%$Q!#p8$1G1S4ng01H9Q34g01IAO2S4oQ4m!#Jq$pO3S4!#cs,!wL$S4qQ1AfB!s2%r!v~'!#pH$!tf%JDS4s!#Hi+4kQ4^O4Q1WQ1X!#tk'@Q!#Ci,!#u',0!#ay%!u=$KHS4t!u=&uO2O1g01LJS4vQ4k!#po&1MQS4w!sK&xO3!su$O3!#LT$!#qd&!vX/Q!vS%A!vS0yQ!vF0!um+!ud%C!ud%z!ud4Q!u_0y!u_7AQ!#wi&!u_:yQ!uR%Q4vQ4y!sr'!u@9Q!#zh/U!s%$V!t?2C!t?1S4{Q!#xj%Q1c!s+$!#wv$!#vz$k!y,$!#ux'rQ1AfE!ue%|!ue1!#um+!#ug&!#ub-!vx-C!vx0}!vx=4|O3S4~!vr@}!vr/4{!v]5}!v]/}!v];!tl,D!tl/50Q4mf1!tl5!v#%F!v#$51!xfA50!xf7D!wM252!#}O+!u2&50!u2-50!u29!xaGG!t:33!xaSI!u`%4O3S55!xdL!vp%F!vp06Q4mf3!vp6Af6!t3%7Q54!vpA1vfG!s{08!w$/53!uo+4!vh'8!vh/8!vh;!t`47!t`%9Q1AfJ!#~M-!tf<H!tf0:!xh7H!~P:5!t{':!t{/:!t{7!xcGK!xc3;!xcSM!ut%<!~FO!v^19!sh%=Q1Af!#fk$5>!vaDK!va0?!xI0;!uU+8!vL'?!vL/?!vL9!t24L!t20@!wm7L!wm:9!tG'@!tG/@!tG5!wkGO!wk3A!wkSQ!zU5!}JA!v#1N!v#0B!w30A!tu+<!#xc+O!sW0C!uz/C!uz7!ue0P!ue3D!sA+=!t1$!#A+$AfPQ2g!u9$1!sU-O3S5Ef0!uC$0!ts'!sh3!ts$P!ts0FQ2[!ts+F!sw'xQ4Y!#_P$!tx7Q!tx3G!sA+>!tx0Q!tx$S5HO2O1S5I!t~0!w\%ef0O1Q5Eg01NTS5JQ1;Q5I!x1$!tB0R!tB3K!sA+?f0!t#20124f0Q5Hg01O0S5LQ5HO1O6!v6'!t~/5H!sc0Q!tQ%1AfR!u3$!tX5S!tX3M!sA+@!tX:!$8{$P!tO,!u3-!$+e%!s\-g01P6S5N!tV&@Q1FQ1leS5OO2S5P!x8,S!x80Qg01PTS5RQ4XQ5O!y8%!$&:'f<Q5OO1Q3c!s}$!$&P&2S5S!$,_'!t&$!$&i&g01QXS5T!}]DV!v-3U!}]SX!}]MfAQ5T!tX;U!tX3V!sA+B!$=F-!tk<!#7A&BQ!$;E25W!u-1AfDf1O2Q1AfW!#7b$X!u71S5YO2S5Z!u=1g01R2S5[!tt'!$>F%!#Qj%1NQ47O2S5\O1S5]O3S5^Q2p!u\2T!u\3_!sA+A!$4S$5^!u]/_Q5^!$?7%Q!$?_,5`!sD$!$?Z%!sJ,O4S5a!sA$;Q!$?4,Q!u'55]f1O4!$?G/!ur$0S5b!vm0A!$1`$5c!vp0d!vp04zQ1AfV!xx=f1Q2iQ5\g01S7S5e!t}'2S5fO2S5gg01T<S5hQ5\Q5fQ5]O3Q2pQ!u^%!uI%5bQ5ZO2S5iO2!#vC,!#vF3g01T]S5jQ1NQ!$&0$2O2S5kf1g01U;S5l!#nH$4S5m!#vo`!$%8$!$/M%2S5ng01UYS5oQ3Y!#vy&5p!#vy+!t2WYQ3ZQ5n!su+!#|C,!#x[A5og01V@S5r!s7'nO3S5s!sq&O8!#xWBi2C4__x!{d%C!w3'@Q1Nf1!$J`$5t!$$|%!w$$u!sC&2Q1`f2f3O2S5v!x~-!y+'!#}D$C!#y9$p,1sfNp,2HnO4!#|Z/!ss$!y?'!#8%$!s5&N!{~,f0!{}-i2D1z!t|$Dg01Vc!{~+b!$NL+af0O6!#Vc$!yw$aQ5ig01WlS5w!|22!}-'5]f0O6!sT$bQ5Z!|j%g01Y6S5x!|f7f0O5i2E2Hx!t[$E!#=n%2pQ5WQ5Yf1!|K%f<!zQ$ZAS5yf!#ux$lO1S5zQ1oQ3df0O5O2i2F2Hr!sh$F!s+$1!#|N$O4i2G2HF!uA$G!s8'H1A!s7$Hi2I3Hms!s3$I!s+%i2J4__rc!s4$J!sr$Ii2K4Hinv!s4$K!u0$2n211100001012!s/$0!#@$$Bi2L3Hf!t[%L!sSEM2H!$Il$M!sRC!#8m%!sL&0!sL-!#];$i2N1!ze%Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!uy%Ri2S4Hsc!$6c$Si2T3Hs!v$%Ti2U2H!yM%U!#]x$Qg01[LS5{!$9R$8O!$Ru$=!s5+S5|g01\3S5}!s:-~!sN%5|Q5~!#GIF=!#HV2!#<gP?!#GFQ5|!$GK%!$Ct-41O3S60Q21Q1pQ23Q2X!$H;'4S61Q!$Cw%1Q22g01\OS62!sJ'>!$Wh,63O1S64O4S65Q2]O3S66f3!#9w&NQ2^Q41Q2XO2S67!s4'!$IK+O1!$Fb041Q61!$IM+60Q!s}$!$/b~3ZQ3!#6e&!#7YAg01]AS68!t6X!#8l-O6S69!#7wK3m!$1T%63O2S6:!#7oKQ!$1E&!{1$5tg01]eS6;!yQ%S6<Q37f2!s}$!#7S4!$1`%2f5O!$4z17Q!x9+64O2O2!x255!x20!$NY+Q!$NT,2eQ!$ME$<Q2gO2f:!$M2441!$M2$6=!$M2,6=O!$M2341!$M2$Q!$M,$6!$M,%O6!$Kc/4!{='61Q66O3O4S6>eQ6>Q!$L}44>O!$Lm365!sf,!$Q{+6?O3O3S6@!$L{34>Q6@O4S6AeQ6AQ!$Lv->!#B<$6B!$Lv:>Q2rO2S6C!$Lh-6D!sJ3uO2S6E!$LZ-6F!$G/$6GO2f;Q2pQ6DQ6Gf:!s1$FQ2xf9!$LU5!tX$!w:$AQ!$L=4!tU$!sD'!$L53!tO$!sD'!$L536HeQ6HeQ2~Q4Af>Q34O3S6IeQ6IQ2pQ3<Q3DQ!$<L-!$;IB3|Q!$9?'@O2S6J!z^/O!$9B8Q!$9=$?!#N<-6K!$9=$6L!$8C$6L!$8l96K!$9=$6M!sO&M!sO>WO2S6N!sO&N!$9=36OeQ6OeQ46Q6KQ4:O2S6PeQ6PQ4<Q4=Q4k!$7b$6QeQ6QQ2pg01^BS6R!#k>/33Q4B!$FD$_JS6SQ2{Q1L!$j/'3S6TQ1pO4S6UO4S6!tt$!si:Q6Sg01`PQ2{!#7O%WQ2c!$W`%LO3S6X!sq&YO4S6Z!sq@TQ22O4S6[O4S6\!sQ@X!sQ&]O4S6^!zs&_O2S6`O2Q2_!#C}-VQ3g!w+$`!s9%!$lf&S6a!$C]$6bO2S6cpB012!$Oc&6bQ!$Fwd!#HFI!#H;'!$A~%!to,dO3S6eQ3ZQ!$Ff+6f!$FVH!u,&3!#H=$`f1!t#/g!up&h!#H13<Q!$F<0S6iO4!vZ+LO2S6jg01aXS6k!#4'%6!{,,1!#6y$y!~e$S6l!sX&mO!$S7$`Q6l!tU,!{E&S6neg01b9S6oQ4yQ6TO2eQ1mp-0g01c>S6p!xe'UO3g01c[S6q!y//g01d_S6r!sM-S6sO4Q!sw&sO2n!#z`&20101eQ6VeQ2pQ6ZQ6`!yF%Q1a!yE&!uA+1a!{3'O2S6tO2S6u!#;[%!v\$vO2S6w!yN,!sD$Q1!ym'x!yV1!$;o$Kg01e<S6yg01ehS6zQ1Ng01fQS6{Q1NQ28O2S6|Q!s?$Q!s:&!$d5%2!s6'6O2S6}O3S6~!v0$g:S70O2!zb'O3!zd+!#QeD!#?y95pO6S71!#Q?B!#Pj-!$OeP^Q!$TZ94O6O7S72!#@rI!#RK$!|Q$5s!|Q&!w|,73O3S74!|K'75O8O8O8S76!|RFC!|X01NQ6<Q5uQ1VQ5uf4!{:&!y@%`f3f4O2S77!tK,!#AP3!#R'1!|~%!$TH&!#R4$:p,2Hn!$PW$6!}>078!#Wg>Q!#W>a5sQ3m!#3l,7!#E9I5s!#4L07:!#4LG!#Up&37Q1`f0f!wq$;!|F%7<!#4`&f2O2S7=Q!$^D1!#Ub3p,3HsnO3S7>!vQ1?O4!}~&1LO2S7@Q6kQ1aO1S7A!#4e76WO2S7B!yW/C!#4j'7B!sm$!#4e&7De!#3g&X!#4`'Q!#4[+YO3Q!#4V0Q!#4Q+YO3S7E!#4Q'7E!#4Q5Z!#4Q$\Q6_!#:q36c!u4-!#7~'7FQ1!$]6%gfS7G!#oC,G!$y8$1hfS7Hg01iFS7I!$m|+LO2O1S7JO4Q22!#xP$!#5-$S7KQ!$f=$36Q6bO2S7LQ1VQ!t9'Q!t41!#8a$!#4`'!st%S7MO2S7N!#NI_!#3M<pO7S7O!zn,!sP<6fO7!#LfGVQ3gQ3s!#C&$3iQ6h!z?1!$}G$!}\%!$W3/S7PQ2pQ7FQ7M!$Sv$!}_5!#b%$!uf,!#54D6d!#Pr&!u1:Q7Ff!#WM$=i2V7!$`S%!s7$VS7Qg01icS7!#B'+!y_$!$DS&3lQ6i!t{%g01k2g01k]S7S!sG+!#9u+1=!yH,!z3,Tg01l7S7U!$=]%7Sg01l\S7VQ1=g01m<!sq+!sd'!$7H%!sj,W!sI47WO<!v[a6d!v[JT!v['!#b+%VS7XQ1;!|p%!vJ%b!#Hb$2b!#AA&7V!v6+1S7YO2S7Z!~u%[f=f1g01m^S7\!sj/aQ1:!#5@$]O2S7^Q37Q7]Q7ZO2S7_!z'%!s<+6a!st%`g01nES7aQ7^Q7_!sG,!#Bq&N!#xR+!vm&1S7!}^$cO2g01nnS7dQ7^O1Q7U!#6u,!s^,!s4$!x#$dQ37!#_8$O1i2W1y!sH$W!sN%S7e!t}$]!x+&!u<%fQ7ZQ7cg01oLS7g!sp&!s%0`!ts0!s19`!th'cQ1Ng0202!s7%g020U!#8[$0O2O4O2i2X1m!s]$X!s+$AS7h!}D%1s!se%p,1sO2Q7YQ7bg0219!zV&!u[&VQ7V!tU:47!uR'Vf0O1!#5Z%0!zZ8S7iOBO<O6f0O4S7jQ7`Q3EQ3FQ3HQ3I!uv-wQ3KQ6y!#CY&!#Cb17O2Q6}O3S7kO3Q!#CM:jQ1NQ5kf1!#n]%3O2O4S7l!#65Z!#]oD!#mV+7m!#>BAnQ3mQ6e!#\J&7S7n!#DDB!#^GW!#pJ$1!#3;'o!#^W1!#pDe7o!#`]3!v`9!v3I!#OA'7oO3S7p!vA+!#E[$q!#AcHi2Y4__x!$#D$Y!yp-VQ1=!#At$!$nd$1`f0!#6T-r!#3J$s!#ps%3Q1LO3Q!#`S'7!#qA&4O2S7u!sv&3f!$i>$f4!#FU$5!#V{$!#FD-S7v!#FM9Y!#Bt$!#5C%5O2S7wp,1sf3f>!#qg$6S7x!#:I&Z7!$zU$!#a[$Zi2[!s7&!#7-$[i2\3Hx!#7C$\!}D&!#p$%O8O4O4Q6jQ!#Q>06n!#@+=Q6mO1Q!#@t/e!#C&3TO4!#CS4[O3S7y!#CV<!sF$z!#CV+z!#CV5\!#CV$^Q2x!#Q%26w!#CU%!#Y3,2S7{!u<:tO1S7|Q7HQ7IQ1L!#K9,1S7}!#CJ5~!#CJ%6uQ6xO2S80!vD$!t-77|!#CD281O2S82!#R+7!#5-,!#4}$9O2S83Q6~!#4{3S84!#KtM!#Q1f!#L3-!sH:2!~FD5Q7:!}f%!}j$85!#PG\37Q5v!#LS$8!#KD+f3O2S87!|;$88Q!#W#/`f4!s>%9!#KY,8!sg$;Q1=Q89!#KT%!#Px7!#P~M3Hs!#Q+%7!}S%!s+$>Q2pQ7{Q81!#FKf73Q3Z!#7V+!#Bn<{!#Bn&!s+$VS8<Q!#F;,Q6t!#=#'!#Rsc!#RFKr!u8$4Q6dO3S8=!#RT08>!#RTO!#R@&Q1`Q7!~R+O2!#^Y1!x05Q!#R?18?Q!#F$,!v7$!#F#-Q6tQ7YO2S8@O2O2S8Af=f1Q!#El&!sE$]O2S8B!#E&%8@O2S8C!#Ea$!s<+!so%!tj+!sq%DQ7aQ8BQ8C!sO37bO2S8EO2Q7dQ8B!#EN?!#E%'7fQ8@Q8EQ!#Dq^7hQ6tQ6t!#CK%6t!#D4&Q!#C2/8FQ8D!#C2G83Q!#Bt>!#B]x!z%&pQ73O3S8G!#Bk/!#?[L8G!zj$!#Bs+8H!{Q+!#?_J!#?W7!#4G%0f!xv$I!#4G-J!#?q-Q8J!yK3KQ!#>w<Q!#>U&!s+$Z!s+$[!s+$!#>887@Q!#Zc&7D!#:l;1GQ7CO1Q!#;\/!#>24X!#>26]O3S8L!#>2<!sF$M!#>2'8M!#>25^e!#sX'O4Q!%%{-4yQ1wQ4CQ6U!s/'Y!s/'[!s/']Q4D!$iD'8NO4S8OeQ8OQ!%%}+!$gs%!$~T$1pQ4JO3S8PQ!$~J'8NfB!$~J2!$aE,Q!$~'E!$}{'!$}s'!$}k'!$}c'!$}['!$}S'!$}K'!$}CF6W!s/'4Q!$y~C8!tC$4Yg021^S8RQ!#s},!#W\'!%E@%4YQ8R!#u9%!sB1!$Kz&O3S8SQ4HQ4!w>%BQ6T!s/'X!s87!$mN$!s_%TO3O3Q4\Q8TQ4]O9S8UQ6@Q3cQ!$m&3!s@$O4S8VO!$m&%Q!$l}1!w}%!$lx,Q4dQ8N!$lk/8V!$lk$Q!$h}<Q4jQ4}Q4lQ8UO1S8W!$hc7Q4nQ4oQ8WO!$hO'8XQ!$aXC8U!$U33C!$h,B}Q4t!tZ&YO!$au3w!sA&ZO!$gvH50Q!uI08X!$#2%4qQ!$auE!u7-!$a],!tz'50Q!tr,!$a]'!tj:!$6pFF!$HL18[!$6sRHf1O2S8\O!$gHU56!vJ=8\O3S8]!vM@6!vM/8[!vM56!vM/6!vM;!t\'8Q8W!$g$,8XQ!$d/0!tN48!wu0!$bj+!$fT'8!tN/8!tN9!wmGJ!wm3^!wmP5>O3S8_!wgL!$fK$I!$,$-8`Q8W!$fK,!wq+57Q!$`wEJ!sr0a!w~0^!u]+!$fB&8a!vV-8a!vV;!tW29Q!$cF2!ww4?!ww0!$b@+!$ef'?!ww/?!tG7!wuGN!wu3b!|dSP!|d%c!$efP!v&,=Q1AfO!sk%d!v3BB!wT0b!u<+!$eM'B!v3/B!v39!sz2C!w/0!$b<+!$e$'C!sz/C!sz5!w,?5K!vmST!$dh`Q!z|0e!uR0!$^:+!$dh,R!sW0f!{4/f!ub7!sq%M!$G/-!$bV,S!$dP'g022dS8gQ8g!tl'GQ6j!s?$3f!#?$&!%[|%8hO3Q7|Q8hO3S8i!t;&S8j!$e-2!tF3^Q5Q!$dv-Q!u%'S!u%4!$ZK+!$dY0T!u%+S8kQ!tK+!wG%!$dS$8j!$Qx$Q6jQ1N!sw'!$]z+?!sw0U!$eR$8l!sz%mQ!u{1!sx%!ug0n!tB+012D!%t4%!#_u-!u858k!s}2!#y#%!t#1o!uz'!$e2$8m!y~$!st%U!st+@f0Q!sQ+!tR$4f0Q8lQ5LQ8l!tP/!ui/8lQ!t-31AfV!us&p!t8,!sY'W!#3q2q!sA+A!tP7!$ao$T!tL,!u$-!$ET$!tN-!$f2&AQ5OO2S8r!{H,W!{H-Q5RQ8Q!$e{5=Q5OO1S8sQ!$em,!sl$!wL&3S8tQ5JQ3L!%xE$8uQ8hQ8u!u[2Y!u[3v!sA+C!u'&!w}6f0!w|$f0O3S8w!uK&i2]1l!v'$]f1g024cQ1S!$WS+!#b;&3S8xg025BS8y!$E;%6!tc2X!tc3z!sA+B!tc=Q8x!yb&xO3S8{!w2+!$hhD[!t?3|!#5]R]!$hhMC!$hh=Z!tX3}!sA+D!&#0/8~O!$hkBD!$hk390!u1051Q1Af\!u15S91O2S9!u72!$fX51wQ5\Q!%l@$47!#`0,O4S93!sE2p!$#d,O4S94Q5]O3S95O3S96O3S97Q!$i;'!zG597!#5x'VQ1_Q9!sw%!$h{09!#dw$!$h{&!sJ+O4S99!sA$!$h{B96!$h{:9:!v}0C!v}5;!$hx0|Q1Af[!$hx=0Q1s!$hT%93Q95!#k12!#jX~!#jX~!s@:8>!#z6]!$<{'!sSA!#ey$!$hH+7!#vt&O8O8S9<!#l4\86Q!#km$8!#eN&1`Q8:!#vv,9!$9i$!sD%f4Q8!s3$=Q9=Q89!|Z,!xw&!s+5!#kx?R!#kxA!ta&LQ6r!}D&93O3S9>!t_'Q1`Q9>Q7VQ6p!sH-!u0%?!u0-!|A$!s^%=Q9?Q1a!u2'S9@eQ!$p`'!t/&Ae!{+-4Q5]!#kab!{-g!$7}F!s@:6f!zd^3\!#m2&9B!$3lAe!zg<!zbGS9C!z\01V!#sp$f!%he-87!xi+f3!zg/D!zg/3f3!xZ&DQ77!zf@!z`+S9E!$pb,R!$ET,5!zTC4O3S9F!zT0F!zT14!zT'G!zT4F!tx&G!zT0H!zT0!t/$IeQ5gO6O6Q!$x7'96!$x7$!#8r$!#8]$9:Q9!si$JO2g026ES9K!#8`1!s~+6!#:_-f0g027QS9LQ1@Q5\Q93!tH&Mg027kS9N!s?'4!s?&OQ6;O2S9Pg028ES9QQ!s9$Q3c!sM%O2O!|_$Rg028_S9S!sd'6O3eO9!#;:,7Z!#;:,Q!u$>!#=$,f1Q9Q!tz-!t9$TQ!tu03O3!tr&U!td'3O2O3S9VQ!t]&3!t]1Q6tQ8@!t\-g0296S9W!ty-!sI1f1f0!$KX~5n!$j}N!#3t/!#zc?4Q3Z!$4[,8!#xHO1=f1!$r;%!$zU&!$0`/9X!{q&5v!#xe-`f!#xj,O2!}C;!}@/fU!$zy0!yN0!wp3:@S9Y!sC,p!#B-1!wo0!$HH<9B!$m%Hf0!u9$!$G-'O1!tw/S9Z!y,L!xn@sQ3ZQ8=!$#TA!wk8Q7;!#}5&;!#u6,9[!wL2!w@6O2S9\!uF1]O9i2^2F!u]%^i2_2F!$$o$_i2`1!$|=$`Q2pQ99Q9JQ!$~S;96!$~S&9:Q9!%8x$hQ!$~N496!$~N$!uL$!$~H,90Q91f2!$~H%>f1Q!$~C$w!s8$!&P6-IO1O!&>:%9^!sG4!%v3'3O1O1S9_!sT-`Q5zO3O3!%#6-!tP$!%#0%S9a!#ue&!un$G!s2-!$~s$H!s2-!s+/!$~}%!s+$K!$}tGL!sLH!$~hc!tl$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!sp$]!%?g$~Q!$~&%1>!w6$S9bO!$~2-9bO2S9cQ!$~,%!s5%d!sI%9cQ9d!#dUF@!$~,]!%[v2O!#Q~9O2f0Q9c!$~#56KO3S9eQ!$}i-1pQ!$}d$64O4S9f!s@,22Q!$}~-9_O1S9gO1S9hO4S9i!$}y$9jO3S9kf6!$}~/6K!$mU$9l!s4'!$}~<6K!$}~$S9m!u&&9eQ9fQ9j!$~%}g02;IS9n!#:/L6!#NAC3^!#:QH6:!#Eh/!#E2FQ1NQ5}!$}T&!#E0%=Q63f3!#D@<!$um%5f8!%5q7=!wa&64O2Q9l!$}Q26KQ9f!w]$o!w]-i!%&`~!%&`%XQ1N!|n&p!wcV!t0C!%%x&9gO2S9q!#>wK!#;u&!ti$Q!%%g&9gO!%%g>8!%%g4!{z+9hO2S9r!w?7i!%%j+9e!%%jB?!%%j$=!%%j46K!%%j$9s!%%j,9sO!%%j36K!%%j/9eO2O6S9t!%%o56KQ!%%/'9kO3O4S9ueQ9u!%%o6kO3S9vQ!%%r19i!s/'fQ6?O3S9w!#H0$x!%%m4kQ9xO4S9yeQ9yQ2pQ5dQ!#[4-A!%%R$9z!%%R-9{!sJ3uO2S9|!%%R-9}!$y]$9~O2f>Q2pQ9{Q9~f=!s1$}Q2xf<!%%R55cQ1GQ6l!%%+0!tM$Q!$v%%!%%J3!tG$!sD'!%%J3:0eQ:0!%%J$yfA!%%J$:1eS:2Q:1Q!%%McCO!&;fF!%%J%B!#q}-:3!%%J$:!&:g%:4!#Qz,!s_/:3!%%J$:5!sO&5!sO>WO2S:6!sO&6!sO'!v,,7eQ:7eQ46Q:3!%%J$:8eS:9Q:8!%%M&}!%%M$::eS:;Q:!%-M$R!$,+/!%$`,!$33%63O3S:<!%$N$:=O4S:>Q!%#{1!s_2!$45%!#B8':?!%%<$:@!sl&AO4S:B!sl66[O4S:C!s@7]O4S:D!tHB2{!$]3'38O3S:E!%%X$:FO4S:G!sdE38!ug&H!s_&IO4S:J!ugE:?Q2dO3S:K!s_&LO4S:M!vHFd!#Hi'3S:N!sd&OO4S:P!|y%:QO2S:RO2S:SO2S:TO2S:!yw$V!%'lB63O2S:W!$N'$:X!#@z%!%'d&:X!%'d'!#JR%!#exO!#QnB!#>e-S:Y!#QqN!#fof!$E3D3\Q6:O3S:Z!$L60:[!#e8&!#N,M5}!#Rr%S:\Q9XQ87Q37Q77!wB&]!#]N%4!wZ&^!$LJ0!#]2=!#Rm,:f=!#de,O6S:_!#4R1!$[O31!$x$,50!%,g$:`!$YO$:aO2S:b!#TZ%:`!ti&!&[C%:dO2eQ6oQ50Q:<!$x%5:=!$x%150!$DE+:=O3S:e!$DE$50Q:e!$DE4:>eQ2pQ:BQ:V!%,T>:?O2S:fO2S:gQ6v!{+/:gQ!%,74!{+P!zW~!zW/!%'N^!uv%hO3S:i!zb+j!#lr%:k!$L3M!#lt,!zd+88!w3,89!t;$!zW7S:l!zZ5!#lH6!zc,2HsO7S:m!zb/S:nQ7?!$L#0!zb26WO2S:o!um&pO2S:q!zb'o!%#b+S:r!z_-@!z_7A!z_?AO3S:s!z_,!%555:B!z_%CQ:U!#6g,!$~J$7LQ7NQ!${0-7QQ!$yT@!$WL$7[f@f1Q!$p:L83!$pC,}O3S:t!$b54:u!$T?M!$nXD!#at@oQ!#Oj77qO8S:v!$S\X7sQ5}f3!#b6-4!#b60!y?%f5O2S:!$gP%!$aO$Q37f5!$a]$6O!#l]3S:x!s/'y!{%:!$kv&!$kl+f!#DG$O7S:z!z~-!$T?D!#7$4VQ!#6b-!#nu+:{!#Cu,!$kq::a!$kq2S:|e!{<4TO4S:}!{h'!$ki150Q!$k[&!s1%!{O2S:~eQ:C!{R%DQ:T!#73+!$jQ$80Q!$ioJ:O2S;0!$io7;1!#7=X85!#58a:]!w$$uf6O2S;2!#9U0`f5!s>%3!#dQ,;4O2S;5Q1=Q;3!$h&AS;6!#5oR!#{;+8S;!$h89!$fl<!#;4i76!#9/d8;!v-78!v-;Q!#8Z0Q!$f7'8Af@f1Q!$bqL;0Q!#5[6;9!#5[M!$a@,!#4bZ8KQ!#3Z<Q!#3@Q!#;X-!z`-:o!zW/:O2Q:r!#3:%!$`y9;:!$`y2S;;!#3:4XO4S;<!#3:&!$`q150Q!$`c&!s1%!#3:2;=eQ:D!#3:$GQ:SQ!&z<,Q6a!#zw$!#KM%38O2S;>!|W&S;?!sP'!#Nj+2S;@!uD96aO1S;A!$w52;BO2S;C!#4DA;0!$i16S;D!#DP~!#DPX!$3re!#E1E!#xA'S;E!#M:I3nO3S;F!#M:/!$3K,;G!#7Ed!#7;0f!'DE,S;HO2S;I!#MU%5!yB&J!#7;CK!#43;!#6p4;@Q;B!$x&f!%;r$!#AO+!v5:Q;@!$x&1;L!#8<0a!#8<8!#g_T!&}?+;E!wnH!%X@'!&{U%Q6!#f%-!vj'<Q3k!vd/S;M!#VG\!#Ur~!#UrZ6e!${&$;N!#Ur0;O!{]'P!#UuO!#?s/!$sC&4!${1,!${;9!{8-Q!{85Q!#UW0!${M0a!${M2a!${M$;R!#7+$S!#KM$!${M'a!${M$;T!$zf%;RO2S;U!#9b$!s<+!so%!$u$0;VQ7aQ;TQ;U!sO37bO2S;W!${M$;T!${MK;RQ;W!${McaQ6a!${M&a!${M8;XQ;V!#?Z8!#MiO!#79V!$;;%!$ztN;N!#7$'S;Y!#@Oc!xi%7r!$zP/7r!#6~-!%H^$;[!#@xm!#@p-:{!#>i&Q:`!#8+%\!#M/,!#>U::{O1!%7a%!':C%!zN%1!#A,/]!#A,3:EO4S;^!#V'4F!#V'>FO3S;_!#AF';_!#AF4`eQ:G!#AF$JQ:R!#AF/;>O2Q:XO2S;!&82$=!#h8%2S;b!#CK9>O1S;c!#A,3dO2S;e!#A,2!#@_~!#@_~!#@_d;F!#7A'fQ:[!#@#-g!#@#p;JO2S;h!#?p'!x,%i!#?pCj!#?pNbQ;d!%XAgnQ3ZQ!&$8'!#?p<b!#?p2k!#?p/;>!#?puf!#?pX1`!#k%%!#?wGl!#?w~!#?w~!#?w8;F!#?w%m!#?w1n!{U'o!#?wf!#_d$!#?rCp!#?rP;>!#?r1;>!#?r%q!#7N$r!#?r0;>!#?r%s!#?r&qO2S;t!#8a%s!#?I+;>!#?r2uQ7aQ;sQ;t!sO3!#?r$v!#?r%s!#?rLqQ;v!#?rb;>Q;>!#?r%;>!#?r9wQ;u!#?r~!#?r=!#OG$!#?rPm!#?r,x!#?ri1`!$6n%S;y!#?|/;y!#?|-z!x[%{!#?|y;\O2Q:d!z-&!#=9:\!#?i'6!#i-$!#?d1!#f#4:HO4S;}!#?d4I!#?d>IO3S;~!#?d+~!#?d3<0eQ:J!#?d$MQ:Q!#?d%:!#~K%Q1aQ2dO2S<1!#Y{&<!#:x&!$$H$2S<3!#BG9fO1S<4!#?o2<5O2S<6!#?o31!#?o~!#?o~!#?o?:j!#7JF!%|$+!vo$7O3S<8!#Y-:<9!#Y-rQ;3!#v3$<:O2S<;!xj&;3!t^&<!#@9B<=!#@9M<3Q<5!#@9f:hQ3ZQ<7!#@9B<3!#@91<>!#@9/:!%#~'Q:n!$SCK!#=2f:i!#=2$<?!#=20<@!#=%O!%R/1:?O!%R&T<A!#<g/:f!#<g1:f!#<g$<B!~d%C!#<g0:f!#<g$<D!#<$%<BO2S<E!#5_$!s<+!so%!#<g0<FQ7aQ<DQ<E!sO37bO2S<G!#<g$<D!#<gK<BQ<G!#<gb:fQ:f!#<g%:f!#<g8<HQ<F!#<g8!#miO!%Q__:hO3S<IQ!%Q_X<I!%Q_1<J!#=$kQ8I!#3_%K!#=%/<K!xr3L!#<~s!$+&-!#4u$!&C@-!#:S;p!#=1'2d!$-R$!#=1/<N!#=14KO4S<O!#=14L!#=1>LO3S<P!#=1'<P!#=14QeQ:M!#=1$P!$Dh%!#7['<!%~N%6t!#=-'R!sD&!$=o,2S<S!u^9<1O1S<T!#=33UO2S<V!#=3~!#=3~!#=3Q!#U|E<8!#7:'W!sVA!$iP$!#=G7X!#=Gp<<O2S<YQ1=Q;4!#=1CZ!#=1NSQ<U!#=1f<7Q3ZQ73!#=1CS!#=12[!#=1/<1!$$Lr!zQ~!z/-<W!xj'\!$%cd1!$;l,2d!x\9S<]!xV<!$%s1!#@o~!#@o2<8!#@o%^!#@o1_!#@o^2d!#@oV`!#@o/<1!#@o1<1!#@o%!&1p$<b!#@o0<1!#@o%c!#@o&aO2S<!#OP%!s<+!so%!#:{1eQ7aQ<cQ<d!sO3!#@o$f!#@o%c!#@oLaQ<f!#@ob<1Q<!&7r&<1!#@o9gQ<e!#@o~!#@oF!#M#$h!#@oZh!#@o2i!#@oo!#?C$j!#@o0j!xr3k!#Voy<M!#>G$;:!#@l-!#>4:M!#@l+!%f-&d!#@q3l!#@q4NO4S<m!#@q4O!#@q>OO3S<n!#@q+n!#@q4oeQ:P!%kj-O!%kr650Q!%kW$:=!s/'AQ!%kr4!sA&F!s/'I!s/'L!s/'O!%l>,!%iD'<pO4S<qeQ<q!%lF=8PO3S<r!%lF+<pfE!%lF~!%lFq9h!%lFD<sQ!%kx'!$[h%!#<k%!%l<0!$\e%!sB8!$]b$!sB<!$6x&!sG08S!tQ,t!%lx/:<!s/'@Q1!%m29:E!s/'H!s/'K!s/'NQ!%mD,!t3,uO!%mL%<u!%mL$<vQ9x!%mL7!s@$O4S<wO!%mL9!y'%!%mL1<p!%mL/<w!%mLG56Q4lQ<vO1S<x!%mL><xO!%mL'<yQ!%glC<vO!%mL2F!%mL0S<!%OD+!%h+,4t!t]&{O!%h424w!sA&|O!%mOI8Q!uL0<y!$k7%4qQ54O3S<}!u=@8!u=/!%h[,!t}+8Q!tu-!%h[&!tm:!$~=FI!%Ol1<~!%QFRKf1O2S=0!$~IJS=1!%mU-8`!vP==0O3S=2!vP?8`!vP/<~!vP48`!vP-8`!vP;!t\'aQ<x!%mU,<yQ!%k90!tN4a!tN/!%i},!%mU&8a!tN/a!tN9!wpGM!wp2=!'U'P!%gh2!wg?4!%mU$5@Q<x!%mE,!wa+57!su$S=!%ph?1vfM!$qr-=!}Z0=!'Td4=6!vI-=6!vI;!tZ29Q8cO3S=7!|g@B!wm0!%j>+!%mK'B!|g/B!tJ7!%iD?G!|ESS!%iDNS=8!%m3$!um,=Q1AfR!sk%S=9!zb@e!#3\/!'JH+!%m3&8e!zb/e!us9!sz2f!sz0!%j_+!%m3&8f!sz/f!sz5!vm@V!%uqPX!vgM:!%m04T!zd0;!uO0!%fV+!%m0,U!sW0<!zt/<!u_7!sq%!%e{+!%m0,8pO2O1S==!%bG$!s%'iQ;A!%i$$;c!s-%<4!s-&T!%i8$=>!t,&S=?!#Lc+!t89!u'$V!u'0@!%m2%S=A!u-$!'Wv&<t!u-3!%h[,!%m50W!%m5+=BQ!t^+!wO%!%m5$=?!%m55!%e:,!%m50X!%j@$=C!sz%D!v11n!v1EE!tQ+!%mD>!uG0=B!t41o!t4EF!v>'!%lI$=D!zD$!t%%!%b%+@f0Q!sQ+!t_$4f0Q=CQ5LQ=CO1S=G!t`,!v0/=CQ!t131AfY!v:&H!t;-!%f/+A!t;7!%fC$W!t4,!tk-!%0~$!t6-NQ!%lD&!yE&Z!yE0IQ5RQ<s!%m54Q!%m-&!%lr$!%lj9\!#:Z2J!sA+!%lj-!s%'wQ;Af0!wJ$!s,$<4!s,%Tf0O3S=K!u_/]f1Q8xQ!%lP38|!t1+B!t16{!xV$x!xV&x!xV&x!xV&xO3S=L!v;+!%lED^!'@C``!#8[LS=M!%lE?]!tX2!%l+<!%ki7_!%ki5=NO2S=O!t^1S=P!%klD!#cb+O4S=Q!sE3!#z4+O4S=R!sE3!$;f+O4S=S!sE3!$Tw+O4S=TQ96O3S=UO3S=VO3S=WO3S=XO3S=YQ!%l['!z85=Y!#5F'VQ1_Q=Yp,!%l[3=Z!sD$!%l[&!sJ+O4S=[!sA$!%l[B=X!%l[:=\!wT$!%l@6^!y-7S=]!wO%!%lC-=QQ=W!#o:~!#o:~!#o:Q<W!s@<_!%e#]!#on'!#lfA^Q!%le<O8S=^!#ooh<Y!yn$=Q1`Q<<!$7F,=_Q3!%e%+5Q<<!#^]$=_Q;3!}[,!yI&!s+;!#j`1!%lp1fU!$p]5=`!#h<-!tl'!%eG,=QO3S=a!tj'Q1`Q=a!%eG/=Q!%eG%=b!u;-!|[$!s^%=Q=b!%eG-=c!%eG-!t/%d!%lu,=RQ=V!$6#~!$6#~!$6#U!{^:@!{^^!%-w'!{^B?!{^Be!{^j!%uJ,<!%uJ-=f!{^2!%uJ%=f!{^^Q!{;ERO3S=g!{;0g!{;1R!{;'h!{;4g!tr&h!{;0i!{;0!t/$j!{;/SQ=U!$W,~!$W,~!$W,Q;!%uZ;;n!{;^!$Wa'!sSA!$OX$!{;>k!{;i;h!yT,;!&\c,S=l!{;1;J!yG&l!{;~7Q=SO3S=m!{;0m!{;1S!{;'n!{;4!'Fk%=n!{;0o!{;0!t/$p!{;/TQ96!{;~!{;~!{;UE!s@<O!{;^!$yW'!{;BN!{;Bq!{;jI!{;-H!{;/r!{;2H!yG&r!{;~7Q=TO3S=s!{;0s!{;1T!{;'t!{;4s!tr&t!{;0u!{;0!t/$ve!&5bA!#?eZ9<!$5[j;5!w`-!$u`,S=w!w`2!'IZ%=w!w`FS=x!wcK9@eQ!&0};9CQ!&'Z/U!&'Z;9HeQ!&&>&S=y!%`J$!&&I0=X!&&I$!#N`$!#NK$=\Q=OO2S=zO2!&$B<=Xp!%D5,f0Q!&&?'=Q!&%~$={!&$C+=R!s:&|!s:-S!s:&}!s:-T!s:&~Q9NQ9MQ9PO2S>0O2S>1O2S>2O2S>3Q9LQ=|Q>2!s/$}Q>1!s/$~Q>0Q9R!#wm'>4!&%D&4!u`$!&%D%!#Q6%!&&{I=X!#S2,f1!u^0!{9$>5!u^0!s:%6!u^0!s:%7!u^0!s:%8!&'_,3!s:$!&'p/!s7$6;!|\$>9O2S>:O2S>;O2S><Q9LQ>6Q>;!s/$7Q>:Q9QQ>8Q>9!&+D%=T!&-&$!v+%=!v+&=T!v+1Q6aQ;R!v'0W!vC-!sD1f!&#TJ!#6c?!$yV$!#78,!}n?!t7$=Q7rQ7r!|n$!&$$:>>!xO0!uJ2!xO>!#Xz+f3!xO1SO3S>?!xO1!s:$@!xO1!s:$A!xO1S!x;03!s734!s7%!xL%O2S>BO2S>CO2S>D!x@$@Q>C!x@$AQ>B!x@'S!x@'S>E!x>'S!x>2;>Q;q!x>9;R!sD2!x>i!$ez$!$~A'!x>H;yQ;Z!x>AF!x>1q!x>K!#^Y+f5!x>1RO3S>G!x>1!s:$H!x>1R!wq/=T!s7293!s734!s7%!x;'O2S>IO2S>J!x/$HQ>I!x/'R!&8M%>K!x,'R!x,2:fQ<B!x,:q!sD2!&6d~!&6d+!%vvK!&6dJ:i!yF$!$km'!&6dU9bO2Q!&6N-!$]+$`!&6L$!$s40!#=+3!#<o'!#<7,Vf\!&6Q6!w@&!wX2!z;>!#f5+f7!&<y+=Q!#Yv$>L!z;1Q!z#0S!s73T!s7293!s734!s7%!z8,O2S>M!z+'QO2O3S>N!z&'Q!z&2<1Q<a!z&9<B!sD2!z&P!#X[?8Q3ZQ<?!#34G!xh2Q!&7[%dO2S>OQ!&7l':?O2S>P!xb2!$H{+!&7[1>Q!xL1a!#>JK!&BG+9!#A&0!~3$R!xL0!s:%S!xO0!s:%T!xR0!s:%UQ9NQ9TQ9UO2S>VO2S>WO2S>XO2S>YQ9LQ>SQ>X!s/$TQ>W!s/$UQ>VQ9V!#=|+Z!&CH+!#=|1!&CH1!xY/a!&CC^!xY?!$W[$<^!xYX9[Q1`Q>O!xCL[!xC0!ud2Y!s>,!x>'!ue+0Q9ZQ9]O!t]%^!s+$_!s2X`Q2pQ=[Q=z!&=~<=X!&=~&=\Q=O!#oe%!&=~4=X!&=~;=Nf2Q!&<Y~!&<Y~!&<Yq9d!&/A+!&:%'!&9p-!&:2'9hO4S>!,V0'!&:2311Q17O1O1S>]O1S>^O4S>_!&:7$>`O3S>aO3S>bQ!&9Q1>aQ!&5+->\Q>`!#B3HP!#WtW9nQ!&4yW!t<:!&9^I9qQ!&9^[!&5:&!&9^$9g!&9^E2!&9^;9r!&9V8>\!&5=/!x$$!wM`{!v7I!&8T->]O2!v?+!v;E3}!$U%$>]O!$\Q/Q!+3?0Q!&86->^O2!ut7_O4eQ!&6b&!&6d=>bO3O4S>ceQ>c!&6d%!&6S4>_!s/'\Q!&6N$O3S>d!&6P6>dO4S>eeQ>eQ!&3k$!&0l$!&0ZL1>!}/$S>fO3S>g!&/t$>!}d$iQ!&0bG!sd$j!&0]$>k!sg&lO4S>mQ1VQ!&0I$!&05$!&/U$!&-z$!&-G$:PQ!&/gC63Q!tl%n!&-H$>oO4S>p!tlE>jQ:?O3S>q!s_&rO4S>s!&/%$>tO2S>uO2S>vO2S>wO2S>!s?$yO2S>zO2S>{!&/3B>f!%y0&>|!$,8%!&/0&>|!&/0~!#47/S>}!#h0~!#h06!tl@!%`t'!}N%fO2S>~O!'Vb$!$gN'?0!#fW&!#@%M5}!#KF%S?1!%?R1f4!wT,!#etF!#KF,7!&/&2?!&<V2!%w$3!%v}-!xs,?3!%~}+>g!%~}5>h!$_<=>hO3S?4!$_<'?4!%~}4>ieQ2pQ>mQ>{!&-^>>jO2S?5O2S?6!&-^1?6!&-^b!z,~!z,/!&-^^!uv%7O3S?!$x5'?9!z0O!s+$!#h|,!z/+!$qm1>jO2!z0I!#hA$!$-007!&-X1?:!z8/S?;!&-X<:o!u\&<O2S?=Q!&-:->k!z;7l!z;?lO3S?>!z;,>!z;6m!&-:&>z!&-:~!&-:2!&,^~!&,^8!#Cj47qO8S??!$mjX!&,^&9bO2Q!&+i'?@!y::!&+i3;!&+i+?A!y7-!&+iR:|eQ:}eQ!&&{0>y!&&{G!#r}O!#3%,!&&JZ?1Q!&%=J7!&%=7?B!|Z/Q!&%=~!uh1!&%=Z?1Q!&$w=!~y1!&$wN!&$QZ!{U[8KQ!{B=Q!{$R!#5Q&;;eQ;<eQ!%~c0>xQ2pQ;?Q!%}M4!$'&O!x+-!%ysZ?1Q!%xp=!zK5!%xp$!%wL<!%uU^!uE/!%s[P?1Q!%rt7!#AI0!z9&!%rN%!%oVj!%n;,!z9[;[!z9n;]eQ;^eQ!%kN0>w!x+$aQ!%jQa!wj/g!z1]j!z1ObQ;dQ!%ee<!%cg^!uE/o!z1Tp!z1L!%`e$!%]mj!%\R,!z1\{!z1o|eQ;}eQ!%Ys0>vQ2pQ<2Q!%Xka!wj-!%V%Z?1Q!%U%=!z15!%U%$!%S]<!#<ai!&Q%Z?1Q!&PS<!#<a2!%Rg'!%RA%!%OIj!%Mm,!zC[<L!zCn<NeQ<OeQ!%K,0>u!x>$RQ!%I{a!zC/X!zC]Z!zCOSQ<UQ!%Dox!uE/\!uE]]!zCL!%@;&!%?m%!%<uj!%;A,!zC\k!zColeQ<meQ!%8W&2pQ>pQ>tQ!%RJ-:WO2Q>|!$A1'!#aa$2S?CQ!%;+7:WO1S?D!$do+!%R:$?EO2!#=bj!sH:!%R7~!%R7q:Z!#Y$'FQ?0!$Gj-!{DZ!&%28iO2S?G!#`L%5!#_,+O!$GJT!~Q5?CQ?E!&Avg:Q3ZQ>~!#|6AQ?C!%Qf0!#;70W!#3r8!&%%^?F!wVH!wP'!&%%063O2S?H!#oa0!vk&!&%+0!#D@g!{{~!{{/!#hdD:Z!%Q+$?I!#h\1J!#h\U!#hR3Q:^!%Q3:!{&>!#Fg8!|6%:W!%k32W!%QB$?KO2O2!%k01W!%Q?$?L!%PX%?KO2S?M!#5u$!s<+!sl%!%KK0?NQ7aQ?LQ?M!sO37bO2S?O!%Q?$?L!%Q?K?KQ?O!%k0cWQ:W!%k0&W!%Q?7Q?N!&$n~!&$n=!&wK$!%Q-O?I!#zA&7!#<]c!$RI&f0!~,&P!%Pw/?!$6Q/O2!#=2m1!&Ac-cO2Q?!%5A%!#<f;c!%Pl'>f!t|$O1!+=M;50Q>n!+=M5>o!#i6>oO3S?Q!#i6+Q!#i65p!#?,$s!%jQ+?6!|G$f!%S$,1=!#y/%2S?R!uE9?5O1S?S!#?,3TO!#ddk!#?,~!#?,e?9!$DUF!%ii5!#?&p!&#q$!#om$UO2S?!s?$<:!#?-mRQ?T!#?-f?7Q3ZQ:h!#?-CR!#?-=?5!#?-'?;!#=0/!%f,~!u5$!%f,%?W!#<#1X!#;yO!%f,1!x$%Y!#;{:!#;i+!%f00!#;i/?5!#;i1?5!#;i%Z!#;i4?5!#;i%[!#;i&ZO2S?\!#4m%[!#;@+?5!#;i2]Q7aQ?[Q?\!sO3!#;i$^!#;i%[!#;iLZQ?^!#;ib?5Q?5!#;i%?5!#;i9]!%f#~!%f#F!#|z$_Q!%f#X?_!%f#0!#<&kQ8I!zC&`!#<'0`!#<'~1VQ?=Q1=Q:p!#9o,!#9d;<!#<'':?!$#V$!#<'@q!#<'6r!#<'>rO3S?a!#<'+a!#<'5s!%ec6O!%eg;>h!s/'l!s/&!%egR!se&o!s/'r!%ey5O3O3S?bO4S?ceQ?c!%e}=<!u[$d!%e}+?b!%e}~!%e}v!s/%>^Q4V!v#7!v31eQ1!%el,>j!#90'!%eP363!sB1<t!sh%f!%eG/>g!s/'k!s/&!%eGS!se%n!s/'q!%eY6!tI%gO!%e]%?g!%e]$?hQ>d!%e]7!s@$O4S?iO!%e]9!xc%!%e]1?b!%e]/?i!%e]M?hO1S?j!%e]>?jO!%e]'?k!%e]D?h!%_t+!%eE:!tE%l!%eE6!sA%mO!%eEK!u40?kQ!%e7C!to-!%e78!tg-!%e7&!t_:Q!%cQ3!t\3!%cCC!vM/!%cC7!t\,!%cC'!t\4!tN'aQ?j!%cC,?k!%cCD!tN-!%cC8!tN-a!tN9Q!%af,?j!%af,?kQ!%aX@=!yE0!%aH8!tN,!%aH'!tN3!t<,!%a:B!ud/!%a:7!xj-B!t<7Q!%_o&?kQ!%_[C!z$/!%_[7!vz-e!t<8!%_[4!sz/!%_[7!sz-f!sz5Q!%^>3=;!sz0!%^-4=<!wJ/<!sz6!sa&!%\d-!%]f'=>Q?D!%Y7$?S!%Y7$?!+Hc&S?o!%]P>!%]01?fO!%]0>=BQ!t#+!w^%!%\q$?o!%\qB!%\W'=E!tz3!sv+!%\>T=F!uo5p!u6'!%\$C!sQ+!tI$!%\$%!%[x=!t%4!%[n<!t%4!%[nD!t+-!%[n0!%[^$?e!%[^R!%[F:=KQ?Df0!vR$!#6G$!tx,!%[/R=L!wG$x!wG&!-9Z,!%Zn$!%Y>,!%WqF!#Qh+O4S?q!sE3!#j7+O4S?rQ=XO3S?sO3S?tO3S?uQ!%W%=?u!{?+VQ1_Q?u!$gE2O4S?v!sD$!%W%&!sJ+O4S?!'H@$!%W%B?t!%W%:?xQ!%VS6?qQ?s!#[O~!#[O~!#[OU!s@:X!%=I]?!%VSH!#W4$!%=I;!#\Yh?!#ct'`Q?U!%8d,?y!%8d0?U!%8d$?y!%VPkO!%VP7?!&7{-!%=i6?qO3S?{!#cW'1`Q?{!%=i/?q!%=i%?|!%=i2!s^%=Q?|!%=i,!%=f-?qO3!%:B,!}m$!#|,~!#|,~!#|,Q?F!s@<J!%VJ^Z!{UII!{U~!{U+G!yK,;i!{U/}!%A;1i!y>&}!%Eu^!{2ErO3S?~!{20~!{21r!{2&@0!{24!s^$=Q@0!{2;r!{20!%g671!'Um7;O2S@1!'Um7@2!{cY=^!x3\5}!%/b%S@3Q7tQ7uQ37!,>D&S@4Q1VQ:wf7O2S@!%Fd'!'V,&6!s>%6!%&{$@7!w2/@7!xq-@8!xq/6Q!sQ%=Q@8Q@6!xqL!#5NG!%dz69S@9!yD0=ceQ!%c^D!wU\e!wU\!wK+@4Q!w62@6!#sc$@:!w,0!%`A-@;!w,2!%`A%@;!w,dQ!v`3ieQ!%_'D!{h2@1!'Q97@<!w-Zk!w-vf6!{u&=!w,0=!w,/>!w,2=!w,&>!w,uoeQ!%ZuD!v_\q!v_y!vI-?!vd0?!sA/@!vd2?!vd&@!vduueQ!%VFq!vd-!%VFZ?1Q!%U8=!#:~1!%U8&!%TD-!%TH0?t!%TH$!#L#$!#Kj$?x!%TH$@A!%TH>?t!$jC-!%TH-?qQ94!%>{-?r!%Su$@BQ9NQ={Q>3O2S@CO2Q9LQ@BQ@CQ>4O3O3!%SO+?t!%9K'!#M\%!%SOI?t!%SO9?q!%RW1?r!%R|$@DQ9NQ>5Q><O2S@E!te&DQ@EQ>=!te-=T!te1!%R07!t|,!%R05!%PI&!sK&!%PII?t!%PI9?q!%OT1?r!%P2$@F!uI$?Q>DO2S@G!uI&FQ@GQ>E!uI/S!uI2!%O;6!t|,!%O;5!%MT&!sK'q!uIK!#T<+!%MT-?qQ?r!uI2?rO3S@!%MQ-Q!sK2=R!s73S!s73T!s7293!s734!s7%!%Fa-O2S@IO2Q9QQ@HQ@!%Mt&?r!%Mt$!vc&?r!vc2:WQ?K!vc:q!sD2!%Rxh!$8+$!%LX'!#3`@!t7$=Q?PQ;zO2!#3M$!%Rx6!xG0!uG2!xG>!#Y|+!%K`-?qQ?q!xG3!s70=Q!s73R!s73S!s73T!s7293!s734!s7%!xD1O2!x8'qO2!x6,q!x62?5Q?Z!x69?K!sD2!%S%~!%S%+!/W?'!#PJ+!#O&?8Q3Z!$=^,!$/dN1=f1Q1!#<N%?YQ1`Q?H!%GJ1!#9|1!%,},fO3!ya=!#7pK!%YX,9!#5M0R!ya2=RO3S@JQ9NQ>GQ>JO2S@K!#5M%JQ@KQ>K!#5M-R!}h3!%X[5!t|,!%X[]!$9nD?W!}kH!wb2Q>PQ!%QL'>jO!%W,2!wZ+!%L+1!wO0!%VlI?t!%Vl-;!wO1Q!wO3QO3S@L!wO$LQ>MO2S@M!wO&LQ@MQ>N!wO/Q!wO2!%V$6!t|,!%V$5!%Si&!sK'a!uIK!%Si,=!#@K03!uI293O3S@N!uI$RQ>YO2S@O!uI&NQ@OQ>Z!#@K-3!#>d2!%Rp5!t|,!%Rp5!%Po&!sK&!%Po3!s>+!uD'!sd+!%Pol!%Q/??wQ@A!%Q/<?t!%Q/&?x!%Q/>?t!%Q/@!+h/7!+go'9`!s/&!+hA-!+gk,!+gh%O!+gj;O!%R4~!%R4~!%R4ci2a2g!s|%af0O1i2b1si2c1gn200112b01021112]1112ci2d2s!t-%d!s\$cf0O1!sR9!sL-U!sL7N1112!$9{$di2e2H!''\$ei2f3H1!wg%fi2g3H1!/Gs$gi2h3H1!t}%hi2i2H!s?%ii2j3Hn8!s3$ji2k4regs!s4$ko").
Qed.

(* [comment removed for export] *)
Lemma ms_loop : forall (C : Z), Z_to_le_bytes 8 C = repeat (ms_bb c) 8 -> 0 <= C < 2 ^ 64 ->
  forall (q : nat) (cur rem : Z) regs m,
  getr regs 1 = ra -> getr regs 11 = zw cur -> getr regs 14 = zw rem -> getr regs 13 = zw 31 -> getr regs 12 = zw C ->
  32 * Z.of_nat (S q) <= rem < 32 * Z.of_nat (S q) + 32 ->
  0 <= cur -> cur + 32 * Z.of_nat (S q) < 2 ^ 64 ->
  (forall x : word, cur <= bv_unsigned x < cur + 32 * Z.of_nat (S q) -> m x <> None) ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_memset + 0xd8)) : word) m s6u_rom) (mkst R ra m' s6u_rom)
    /\ filled m' cur (cur + 32 * Z.of_nat (S q)) (ms_bb c)
    /\ (forall x : word, ~ (cur <= bv_unsigned x < cur + 32 * Z.of_nat (S q)) -> m' x = m x)
    /\ (forall x, m x <> None -> m' x <> None)
    /\ getr R 10 = getr regs 10
    /\ (forall r : reg, reg_in r [11; 14]%bv = false -> getr R r = getr regs r).
Proof using Hret.
  intros C HC8 HC. induction q as [|q IH]; intros cur rem regs m H1 H11 H14 H13 H12 Hrem Hc0 Hc1 Hmq.
  - symex s6u_segs (CFG [] [] [EVar 1%nat] [] []) 12%nat [false] NoReads
      [(11, EVar 32); (14, EVar 33); (13, ELit 31); (12, EVar 34)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64)] NoRegions
      [cur; rem; C] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_memset + 0xd8)) : word) m s6u_rom) R HR Hfr Hms.
    all: try (change (Z.of_nat 1) with 1 in *; rewrite ?Z.mod_small by lia; lia).
    all: try (apply symex_store_ok; [lia|lia|lia|]; intros x Hx; apply Hmq; change (Z.of_nat 1) with 1; lia).
    rewrite H1 in Hms. rewrite !HC8 in Hms.
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ ?T _) =>
        let L := reify_tower T in
        change T with (ctower m (ms_bb c) L) in Hms;
        assert (HF : Forall (cst_ok cur (cur + 32)) L)
          by (repeat first [apply Forall_nil | apply Forall_cons]; unfold cst_ok; cbn [fst snd]; lia)
    end.
    eexists R, _. split; [exact Hms|]. change (Z.of_nat 1) with 1. replace (cur + 32 * 1) with (cur + 32) by lia.
    split; [fcoverT HF [iv cur 8; iv (cur + 8) 8; iv (cur + 16) 8; iv (cur + 24) 8]|].
    split; [intros x Hx; apply (ctower_same _ _ _ _ _ HF); exact Hx|].
    split; [intros x Hx; apply ctower_grows; exact Hx|].
    split; [apply Hfr; reflexivity|]. intros r Hr; apply Hfr; eapply reg_in_sub; [|exact Hr]; reflexivity.
  - symex s6u_segs (CFG [] [] [EVar 1%nat] [(addr! (AddrU.f_memset + 0xd8))] []) 12%nat [true] NoReads
      [(11, EVar 32); (14, EVar 33); (13, ELit 31); (12, EVar 34)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64)] NoRegions
      [cur; rem; C] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_memset + 0xd8)) : word) m s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try (rewrite ?Z.mod_small by lia; lia).
    all: try (apply symex_store_ok; [lia|lia|lia|]; intros x Hx; apply Hmq; lia).
    symex_reg HR1 (11%bv : reg) as A11. symex_reg HR1 (14%bv : reg) as A14.
    rewrite !HC8 in Hms1.
    lazymatch type of Hms1 with
    | msteps _ _ (mkst _ _ ?T _) =>
        let L := reify_tower T in
        change T with (ctower m (ms_bb c) L) in Hms1;
        assert (HF : Forall (cst_ok cur (cur + 32)) L)
          by (repeat first [apply Forall_nil | apply Forall_cons]; unfold cst_ok; cbn [fst snd]; lia)
    end.
    lazymatch type of Hms1 with
    | msteps _ _ (mkst _ _ ?m1 _) =>
    assert (F1 : filled m1 cur (cur + 32) (ms_bb c)) by (fcoverT HF [iv cur 8; iv (cur + 8) 8; iv (cur + 16) 8; iv (cur + 24) 8]);
    assert (S1 : same_outside m m1 cur (cur + 32)) by (apply ctower_same; exact HF);
    assert (G1 : forall x, m x <> None -> m1 x <> None) by (intros x Hx; apply ctower_grows; exact Hx);
    destruct (IH (cur + 32) (rem - 32) R1 m1 ltac:(rewrite (Hfr1 1%bv eq_refl); exact H1)
                 ltac:(rewrite A11; reflexivity)
                 ltac:(rewrite A14; f_equal; lia)
                 ltac:(rewrite (Hfr1 13%bv eq_refl); exact H13)
                 ltac:(rewrite (Hfr1 12%bv eq_refl); exact H12)
                 ltac:(lia) ltac:(lia) ltac:(lia)
                 ltac:(intros x Hx; apply G1; apply Hmq; lia))
      as (R2 & m2 & Hms2 & F2 & S2 & G2 & B10 & Hfr2)
    end.
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] |].
    split.
    { apply (filled_join m2 cur (cur + 32) (cur + 32) (cur + 32 * Z.of_nat (S (S q))) (ms_bb c));
        [| replace (cur + 32 * Z.of_nat (S (S q))) with (cur + 32 + 32 * Z.of_nat (S q)) by lia; exact F2 | lia].
      eapply filled_transport; [exact F1 | exact F2 |]. exact S2. }
    split.
    { intros x Hx. rewrite S2 by lia. apply S1. lia. }
    split; [intros x Hx; apply G2, G1, Hx|].
    split; [rewrite B10; apply Hfr1; reflexivity|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
Local Ltac linearize :=
  change (2 ^ 2) with 4 in *;
  let K := fresh "K" in let N1 := fresh "N1" in let B := fresh "B" in let N2 := fresh "N2" in
  let q1 := fresh "q1" in let q2 := fresh "q2" in
  let EK := fresh "EK" in let EN1 := fresh "EN1" in let EB := fresh "EB" in let EN2 := fresh "EN2" in
  destruct (memset_lin_facts s n) as (K & N1 & B & N2 & q1 & q2 & EK & EN1 & EB & EN2 & LK & LN1a & LN1b & LB & LN2a & LN2b);
  rewrite <- ?EK in *; rewrite <- ?EN1 in *; rewrite <- ?EB in *; rewrite <- ?EN2 in *;
  clear EK EN1 EB EN2.

Local Ltac bigside Hm :=
  rewrite ?Z.mod_small by lia;
  first [ lia
        | split; [lia|]; split; [lia|]; apply symex_store_ok; [lia | lia | lia | intros x Hx; apply Hm; lia]
        | apply symex_store_ok; [lia | lia | lia | intros x Hx; apply Hm; lia] ].

(* [comment removed for export] *)
Local Ltac tr HF F2 S2 a k :=
  let F := fresh "FT" in
  assert (F : filled _ a (a + Z.of_nat k) (ms_bb c))
    by (eapply filled_transport; [ eapply (ctower_filled _ _ _ _ _ _ _ HF); prove_In | exact F2 | exact S2 ]).

(*     (        ): ms_big, case group 1 of 4 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma ms_big_r30_1 : forall regs,
  (Z.land (n - (0 - s) mod 4) (-4) <= 8) -> 8 < n ->
  getr regs 1 = ra -> getr regs 10 = zw s -> getr regs 11 = zw c -> getr regs 12 = zw n ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ filled m' s (s + n) (ms_bb c)
    /\ same_outside mem m' s (s + n)
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ getr R 10 = zw s
    /\ (forall r : reg, reg_in r ms6_clob = false -> getr R r = getr regs r).
Proof using Hc Hmap Hn Hret Hs Hsn.
  intros regs R30P Hn8 H1 H10 H11 H12. pose proof Hmap as Hm. unfold mapped in Hm.
  destruct (Z_le_gt_dec (Z.land (n - (0 - s) mod 4) (-4)) 8) as [C1|C1].
  { symex s6u_segs (CFG [] [] [EVar 1%nat] [(addr! (AddrU.f_memset + 0xd8))] []) 70%nat [false; false; false; false; true] NoReads
      [(10, EVar 32); (11, EVar 33); (12, EVar 34)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64)] NoRegions
      [s; c; n] NoVals F0 F0' (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) R HR Hfr Hms.
    all: linearize. all: try bigside Hm.
    rewrite H1 in Hms. clear Hm.
    post R HR Hms Hfr HF.
    fcoverT HF [iv (s) 1; iv (s + 1) 1; iv (s + 2) 1; iv (s + 3) 1;
                iv (s + K) 4; iv (s + K + N1 + -4) 4;
                iv (s + n + -4) 1; iv (s + n + -3) 1; iv (s + n + -2) 1; iv (s + n + -1) 1]. }
  destruct (Z_le_gt_dec (Z.land (n - (0 - s) mod 4) (-4)) 24) as [C2|C2].
  { exfalso; clear - R30P C1 C2; lia. }
  destruct (Z_lt_le_dec (Z.land (n - (0 - s) mod 4) (-4) - Z.land (s + (0 - s) mod 4) 4 - 24) 32) as [C3|C3].
  { exfalso; clear - R30P C1 C2 C3; lia. }
  (* [comment removed for export] *)
  exfalso; clear - R30P C1 C2 C3; lia.
Qed.

(*     (        ): ms_big, case group 2 of 4 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma ms_big_r30_2 : forall regs,
  (8 < Z.land (n - (0 - s) mod 4) (-4) /\ Z.land (n - (0 - s) mod 4) (-4) <= 24) -> 8 < n ->
  getr regs 1 = ra -> getr regs 10 = zw s -> getr regs 11 = zw c -> getr regs 12 = zw n ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ filled m' s (s + n) (ms_bb c)
    /\ same_outside mem m' s (s + n)
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ getr R 10 = zw s
    /\ (forall r : reg, reg_in r ms6_clob = false -> getr R r = getr regs r).
Proof using Hc Hmap Hn Hret Hs Hsn.
  intros regs R30P Hn8 H1 H10 H11 H12. pose proof Hmap as Hm. unfold mapped in Hm.
  destruct (Z_le_gt_dec (Z.land (n - (0 - s) mod 4) (-4)) 8) as [C1|C1].
  { exfalso; clear - R30P C1; lia. }
  destruct (Z_le_gt_dec (Z.land (n - (0 - s) mod 4) (-4)) 24) as [C2|C2].
  { symex s6u_segs (CFG [] [] [EVar 1%nat] [(addr! (AddrU.f_memset + 0xd8))] []) 70%nat [false; false; false; false; false; true] NoReads
      [(10, EVar 32); (11, EVar 33); (12, EVar 34)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64)] NoRegions
      [s; c; n] NoVals F0 F0' (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) R HR Hfr Hms.
    all: linearize. all: try bigside Hm.
    rewrite H1 in Hms. clear Hm.
    post R HR Hms Hfr HF.
    fcoverT HF [iv s 1; iv (s + 1) 1; iv (s + 2) 1; iv (s + 3) 1;
                iv (s + K) 4; iv (s + K + 4) 4; iv (s + K + 8) 4;
                iv (s + K + N1 + -12) 4; iv (s + K + N1 + -8) 4; iv (s + K + N1 + -4) 4;
                iv (s + n + -4) 1; iv (s + n + -3) 1; iv (s + n + -2) 1; iv (s + n + -1) 1]. }
  destruct (Z_lt_le_dec (Z.land (n - (0 - s) mod 4) (-4) - Z.land (s + (0 - s) mod 4) 4 - 24) 32) as [C3|C3].
  { exfalso; clear - R30P C1 C2 C3; lia. }
  (* [comment removed for export] *)
  exfalso; clear - R30P C1 C2 C3; lia.
Qed.

(*     (        ): ms_big, case group 3 of 4 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma ms_big_r30_3 : forall regs,
  (24 < Z.land (n - (0 - s) mod 4) (-4) /\ Z.land (n - (0 - s) mod 4) (-4) - Z.land (s + (0 - s) mod 4) 4 - 24 < 32) -> 8 < n ->
  getr regs 1 = ra -> getr regs 10 = zw s -> getr regs 11 = zw c -> getr regs 12 = zw n ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ filled m' s (s + n) (ms_bb c)
    /\ same_outside mem m' s (s + n)
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ getr R 10 = zw s
    /\ (forall r : reg, reg_in r ms6_clob = false -> getr R r = getr regs r).
Proof using Hc Hmap Hn Hret Hs Hsn.
  intros regs R30P Hn8 H1 H10 H11 H12. pose proof Hmap as Hm. unfold mapped in Hm.
  destruct (Z_le_gt_dec (Z.land (n - (0 - s) mod 4) (-4)) 8) as [C1|C1].
  { exfalso; clear - R30P C1; lia. }
  destruct (Z_le_gt_dec (Z.land (n - (0 - s) mod 4) (-4)) 24) as [C2|C2].
  { exfalso; clear - R30P C1 C2; lia. }
  destruct (Z_lt_le_dec (Z.land (n - (0 - s) mod 4) (-4) - Z.land (s + (0 - s) mod 4) 4 - 24) 32) as [C3|C3].
  { (* [comment removed for export] *)
    symex s6u_segs (CFG [] [] [EVar 1%nat] [(addr! (AddrU.f_memset + 0xd8))] []) 70%nat [false; false; false; false; false; false; true] NoReads
      [(10, EVar 32); (11, EVar 33); (12, EVar 34)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64)] NoRegions
      [s; c; n] NoVals F0 F0' (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) R HR Hfr Hms.
    all: linearize. all: try bigside Hm.
    rewrite H1 in Hms. clear Hm.
    post R HR Hms Hfr HF.
    fcoverT HF [iv s 1; iv (s + 1) 1; iv (s + 2) 1; iv (s + 3) 1;
                iv (s + K) 4; iv (s + K + 4) 4; iv (s + K + 8) 4; iv (s + K + 12) 4; iv (s + K + 16) 4;
                iv (s + K + 20) 4; iv (s + K + 24) 4;
                iv (s + K + N1 + -28) 4; iv (s + K + N1 + -24) 4; iv (s + K + N1 + -20) 4; iv (s + K + N1 + -16) 4;
                iv (s + K + N1 + -12) 4; iv (s + K + N1 + -8) 4; iv (s + K + N1 + -4) 4;
                iv (s + n + -4) 1; iv (s + n + -3) 1; iv (s + n + -2) 1; iv (s + n + -1) 1]. }
  (* [comment removed for export] *)
  exfalso; clear - R30P C1 C2 C3; lia.
Qed.

(*     (        ): ms_big, case group 4 of 4 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma ms_big_r30_4 : forall regs,
  (24 < Z.land (n - (0 - s) mod 4) (-4) /\ 32 <= Z.land (n - (0 - s) mod 4) (-4) - Z.land (s + (0 - s) mod 4) 4 - 24) -> 8 < n ->
  getr regs 1 = ra -> getr regs 10 = zw s -> getr regs 11 = zw c -> getr regs 12 = zw n ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ filled m' s (s + n) (ms_bb c)
    /\ same_outside mem m' s (s + n)
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ getr R 10 = zw s
    /\ (forall r : reg, reg_in r ms6_clob = false -> getr R r = getr regs r).
Proof using Hc Hmap Hn Hret Hs Hsn.
  intros regs R30P Hn8 H1 H10 H11 H12. pose proof Hmap as Hm. unfold mapped in Hm.
  destruct (Z_le_gt_dec (Z.land (n - (0 - s) mod 4) (-4)) 8) as [C1|C1].
  { exfalso; clear - R30P C1; lia. }
  destruct (Z_le_gt_dec (Z.land (n - (0 - s) mod 4) (-4)) 24) as [C2|C2].
  { exfalso; clear - R30P C1 C2; lia. }
  destruct (Z_lt_le_dec (Z.land (n - (0 - s) mod 4) (-4) - Z.land (s + (0 - s) mod 4) 4 - 24) 32) as [C3|C3].
  { exfalso; clear - R30P C1 C2 C3; lia. }
  (* [comment removed for export] *)
  symex s6u_segs (CFG [] [] [EVar 1%nat] [(addr! (AddrU.f_memset + 0xd8))] []) 70%nat [false; false; false; false; false; false; false] NoReads
      [(10, EVar 32); (11, EVar 33); (12, EVar 34)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64)] NoRegions
      [s; c; n] NoVals F0 F0' (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) R1 HR1 Hfr1 Hms1.
  all: match goal with
       | |- exists _, _ => symex_reg HR1 (10%bv : reg) as A10; symex_reg HR1 (11%bv : reg) as A11;
                           symex_reg HR1 (12%bv : reg) as A12; symex_reg HR1 (13%bv : reg) as A13;
                           symex_reg HR1 (14%bv : reg) as A14; clear HR1
       | _ => idtac end.
  all: linearize. all: try bigside Hm.
  assert (A1 : getr R1 1 = ra) by (rewrite (Hfr1 1%bv eq_refl); exact H1).
  rewrite ?mulhu_u32 in Hms1 by lia. rewrite ?mulhu_u32 in A12 by lia.
  rewrite ?rep1, ?rep4m in Hms1.
  lazymatch type of Hms1 with
  | msteps _ _ (mkst _ _ ?T _) =>
      let L := reify_tower T in
      change T with (ctower mem (ms_bb c) L) in Hms1;
      assert (HF : Forall (cst_ok s (s + n)) L)
        by (repeat first [apply Forall_nil | apply Forall_cons]; unfold cst_ok; cbn [fst snd]; lia)
  end.
  pose proof (Z.mod_pos_bound c (2 ^ 8) ltac:(lia)) as Hc8.
  lazymatch type of Hms1 with
  | msteps _ _ (mkst _ _ ?T1 _) =>
  destruct (ms_loop _ (rep8m c)
              ltac:(apply lor_lt_pow2; [lia | pose proof (Z.mod_pos_bound (c mod 2 ^ 8 * 16843009) (2 ^ 32) ltac:(lia)); lia])
              (Z.to_nat q2 - 1) (s + K + B + 24) (N1 - B - 24) R1 T1 A1
              ltac:(rewrite A11; f_equal; lia) ltac:(rewrite A14; f_equal; lia) A13 A12
              ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply ctower_grows; apply Hm; lia))
    as (R2 & m2 & Hms2 & F2 & S2 & G2 & B10 & Hfr2)
  end.
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] |].
  split.
  { tr HF F2 S2 s 1%nat. tr HF F2 S2 (s + 1) 1%nat. tr HF F2 S2 (s + 2) 1%nat. tr HF F2 S2 (s + 3) 1%nat.
    tr HF F2 S2 (s + K) 4%nat. tr HF F2 S2 (s + K + 4) 4%nat. tr HF F2 S2 (s + K + 8) 4%nat.
    tr HF F2 S2 (s + K + 12) 4%nat. tr HF F2 S2 (s + K + 16) 4%nat. tr HF F2 S2 (s + K + 20) 4%nat.
    tr HF F2 S2 (s + K + 24) 4%nat.
    tr HF F2 S2 (s + K + N1 + -28) 4%nat. tr HF F2 S2 (s + K + N1 + -24) 4%nat. tr HF F2 S2 (s + K + N1 + -20) 4%nat.
    tr HF F2 S2 (s + K + N1 + -16) 4%nat. tr HF F2 S2 (s + K + N1 + -12) 4%nat. tr HF F2 S2 (s + K + N1 + -8) 4%nat.
    tr HF F2 S2 (s + K + N1 + -4) 4%nat.
    tr HF F2 S2 (s + n + -4) 1%nat. tr HF F2 S2 (s + n + -3) 1%nat. tr HF F2 S2 (s + n + -2) 1%nat. tr HF F2 S2 (s + n + -1) 1%nat.
    fcoverT HF [iv s 1; iv (s + 1) 1; iv (s + 2) 1; iv (s + 3) 1;
                iv (s + K) 4; iv (s + K + 4) 4; iv (s + K + 8) 4; iv (s + K + 12) 4; iv (s + K + 16) 4;
                iv (s + K + 20) 4; iv (s + K + 24) 4;
                (s + K + B + 24, s + K + B + 24 + 32 * Z.of_nat (S (Z.to_nat q2 - 1)));
                iv (s + K + N1 + -28) 4; iv (s + K + N1 + -24) 4; iv (s + K + N1 + -20) 4; iv (s + K + N1 + -16) 4;
                iv (s + K + N1 + -12) 4; iv (s + K + N1 + -8) 4; iv (s + K + N1 + -4) 4;
                iv (s + n + -4) 1; iv (s + n + -3) 1; iv (s + n + -2) 1; iv (s + n + -1) 1]. }
  split.
  { intros x Hx. rewrite S2 by lia. apply (ctower_same _ _ _ _ _ HF). exact Hx. }
  split; [intros x Hx; apply G2; apply ctower_grows; exact Hx|].
  split; [rewrite B10; exact A10|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Lemma ms_big : forall regs, 8 < n ->
  getr regs 1 = ra -> getr regs 10 = zw s -> getr regs 11 = zw c -> getr regs 12 = zw n ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ filled m' s (s + n) (ms_bb c)
    /\ same_outside mem m' s (s + n)
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ getr R 10 = zw s
    /\ (forall r : reg, reg_in r ms6_clob = false -> getr R r = getr regs r).
Proof using Hc Hmap Hn Hret Hs Hsn.
  intros regs.
  (*     (        ): which case group, decided without touching the goal *)
  assert (R30D : (Z.land (n - (0 - s) mod 4) (-4) <= 8) \/ (8 < Z.land (n - (0 - s) mod 4) (-4) /\ Z.land (n - (0 - s) mod 4) (-4) <= 24) \/ (24 < Z.land (n - (0 - s) mod 4) (-4) /\ Z.land (n - (0 - s) mod 4) (-4) - Z.land (s + (0 - s) mod 4) 4 - 24 < 32) \/ (24 < Z.land (n - (0 - s) mod 4) (-4) /\ 32 <= Z.land (n - (0 - s) mod 4) (-4) - Z.land (s + (0 - s) mod 4) 4 - 24)) by lia.
  destruct R30D as [R30P | [R30P | [R30P | R30P]]].
  - exact (ms_big_r30_1 regs R30P).
  - exact (ms_big_r30_2 regs R30P).
  - exact (ms_big_r30_3 regs R30P).
  - exact (ms_big_r30_4 regs R30P).
Qed.

Theorem memset_walk : forall regs,
  getr regs 1 = ra -> getr regs 10 = zw s -> getr regs 11 = zw c -> getr regs 12 = zw n ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ filled m' s (s + n) (ms_bb c)
    /\ same_outside mem m' s (s + n)
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ getr R 10 = zw s
    /\ (forall r : reg, reg_in r ms6_clob = false -> getr R r = getr regs r).
Proof using Hc Hmap Hn Hret Hs Hsn.
  intros regs H1 H10 H11 H12.
  destruct (Z_le_gt_dec n 8); [apply ms_small | apply ms_big]; assumption || lia.
Qed.
End Walk.

(* [comment removed for export] *)
Theorem memset_run6u_ok : memset_run6u.
Proof using .
  unfold memset_run6u.
  intros mem regs dst c n ra Hd Hn Hdn Hc Hmap Hret H1 H10 H11 H12.
  assert (G : forall (R : bvmap 5 word) (r : reg), bv_eqb r 0%bv = false -> getr R r = reg_get R r)
    by (intros R r E; unfold getr; rewrite E; reflexivity).
  rewrite <- (G regs 1%bv eq_refl) in H1. rewrite <- (G regs 10%bv eq_refl) in H10.
  rewrite <- (G regs 11%bv eq_refl) in H11. rewrite <- (G regs 12%bv eq_refl) in H12.
  destruct (memset_walk mem dst c n ra Hret ltac:(lia) Hdn Hn Hc Hmap regs H1 H10 H11 H12)
    as (R & m' & Hms & F & S & Gr & A & Hfr).
  exists R, m'. split; [replace (zw A6U_MEMSET) with ((waddr! AddrU.f_memset) : word) by (apply bv_eq; reflexivity); exact Hms|].
  split; [rewrite <- (G R 10%bv eq_refl); exact A|].
  split; [intros r Hr; apply Hfr; eapply reg_in_sub; [|exact Hr]; reflexivity|].
  split; [exact F|]. split; [exact S | exact Gr].
Qed.
End FXG.
