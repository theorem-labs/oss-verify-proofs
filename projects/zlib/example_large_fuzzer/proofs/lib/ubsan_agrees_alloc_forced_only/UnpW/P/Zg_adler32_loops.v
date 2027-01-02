(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_kit Z_dview Z_dkit Z_adler32 Zg_adler32_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_adler32_loops () := KReplay.lz_vm "#$Z]I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only3Lib4Step8rw_cellsC:!t0q4UnpW3Lib5Image5psegsC56Stdlib6ZArith6BinInt1Z3addC!y6@;bv_unsigned!y=>Z03!u@x1P@Zg_adler32_loops8az_frame!wcw5Frame3stk!vR<2le!vn=sub!vD@2!s}>t!s}=pow!zi25Logic3and!}u@Z01!vEs1Z7ZChkAdl4RLIM!wLw3Mem7mem_inv!xT}5munchK!~aA2!#3%<pro!wC0!sF81!t-B1!uV~wmono!#3g~age>ro!#4w$_imageK!#9cC1!#3v@DZ_to_bv_obligation_!vb3!{b%2eq!#8O=4bool!wd?!sF$1I!t$;0!vV~mage:ro_bytes_b!~U<>pow_pos_nonneg!tz84True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!u`$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!xp=uni!t\?4kin!}V$!tXK!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fi!sq8;ZifyClasses;rew_iff_rev!zW<6of_nat!v$<3nat!#E,-!sE71!tWB5mkrelC!|F78!tn%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!uj@0!zDE3!sIE7C!t3;6length!#Fx}!#9#%I!#;?vCells4cell00K!t/~ell05!#B8|8RQ_b!}k$!t1|2RQ!u6~RH!u6~!u6&H!u6~RT!u6~!u6&T!|rxExec8evt_step!#NR~!#NR-7az_pos!#L0=lor!sC=mul!#8v<modulo!wOu9ZChecksum5ABASE!wTw6MState2MS!#Qc}mkR!#Gz@7!#Gz%!#<;;!#X|&2!tts6Common8PropExec7seg_rom!#[OH9bvmap_setK!sVH4tree02!sSO1!v2D!#KC83and01!u=;?!s<2>!tH$!sE+>ms_svc_pendingI!sl[achine_result00!snZ=!sn'state00!uKZ4stepK!uAi1!#C98eq_ind_r!}`~;lift!tU&!t5~:interp_eff!{qA3Sem4exec!{;A5Instr5instr06!sRHmsize04K!tMEcore!#WNt!~y36v_addi!#4x@9bv_!#bj$I!u-J!{5[=ov_read!#TS$!tdA:bv_extract!#_q=N!#36L6BvBase@le!#Uz%to_wor!#f%A6b!va$!ugZ@range_meets_vvar!~&j3!snj2C!#IE{6c!xS%!t/v2FP9bv_lit_eq!#CvwStep@!#_k'!zq$at!vJ}7cell!t0~ls5csiz!#lKw3Mem2wa!wM|D!#p7&_!#cK&!}E>!#?t1sext!#6a~Exec9b_add!t8w!#:y,8step_gen!#46Y:fetch_word!#f;A2!t0Z8is_ecallI!#<BL0!x5BDecodeC:d!s-$_any!#Gq~Exec7v_mulhu!#MO<shift!#Acw7ZBridgeBinr64!#xn'_lit!t=~e6zr_lit!#hj?2!#hLE8!sJF5!#_&D2!#fkH5!#ChD7mul_div!#C?Hulop04!yv~!yv%m!yv&!x?v8StepFast;sf_!#WR&!#F`MB!tc~st8sf_congT!w%~!w%$5v_sub!#72}A!}P/_wrap!zJE5alu64!wSHaluop!#V3~!#V3%alu_sub!y7N:!tb~!tb$6v_srli!#l>59SatDivModCZ_mod!#v{%!s,&!#7T;7div_mod!#RX73no!#_A=di!#pt<=mod_pos!#cT$!#mp;:comparison!#{z=!sL/2!#Xe7!#z+$!$$bw9LiaTuning9zify_doneK!#u%?!#zp/3!#7SC5Psatz06!sOK2!tLN2!s{K5!sOK7!sOK4!#:g=3Pol!#zR7!u>;1!#<j?3!#<FE7!#;{H!#|ZE5!t<F!#u`E4!$&575False00!#5^M7!#I`Iz!#I`~!#I`%8alu_srli!#62M9!#;5~!#;5%add!#N<{F!#N<6_r!x0N1!#:h~!#:h'!uzv!w06lui!#J8Al!#_QDconca!zk~!zk%5b_lu!zhO!wn~!wn&!#bj$w!#AdH32!sNFlow3!#A`~!#A`$w!u-%!vjN;!zJ~!zJ'mul!~Tw!#O}&9zr_!#RJ~!#RJ$:zr_mod_any!#NeM!zi~!zi%5m!v}{4Exec3evt!$#'~!$#'-3azq!t:~!t:06az_fin!$%V~!$%V2red1!t>~!t>09PC_AZ_MOD".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Lemma land_ones64 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Ltac br_norm K := zify_cond K; rewrite ?unsigned_lit in K by lia; rewrite ?land_ones64 in K by lia.
Ltac br_true := let K := fresh "K" in if_cases K; br_norm K; [clear K | exfalso; lia].
Ltac br_false := let K := fresh "K" in if_cases K; br_norm K; [exfalso; lia | clear K].
Ltac br_cases K := if_cases K; br_norm K.

Definition PC_AZ_FIN : Z := 0x1a6bc.      (* [comment removed for export] *)
Definition PC_AZ_MOD : Z := 0x1a678.      (* [comment removed for export] *)
Definition PC_AZ_TAIL : Z := 0x1a658.     (* [comment removed for export] *)
Definition PC_AZ_TAIL1 : Z := 0x1a65c.
Definition PC_AZ_BYTES : Z := 0x1a660.    (* [comment removed for export] *)
Definition PC_AZ_DO16 : Z := 0x1a58c.     (* [comment removed for export] *)
Definition PC_AZ_NMAX : Z := 0x1a450.     (* [comment removed for export] *)
Definition PC_AZ_IN16 : Z := 0x1a464.     (* [comment removed for export] *)
Definition PC_AZ_SHORT : Z := 0x1a394.    (* [comment removed for export] *)

(* [comment removed for export] *)
Definition az_frame (s0 s1 s2 : word) (j : list byte) : list cell := [CB 8 j; C8 s2; C8 s1; C8 s0].

(* [comment removed for export] *)
Definition az_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v lo : Z) (m0 : mem) : machine_state -> Prop := adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v lo m0.

Lemma shl16_small : forall b, 0 <= b < 2 ^ 48 -> b ≪ 16 mod 18446744073709551616 = b * 2 ^ 16.
Proof. intros b Hb. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_fin : forall (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (q8 q9 q10 q11 q12 a5 a6 a7 q18 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (a b lo : Z) (j : list byte),
  rw_cells psegs m (bv_unsigned sp + -32) (az_frame s0 s1 s2 j) ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  0 <= a < 2^16 -> 0 <= b < 2^16 ->
  mem_inv psegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono psegs m0 m ->
  evt psegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z.lor (b * 2 ^ 16) a) lo m0)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 q8 q9 q10 q11 q12 (wz b) (wz a) a5 a6 a7 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_AZ_FIN) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros FR STK LO SP63 Ha Hb MI MU WM.
  unfold PC_AZ_FIN, az_frame in *. do 2 zs. rewrite shl16_small by lia.
  do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold az_post, adler32_postS. do 14 eexists. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact STK].
Qed.

(* [comment removed for export] *)
Ltac az_magic MI :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    let bs := eval vm_compute in (option.default [] (image_bytes psegs 0x106b0 8)) in
    let RO := fresh "ROM" in
    assert (RO : ro_cells psegs mm 0x106b0 [CB (length bs) bs])
      by (apply ro_cells_image; [exact MI| vm_compute; reflexivity| lia| cbn; lia]);
    cbn [length] in RO end.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition azq (x : Z) : Z := Z.shiftr (x * 4223091239536077) 64.

Lemma az_red_core : forall x, 0 <= x < RLIM ->
  x - Z.shiftr (Z.shiftr (x - azq x) 1 + azq x) 15 * 65521 = x mod ABASE.
Proof.
  intros x Hx. pose proof (RT_div x Hx) as E. unfold RT, RH, RD, RQ, AMAGIC_IMAGE in E. unfold azq.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in E.
  rewrite (Z.add_comm (Z.shiftr (x - _) 1)). rewrite E.
  rewrite (Z.mod_eq x ABASE) by (unfold ABASE; lia). unfold ABASE. lia.
Qed.

Lemma az_red1 : forall x, 0 <= x < RLIM ->
  x - (Z.shiftr ((Z.shiftr (x - (azq x) mod 18446744073709551616) 1 + azq x) mod 18446744073709551616) 15 * 65521) mod 18446744073709551616
  = x mod ABASE.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx) as Q. pose proof (RH_bound x Hx) as R. pose proof (RT_bound x Hx) as T.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Q, R, T. change (983265 * 4294967296 + 221234637) with 4223091239536077 in Q, R, T.
  fold (azq x) in Q, R, T. rewrite (Z.add_comm (azq x)) in T. unfold RLIM in *.
  rewrite (Z.mod_small (azq x)) by lia.
  rewrite (Z.mod_small (Z.shiftr (x - azq x) 1 + azq x)) by lia.
  rewrite (Z.mod_small (_ * 65521)) by lia.
  apply az_red_core. unfold RLIM. lia.
Qed.

Lemma az_red2 : forall x, 0 <= x < RLIM ->
  x - Z.shiftr ((Z.shiftr (x - (azq x) mod 18446744073709551616) 1 + azq x) mod 18446744073709551616) 15 * 65521
  = x mod ABASE.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx) as Q. pose proof (RH_bound x Hx) as R. pose proof (RT_bound x Hx) as T.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Q, R, T. change (983265 * 4294967296 + 221234637) with 4223091239536077 in Q, R, T.
  fold (azq x) in Q, R, T. rewrite (Z.add_comm (azq x)) in T. unfold RLIM in *.
  rewrite (Z.mod_small (azq x)) by lia.
  rewrite (Z.mod_small (Z.shiftr (x - azq x) 1 + azq x)) by lia.
  apply az_red_core. unfold RLIM. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_mod : forall (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (q8 q9 q11 q12 a5 a6 a7 q18 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (a b lo : Z) (j : list byte),
  rw_cells psegs m (bv_unsigned sp + -32) (az_frame s0 s1 s2 j) ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  0 <= a < RLIM -> 0 <= b < RLIM ->
  mem_inv psegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono psegs m0 m ->
  evt psegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE)) lo m0)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 q8 q9 (wz 66592) q11 q12 (wz b) (wz a) a5 a6 a7 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_AZ_MOD) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_adler32_loops ()) [] "#'csp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%|g002;Q!tt$2gS1;!tk$!tc&<O1S1=Q1:O2S1>Q10Q11Q!tj%?O1S1@!sf%3LS1A!sD'!u:$BO1S1CO1pB1!v&$DQ1Dg003nS1EQ!s%$g004LS1FQ1CO1S1Gg004lg006NS1Hf5g0083S1Ig008PS1JQ19fUO2g009:S1K!tS&L!s8%XfOfNfMf0O4O4g00;IQ1Hf6f2Q1IQ!sb%VO2Q1LO2!sF$<gS1Mf3g00=CS1N!sI&W!ss$=`S1O!t,&PO2!s:$>>S1Q!sL&X!s8%ZS1RQ1O!vK/S!s6$;!s%1!sB&TO1S1U!s2%VO1S1WO2S1!sr%?7S1YQ1Mg00?RS1Zf7O2Q1Qf7g00@0S1[O2O2S1\Q1\g00AOQ1Hf;!s`$Bog00DOS1]g00DoS1^!vz%O2S1_g00EOS1`!s9%f8!u6&\!uz&EoS1aQ1_O1O3f;f<O3g00F!t'$<f=!s4$GoQ1Hf>!u]'!s%+!uP%2!s+-;!vO&b!uX%cO1!s$3S1dQ1]Q1Cg00I]S1eQ1B!vN'!sy/2!vT/fO1S1g!sk/hg00J@S1i!se$hO2O3!s}%Q!sx62Q!sc1jQ!s^&j!s^;!s%%!{\$k!s\'l!s\'l!s\;!tu$mO1S1n!sR'n!th>!s%+!y'$o!tp/p!sf'p!sf5Z!sB'ZO2O3S1q!t,4UO1S1r!sM'r!si/qQ1a!|x$O3!s$1S1sf2g00K3S1tg00KMS1ug00KmS1vO2S1wg00LMS1xQ!s>$LgQ1HQ1dQ1sO3Q1vO3dg00NQS1yQ1SQ!{>%zQ1Q!u#$SO2S1{Q1M!s4$W!{>$!s1$XO2!~y%!#3#&|!sK'!sY$}g00O9S1~g00OUS20!t&%f1O3pB0000i202HapB0120S21Q1}Q1~!si'!t'/!sF$2Q1ag00P9S23O1Q1FQ23O1g00PeS24Q1E!s3$QCS25!s3+aS26g00RES27!s;'S0S28g00SOS29Q29g00SoS2:g00TOS2;!#5,$U:S2<!}+$ZO2S2=g00U]S2>Q!s<&dO2S2?!};$VDS2@O7g00VdQ!t6&Q2:O2S2Ag00WFf0f2Q1wQ!wE'X8f0f2O2!w@+Xd!t8%f1O3O4S2Bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!vR'dO2f0i247__arith!sD$4i257__sat64!s7$5i26!s7&5!s7$6g00YC!sk$IQ1dg00YnS2Cg00ZNS2DQ!s%7g00ZmS2E!{[&2FO1S2GO1S2HO1S2I!s<%JO1S2KO2S2LQ1RQ!#6\%8O1S2MO2S2NO2!tE+!sA$5O1S2OO2S2PQ2NO2S2Qg00[L!#5V$!sR$Ef0i271x!yN$7!s9%!wz%\1Q1Mf1f0O2O1i281y!sJ$8!sP&2LQ2Pg00\O!st'!s%/I!t$$!s{'!s19I!sS't!t?%]5!tJ+]XQ1I!tJ&4O2i291m!s]$9i2:1n!s1$:!u\$d!se%!wt$Q2KQ2Og00^<g00^aS2R!ta,2CQ2C!tY:2R!sl&2Cf0O1O2!s>'JQ2O!sA'OO2O<OBQ2NQ2N!s;'NO2O<Q1zQ1|Q21Q22Q!~S%!wW%SQ!~H+2M!~H+2N!~H22T!}c&!~3%2M!~3,!~,'U!~,0!sh0!sF$VQ1aQ!~$/Q!}{&Q!}v&Q26!|\,8Q!}b$Q2:Q!}X'_@S2W!uI$?!}K&!ug$3Q2>g00_cS2X!s;$!}f%SO2S2YQ19O3S2ZO4Q2@O7Q2AQ2B!|s%!|g%!|^&2Qf0!|K%!|@%!|5%i2;!|F&6!s7$;i2<!s7&7!s7$<O4!{5,!|O$`FQ1CQ1sO2S2[O1O2!v$$eO8g00`f!#=0%dQ1]g00bHS2\g00ciS2]Q2[!s]$!vD$\O!~w$g00eJf=f5O2S2^Q1Y!v{%g00fmS2_f=!t/$1MQ!s2%f=O2O2S2`Q2^Q2`g00hJf?f7O2S2a!sd/imS2bf?!sd+!s2$f?!sd%cQ2aQ2cg00kJfAf9O2S2d!sd/lmS2efA!sd+!s2$fA!sd%fQ2dQ2fg00nJQ1Hg00olS2gfffefdfcf_f^f]f\f[fZfYfXfWfVfUfTfGfFg011\S2hg0129S2ig012VS2jfBg0136S2kO2!#3[,6O1S2lO2S2mO2Q2jfCQ2kO2S2nO2fAfDOES2og014XS2pg0166S2qffg017TS2rQ19!#E>+e!#E>&2S2s!tv$bfaf`fSfRQ!sQ&!#B+12!#>V3bO1!s$7S2tO2S2ufQfP!sr%fBO2S2v!s3&CO2S2w!#G1%L!v86KfJfIfHOOS2xfG!t]7!#F8-!#Cr12Q1m!tZ/y!s3/z!s3+2S2{!wG$8:S2|Q1:O1S2}fEg018\S2~Q1HO1O7S30Q!vj$:DS31Q1=Q1:Q1e!s/$!t_%<O1S32O1S33Q1i!s?-!#EQ42!s>4!v{4!sp%4O1S35!u,+36!u:-37!s3,!s9'8O1O2O3S39!vK-!tH8;!tN7;!s%42!s\1!sn22!sh4!t'2!s%8UO1S3:!u33!s$sS3;O2S3<g01;4S3!wv$!s+@g01;a!xn%3>g01<NS3?Q1:fHO2Q3>O4Q!s5%OO2S3@!s8/`O2S3A!sr'>!s<&XO2S3B!sN$S3C!sS+dO2S3D!tM1!sY'\O2S3E!sY&F!s;&QO2S3G!sQ3TO2S3H!sQ&IO4!t-+fO2S3J!u[7!sa'M!uF&S3K!s8&RO2S3L!sN3VO2S3M!sQ&N!t/+bO2S3O!t%9ZO2S3P!sY&Q!s;%Q2vO2!sO3J!tR+RO4O4O4S3SQ2}!wh=!s_'N!s_+T!s8&SO2S3U!sN3WO2S3V!sQ&WO4S3X!s@&cO2S3Y!t+9[O2S3Z!s\&[!s;&PO2S3\!sQ3K!tW+]!u6%^!ue'sO2S3_!u;?L!sb+`!s['uO2S3a!sO3UO2S3b!sR&c!wI+aO2S3d!t&9YO2S3e!sY&f!t,'wO2S3g!sR3I!tV+hO4S3i!wQ%O5!#6j5;Q!#62/3jfFQ2}fEQ!#5x,kg01=0Q1xQ1A!|W&lg01=KQ30O1Q2}O3Q1xg01>QS3mg01?YS3nO1g01@`Q1HQ30O2S3og01A\S3pQ3nQ3kO2S3qO3Q1tQ3lQ2}O2g01BdS3rQ3mQ!sf&CB!tW'g01DiQ1Hg01FO!u=-4O1S3!wa$tg01G6g01GbQ1vQ39!#7n%!#7^-37!#6H$!sA$1Q1gO1S3u!s@$6O1S3vQ1iQ3uQ3v!#6n$wO5S3xg01HNS3yQ!#:M${!vB$O5O3fEO3O2!t~'Q1x!s1'f0Q!u^%2pQ!#9M'39Q3<!{q=!s+%hQ3\!#43%dQ3fO4S3z!xE&eO2S3{!y59]O2S3|!xd&}Q3LQ3c!#3D,gO2S3~!s['XQ!|7,[Q3gQ!{R&40O4S41!}gC!#5{$S42Q3HQ3CO4S43Q!#5R+FQ3GQ3`!sx%!tO&Q!#@+1f!#@+'O2S45!t11KQ3aQ!#4H$!#4>'Q!sn/fDO2S46O2S47Q3RO4S48!#3u%49O5fHQ3jfGQ2}fF!{-,O2S4:O3!#L?$Q3r!#8i$I7Q2ug01J^S4;!xh$wO2S4<O2Q1:!x?-Q3mQ1^g01KFS4=Q1!tP$>!xh,AQ1GQ3mQ4>O1S4?g01KoS4@Q1HfFf0Q2JO4S4AQ3pQ4>Q1`Q!sj$Q3y!y4/g01M4S4BQ1!s1$]S4C!s1%N;S4Df0O1O4!w_=!s+%R!wC$>!vZ&QO4S4EQ!#9-2!yK'^O2S4F!x<&GQ3U!w<$!yK+hO2S4H!s[&!xQ247!xQ+IO4!yHC!{8%S4JQ3b!{;%4KQ!{1,!zn%K!su%L!yH9g!yH0M!t11T!yH$WO4!{?1!yH-EO2S4NO2S4O!{T$S4P!#5l&S4QfIg01O;S4RQ19Q2{Q3tO3fH!~D$fGO4O2Q1uQ!xE$O`S4SQ1H!xC%3g01PhS4T!xg&Ug01R0S4V!s6&Wn010!s#$20000S4Xi2=2bsn10112700021112=01Q1^!y''!#3I44=Q1>f1f4i2>1ci2?6c_regsi2@7c_f!s1%A4c_pci2B6c_fcsri2C!sM$svn0112>00015012?12@12A12B12C!t%+3!sKC:f1f2!sKC@f1f1!sKB3lf1f0!sK>f0!}l/i2D6resulti2E2m'n200112D00012112>12ES4YQ4V!}A%4T!s-$i2F1r!w,%F00031!sZ&0Q4:O3i2G1b!~i$G!~i%!z,,2tQ4<O2!~_7!~O44?Q!~384QfIQ3j!yX0S4ZQ4X!xg6!u25!u,<!u$-AQ1GO1S4!{M%Gg01S8Q2]Q2J!#TY$4\O1O2Q4[!u:Ef0Q4Z!{G%Q!{B$!v''dO2S4]!{N$Q4UQ!{43!uBai2H1o!uG$H!wI&3<!w93!#<15f0Q!#82>!vE/1t!sp,qO2Q4BQ19Q4C!s+$DQ1sO1O4S4^g01TY!s;$^Q3;!#\S%3;O2Q1xQ1E!#4/$Q4^O2Q3;O3dO4O6Q!#8&$EQ!v>%4g01V:!s8%!#mw$2\Q4\!#XH+S4_Q2EQ4\Q2JQ4]f6!t5$A!sD$Q3?!sU%O2S4`!tE&!sA%g01WdQ!sb$O2Q4`O3eQ1tQ2RQ2J!sO%!s1$g01YFQ!xa$!sG%1:g01Zf!#Ze'Q2EO1O2O1S4a!t/&:Q4]Q4aO3eO<O6!#6m1Q2uO2!{n&g01\AS4b!|$+6Q!#5~%ug01]oS4cQ3uQ19Q3wO3O3g01^ZQ2u!#<<%3O6Q3og01`D!yq$!#Ay,!#E=+Q1eQ1?!#od,!#Pj038!#Om34dQ1iQ1?Q4dO2O3S4eQ3xQ3s!vv&1@O1S4!#GN$@Q4eO2S4g!up%4fg01ahS4h!t^${O2Q4gO3!#cZ$ug01bjS4iO2S4j!#ie&1cJS4kQ4eO1Q4i!sR'A!#>P$dJS4l!#uC$4mO1S4nQ3?Q4m!~p$l!yb$xQ3s!~b%o!tR&ng01e6S4p!s{&oO3dO>O6O4!#@%'egQ2wQ3!#?q+1:f0!wn%g01gOS4qQ2ifD!zi%2M!#;`$r!#3+/EfC!{$$x!#59+!s\%0!s\/Q4rO3i2I1z!sa$I!yX%!sV0C!t41sO2!y?'wO2S4tg01goS4ufCg01i^S4vfC!#ex/2SQ2TQ2UQ2V!t`$!#dg0g01kAS4wQ1Ef1O2S4x!#dq&g01k_S4y!#dv6g01lCS4z!#e:8!#eQ=Q2=Q2>g01lgS4{!t^$3O2S4|!#e'%S4}!sfA4|g01mJS4~!#es&O!#Xg<!s%q!{q4!{u$50!s=7!s$?S5!s'$2O2!uk'53O7S54Q2|Q29O1Q!vw:!v:EQ4~Q!#ho'O7O8!#hs:i2J4__x1!z5$JS5!#nJ$!#en%f0O2S56Q1Qf0Q!tv$2S57!sE,1O2S58Q1Qf1!#m%$!#kd-JS59f0fHf@O2!#i|4!#iq$!#if%2O2O6!|15Q4t!|21sO3eg01n1S5:!}:%n[S5;!}[&4S5<g01oG!}k'O6S5=!s}&5<Q4sQ1:eO3S5>g020oS5?Q1HQ2gf!#gp&`!#gp9HfGQ2hQ2iQ2nQ1OQ50O1S5@!#gH$D!#gH$5AO2fBfEOE!#H}&!#O+,44Q!#My5?!#<a$O2S5B!#N+'!#M^$S5CO4!#<P6!#7M9;!#a{3!#bz@!s5$32!zD%D!zM'E!s,%F!zg5G!s95H!#8L%5HO2O3S5Ig022XS5JQ5;!#f>,kO1S5K!#UV+!sq$!#UV&!sI%oO1S5L!sI-F!sI0!#V<-!tz$!t=$MO4S5NQ3sQ2p!#Lb6z!#LL0!w2$4rO2S5O!#TG'~Q40!#MQ$!w5&!#i~5!s%/;Q!#ib$S5PO1S5QO1S5RO1S5S!v7+2S5T!#AK3Q1tQ!#;P'5IO2S5U!#;P&Q!#;K$3jO2Q5UO3dQ!#;;&Q4kQ5I!#;6-!#:v4!ux$O4O2S5V!#:v&Q4p!s^%5VO3dg023DS5WQ!$7K$!#CW+!vQ4!#Q]-4G!#Q8%!~`$X!#QL&4HQ!#P{04LQ!#Op45B!#Op'!#OJ$S5YO4fIQ5TfHQ2}fG!#J|0K1tpB012KQ!~5$Q5;Q46!~0&ZQ4rf0O5Q5=Q5>Q!}i+h!}k&a!}k:IfH!}i&5AQ!}a'E!}a&[O2fCfF!}a+!u|C!#<v/E!#4B+S5\O2S5]O2S5^!vB2S5_!yo$!up:!}~C2!}~:!s+$!}_'`!}L5a!s95b!}_'b!|H%cQ!}Z/!|l0a!}R1n!sA-`!sA&!}/%d!}/0!ua%!y$?O!y$2!v3$!#d84!|W1e!yD4!|W1cO2S5f!|W25TO2Q5f!|W4c!|WBd!|W+g!|W0cO1Q5gO3dQ!|RG!s+0]Q3L!#[P%YQ3[!#3x$!sH0!#[M&_O2S5h!#ZA$5i!z36F!z3/jO2S5!{/$l!vu$!#[u'iO2S5m!wO'!#Z~04O!#Z~%O4S5n!#[uB!#]X$S5oQ3M!#][$5p!{~1UQ3T!ss%qQ!#[u7h!#[u-5r!t1042Q5XQ!#qr$!#c<-!#[u,FO2S5sO2S5tQ3`O4S5u!yO&JQ5efIQ2}fH!#3N-!#3I&!#38'!#I<%24jS5vQ4NQ5]!#I?5Q1NfFQ2jQ5j!#Dqn5!}=2!s$GS5w!vK%xO2S5y!#Je1E!#Je21Nf0!#Iy%5k!w-%Q!s\+I!s\%!uO$\Q!$59$!se4Ff0!s\3!#K>-1Nf!sg'!th%O2S5z!#K>'!#5N${g026PS5|Q5\O1O6!#TZ&NO2S5}Q4ufEQ4vfE!#KQ;55Q59f0fJfB!#DWU1NQ5}Q5{!u>%zO3eg028=S5~g028eS60!xh&3S61g029QS62!x{'!sr+61Q5z!#DL$!#9Y+i!#9[%b!#9[9JfI!#9Y&[!#9Y'F!#9Y$63O2fDfG!#9Y'!}%/5qQ!{v6^!{v+5uO4S6!{S<!#91E!s55!s;/!#9I4!#L@%S65O1S6!$%B-6!$%B/S6!sP$S69O!zz36:!#9]%6:O2O3S6;g02;9S6<Q60!#Cs,gO1S6=!#9O+!sq$!#9j+!#D6-6!#s1%S6>!sD'!#Dw,!tu$!sD$?O4S6@!#:00!#583!#4n2?!s;$yO2!#4v%Q5rQ!w:+!#D65;Q5RO1S6A!uj+2S6B!#463!#:@/6;O2S6C!#:@2eO2Q6C!#:@26;!#:@@!uX$O4O2S6D!#:@-!s^$6D!#:@W`Q3U!#:@%DQ3F!#@L$!sH0>Q3A!#8Z$6E!#:65G!#:6,6FO2S6GO2S6!#tC$!#:6'jO2S6I!wO95t!wG&O4S6J!#:6B!#<>$S6KQ3VQ3[O4S6L!#<D+5iQ5XQ42!tI,!#:32i!#:3-6!#@604JQ5lQ3fO4!#JY5!#:3$!uS$NO2S6!#<<&S6P!yJ$KQ6BfJQ2}fI!#:36~Q60Q5sQ5kO3Q5y!#:>/;eS6QQ5y!tq$1!$Oj$6RQ1eQ6!$Un$3O1Q1i!s4-!{]%SO2S6T!#:q64qQ1NfGQ2jQ6F!#7b%S6U!se,S6VO2S6W!#9Y0Q5x!#]A4f0!tD-2S6XQ!s]+!#]<35x!sR1Y!#8z+yO2S6ZQ4uQ5xQ4v!sQ$!#8_8g02=LS6[!yx&J!yx/!#:#$!$CT%6\!s1+5wO2S6]!$Cm&j!sb&L!sb/^!sL&_O2S6`!$Dw-g02>=S6a!s\&K!s\/b!s\$g02>^!v7$EQ5wQ1ZO3S6cO1S6d!s<&6^Q1IQ2iQ5wg02?7S6eQ!tA&O2Q6_O2O3!t<+?TS6f!sE%Q1tg02@;g02@aO!$Fi&!tx%geS6hO3Q1YQ6`Q1QQ6_!sw&g02AGS6ig02AcS6!uf'M!u0/k!sl&leQ6lp-0Q1!$K/-]Q23g02CKg02D7S6mQ1Eg02D`S6nQ1EQ2HO2S6oQ!s?$Q!s:&GO2!s1'!~J$p!#h;$2EIS6qQ!sj'F5!s-&^!vM%!s[,EO2S6rO3!sQ+GG!s-%H!tl%K!yR&Q6o!sK'Q6p!sd'D!#ja%S6s!$Vo$g02HQS6t!w%$!uH$Q!tU'!sZ'IO2!s7'sQ6rO3O3Q6tO2!#d+&O3O3S6u!#d3+2I=S6v!sW$!s+-!$J3%f4Q!#dO$4O2O4S6wf2!s7&3O2S6xO4f!$J_'O4!$Ja'!#di8Q!#dd[Q!#d_%2!~++y!$Ji'!sc?6yQ!#d\'!y2%z!#aX'S6{!#bT+!t~:!#g$92I[!u?U6zg02J?S6|Q2=!tT'6S6}!tT+!#ch@!ux%fO2S6~Q6|Q2W!y`%Jf!t+%!sH'gO2O3Q6yO3S70!t6'8!uaD!wa\6~!wQI~!x6$!#id&O7!t`Yg02KI!s?7f6O6Q53!s~/!#kj\2KmS71!w=$|!vi&2!u\H72!#hV3S73O8O8!#h_<!#hW$i2L4__x!#<-$Li2M4__x!sB%Mi2N4__x4!s4$Ni2O4__p!#i7$O!#5>3YQ!#ho&!#71&cg02LP!#72$!#7c$f4!#7b'f5O2f3!#7S+!#ib+4O2Q1Mf4f!#N#$1Yf7Q1Qf3!#j6%!sO+Q1Nf4f5O2S7!sY$QQ74!#j;2!s+512J!s+$L!s+$M!s+$N!s+$OS75f0!tS&OO2Q6e!#8<%O!#8<,76!#6g$76Q2jQ!s4&S77fOf2f3fAfGO9!#Mr$!tw0N!#;r+N!st/8!sf&9O2S7:!u=&:!u=&ei2P2H!w{%Pi2Q2H!$WL$Qi2R1H!s1$R!#O$:i2S!$WR%8!s7$SO!#lj76Z!#?/-Q6YO3eQ5~g02LmS7;Q5yg02MYS7<Q6RQ19Q6SO3S7=O3S7>g02NDS7?Q5yQ6S!t,-7>Q6Y!#OL2j!#ON%c!#ON9KfJ!#OL%63!#OL'G!#OL$7@O2fEfH!#OL'!#F?4!#Eu1!#Ek-6UO2S7AO2!#F0&6MQ!#D|<!#O\<!#OG4!#as12!#kL$7BO1S7C!#Nx37D!s95E!#O3%7EO2O3S7Fg02OmS7GQ7!#ao&!#O'-7D!#O'/!sA0C!#F-%7HQ6SO4S7I!#Nh/!vQJ6W!vF9!#Nh2;Q!#N`/7J!#Hc3!#N`/7FO2S7KO2S7L!#Nc/6BO2Q7K!#Nc27F!#Nc&S7M!#Nf8!uV$O4O2S7N!#Nf-!sa$7N!sa$O!#NiTKQ!$Pc%Q3{Q3}O4S7PQ!#`{'!s+&>Q3d!#M8$7Q!#Nl5H!~B/RO2S7SO2S7TQ3f!#Nl,!{@$U!wS96O!wK&S7VO4S7W!#NoB!#Pm$S7XQ3BQ3FO4S7Y!#Ps+6EQ5XQ4J!#No<j!#No-7Z!t-05oQ6HQ3QO4!#ky:fHO2S7[O2S7\!#c6&7]!yQ$LQ7JfKQ2}fJ!#No87;Q7AQ7=O3Q6W!#No/PYS7^Q6WQ6G!#N<61I!#N?%HQ2jQ7R!#N?&7_!#N?,7`Q7R!s=%a!#ND&S7b!$:i26V!#MW%6GO2S7c!sX%dQ!sP86F!sE%eQ7b!#NY%7eO!$32&7eQ7eO3eQ7dg02R?S7fQ6FQ6VO2!$3C4!|}$!t=%Q4bQ6V!s3%6!#7'$SoS7g!uw&3S7hg02T[S7i!v2'!#6p+hQ7e!#6p2k!#6r%d!#6r9LfK!#6p%7@!#6p'H!#6p%jO2fFfI!#6p'!z@5!yv2!yl/7`O2S7kO2!z1'7ZQ7]O4S7l!y$9!#|\Q!#_T67B!#6T+m!#6g4n!s95o!#6z&o!#66$pQ6<Q7g!#^A5!sd$!#6u9m!sA0!s\+5KO2O3O4S7q!#|&;!#3_-!#3N'7aO2!#3-&7UQ7V!#xU$!vX&!#7,2!#^r'QO1S7rO1S7s!uZ+2S7t!}14!#7=0pO2S7uO!#^w07JO2Q7u!#7:3p!#^w@!u`$!#77$v!#77/pO1Q7v!#^wWTQ!$[C%Q3JQ4GO4S7wQ!#]y'!s+&>Q3O!#5U%xQ5XQ3Q!#6d,lO2S7y!zr97\!z_&S7z!$NY;IQ3e!#8W%{!wv6!#[P-I!#Cm+I!#8Q-|!#4I'}!#4I-~O2S80O2S81Q5o!#7B<k!#7B-82!tm06KQ7T!#uK1!#A60fI!s^%3!#9H&8!s'$5O4fMQ7tfLQ2}fK!#7B9gQ7kQ7SO3Q7a!#7B+Q5vQ6N!#7=97_O2S86!#pd1GQ!#pd<7!#Et$2Q!s\+!#pd,6F!#pd:H!#pd%!s\-!#73%AO2Q7cQ5|Q6F!#p:,6NO2S87Q4ufGQ4vfG!#p:CLfD!#p:X87!#7|&7A!#Gz$Q60!vR&3S88Q62!v`'!sc+88Q7A!#7k2l!#7m%e!#7m9MfL!#7k&j!#7k'I!#7k$89O2fGfJ!$&^7!|V/7x!z737~Q7|!yN%:O2!|`'7yQ7zO4S8;Q2}Q!yY;!#pFZ!#8912Q65O1S8<!#7Z,8=!#7k18>O1S8?!s<1O1S8@!#8'%8@O2O3S8AQ!#p/-!#7h-!sd$!$&k8!t=$!se$BQ!$'L4!th$!sD$CO4S8D!#86/!vA%!w70!#3D686O2!~Z'82Q8!#p#$M!#863;Q!#7~/8E!}m4!#7~/8AO2S8F!#7~2tO2Q8F!#7~28A!#7~@!uP$O4O2S8G!#7~-!s^$8G!#7~V42Q!$pf%Q3~Q5i!#;2$!sN0>Q3Y!#7{$8H!z\3!#6l$J!~}$!#{z&!#6W,8IQ6\!z{%JO2S8KQ3[!#8`,mO2S8L!w\983!wT&O4S8M!#8`9cQ3P!#:'$8N!|S05XQ6K!#7n<l!#7n/!$sG07X!#Ax0|O2S8PO2!#s41!#BG0fJ!sq%Q!#:e&8R!yV$NQ8EfMQ2}fL!#p3;7[!#7~$86!#7~,6QQ86Q!#oS280!#n~17_!#75+6X!sF,!#7#'kO!#nO&86O2S8SQ4uQ7_Q4v!sb$!#6t96[!#l9&!#n8&^O2Q!#n,'79O2S8T!#Zp-Q6aQ!#kG%Q!#m9'78!#\U'Q6eQ!#Y[%O2!sg$!#\_'6f!s@%Q!#li&8TQ1QQ79!#]W'iQ6!#[%+8UeQ8U!#^52!#iH+!#i=/6wf2!#hn+f1!#iT36x!y<$!#i/A!#gQZQ!#f\QTO2S8VQ6|Q!#f9~!#f9'8V!#c[G8V!#f9:!#caH!#cY$!#cQ$!#cI$!#cA$Q!#`v,Q!#`v-Q!#C9,8W!yk%8WQ2jQ!s4&S8XfQf2f3fCfI!#`v7P!#D/+P!st/Y!#D/&8ZO2Q1QQ8Z!#`s&!sl$P!s+$Q!s+$!#`b;!s+$!#`W98SQ!#`W-7k!#?[%7;Q86Q7=O3S8[Q7?!~=$!#`:-8[Q7k!#?[2m!#?]%f!#?]9NfM!#?[%89!#?['J!#?[%\O2fHfK!#?['!#6E4!#641!#5N/}O2S8]O2!#6G&8OQ!#5'<Q7FQ!#]}1!t<D81!t%7!#Mn5;Q7rO1S8^!#<f-_!#6U3Q!#]g18E!#]g'7MQ!#\pU4JQ!%'=%Q4HQ6E!#BV$!sN0>Q3D!#;b%`!#;b8KQ2jQ!#|C%!#;b0aQ6b!#9y&bQ3F!#;_,nO2S8c!vU:Q!vU&O4S8d!#;_9NQ3ZQ5iO4S8e!#=g+8HQ5XQ7X!#;_<m!#;_/f!s{1I!sZ06\O2S8gO2Q3}O4!#NN:fK!sq%hQ5oO4S8!ta$j!xZ$OQ8_fNQ2}fM!#\~;8]!#\~$80!#;b,7^Q80Q8P!#;b1J!#\D'8k!#[r27~!#;L&PO2S8l!tc%mQ!sP+8:Q8k!#;{%8:O!#\1&8!s4$3eQ8mQ7fQ7|Q7~!#\+680O2Q!s}%Q4bQ7~!s3%6!#Ny%!t}%3S8nQ7i!u3'!~X,nQ8:!~X3n!~Z&g!~Z:OfN!~X'\!~X+K!~X&oO2fIfL!~X,!y>4!y,2!xG/8IO2S8pO2!y@&S8qQ8fQ!w|=!#K,E!#[z?!%>T&S8r!#J]4s!s95t!#Jp&t!#Ik$u!#[u/!#J7/s!#[u;!t:$!$Y%533!#[u%8v!#4}0!va-!v/%!|&28K!{o+8!%4+%fO!#J]5!#4u0w!{h4!#J]0uO2S8x!#J]18_O2Q8x!#J]3u!#J]Av!#J]'y!#J]/uO1Q8y!#J]V5oQ!%>V%Q5mQ7QO4Q!#IG'!s+&>Q3{!#5y%z!#5y8LQ6_!#5q-Q6^!#40&!#lg$!#5n'oO2S8|!{%98h!zn&O4S8}!#5n9WQ3EQ6EO4S8~!#7s+!#7b18a!}~$!%?q$S90!#6%8n!#6%-91!t61cQ5XQ4GO4!#<N:f!%Km$9!#<M$S93!yH&PQ8wfOQ2}fN!#[O;8pQ8gO3Q8J!#kk/VCg02WiQ4;Q11Q34O1S94Q1eQ94Q2lQ1i!s/%!|B$95O2Q6=O2O1Q!#[~35@O2S9!#[~+!#5l$96!#5l'96Q96O3eQ4c!~W$9g02XIQ1?Q94Q3uQ95Q2rQ3u!%d]$5O3S97g02Y1Q95!#[L$!sm%7Q96!#5N2o!#5P%h!#5P9PfO!#5N&o!#5N'L!#5N$98O2fJfM!#5N+!xv-90Q!wl58b!wl+93O4S99!wL;!#5;3!#Xs31cO1S9!%J'3S9;!#4^%9;!wB%<g02ZW!#4B5!sc$2O3Q95O2S9=!#4/0!{:4!{%896O2S9>!z|&Q91Q!uJ+!#B95!#4C&5PO1S9?O1S9@O1S9!#yH-9B!zO4!#4R/9<O2S9!$I&28wO2Q9!$I&39<!#4R@!uk$O4O2S9!$I&/!s^$9!$I&W6KQ!%Ds%Q6IQ7xO4Q!#B:'!s+&>Q3J!#4R$9E!#4R8MQ2j!#R?&!#4Z0!z7$FO2S9GO2S9H!yg$!#4`'pO2S9I!ww99!#3j&O4S9!$I?:CQ3|Q7QO4S9K!#6Z+8zQ5X!%@}/!#4M2o!#4M/!#7:1NQ8{!#[31!#>C0f!${z$9M!#>B&9N!y[$QQ9BfPQ2}fO!#4M5!~/$!#4B/[CQ96Q!%?L$1e!s+$!%qA1!|O%V!|8%O!|C,!zO$QQ!%Eq$9Q!|H%R!wC%!#yv3!sz8!s%$!sy,!}H/SO2S9T!#572T!#57+TQ9T!#571\kQ7gg02]SQ96O1Q!%+p%?Q9R!%r+%9Ug02^;Q96Q!tx$!#5>'UQ9T!#5>2p!#5@%i!#5@9QfP!#5>%98!#5>'M!#5>%VO2fKfN!#5>'!yT5!yC29>!yC'9LQ!x:=!#CP6!#gE7!#xL<12Q9P!w2/W!wE5X!s95Y!#5z&Y!xX%Zg02_c!#5z6X!#CY;!t9$2O3!wX$S9[!#6=/!vAD!#6=%TO2S9\!vL7!#CQ4!#5}0]!|#4!#5}0ZO2S9^!#5}19BO2Q9^!#5}3Z!#5}A[!#5}'_!#5}/ZO1Q9_!#5}V7XQ!%X=%Q7UQ8HO4S9`Q!#BL'!s+&>Q3~!#6$%a!#6$57:!#5q,78O2S9bO2S9cO2S9dQ5i!#5q,qO2S9e!zn:M!wH&S9fO4S9g!#5t9fQ4FQ7xO4S9h!#7|+9EQ!$w$+!#5t7p!#5t/i!s{1WQ9!#UE2!#DP0fN!s^%j!#DR'k!y:$RQ9]fQQ2}fP!#5t6UQ9T!#fa09GQ1JQ!$Wa+rQ!$W\%r!{l%l!#5F84qQ2jQ9!#VS$!sS%2S9m!#gB12jQ9!#wY8!$WJ$!s]$Q!s]+!%5X4!sf$!t10nO!#gt&!#;3$oQ5|Q9F!#CZ,!sd+9o!t0+n!#^A+9GQ!$?h'9lO3S9pO3S9qQ7?Q9GQ!ug$6S9r!#68&qQ9n!%,Z%9s!#6;+q!#6=%j!#6=9RfQ!#6;&V!#6;'N!#6;%tO2fLfO!#6;+!ys4!yb29\!yb'9iQ9kO4S9u!x\9!#Rh<!#681!s+2!s>-!%gt&S9vO1S9w!#6%4x!s95y!#6<&y!yN%zQ!$?^-!$/g-!sd$!$/L51OQ!t:$2O3Q9lO4S9{!$/T;!~u/!~d+9mO2S9|!~A'9eQ9f!$'P$!vK&!#ET5;Q!#ED$}O!#6E,~!|P4!#6E0zO2S:0!#6E2]O2Q:0!#6E3z!#6EA{!#6E&:1!#6E/zO1Q:1!$/OWIQ!%eL%Q7yQ8`O4S:2Q9!$/O34!%ig%:3Q5XQ6E!#5o,rO2S:4!zJ:j!zJ&S:5!$/O;QQ5h!#7h$:6!wq09\!${E%S:7!#5o8q!#5o-:8!s~1CQ9d!#U;1!#U&0fO!s^%9Q3cO4S::!t:%;O4fSQ9~fRQ2}fQ!#`|;9cQ!~n$:<Q9mf0O5Q9rQ!~V/r!~X&k!~X:SfR!~V't!~V+O!~V%:=O2fMfP!$&b7!wi/:3!v90!#5`$!#J#'OQ77!#Iw/76O2S:>!#nV$:?Q1!x,$@O2S:AO2S:B!xK':4Q:5O4S:CQ2}Q!v3;!#3IB2!#3I92Q9vO1S:!$Ka4:E!s95F!#37%:FO2O3S:G!#37/!#_%-!sd$!%8i8:D!#37-:H!#37/!u\%!s2&7Q!ya6|!ya+!y>%!v-$!#BC5!~|/:I!yZ4!~|0:GO2S:J!~|3~O2Q:J!~|3:G!~|A!uH$!~|%K!~|/!s^$:K!~|XcQ!%uk%Q8LQ8zO4S:LQ!#A<'!s+&>Q5m!~|&M!zJ<8!$UH,Q8YO2!#=A+S:NO2S:OO2S:P!w+$!#3b'sO2S:Q!w^'!~|1:9!~|+RO4S:!%tt:[Q3A!#50%T!|E09\!$tt%S:U!#3e8r!#3e/V!s~1fQ5X!#TN1!#T=0fP!s^%WQ3NO4S:!#`}%fTQ:IfSQ2}fR!#3b5!#3T+!#QL&`OQ:A!#OV%!#B:22iQ:NQ9S!t8%Y!#B21:@!#B&22if0!sU&Q!sU+!#B&02iQ:@!sy+Z!#Az'!~~%[Q4uQ:@g02b5Q:?Q1rg02c[Q:>Q5w!%P]<!&6CA!#~SY4~Q!$iY'!$h]BQ2>!$c0-!&6S;1YQ6gQ1MQ5w!#|Y%!&6c6!#|N-O3!&:G0!&9#]!$$x%!%Qg%r!%O_'!t|=!$#$$r!tt9O4!#~232iQ:[!xp+ZO3e!%B3$g02eBS:\!z%&4S:]g02en!z9'O6S:!$ux$:Q:]Q:Z!#Ff%:_!#;6+s!#;8%l!#;89TfS!#;6%:=!#;6'P!#;6%`O2fNfQ!#;6'!~-/:UQ!}45:B!}4+!|i%S:a!|l9Q1!$OLX!s>1!$_@+S:bO1S:!&Q13S:d!s95e!#:Z&e!#:Z$fQ5JQ:\!#FP5!sd$!#Fk8!t:$2O3Q7HO4S:g!#Fk;!#7E-!#74':YO2S:h!#6Y&:QQ:R!#Bl$!vP&!#Fk5!#:k$?O1S:iO1S:j!uJ+2S:k!#4m3!#:u0fO2S:l!#:u1:IO2Q:l!#:u3f!#:uAg!#:u'm!#:u/fO1Q:m!#:uWNQ!%|w%Q8cQ9EO4S:nQ:!%w`1>Q6I!#:u%o!#89&!#:7'tO2S:!#>{'!#9N0:W!#9N'q!#Fs;FQ3d!#<@%r!wy09\!$T4%S:s!#:48s!#:4/t!s~1QQ:PQ8HO4!#Lc5!#:4$QO2S:uO2S:vQ3WO4S:w!t=%xO4fUQ:kfTQ2}fS!#Fv6:Q19Q:\Q:O!#3'%yQ:Yf0O5Q:^Q!~i/t!~k&m!~k:UfT!~i'`!~i+Q!~i&zO2fOfR!#Fy8!wo-:o!v?02i!#F|2QQ8X!#F|/8W!#?_-Q9SO2S:{O2S:|O2S:}!xS':pQ:qO4S:~!|4$!v8:!#3^B2!#3^92Q:bO1S;!%aG3S;1!s952!#3G%;2O2O3S;3!#3G/!#F`-!sd$!#F{8!t:$!#3G';4!#F{0~!#6i,sQ!yi6h!yi+!yC%!v-$!#F{4!#3+/;5!y_4!#3+/;3O2S;6!#3+2kO2Q;6!#3+2;3!#3+@!uH$O4O2S;7!#3+-!s^$;7!#3+WWQ!&&X%Q8|Q9a!#68$!sH0>Q7!$iv%;8!zIBR!$=8+R!$=8,;9!#qZ4;9!zc5;:O2S;;O2S;<!wR$!#48'uO2S;=!x+'!#3R0:v!#3R%O4S;>!#489}Q3O!#5[$;?!|j09\!$T-%S;@!#488t!#48-;A!s~1[Q5XQ8`O4!#Qb:fRO2S;BO2S;C!&3k$;D!ys&VQ;5fUQ2}fT!#GI6!#3|'!$[\':uQ:|O!%N|8!wA$;:!w/&O2S;E!$[k1QQ!$[k<;;!s\%Q!s\+!$[k,:{!$[k:R!$[k%!s\-!%MQ1Q!sg&!te,F!#H:+|O2S;GQ5|Q:{!$\8,:!x\$HQ4ufQQ4vfQ!$\8CVfNO2S;I!#FAA2!$\;6;HQ;G!u<%F!$\;+!w1%3S;JQ62!w?'O6S;K!sf&;JQ;F!#DM%;L!#8b+u!#8d%n!#8d9VfU!#8b&z!#8b'R!#8b$;MO2fPfS!#8b'!{5/;@Q!z;5:}!#O[$;NQ9IQ!yp?!#7mG!%LG%;!#wG3S;P!#7G&P!#7G$Q!$[9/!%Kw-!sd$2O3Q6>Q6?O4S;R!#7//!uK;!u:%!|R2;EO2S;S!#?R%!uS&!#CP5;Q:iO1S;T!#7B-U!|l4!#7B0QO2S;V!#7B1;5O2Q;V!#7B3Q!#7BAR!#7B'W!#7B/QO1Q;W!#7BWCQ!%^M%Q9IQ:3!#=I$!sH0>Q7y!#7B%X!#7BAS!#7B+S!#7B-Y!#7B5Y!#7B5Z!}u%[!z/$O4S;\!#7B%vO2S;]!x3'!#6\0;C!#6\%O4S;^!#7B84GQ3YQ9aO4S;_!#9t+;8Q9\!$\J%S;`!#7B8u!#7B/a!t+1FQ;<!#ET$;b!#9$/5X!#9$'O4fWQ;UfVQ2}fU!#d4860Q;BQ;;O3S;cQ;Ef0O5Q;KQ!~U/v!~W&o!~W:WfV!~U&;M!~U+S!~U&dO2fQfTOES;!tt'!vK/;`Q!uQ+!u@2!v30!xR&;Z!#6l'!$uC'O4S;f!ub9!#PFD8>O1S;g!~r5h!~r'h!~r%i!~r0!$fj-!sd$2O3Q8BQ8CO4S;j!#OD5;\Q!y_<S!y_+Q2}Q!uC&!#B{4!~_1k!xF4S;l!~b1iO2S;m!~b3UO2Q;m!~b4i!~bBj!~b+n!~b0iO1Q;n!~bXf!%Vy&Q9eQ:MO4S;oQ!#AA'!s+&>Q8!%Uj%;p!~eBT!~e,T!~e/q!~e6q!~e6!#y6$8zO!#B{+wO2S;s!w~'!}y15X!}y&!#P2:5iQ3D!#531;X!~Y$F!zv%t!~Y9v!~Y0u!t%1}Q;[Q9E!#lP$!y[+!|<2!v%$;r!|<0Q!~u+XQ;kfWQ2}fV!~u6!~g,!#A]$;M!%HH$gTS;v!~r&w!~t&p!~t:XfW!~r'd!~r+T!~r&wO2fRfUOES;x!y=9!xv/!xeHg02i1S;yfTO1!x\6!s>$!x`6zO2S;{!xc+S;|Q!x\;!#Fv-0!w_%}!xn6;tQ!ww5!#:\E;yfS!u1:S!u18~!sO$9EO4S<0!xyEz!xyP!#GN0;d!s+$!xj$!wx5!vRIQ;d!tI%!vP@!u@2;}!tyM6ffSQ2k!#fHo!%SS'!w9$<1!#fKCQQ1Z!sS$!#fK6S<!&{/'kO2S<3e!$mV$!#g%$;dO!sE$;d!sE$O2S<4!uK+6[!|K&!$hM%T!s0'!s;-Q2jfV!sb&!$oQ/<!tm%;Q!t@%<4g02j]fx!}{+!#fu&!#=w9Q;{!zz<U!zz&U!zz:U!zz6O2Q9T!&'^:Q2jfU!v?&5Q;wfSfRfQfP!xF06[fV!wZ&6!v0&V!u}+!s>%7!v3,X!tD&!v3/S<8Q6[!sA&S<9!sl&XO2Q!sa/Z!sa8:Q!$q~%!yu2!$qc$!%[v$2O2!%[qN!&=DB2>Q!%TO$6y!#ms&PO2O3!zP&S<;!$oK'<;!$oGH!u;'Mf0Q1Nf1!sx%2Q1Mf1Q1Nf2!s7&!%Qy4!#Sa&f|O2S<<fXfTO3!#QV@Q1MfSQ!'A5'wO2S<=!t/&e!xJ0<6Q<8Q<9Q!w,&!w&2!&EL+!vi[4~Q!''9%YQ11!$IB$!vf,>!vf,>!vfC!tn$Qf0Q1X!}r$f1!'8^2Jf0Q<<fSO!%2&AQ1QQ<=!sd$e!'/[6lO2S<?!'/[,lO!#3R'm!z]3@!'/[0l!'/[3<A!'/[0!sh/!sF$B!wF&6[!{h&S<!'6v$ZfZ!|02\!sF&D!tT3E!x+Y!&FO_!#7H'!%^UD!&GHI!y?/6!y?-!&GX>!y3%S<F!ux$YQ!&GF&!#5R%!%]H,2m!|o3S<Gf0Q<Df8!yIC!s+$Si2T!%Ye%!$yL$T!#9G+<5!y:%<5!t6&!|v2?Q<@Q<AQ!x\+<CQ<EQ<FQ!tR$2jf!#y]$f7!tYI!tN3;w!#:o%w!tN'!','$Oai2U2Mb!sV$Ui2V2Ma!s2$V!#AC+~!#9C%g02lLS<HfS!{|1!ypW!&ML,54!x+EIQ1EQ!&L:$!%b?'2!wu5JQ!#`%6!%b4+S!~x%SQ!'Mq$e!#`5$!#cZ%!#h49;yfR!#<>9R!#<>5!sO'<HfR!xQ1IQ<Jf0fUfM!x17!ts,R!ts%R!ts0!#Cv%eQ;lO3eOBi2W3sfE!sb$WOB!s-~!s->!td&2o!#E\,!$2V-^Q!&~=2`Q5BQ!&}W$dQ!&|V&fGQ!&|55O3eO6i2X2T!z[%Xi2Y2T!z[%Yi2Z3Hb!ve%Zi2[3Ha!s3%[i2\2Q!sX%\i2]2Q!sX%]i2^3ROM!s3$^!u/'g!#A''!'6&+!#@q%!'6L%@f?!#MQ%2jf;!#Cg$!'8{&<!#Cf%f:f=OEQ2pQ2qf_!#PM2^O!#PM&!%S{2u!&4B$rQ19f;O2!s0&<O2fHfGfFfE!t^6DfCfBfAOOf@!sV%g02n<O2f?Q2}f>!v]0i2_2W!%/[$_i2`2MU!s2$`i2a2MI!s2$ai2b2H!&lG$!s+%0i2c4SP6!}1%ci2d2LO!s2$di2e3STK!s3$ei2f2FR!s2$fi2g1j!s1$gi2h2l!&ht$h!s+$Gi2i1!'Nn$ii2j2m!#;>$!sU%9i2k2fc!s2$ki2l1F!s1$li2m2t6!s2$mi2n2t5!s2$ni2o2t!%nH$oi2p2t!tt%pi2q3q1!'I&$qi2r2a7!s2$ri2s2a!so%si2t2a!so%ti2u3q1!#Sj$ui2v3q1!%o9$vi2w2q9!s2$wi2x2q!s|%xi2y3s!sK&yi2z3s1!u@%zi2{2s!sX%{i2|2s!sX%|i2}2s!tV%}i2~2s!tV%~i302s!tV$30i312s!uG$31i322s!uG$32i332s!tm$33i342s!tG$34i352s!tF$35i362t!sJ%6i372t!sJ%7i382t!sJ%8i392tp!s2$9i3:2g!s2%:i3;2s!s2%;i3<2r!wh$3<o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma bZ_cons : forall c d, bZ (c :: d) = bv_unsigned c :: bZ d.
Proof. reflexivity. Qed.

Lemma az_bytes : forall (d : list byte) (ra sp' gp tp t0 t1 t2 q8 q9 q10 x11 a7 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x16 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b : Z),
  bytes_at psegs m p d -> d <> [] -> 0 <= p -> p + Z.of_nat (length d) < 2^63 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists x11' x16',
      ms' = MS (mkR ra sp' gp tp t0 t1 t2 q8 q9 q10 x11' (wz (p + Z.of_nat (length d))) (wz (snd (adl_raw (bZ d) a b))) (wz (fst (adl_raw (bZ d) a b)))
                   (wz (p + Z.of_nat (length d))) x16' a7 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz PC_AZ_MOD) fc None m (seg_rom psegs))
    (MS (mkR ra sp' gp tp t0 t1 t2 q8 q9 q10 x11 (wz (p + Z.of_nat (length d))) (wz b) (wz a) (wz p) x16 a7 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_AZ_BYTES) fc None m (seg_rom psegs)).
Proof.
  induction d as [|c d IH]; intros until b; intros BY NE Hp Hl MI; [congruence|].
  cbn [length] in Hl, BY |- *. rewrite Nat2Z.inj_succ in *.
  pose proof (u8ro_read psegs m p (c :: d) 0 c (wa (p + 0)) BY eq_refl ltac:(lia) eq_refl) as RD.
  replace (p + 0) with p in RD by lia.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at psegs m (p + 1) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. exact (proj2 BY). }
  unfold PC_AZ_BYTES. do 5 zs.
  replace (wz (a + bv_unsigned c + b)) with (wz (b + (a + bv_unsigned c))) by (f_equal; lia).
  rewrite bZ_cons, adl_raw_cons.
  destruct d as [|c2 d2].
  - (* [comment removed for export] *)
    cbn [length] in *. replace (Z.succ (Z.of_nat 0)) with 1 in * by reflexivity. zs. br_false.
    apply evt_done. do 2 eexists. cbn [bZ map adl_raw fst snd]. reflexivity.
  - pose proof (Nat2Z.is_nonneg (length d2)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_true.
    replace (p + Z.succ (Z.succ (Z.of_nat (length d2)))) with (p + 1 + Z.succ (Z.of_nat (length d2))) by lia.
    apply IH; [exact BY' | discriminate | lia | lia | exact MI].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma Forall_bZ : forall d, Forall (fun b => 0 <= b < 256) (bZ d).
Proof.
  induction d as [|c d IH]; [constructor|]. rewrite bZ_cons. constructor; [|exact IH].
  pose proof (bv_unsigned_in_range 8 c) as R. change (bv_modulus 8) with 256 in R. lia.
Qed.

Lemma adl_bnd : forall d u v U V N, 0 <= u <= U -> 0 <= v <= V -> Z.of_nat (length d) <= N ->
  0 <= fst (adl_raw (bZ d) u v) <= U + 255 * N /\ 0 <= snd (adl_raw (bZ d) u v) <= V + N * (U + 255 * N).
Proof.
  intros d u v U V N Hu Hv HN.
  destruct (adl_raw_bound (bZ d) u v (Forall_bZ d) ltac:(lia) ltac:(lia)) as [H1 H2]. rewrite bZ_length in H1, H2.
  set (n := Z.of_nat (length d)) in *. assert (Hn : 0 <= n <= N) by lia.
  assert (M1 : 255 * n <= 255 * N) by lia.
  assert (M2 : n * (u + 255 * n) <= N * (U + 255 * N)) by (apply Z.mul_le_mono_nonneg; lia).
  lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_tail1 : forall (d : list byte) (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (q8 q9 x11 x16 a7 q18 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (p a b lo : Z) (j : list byte),
  rw_cells psegs m (bv_unsigned sp + -32) (az_frame s0 s1 s2 j) ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  bytes_at psegs m p d -> d <> [] -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^63 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv psegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono psegs m0 m ->
  evt psegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 q8 q9 (wz 66592) x11 (wz (Z.of_nat (length d))) (wz b) (wz a) (wz p) x16 a7 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_AZ_TAIL1) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros FR STK LO SP63 BY NE LE Hp Hl Ha Hb MI MU WM.
  destruct (adl_bnd d a b (2^32) (2^39) 15 ltac:(lia) ltac:(lia) LE) as [B1 B2].
  unfold PC_AZ_TAIL1. zs.
  eapply evt_cut.
  { eapply evt_eq; [| eapply (az_bytes d); [exact BY | exact NE | lia | lia | exact MI]]. reflexivity. }
  intros ms' (x11' & x16' & ->).
  eapply az_mod; first [exact FR | exact STK | exact MI | exact MU | exact WM | unfold RLIM; lia].
Qed.

Lemma az_tail : forall (d : list byte) (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (q8 q9 x11 x16 a7 q18 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (p a b lo : Z) (j : list byte),
  rw_cells psegs m (bv_unsigned sp + -32) (az_frame s0 s1 s2 j) ->
  stk psegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
  bytes_at psegs m p d -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^63 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv psegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono psegs m0 m ->
  evt psegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 q8 q9 (wz 66592) x11 (wz (Z.of_nat (length d))) (wz b) (wz a) (wz p) x16 a7 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_AZ_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until j. intros FR STK LO SP63 BY LE Hp Hl Ha Hb MI MU WM.
  unfold PC_AZ_TAIL. destruct d as [|c d].
  - cbn [length Z.of_nat]. zs. br_true. cbn [bZ map adl_raw fst snd].
    eapply az_mod; first [exact FR | exact STK | exact MI | exact MU | exact WM | unfold RLIM; lia].
  - pose proof (Nat2Z.is_nonneg (length d)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_false. replace (Z.succ (Z.of_nat (length d))) with (Z.of_nat (length (c :: d))) by (cbn [length]; lia).
    eapply az_tail1; first [exact FR | exact STK | exact BY | discriminate | exact MI | exact MU | exact WM | cbn [length]; lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Ltac get_x13 R := lazymatch R with TNode (TNode _ (Some _) (TNode _ (Some _) (TNode _ (Some ?v) _))) None _ => v end.
Ltac get_x14 R := lazymatch R with TNode _ None (TNode _ (Some _) (TNode _ (Some _) (TNode _ (Some ?v) _))) => v end.
Lemma TNode_eq3 : forall {A} (l l' r r' : tree A) (v v' : option A),
  l = l' -> v = v' -> r = r' -> TNode l v r = TNode l' v' r'.
Proof. intros; subst; reflexivity. Qed.
Lemma Some_eq1 : forall {A} (x y : A), x = y -> Some x = Some y.
Proof. intros; subst; reflexivity. Qed.
Lemma wz_eq1 : forall x y, x = y -> wz x = wz y.
Proof. intros; subst; reflexivity. Qed.
Lemma MS_eq2 : forall r r' (F : bvmap 5 word) (pc pc' : word) (fc : bv 32) rv (m : mem) ro,
  r = r' -> pc = pc' -> MS r F pc fc rv m ro = MS r' F pc' fc rv m ro.
Proof. intros; subst; reflexivity. Qed.
(* [comment removed for export] *)
Ltac zreg_eq :=
  lazymatch goal with
  | |- ?x = ?y =>
      first [ constr_eq x y; reflexivity
            | is_evar x; reflexivity
            | is_evar y; reflexivity
            | lazymatch goal with
              | |- MS _ _ _ _ _ _ _ = MS _ _ _ _ _ _ _ => apply MS_eq2; zreg_eq
              | |- TNode _ _ _ = TNode _ _ _ => apply TNode_eq3; zreg_eq
              | |- Some _ = Some _ => apply Some_eq1; zreg_eq
              | |- Z_to_bv _ _ = Z_to_bv _ _ => apply wz_eq1;
                   first [ lia
                         | lazymatch goal with |- ?u = ?v => is_Zlit u; first [is_Zlit v | unfold v] end; reflexivity
                         | cbn [fst snd adl_raw map bZ app]; lia ]
              | |- mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ => unfold mkR; zreg_eq
              | |- _ = mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => unfold mkR; zreg_eq
              end ]
  end.
(* [comment removed for export] *)
Ltac set_acc A B :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    let va := get_x14 R in let vb := get_x13 R in
    replace va with (wz A) by (cbn [bZ map adl_raw fst snd]; f_equal; lia);
    replace vb with (wz B) by (cbn [bZ map adl_raw fst snd]; f_equal; lia) end.

(* [comment removed for export] *)
Ltac az_rd BY p i :=
  let RD := fresh "RD" in
  pose proof (u8ro_read psegs _ p _ i _ (wa (p + i)) BY eq_refl ltac:(lia) eq_refl) as RD;
  try (replace (p + 0) with p in RD by lia).

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_blk16 : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (ra sp' gp tp t0 t1 t2 q8 q9 q10 x16 x17 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b n : Z),
  bytes_at psegs m p (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  0 <= p -> p + 16 < 2^63 -> mem_inv psegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt psegs (fun ms' => exists x16' x17' t0' t1',
      ms' = MS (mkR ra sp' gp tp t0' t1' t2 q8 q9 q10 (wz 15) (wz (n - 16)) (wz (snd ab)) (wz (fst ab)) (wz (p + 16)) x16' x17' q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz 0x1a654) fc None m (seg_rom psegs))
    (MS (mkR ra sp' gp tp t0 t1 t2 q8 q9 q10 (wz 15) (wz n) (wz b) (wz a) (wz p) x16 x17 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_AZ_DO16) fc None m (seg_rom psegs)).
Proof.
  intros until n; intros BY Hp Hl MI. cbv zeta.
  az_rd BY p 0. az_rd BY p 1. az_rd BY p 2. az_rd BY p 3. az_rd BY p 4. az_rd BY p 5. az_rd BY p 6. az_rd BY p 7.
  az_rd BY p 8. az_rd BY p 9. az_rd BY p 10. az_rd BY p 11. az_rd BY p 12. az_rd BY p 13. az_rd BY p 14. az_rd BY p 15.
  unfold PC_AZ_DO16. do 50 zs. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 4 eexists. zreg_eq.
Qed.

(* [comment removed for export] *)
Lemma firstn_blk : forall (q : nat) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (d : list byte),
  firstn (S q * 16) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::d)
  = [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15] ++ firstn (q * 16) d.
Proof. reflexivity. Qed.
Lemma firstn_blk0 : forall (d : list byte), firstn (0 * 16) d = [].
Proof. reflexivity. Qed.
Lemma bZ_app : forall xs ys, bZ (xs ++ ys) = bZ xs ++ bZ ys.
Proof. intros. unfold bZ. apply map_app. Qed.

(* [comment removed for export] *)
Lemma az_do16 : forall (q : nat) (d : list byte)
    (ra sp' gp tp t0 t1 t2 q8 q9 q10 x16 x17 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b n : Z),
  bytes_at psegs m p d -> (1 <= q)%nat -> 16 * Z.of_nat q <= Z.of_nat (length d) -> Z.of_nat (length d) = n -> n < 16 * Z.of_nat q + 16 ->
  0 <= p -> p + n < 2^63 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists x16' x17' t0' t1',
      ms' = MS (mkR ra sp' gp tp t0' t1' t2 q8 q9 q10 (wz 15) (wz (n - 16 * Z.of_nat q))
                   (wz (snd (adl_raw (bZ (firstn (q * 16) d)) a b))) (wz (fst (adl_raw (bZ (firstn (q * 16) d)) a b)))
                   (wz (p + 16 * Z.of_nat q)) x16' x17' q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz PC_AZ_TAIL) fc None m (seg_rom psegs))
    (MS (mkR ra sp' gp tp t0 t1 t2 q8 q9 q10 (wz 15) (wz n) (wz b) (wz a) (wz p) x16 x17 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_AZ_DO16) fc None m (seg_rom psegs)).
Proof.
  induction q as [|q IH]; intros until n; intros BY Hq Hlo Hn Hhi Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hn. rewrite !Nat2Z.inj_succ in Hlo, Hn.
  assert (BY' : bytes_at psegs m (p + 16) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at psegs m p ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H. exact H. }
  rewrite firstn_blk, bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_blk16; [exact BY | lia | lia | exact MI] |].
  intros ms' (x16' & x17' & t0' & t1' & ->).
  zs. destruct (Nat.eq_dec q 0) as [->|NZ].
  - br_false. rewrite firstn_blk0. cbn [bZ map adl_raw]. apply evt_done. do 4 eexists. zreg_eq.
  - br_true.
    lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
      let va := get_x14 R in let vb := get_x13 R in
      lazymatch va with Z_to_bv _ ?A => lazymatch vb with Z_to_bv _ ?B =>
        eapply evt_mono; [eapply (IH d) with (p := p + 16) (a := A) (b := B) (n := n - 16);
                          [exact BY' | lia | lia | lia | lia | lia | lia | exact MI] |] end end end.
    intros ms' (x16'' & x17'' & t0'' & t1'' & ->). do 4 eexists. zreg_eq.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_iblk16 : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (ra sp' gp tp t0 t1 t2 q8 q9 q10 q11 q12 q15 q16 q17 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b e : Z),
  bytes_at psegs m p (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  0 <= p -> p + 16 < 2^63 -> mem_inv psegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt psegs (fun ms' => exists q8' q9' q18' t6',
      ms' = MS (mkR ra sp' gp tp t0 t1 t2 q8' q9' q10 q11 q12 (wz (snd ab)) (wz (fst ab)) q15 q16 q17 q18' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 (wz e) (wz (p + 16)) t6')
               F (wz 0x1a528) fc None m (seg_rom psegs))
    (MS (mkR ra sp' gp tp t0 t1 t2 q8 q9 q10 q11 q12 (wz b) (wz a) q15 q16 q17 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 (wz e) (wz p) t6)
        F (wz PC_AZ_IN16) fc None m (seg_rom psegs)).
Proof.
  intros until e; intros BY Hp Hl MI. cbv zeta.
  az_rd BY p 0. az_rd BY p 1. az_rd BY p 2. az_rd BY p 3. az_rd BY p 4. az_rd BY p 5. az_rd BY p 6. az_rd BY p 7.
  az_rd BY p 8. az_rd BY p 9. az_rd BY p 10. az_rd BY p 11. az_rd BY p 12. az_rd BY p 13. az_rd BY p 14. az_rd BY p 15.
  unfold PC_AZ_IN16. do 49 zs. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 4 eexists. zreg_eq.
Qed.

(* [comment removed for export] *)
Lemma az_in16 : forall (j : nat) (d : list byte)
    (ra sp' gp tp t0 t1 t2 q8 q9 q10 q11 q12 q15 q16 q17 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b : Z),
  bytes_at psegs m p d -> (1 <= j)%nat -> 16 * Z.of_nat j <= Z.of_nat (length d) ->
  0 <= p -> p + Z.of_nat (length d) < 2^63 -> mem_inv psegs m ->
  evt psegs (fun ms' => exists q8' q9' q18' t6',
      ms' = MS (mkR ra sp' gp tp t0 t1 t2 q8' q9' q10 q11 q12
                   (wz (snd (adl_raw (bZ (firstn (j * 16) d)) a b))) (wz (fst (adl_raw (bZ (firstn (j * 16) d)) a b)))
                   q15 q16 q17 q18' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 (wz (p + 16 * Z.of_nat j)) (wz (p + 16 * Z.of_nat j)) t6')
               F (wz 0x1a52c) fc None m (seg_rom psegs))
    (MS (mkR ra sp' gp tp t0 t1 t2 q8 q9 q10 q11 q12 (wz b) (wz a) q15 q16 q17 q18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 (wz (p + 16 * Z.of_nat j)) (wz p) t6)
        F (wz PC_AZ_IN16) fc None m (seg_rom psegs)).
Proof.
  induction j as [|j IH]; intros until b; intros BY Hj Hlo Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at psegs m (p + 16) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at psegs m p ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H. exact H. }
  rewrite firstn_blk, bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_iblk16; [exact BY | lia | lia | exact MI] |].
  intros ms' (q8' & q9' & q18' & t6' & ->).
  zs. destruct (Nat.eq_dec j 0) as [->|NZ].
  - br_false. rewrite firstn_blk0. cbn [bZ map adl_raw]. apply evt_done. do 4 eexists. zreg_eq.
  - br_true.
    lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
      let va := get_x14 R in let vb := get_x13 R in
      lazymatch va with Z_to_bv _ ?A => lazymatch vb with Z_to_bv _ ?B =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (p := p + 16) (a := A) (b := B);
                          [exact BY' | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end end.
    intros ms' (q8'' & q9'' & q18'' & t6'' & ->). do 4 eexists. zreg_eq.
Qed.

