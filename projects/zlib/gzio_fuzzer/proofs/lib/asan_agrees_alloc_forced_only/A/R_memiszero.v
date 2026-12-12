(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/A/R_memiszero.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 247 lines of code is new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Walk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_small R_m2s R_thread R_cache_defs R_prim_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_R_memiszero () := KReplay.lz_vm "##p5I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z7div_mod!sG<3add!tt>Z02!sa<>pow_pos_nonneg!twG1!ss<2lt!tU@!s`?e!uT=powI!s}+4Init5Logic4True00!s_<:pow!uN4!sf-2eq01!t$29Datatypes:comparison!t2>7!sL%eK!sm;4list01I4!sg&9micromega:ZM!s1';!s|%Proof00I!srA0K!sr56VarMap1t!uG/!wH60I!sb?!t$75Tauto8GFormula07!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!yE@CZ!sT$Checker_sou!vk?bool!#4t-!sF81I!|0;0!tZA=!tZ0C!yu<4f!x`5!t3%5Fals!}~?3mul!sC=div!sC<6modulo!sF<=mod_pos_bound!u369SatDivModCZ_mod!#3U%!s,&!sWCdiv!sW1!yVI5!vE83and00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only3Lib8StepFast;sf_evt_step!t,m6ImageA5asegsC:!s}g1A;R_memiszero2MZ4mz_Q!u%m5Frame3mkRC!#>T?7Z_to_b!z5=3sub!siA;bv_unsigned!}P<6option02!uYi6Common8PropExec7seg_romK!#A9C1!uCAD!v-&_obligation_1K4ELinuxProcessSemantics5Riscv5Instr5instr05!sRG;branch_cond05!zfnMState2MS!tTA7Prelude4tree02!sSO1!xPD1C!suH6bv_ltuI!suC0!su;?!s<2>!t,$!sE+:fetch_word!#8}A2!t0Z8is_ecall!#:M<prod00I!yUM!#:y=!sr$!v{CDecodeC:d!s-$_any!#6cu8sf_cong!{~<!vWB>machine_result01I!snY=!sn'state00!~8A6bv_add!z\I4sext!vYv<sf_!~[&pc!#6r;8ltb_spec!yp<8BoolSpec!#?Q>ltb!u9m4Exec3evtC!#=g66eq_sym!sB88eq_ind_r!#@i<ltb_lt!#J&?3!sD@2!#GfE8!#G;D5!sIE2!#7Us<!#<'&_lit!#N:A!u^7!#N::2!#C$C5Psatz06!sOK2!tl<3nat!sEC1!u2N!#L/E3!#EWH3!y0F5!sJF3!t`E7!uWN3!|U<ind!#E9y6mz_end!}=Age!x|K4!v0>3Pol!#>j-!#Tm53!t6K5!sOK7!#BZS6C!|}<negb!#7G=e!#7G$!#6{=eb!xQ85proj2!#N+'4Bool!s'$=negb_true_iff!sG6>!sG$fals!sH%!#Gow5v_su!#9,m7ZBridgeBinr64_!#5A-!t3u6zr!t#$!xu@3Sem5alu64!#IMGaluop!#K}{alu_sub!#K#M:!#CW}TC3!#Ax$7tactics<f_equal_help!#3><of_nat!sF=to!sF$!}}5;ZifyClasses;rew_iff_re!#QD=max!snB5mkrel!#?p8!t,%fl!siEappI!#:l?!#\968ZifyInst@!v0%_!uo%_eq!#3P<max!#Cq6!#]J%or!#cOG6!#:;D4!#9Ky7mz_tai!vqC6!vq$2!sLB3inj!vv?7Inj_Z_Z!vK3Peano2l!#__54Znat5Nat2Z6inj_le".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Definition memiszero_entry : Z := 0x69dd4.

Lemma land_m8 : forall x, (0 <= x < 2^64)%Z -> Z.land x 18446744073709551608 = (x / 8 * 8)%Z.
Proof.
  intros x Hx. change 18446744073709551608%Z with (Z.land (Z.ones 64) (Z.lnot (Z.ones 3))).
  rewrite Z.land_assoc, (Z.land_ones x 64) by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma skipn_repeat_P : forall {X} (x : X) k n, skipn k (repeat x n) = repeat x (n - k).
Proof. intros X x k. induction k as [|k IH]; intros [|n]; cbn; auto. Qed.

Lemma firstn_repeat_P : forall {X} (x : X) k n, firstn k (repeat x n) = repeat x (Nat.min k n).
Proof. intros X x k. induction k as [|k IH]; intros [|n]; cbn; auto. f_equal. apply IH. Qed.

Lemma zero_read : forall (m : mem) beg size p (n : nat),
  bytes_at asegs m beg (repeat z8 (Z.to_nat size)) -> (beg <= p)%Z -> (p + Z.of_nat n <= beg + size)%Z ->
  ov_read_bytes asegs m (Z_to_bv 64 p) n = Some (repeat z8 n).
Proof.
  intros m beg size p n ZB H1 H2.
  pose proof (bytes_at_ov_read asegs m beg _ (Z.to_nat (p - beg)) n ZB ltac:(rewrite repeat_length; lia)) as R.
  replace (beg + Z.of_nat (Z.to_nat (p - beg)))%Z with p in R by lia. unfold wa in R. rewrite R. f_equal.
  rewrite skipn_repeat_P, firstn_repeat_P. f_equal. lia.
Qed.

Section MZ.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m0 m : mem) (beg size lo : Z) (junk : list byte).
Hypothesis Hsz : (0 <= size <= 2^40)%Z.
Hypothesis Hbeg : (0 <= beg)%Z.
Hypothesis Hend : (beg + size + 8 <= 2^64)%Z.
Hypothesis ZB : bytes_at asegs m beg (repeat z8 (Z.to_nat size)).
Hypothesis FR : rw_cells asegs m (bv_unsigned sp - 16) [CB 8 junk; C8 ra].
Hypothesis ST : stk asegs m lo (bv_unsigned sp - 16).
Hypothesis HLO : (0 <= lo <= bv_unsigned sp - 16)%Z.
Hypothesis MU : munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m0 m.
Hypothesis WM : wmono asegs m0 m.
Hypothesis MI : mem_inv asegs m.

Definition mz_Q : machine_state -> Prop :=
  frame_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 [(bv_unsigned sp - 16, bv_unsigned sp)]%Z lo m0.

Lemma mz_end : forall t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  evt asegs mz_Q
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x69e60) fc None m (seg_rom asegs)).
Proof.
  intros. clear ZB.
  zhide.
  do 3 zstep.
  replace (bv_unsigned sp - 16 + 16)%Z with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned.
  pose proof FR as FR'. pose proof ST as ST'.
  release_frame FR' ST' (bv_unsigned sp).
  zstep.
  finish.
Qed.

Lemma mz_tail : forall (k : nat) q t0 t1 t2 a0 a3 a5 a6 a7 t3 t4 t5 t6,
  (beg <= q)%Z -> (q + Z.of_nat k = beg + size)%Z -> (1 <= k)%nat ->
  evt asegs mz_Q
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 0) (Z_to_bv 64 q) a3
             (Z_to_bv 64 (Z.of_nat k)) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x69e4c) fc None m (seg_rom asegs)).
Proof.
  induction k as [|k IH]; intros q t0 t1 t2 a0 a3 a5 a6 a7 t3 t4 t5 t6 H1 H2 H3; [lia|].
  pose proof (zero_read m beg size q 1 ZB H1 ltac:(lia)) as RD.
  change (repeat z8 1) with [Z_to_bv 8 0] in RD.
  zhide.
  zstep. clear RD.
  do 4 zstep.
  destruct k as [|k].
  - ifF. eapply mz_end.
  - ifT.
    replace (Z.of_nat (S (S k)) + -1)%Z with (Z.of_nat (S k)) by lia.
    eapply (IH (q + 1)%Z); lia.
Qed.

Lemma mz_t64f80 : forall t0 t1 t2 a3 a5 a6 a7 t3 t4 t5 t6,
  evt asegs mz_Q
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 beg) (Z_to_bv 64 0)
             (Z_to_bv 64 ((beg + size) / 8 * 8)) a3 (Z_to_bv 64 (beg + size)) a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x69e40) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_R_memiszero ()) [] "#%f5p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%@g002;g002\S1;p,3begp,4sizeO2S1<g0039S1=Q!t/%>g003WS1?Q1=!tY$!tQ&@!s6'!tl&4?S1A!sG/BO1S1CO1!s4%DO2S1Eg004dS1Fg005@S1GQ1@O2S1Hg005^S1IQ1GQ1DO2Q1FQ1Gg006:S1JQ1@!s<$S1KO2pB1!vO$L!s/'MQ!s^&!sq$Ng006WS1Og0073S1P!sc%f1O3pB0000i202HapB0120S1QQ1NQ1O!si'!t-+pB1!sF$RQ1?Q!ub&!w#$SO2S1TQ1H!sY'S!t|'Q!tw&!sH$U!tw,V!s/'W!t:'!tb%S!tb,!t\'X!t\1U!t\3Yf1g007WS1Zg0081g008W!ur'O2Q1HeS1[O1Q1Vf4Q!s0%Lg0098S1\g009XS1]O1g00:DS1^Q!s3'dS1_g00;BS1`!s8$;`S1aQ!s3&<>g00<bS1b!s8'=MS1cg00=lS1dQ1dg00>LS1eg00>lS1fQ!sQ&Q1cQ!sG$Q!sB$?PS1gQ1`g00@;S1hQ1`Q1>O2S1ig00@^S1jQ!s<&GO2S1kO4g00AES1lO7O6g00Ae!t%,!zl$mg00BGf0f2Q!v2$C9S1ng00CYS1oO2g00D9S1pQ!s;$DSf0f!vF$oO3dg00E?!t;%f1O3O4S1qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1p!u:%Q1GO3g00E^!ww%f0i247__arith!sR$4i257__sat15!s7$5i26!s7&3!s7$6i27!s7&2!s7$7!s='8!s=&4!s7$8!se%O!tL+<Q1;g00F;S1rQ!}f$FX!s<$!vy$s!u|$G5!s8,tO2!t{$GU!s:%Q1EQ1MQ1QQ1RQ1TQ1WQ1XQ1Yg00H<!s],u!zU'<O2S1v!s4'!sB$w!s4'tO2S1x!zt+!{^$yg00Hm!so,zQ1vQ!sY,s!{L-!sV${f3!zz$S1|Q1Vf6!{/'Q1\!zp$Q!zx&Q1_!xy&!zi%Q!z79Q!z2$Q1kg00I^S1}Q1iO4Q1lO7Q1mQ1q!x[%!xO%!xF'F!uR'f0!x,'9!wL&!w]%9!wL%!wo/!wd/i2:!sU&!s=%:!s[%!w>$JES1~Q1x!t4$t!v3%20!wm$J`S21g00L?S22g00MVS23g00O2p,2rag00PFS24Q19g00PlS25g00QIS26Q19p,2spO2Q1=Q16O1O2O2S27p,2gpp,2tpf<f;f:p,2s0p,2s1Q!so$!#8O$O2S28!s7%!}3%29!s4'rQ1s!ts&:O2S2;f!sA+<O2S2<f8f7f6p,2s2p,2s3p,2s4p,2s5p,2s!s?$7p,2s8p,2s9p,3s10!s+$1f5f4f3f2OOp,1F!s|'=Q!#;D3Q!#9Q%!s/%!s%+!sA/A!#9o&2=O1S2>!#9o$!s$/S2?!s,%@O1S2A!s=,BO2S2Cp,2fcg00R3S2DQ1:O1S2Ep,1mg00RUS2FQ22O1g00T3S2GQ11Q17O1S2H!u$$!t_/2!s54!s>8!s22C!t[%I!u#/J!u:3!s$3S2Kg00TVS2LQ2HQ2KO2O3S2Mg00UIS2Ng00V5Q!t}&BO1S2O!w#&2=!sf%PQ2LQ!s<%!t=$2O3Q2G!s8&1CO1!sF-I!sF,11Q2>O1S2Q!sN$!v$$R!sQ$QQ2R!tT%SO4S2T!sF$4O1S2Ug00VgS2Vg00X;S2WQ1:Q!s+@g00Xh!wR&Xg00YUS2YQ1:f2O2Q2XO4Q!s5%8O2S2Z!s8/!zi$[!sr'X!s<%!zI$!s`&S2\!sS'!|1$O2S2]!tP1!s\-3!t>0Q29O2!sL43s11!sM&O4S2^!t,-raO2S2_!u]7!se&f6!tf+`!tE,1O2S2a!t^69!sT+b!ui+!}D$c!u9<5!sY+d!sW&9O2S2e!tW34!sN+fO4O4O4Q2E!wl=!s\'!vu,g!tA,0O2S2h!tZ68!sT+i!vD-t!wK$j!u8<!th,k!wN';O2S2l!t[3!ua,m!u7%!sS%7O2S2n!u<>p,2s!yp1Q28!xX90!xX-o!tE&!t[$p!t$<!xP,q!t''!wy$r!u53!z''S2s!wH%O4p,1FQ1n!{y%Z7S2tQ19Q2;Q28O3S2u!#6:<AQ!#5M$!#3:-vO2S2w!sZ4AQ!#5l-xO2S2yn010!s#$20000S2zp,2fcQ!#5p$Q!#5k%O7!#B\$ZdS2{Q10Q2HO1S2|O1S2}Q2YQ2|Q2MO2S2~O2Q1pQ2}g00[FS30Q22Q2CO2Q2~O3dQ1Z!#C1$\HS31O2S3!sU$!s9%hS33Q2MO1Q31!sR&2{g00]hg00^HS34Q1`O2S35O1S36Q2YQ35g00_4S37Q!sD$Q2TQ2UO4O2S38!tY%36g00_TS39!t&&8!#DJ$`ES3!#MD%aaS3;g00biS3<Q2V!{t=!s+%sQ2e!yZ&pQ!#3m$]Q!~n%!~a2gQ2aQ!}y-=O2S3=!sD'dQ2[Q!{%%!}<E!#5T$S3>Q2hQ!|e%!|X+kQ2lQ2`!sm%!{g+oQ!#34+qQ2rQ!~O'!z,%f0!xY9O2i2;1ypB012;!zR%Q2ug00d0S3?!zU$Cg00dUS3@Q2Q!s7$SO3O3Q!sD'!z7&2UO2S3AO3!yz-101Q2zg00e@S3BQ2uQ2BQ2vQ2xQ2UQ2QQ2S!y:$`Q!{'$3C!s4'xO2O9O4g00f`Q2:!#@d&g00gBS3DQ1F!s<-S3EQ1I!s4%Q2:O2S3Fg00gfS3G!sM0HO3Q3HQ1nQ3DQ3EQ!sM$hCS3I!zv$3!x{F`!w+$!#:7+>O2S3J!y,A!xC+[!xC&K!y>2@O2S3L!y>,3=Q3>!y>Ip!sy&M!y><!sQ+!{'%S3N!yO5!tT$?O2S3O!s<'!yY%g!#4`/!#35:O3f1Q3Eg00iVS3PQ1nQ2uQ1og00j2S3Q!xA$:Q1`!~\%Q3Gf0Q26!yL$8O2S3RO2S3SQ1oO3i2<1z!zL$<Q!s`$!xF&!sc-Q2:f0O2S3T!sX$!sS&1`!s%$~!t2,1!sL%U!sL$Q1Ff2f1O2S3!#Tq%Q1F!sI%!sX,!sG&W!s~&1000S3XQ3V!sI,3f2O2S3Y!sI-g00jP!sq%f0n20!{f'12!s-%0i2=1m!tu$=i2>1n!s1$>S3Z!u'&3XpB112=!s+$>S3[f0!zv+Q1uQ1yQ1zQ1{!uZ'!#MO0g00k0S3\!#T9$kNS3]Q1`!tu%^f!#Mn'O4S3_Q!#U^+klS3`!#Mx8!#N7=g00lPS3a!s1%m3S3b!ta$3O2S3cQ1iO3S3dQ1}Q!s?&!#\0%2S3e!#Ne%S3fQ2DQ1dO1Q3fO8!#Nu:i2?4__x1!vL$?i2@4__x2!s4$@!v$'FQ1rf0!#L>$3gf1!#Z\%rf1!s:&hf2!#Ym/?!s+$@f0!v|'sf4O!#T`$4!#Od-O3i2A1H!s3$AQ3Rg00mVS3i!s]'!#S^+!wg1|Q1Vp-0!tn%g00o4S3jQ1]g00oTS3kg010@S3l!sD$10iS3m!s1%1RS3nQ!s%$g0121S3oO1O1S3pO1S3qO2S3rQ!s^$Q!sY$!sQ$o!vx%s!s9'oO2S3tO3O3S3ug012PS3vO2!yH'O3!#Ss'!xy,Q!xtX13<S3w!tC$!s+%cQ3eO3S3x!xr$g013_S3y!#[G&!#Ok7!s%~!s%d8O1!s$eS3z!sKE!s$3S3{O2S3|!|<+}!|<,!wpUQ1kQ3yQ3c!su+~!suBg014FS40!t9\!~F+41g014jS42!s[7f4O6O7!t[+!t?:3~!tBA3cQ1}g015N!tP$!z+%@O2Q19O3S43!tZ&O7O8O8!#3r<!#3j$!#3b$i2B4__p!#3~$B!~'+Q1IQ1;Q1;f0f1O2S44Q1>O2Q3{O2!#^;$!#4,$~!s3&3O2S45f4!s:%45Q1Ff3Q1UO2!#^`0!#4K4!s+$Bf0Q1I!#l8%Q1=Q!yb$2S46!s:&!#lY'Hendp,4H!s4$3HszO6!#4~,!#]j;O2S47O6!#<v&;O2S48Q3iQ2:!#55I!wF$!#53$161S49Q3tQ3k!#4T&t!#4W,!s%%qO1S4:O1S4;!uB%<O3Q3vO2O2!so%!sd-!sa$4:O2S4=Q3u!sO&S4>!sP&!s/+!sY3;O2!#5~0pO2S4?Q3s!#F4$!#5f/!s$%!#5l+\!sX$^f1Q!#<3$!x3$@O4S4A!#6-B!}S^!#6@$!#;v$!#^7%2S4B!#6P$4C!|^+D!~hf!#d\'S4E!su,~!|'$!t+_!#>3$4B!#eb&!sr`!v/$4CQ1iO3!v@$!#5d'4F!uzf!tt+S4G!suC!#4F941Q!#5,95!#5,F!y+Gd!#iM'!w>F!#5?+S4H!#5B$!#5FLC4__x!s:%C!#5L3`!#lH&;!#GE%4IO2S4J!#lb'f!#5#1Q1FQ3hf3!#5m%;Q1;f4!s5%!#6-&S4K!sb&5O2S4LQ1~Q4Lf7!#6>,Q1rf5!#CK$4M!#C]$4M!#6=>!#6I<C!#6O'46!#{g/Q1sf2f6!#6B79!#6BHO6!#K]+48Q3RO2S4NQ1oO3e!s@&2u!s5%O4!s7&1oQ2uO3g016]S4O!s9&1nQ!#Q>L3>Q3J!#Q>$3L!#Q4I!#Qn$S4P!#Q41BO2S4Q!sO'dQ3OQ3K!#Q4G3=!sy&R!#Q4:3M!#P{9AO2S4S!#P{/!#QO$O4O4S4T!#^`+f0Q2wQ!#]Q2!#Q?:i2D1b!{&$DS4Ug0179S4VfAf@f?Q28Q2;f>Q2<f=!#pM$f9f8f7O>!wAN2g!un'Q3O!wA@3M!w0+!ua,dQ3J!ua+!v~94P!vm<K!vm4!#V6+!vc%>!vc,W!#Tc$w!vJ;eQ2uf0!#>l%Ai2E2C!#A'$Ef0O1Q3FQ!#Tz'31Q!#Tu5SQ31!#T-'!#T[8T!sI/1!#TQ1U!sC$Q1If1f2O2S4X!#3H&I!#BC$!sO'W!sl&1000S4YQ4X!s@'Y!s@-g018W!#T6>!tU$;i2F1x!s1$FS4!#T1&4YpB112;!s+$FS4!#T1P!#MeaQ3cQ3yQ3a!s2$eQ1iO!#7v&S4\!#9B+\!#7wHS4]!#7`'f0Q3hO2!w&$Q1rf!#7'$S4^!#Rt6S4_f0Q1s!um%!#Rw:!yE%Q3RQ47O6Q!#DcU!#Df&!#CB+4=Q!#Rr&97S4!#SC$19!s-&:!#AK+aQ3rO3S4b!s_'?Q3tO3S4c!#Cd+!#DO%!#Ee/g01:_!s-%;H!tR$>O2!sa&d!sr'<Q4?!sm+S4eO2S4f!su'f!u&4<!u32Q4bQ!#T+%4g!#EAI!s+$!#Z@%f2!#EL%4O2S4hO4S4if1Q!#EV$j!#EVY!#DcD!#D6,!#?}FbQ1`Q2=O2S4k!zc+lO8S4m!#Dqa4B!#A-/S4n!#B{Zl!#B{:6O6S4oO7S4p!tyaCQ1j!#I/&!}m$1iQ3cO3Q4k!}r+!u4D!#FJC!#Eu,!#C\$S4q!#CaN!#CY$i2G4__x4!s4$G!#Cg$S4r!}I3!#CY$4!$<8&4s!#73+3Q3hO2S4t!#C/%6O2S4uQ!$3x%;f!#RE%;Q1rQ1>f3O2f6O2O3!#D/+6f5!#D/-!#D+%!#Cw26!#4L%v!#Cw%v!#CwJ!#C}<G!#D'$S4wf0Q20Q1t!#D133f6f:f;!#D50O;!#5R,!#D/F4NQ31!#C|/!s5$!#C|'31Q2uO3Q!#Cw$31Q4UQ21!#?\%!#=B&y!#=B6Q2GQ!$,nDA!s%4!sJ;3!#\W%4xO1S4y!#\g'4!#]DCS4{Q!$,q$4{O2O3S4|Q2Ng01<!ts%OQ!$,W-!sv$!$,W/!t@%}!sI&4}!sD+Q!sD$yO1S4~!$,M%4~!t0$50O4S51Q2UQ2V!vF'!#|%%1<cS52Q!#|++<O3O1S53Q!#{U5!#{X$@O1S54!uF+55O2S56!#{]157!#{];Q!#{H'4|O2S5!#ym%2}Q!#{C%yO2Q58O3dQ!#{3&Q33Q4|O!#{-,!#zl&Q!#zg'!uW$O4O2S59!sx%36Q39!s^%59!su$:Q1:Q3;Q!#zS$!#GI$!#w|<!#@z$!vH%Q5!#wT'yQ!#wm'50!#wm-yQ!#wb557Q3BQ53Q2xQ2vQ55!#w]%50Q!#wR'55!#wR&1=AQ1<Q2:O2Q3D!~4$!s4%S5:!#wX$!$8r$5;g01=c!sD,<O3Q5<!vI$DQ5:Q5;!#LyNMQ4S!#w9-CO2S5=!#M'H3O!#L0$5>!#M'1EO2S5?!#I'+4QQ4R!#M'HL!sy&@!#w9C!#O%%S5A!#M<9DO2S5B!s<'qQ2rQ4PO!#w9-!zi;O3f1Q5:!#I8%53Q1o!#I8552!#w2/!wc$CO2O1S5D!#vZ-!s`%1<!s`1TO1S5E!sN-g01>@S5F!t+/!xd,GO1S5H!sU$S5I!sJ'G!{}$S5J!#9d%5JQ5I!#IF'>[Q5GO1Q4ZQ!#Ha%!tT$!#H^4!#Ha4!#`@D!#Ha@x!#Ha+4B!#u/$5K!#@%&5L!#=/'5L!#<zN!t~-IQ44Q4^!#Xu&!#Lr%5MQ1rf3!#;O$5N!#Hu6!#:|$!#Hx%!#g2,f4O4!#I#<O4Q5CQ3i!v_$!#HyT49Q4gQ4e!#H-/!#fg'!#G-&4bO3O3!sM%!#Fx,!#Ft14if!s1+@f4!#z@+O4!#e<}x!x'+O!#B4+!#F2b!#Nx/b!t<$BO2S5P!yH&Q!tC+R!#CsC!#Ei`3x!#Ei55P!#EiP!#ssD!#sF,!#HL95O!twE!#c8/O8O8S5S!#FWT!#FO-!zt3!#E&$44O2Q!#FH-1Q5NO2S5TQ!#F>-3f4O2S5U!#FA+5!#FA44f5O2S5V!#FD,!#c@$!#dN'6f7O2S5W!#F<$5W!#F<k!#F9&!~P43f;f?f@!#F9[!#TkHQ4rQ!#Gf?!tSa!#8|-48Q!#9x&X!#dt/53!#dt453!#Gv'!#doR4RQ5!#`T%5?!#>jH!#?L%S5Y!#>j1GO2S5Z!sO'dQ5BQ5!#_m%S5[!#>mA4Q!s|&\!#>m:5@!sp%]!#>_5FO2S5^!#>_/!#?3$!sY%_!#du2!#Fi2!#>{:!|b$DS5`Q4VfFfEfD!#dk%CQ2<fB!#d~$f>f=f<!#dkO4P!ug'Q5B!w=@5@!w++!uW,dQ5=!uW+!vw95Y!vf<>!#BD3!#Ch+!#B:$R!vY,a!#dkC53!#dk-H2C!#HB$Hf0O1Q5;!#BY+!#dk75D!#dk3!#B?0E!sF/!#B2+H!#Af%b!#Aw+!#B0$c!#Aw&cQ5b!#Aw'?<!#Aw$3ZQ3!#Aw~!#Aw5!$7l$!#:-$eQ4B!#cZ+5d!#At+d!#AtYFQ3gQ5!#rx%3h!#tM$3O2S5e!#Aj>!#6=/!$7d$!#Ajf!tg,!$$+'!$625!$#D,!#A3&3!#A3N!w6@5Q!w6$x!#>$I!#?v,!#<i$!wLMS5f!wO04^!#<V$5T!#;s%5e!#;j-5!#;j+5V!#;a%V!#;aD!x%2S5g!#Fp56!#ZU37!x<-!#;Bg!xH3!$-d0!#gc+=!#gc-!$-O44=Q4c!#g;5!|}q!$+['!#ECC!#e2+!#b1$!xmOhQ!}>24IO2Q4tQ4K!#AI0rf!$5;$S5i!xg&i!xgVj!$BL&!#?Z,!xg_!#67%X!#`>/53!#`>4!#?F,31Q5`Q3Q!#\f$?^Q2<Q2;O2Q1:!sV$:f0!$Q~&5!#X#+kO2S5l!#<=&!#843:!sY+f0Q48!yM$!sU+<!#9'3:!t0/f0!sU31ZQ1:Q5lO2Q48g01A:S5mQ2:g01B_S5n!{QE5hQ!w387f<!w3Z2O6Q5CQ5mQ1<Q5n!#6FD5fQ!~G8!tQa!v\25C!w4/eg01D8g01D`S5o!xG&3S5pg01EL!xW'!sl+5pQ5lQ1:eO3!#f>+!#BH%56!#f>M!#f;7!$Du1!s>5!s5%!$E5'S5q!#eu,5rO!#f025s!s95t!#fC%5t!#e9$ug01FjQ5o!#f$%!#ex'1=Q!sf$!#fC+!sA0r!sA0!#fy-!td$2O3O4S5v!#f:%!#B~%!#G7,!#FQ1!#FG/Y!{3+!#FO+!$ru7AQ!#fN+O2S5w!#f:E5uO2S5x!#f:156O2Q5x!#f:25u!#f:Av!#f:'y!#f:-!s^$5yO3dg01GVQ1!#f?0!#F94!#FE/AQ5B!#GO%^!#GO@\!#KU1HO2S5z!sJ'dQ5?!#Ja%!#cAC!#M$%S5{!#Gj;Y!#Gj4Z!w|2f0O2S5|!#Lr'!#c0&w!$aw<I1tpB012I!|l%f0O5g01I2Q1`Q!}o'O1S5}Q5}Q5kg01IOS5~g01IoS60Q5kO1S61O1S62!#he%1:!#G6&}O2g01JOS6!%%Z&5kQ62!%%h'!sv$K:S64Q1GQ5kO2S65O3g01KWS66!#;/&p!#<3%`f!$+v$F!s9-!$#?$L<!s9%f1f0O3O!$/r$;!sS%S67Q5kQ5k!#jT&!t5$8Q62Q65g01LZS69g01M?S6:!#<M+5~Q5~!tB0!s1,6:!sr'~f0O1!#la%FQ61Q65Q69Q1`Q!sr+60!sa/!sz$Q!ug$f0!s_'g01M^!ts&68O<S6;O<S6<O<g01NK!v;,=g01NmS6>Q1~!%%R%!s?%?!vp&65Q5kO3!#x''5kQ1G!|%%!sD%1GO3O2O2S6@!s5$`!#8X-p-0!$+\B!s;$4aQ4?O3Q3t!#B53!$&D74hf2!#H<+!$&7&6!#BUBg01OGS6B!#A}8!$#g9o!#C3Ab!uO$4O2S6CQ1jg01OkS6D!sB$xQ5KO3S6E!#^_'!$D4W6EQ3yQ1!$'&&!$%H:7O6!t1$!#bY^5K!#KA8!tnC1jQ6!#F/&!#a0\i2J4__p!{+%J!yT6!zg$f!#C^$`f3Q25!#k@&S6F!ze-6F!ze$f5!%;D$FQ5N!#Pp%!zv$25Q5eQ5i!sH$3!#`KL!s+$Jf0!tN+1GO3S6GQ6?f3!#l24f7O8!#@i,!#@]%i2K3z!%7p%Ki2L3H!s3&LO4O8!#@%&l!#;d%6!|j$HO3!#F0$Q6HQ1:!#ZEM5>Q5?!#9t%Z!#9t@{!#9t1I!${g+dQ5^!#9$%!#9qD!#;3%!#9n:\!#9n4!#;%'qQ5|!#;%'!#9dB!#HZ%g01PNQ61Q2:fHfGfFQ28fEfDfC!#]t+!#Eu/4]Q!$:|0;!$:|6Q!#9Z'1;Q2:!wO&IQ1<O!s?25O2S6J!s?%!#9[F67Q6IQ6Jg01Qm!{E0!s%&;!#8u9!s1/;!sS'Z!#:P$RS!s7%g01S6!#t2$0O2O4!#8a%=!s+$>Q2:Q2!#9c&2:O2!#:T$Q6<OBQ1!%=j$!#<b$<O2O<Q6=Q!#7~9!u$0!#7{;=!#7{%S6K!#7~:!#7\CQ!#7WP!#sFB1}Q!#7D%!$VY$BQ6CO3S6LQ3dO3S6M!#5Q&!#8E@eQ1jQ!sS+!#8#ZM!#8#1o!#7gc!#V;$6L!#V;T!sH;G!#8SH!#aU%dQ3eO3!v;$L!#8^,!#rll!#@:-!#7n$3gO2S6N!#8+&f1Q6N!#8Z-N!#8Z$4!#8Z&3hQ5UO2Q1If!#}L%4L!~0,5if5O2Q5W!#8g3!#r@L6G!#r:1Q1sf4f8f=!#RQ&9!#8f4!#8_$!#8X&Q63g01SZS6O!$r>&Q61!u+$Q1=Q13O1Q65O2Q66!#DI%6OQ5~Q1Ig01T4!sZ+!sR'!~5&!s4%O2!#E1&;!~C\3rQ6K!#C5<!$E|D!~5z4C!$'q&k!#}O$6PO3S6Q!~5Ic!zx$Q!~5bQ!~5t6P!#aJO!sr@!$H'$6P!#3%J!~_J!$x-+!yx%!$sr-!~a~5Q4I!#~H$6R!~a+0Q6R!~a/R!~a25i!#~j$2!s7%!~g$M!~g&!|n+f4!#ccN!~a4!#?F'!~j&f3!~aROA!#SG$6i2M1E!s<$MOBi2N3sf!s5%N!#D7/!#u?%!#]P8!#u?4!vz$Hf0O1n200212D000010211000!s'$i2O2b!%RF$O!s+$DOB!tA0!$F'?!$\G4!tA$E!tA@!t;1i2P2D!y:%Pi2Q2D!yL%Qi2R2t6!su$Ri2S2t5!s2$Si2T2t!$LL$Ti2U2t!yp%Ui2V2a7!s2$Vi2W2a!sb%Wi2X2a!sb%Xi2Y2a!sV%Yi2Z2t!#Ap$Zi2[2t!#UX$[i2\2t!#Bb$\o").
Qed.

Lemma mz_words : forall (k : nat) q t0 t1 t2 a3 a6 a7 t3 t4 t5 t6,
  (beg <= q)%Z -> (q + 8 * Z.of_nat k = (beg + size) / 8 * 8)%Z -> (1 <= k)%nat ->
  evt asegs mz_Q
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 beg) (Z_to_bv 64 0)
             (Z_to_bv 64 ((beg + size) / 8 * 8)) a3 (Z_to_bv 64 (beg + size)) (Z_to_bv 64 q) a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x69e30) fc None m (seg_rom asegs)).
Proof.
  induction k as [|k IH]; intros q t0 t1 t2 a3 a6 a7 t3 t4 t5 t6 H1 H2 H3; [lia|].
  pose proof (Z.div_mod (beg + size) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (beg + size) 8 ltac:(lia)) as D2.
  pose proof (zero_read m beg size q 8 ZB H1 ltac:(lia)) as RD.
  cbn [repeat] in RD. unfold z8 in RD.
  zhide.
  zstep. clear RD.
  do 3 zstep.
  destruct k as [|k].
  - ifF. eapply mz_t64f80.
  - ifT. eapply (IH (q + 8)%Z); lia.
Qed.

Lemma mz_t64f6c : forall t0 t1 t2 a3 a6 a7 t3 t4 t5 t6,
  evt asegs mz_Q
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 beg) (Z_to_bv 64 0)
             (Z_to_bv 64 ((beg + size) / 8 * 8)) a3 (Z_to_bv 64 (beg + size)) (Z_to_bv 64 ((beg + 7) / 8 * 8)) a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x69e2c) fc None m (seg_rom asegs)).
Proof.
  intros.
  pose proof (Z.div_mod (beg + size) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (beg + size) 8 ltac:(lia)) as D2.
  pose proof (Z.div_mod (beg + 7) 8 ltac:(lia)) as D3. pose proof (Z.mod_pos_bound (beg + 7) 8 ltac:(lia)) as D4.
  zhide.
  zstep.
  destruct (Z.leb_spec ((beg + size) / 8 * 8) ((beg + 7) / 8 * 8)) as [C1|C1].
  - ifT. eapply mz_t64f80.
  - ifF.
    eapply (mz_words (Z.to_nat (((beg + size) / 8 - (beg + 7) / 8))) ((beg + 7) / 8 * 8)); lia.
Qed.

Lemma mz_head : forall (k : nat) p t0 t1 t2 a6 a7 t3 t4 t5 t6,
  (beg <= p)%Z -> (p < (beg + 7) / 8 * 8)%Z -> (p < beg + size)%Z ->
  (Z.of_nat k = Z.min ((beg + 7) / 8 * 8) (beg + size) - p)%Z ->
  evt asegs mz_Q
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 beg) (Z_to_bv 64 0)
             (Z_to_bv 64 ((beg + size) / 8 * 8)) (Z_to_bv 64 (p + 1)) (Z_to_bv 64 (beg + size))
             (Z_to_bv 64 ((beg + 7) / 8 * 8)) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x69e14) fc None m (seg_rom asegs)).
Proof.
  induction k as [|k IH]; intros p t0 t1 t2 a6 a7 t3 t4 t5 t6 H1 H2 H3 H4; [lia|].
  pose proof (zero_read m beg size p 1 ZB H1 ltac:(lia)) as RD.
  replace (Z_to_bv 64 p) with (Z_to_bv 64 (p + 1 + -1)) in RD by (f_equal; lia).
  change (repeat z8 1) with [Z_to_bv 8 0] in RD.
  zhide.
  do 2 zstep. clear RD.
  zstep. zstep.
  destruct (Z.leb_spec ((beg + 7) / 8 * 8) (p + 1)) as [C1|C1].
  - ifT. eapply mz_t64f6c.
  - ifF. zstep. zstep.
    destruct (Z.ltb_spec (p + 1) (beg + size)) as [C2|C2].
    + ifT. replace (p + 2)%Z with (p + 1 + 1)%Z by lia.
      eapply (IH (p + 1)%Z); lia.
    + ifF. eapply mz_t64f6c.
Qed.
End MZ.

Lemma memiszero_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (beg size lo : Z),
  (0 <= size <= 2^40)%Z -> (0 <= beg)%Z -> (beg + size + 8 <= 2^64)%Z ->
  bytes_at asegs m beg (repeat z8 (Z.to_nat size)) -> (beg + size <= lo)%Z ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  mem_inv asegs m ->
  evt asegs (frame_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 [(bv_unsigned sp - 16, bv_unsigned sp)]%Z lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 beg) (Z_to_bv 64 size) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 memiszero_entry) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros Hsz Hbeg Hend ZB HZL ST HLO MI. unfold memiszero_entry.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  apply box in ZB.
  carve_frame 16%nat ST.
  zhide.
  do 7 zstep.
  ifF.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    apply unbox in ZB; assert (ZB1 : bytes_at asegs mm beg (repeat z8 (Z.to_nat size)))
      by (apply (bytes_at_transport asegs _ m mm _ _ ZB MU); cbn [disjoint_from]; rewrite repeat_length; lia) end.
  clear ZB.
  do 5 zstep.
  rewrite !land_m8 by lia.
  replace (bv_unsigned sp + -16)%Z with (bv_unsigned sp - 16)%Z in * by lia.
  pose proof (Z.div_mod (beg + 7) 8 ltac:(lia)) as D3. pose proof (Z.mod_pos_bound (beg + 7) 8 ltac:(lia)) as D4.
  zstep.
  destruct (Z.leb_spec ((beg + 7) / 8 * 8) beg) as [C1|C1].
  - ifT. eapply mz_t64f6c; try eassumption; lia.
  - ifF. zstep.
    destruct (Z.eqb_spec size 0) as [C2|C2].
    + ifT. eapply mz_t64f6c; try eassumption; lia.
    + ifF. do 2 zstep.
      eapply mz_head with (k := Z.to_nat (Z.min ((beg + 7) / 8 * 8) (beg + size) - beg)); try eassumption; lia.
Qed.
