(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/F_fwritex.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Printf_lib F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fwritex () := KReplay.lz_vm "##P/I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z2le!tR>Z02!s`<6moduloC!u[@;bv_unsignedC!t6+4Init5Logic8eq_ind_rI!tT?0!t4A8bv_swrap!t{<3pow!sC=sub!sC=add!tLAD!uZ-_in_rangeI!uc73and!xb@Z01!wp>t!tVA:bv_!wZ$us!sk<7di!sK$!wR83not!u-82eq00!v@=mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!ud;1!u~29Datatypes:comparison!v2>7!sL%eC4!sG&9micr!tY$;ZifyClasses7rew_iff!sn<4of_N!skB9and_morph!sOB6eq!t;$!sLA5mkrel!}c9iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#3E=N!wn>>pow!z@$nonneg!{d84True!sj>:pow!sf&K!yL;4list02I!uA5:ZM!uL,!t#$Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#4t?!t_L2!vP<3nat!sEC1!t5K5!sOK7!#<<F1!waN!vgD2!sGC3!t<N2!sRN1!zkB!#5Y<!sF%!z_76VarMap1t!u+8!sD,!{o7!sD,!t$75Tauto8GFormula08I!x@C7!sQ'0C!su;5eKind!u^=uni!t\?4kind!x|8!t|35!sJF3!sJF4K!ulL1!yn>5PExpr!yD8!st13Op2!u38!sp2!yb>!vb$!sF=6option!tZ8!ut37!t~I!upF3!sIE5!t;I!spF4!z><8B!uQ&!sH6!}m-CZ!sT$Checker_sou!zs?bool!#E;-!sF81!t@A=!t@0!sR6!}c&4f!|N5!#;{$5False00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1P:Printf_lib:swrap32_eq!#G,@7Z_to_bv!tH_3Lib6MStateA!#IQ'lit_wrap!t#c3Mem4sx32".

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
      unfold zidle in *; transport_after_call psegs m mm MU WM end end.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Open Scope bv_scope.

Definition fwritex_entry := 0x26674%Z.

Definition FILE_cells (fl0 : byte) (j1 : list byte) (WEND WPOS : Z) (j2 : list byte) (lbfw : word) : list cell :=
  [CB 1 [fl0]; CB 31 j1; C8 (Z_to_bv 64 WEND); C8 (Z_to_bv 64 WPOS); CB 96 j2; C4 lbfw].

Definition wfile (m : word -> option byte) (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word)
    (B : Z) (content junk : list byte) : Prop :=
  rw_cells psegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk))
                                          (B + Z.of_nat (length content)) j2 lbfw)
  /\ rw_cells psegs m B [CB (length content) content; CB (length junk) junk]
  /\ Z.land (bv_unsigned fl0) 32 = 0%Z
  /\ (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z
  /\ (0 < B)%Z /\ (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z
  /\ (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z.

Definition fwritex_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk : list byte)
    (S : Z) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length bs))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp);
              (B + Z.of_nat (length content), B + Z.of_nat (length content) + Z.of_nat (length bs));
              (Fp + 40, Fp + 48)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' (bv_unsigned sp - 64) (bv_unsigned sp)
    /\ wfile m' Fp fl0 j1 j2 lbfw B (content ++ bs) (skipn (length bs) junk)
    /\ bytes_at psegs m' S bs.

Lemma wr_at_app : forall segs m a n1 n2, (0 <= n1)%Z -> (0 <= n2)%Z ->
  wr_at segs m a (n1 + n2) <-> wr_at segs m a n1 /\ wr_at segs m (a + n1) n2.
Proof.
  intros segs m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i)%Z with (a + (n1 + i))%Z by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i)%Z with (a + n1 + (i - n1))%Z by lia. apply HB. lia.
Qed.

Lemma rw_cells_app : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
    rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
    rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.

Lemma sx32_neg : forall w : word, (2147483648 <= bv_unsigned w mod 4294967296)%Z ->
  (9223372036854775808 <= bv_unsigned (sx32 w))%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fwritex ()) [] "##r2p%1p%2p'2g0000g000SS10g0011S11Q!s%1g001VS12O1O1S13O1!s/%4O1S15O1S16O1g002;S17g002WS18Q!sl4!s%^5!tA%!s$OS19O1S1:g0035S1;g003US1<Q16f0O2Q!tp&!sK$=O1S1>O2O2g004?S1?g004]S1@Q!s_$5;Q10Q14O1Q!sg%1O2S1AO2S1Bg005bS1C!sw'!vC&D!s6$!v;$EO2S1FO2Q1@Q17Q!v9r!s%5=O1!s$_S1GO1S1Hf0O2i201zpB0120Q1?Q1@g006?S1I!v6%6\S1JQ1AQ1:O2Q1>O2!s0&!u_%HQ1;f0Q1FO2O2!sl%g0079!v`&g007lS1KQ!yK$8GS1LQ1A!s>$8eS1MQ1Ag009AQ16O1!wc&9jS1NQ!tN$Q1J!wT&2!tF+!tP,!w'%G!uG%O!sb$:KS1Pg00:dS1Q!tr$OQ1LO3S1RO1Q!s9&!t$13!t$4S1SQ1Jg00;>S1TQ1Og00;[S1UQ1SQ1OO!tZ$;!s3,O3pB1!|p%<8S1V!s@'Q1MQ1L!s1$S1WQ!u|$!s7$;!tR34!tR6X!s_&Y!so&Y!t<&!t:,_S1ZQ!sN&!sI$!ub$2!t7$!s4%!t745!t76[!t7&\O2!to$\!sl$!t7-=FS1]Q!sN&Q1R!vf'U!t+36!t+6^!s\&L!vD-=lS1_Q!sA+!sw+!t}47!sw6`!s\&`!sw'!tW$!s<'!sl78!sl4!sS,N!sM,9!sM1P!td'>!yX&aO1S1b!s<'!s\':!tg+c!s;$T!sW$UQ1c!sn$O!yA%!s3'!u&,V!s;'!y<'>O2S1d!y<1!t3';!t3+e!sO&f!s_&f!t#&!s}'ZQ!sI&!sD$!u1$2S1g!y&'>!s}0<!s}+h!s}&iO!xr%i!xr0Q1]Q!sI&Q1a!xm-!so'=!so+j!sL&!x]+Q1_Q!s<+a!xX-!sb'!xH,k!sL&k!xH0!s<'!s\1?O!ws0!x8%!s@$@!s;+!wr+!s>$AO2S1l!wj1l!wj/l!wj7!s;%Q!w_3!sx$BO2S1m!vX&nO!w9%n!wW5!sI%Q!wL3!sj$CO2S1o!sj&pO!wD%p!wD5o!wD6!sg$DO2S1q!w<8q!w<6!sZ$EO2S1r!sD&r!w40r!w40!sT$F!w+,f5g00>RS1sg00>lS1tg00?RS1u!{%'!vJ$eS1vO1!vP+!#<z$Mf0!sH&f=Q!sF18O2S1wQ1Mf8!sI'EQ1sQ1tQ!t$&!#6s%We!s]/!xX$Mf@!sE&g00@3!wm-!u3$JO2S1xO2S1y!wA$xQ1CQ1Dg00@ZS1zQ16O1S1{O2S1|O2S1}O!#6>$!sT+FO2O2S1~g00A8!s>$}Q!sr1Q1@f0i211xpB0121Q1EO1S20O2S2!#;I$Aa!sY$yQ1sp-0Q1yO2Q1Q!s1%Q1yO3eO3g00BG!w>$@!t'$@f0!su'M!s=%g00BlQ1Mf1f0O2O1i221y!sJ$2!sP'x!s%$s!sV$xO2Q1|Q21g00CJ!t$'!s%/C!t40!s19C!sS's!tP%D0!t[+DSQ1C!t[&4O2i231m!s]$3i241n!s1$4!v>$D!tb'DO2Q1{Q20g00E7g00E\S22!ta-z!s%$!tY822!sl'zf0O1O!uk+6Q1E!sA'EO2O<OBO<O6fHO4Q!w~$F:!tQ$EO!#6j'DO2S23!y?'!s?-F!}''S24!{|'7!sY,5g00FbS26g00G>!s|%f1O3pB0000i252Ha!te$5Q25Q26!sc'!s}+pB1125f1!{D1D!{D$23eO1Q24p-0!y1$!ww5@g00Gbg00HBS27g00HnS28g00IZS29!sF%JCS2:!s1&lS2;!s1%KMS2<!#F7$2g00KkS2=!s@%LTS2>Q!s%4g00M3S2?!#D^%2@O1S2AO1S2BO1S2CO1S2!v1$EO3Q!tJ$Q!sx$Q2BO2S2F!s:1AO2S2G!s4'>Q!s~$2S2HO3O3O3Q28!sB'?O2S2I!s7$!sg/>Q2DO1S2JO2!s?':!s+$;!s+$<!#G8$2!sU'CO2!te'g00MRS2K!s1%N;S2L!vj$8g00NdS2MQ!s%}!#JG%2NO1!s$[S2O!uO%FO3!uj3!sA'G!vd%!vf&Ig00OIg00P5!sN$!tU%g00PV!sd,!}@%2!s4'8!y1&O4O3g00Q7S2P!w-'K!s+$!vS&!#KmQ!s%U!uJ$!s$c2Q2I!zU,H!u@7>!yC,@!yC,!z,-!s%/J!s~%S2QO1S2R!z$/RO2!wD'g00QcS2SO2Q!v\9O!tg2!sh%Q!{9,E!xU$!x8%S!t#$2!s$%g00ROQ27O1!t5$Ro!s2$g00SOS2T!sb$T!{G%SmS2UQ1@f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!s2&7!xh$4g00TKQ1@!t$$TiS2Vg00UMS2W!s;'V8S2Xg00VWS2YQ2Yg00W7S2Zg00WWS2[Q!sQ&Q2XQ!sG$Q!sB$X;S2\!sB7f9O6g00X_S2]!sb:YCS2^!uR%YnS2_!vh$!#T2%2S2`g00ZQS2ag00[8S2b!xL'S2c!uH$[[S2dO7O7g00\;S2eQ2YO1Q2V!t>7!s=:g00\]S2f!sY9!u08Q!u'$Q2cg00]AS2gQ!ti&LO2S2hO4Q!td$6S2iQ!tb+!sp@!up$2M!us+!uu$jQ2gg00]hS2k!vC%^KS2l!tI%!sZ'N!{G%`O3!tE'8Q!u~C[!ubVhg00^nS2m!t{-!wm&n!tH&!shBnQ2aQ2c!tu'7Q!wuXQ!vrLk!s+$j!wb':O2S2oO3Q2g!sB'!vi111!#7}+!vs%n!vs~!vs%Q!vn+12O2S2p!vi+!|a9:O6!vW]!{IW!vZ%OO2S2q!vX$!{D,!wMHg00_U!xm'!wD7q!uv'3!w:%p!w:O!u1@o!v{$`!vp+!yKH!uf%HO2!sc$!wU'O8!s$/g00`8!sk,ZO2g00`Zf0f2Q1sg00aLS2rg00alS2sO2Q1QQ!s6$bLf0f2O2Q2sO3dg00c8!t=$Lf1O3O4i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#G_$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>i2?4__x7!s4$?i2@4__p!t0%@i2A4__p!t0%A!#FG=Q1Kf7Q1Mf1!#PD'ag00cWS2t!#HO&u!#Qm$f6!#Tb'f8O2f3!#TP-!#Oq&4O2S2vQ1Mf4!sw'!sf'Q1Jf8!#V&%!sn'9O2f6!sn12v!#X]$RQ!tP'!#ae'!se2O!se57Q1:!#]C$7Q1Hf7!#Ie,!s+G129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q1MfF!#]_%wf9f!#X6&OO2fGf?f8fFf7f>f6fEf5fLfNO@i2B7__arith!y6$Bi2C7__sat16!s7$Ci2D!s7&5!s7$D!s='E2R0!s2$Ei2F2H1!s2$Fi2G2H!sa%Gi2H3H1!s?%Hi2I2r!s2%Ii2J2q!s2%Ji2K3H14!s3$Ki2L3H13!s3$Li2M3H12!s3$M!sk'N3H1!tE%Ni2O2r!s2%Oi2P2q!s2%Pi2Q2H9!s2$Qi2R2H8!s2$Ri2S2H7!s2$S!to'T2H!uM%Ti2U1r!s1$Ui2V1q!s1$Vi2W2H!tk%Wi2X2H!tj%Xi2Y2H!ti%Y!s+$Fi2Z2H!tP%Zi2[1R!s1$[Q1Bg00d4Q1AO1O6!wX%g00eHQ16Q1B!#CR%enQ1B!sG%!#ja$!sM&gGf!#9O$2ei2\1H!|U$\i2]1w!s1$]o").
Qed.

Definition memcpy_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (D : Z) (a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(D, D + bv_unsigned a2)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' D [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at psegs m' (bv_unsigned a1) src.

Ltac unwrap_in K := rewrite ?land_W64 in K; change (2^64)%Z with 18446744073709551616%Z in K; rewrite ?Z.mod_small in K by lia.

Definition fwritex_postZ (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk : list byte)
    (S : Z) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length bs))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(q - 64, q);
              (B + Z.of_nat (length content), B + Z.of_nat (length content) + Z.of_nat (length bs));
              (Fp + 40, Fp + 48)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' (q - 64) q
    /\ wfile m' Fp fl0 j1 j2 lbfw B (content ++ bs) (skipn (length bs) junk)
    /\ bytes_at psegs m' S bs.

