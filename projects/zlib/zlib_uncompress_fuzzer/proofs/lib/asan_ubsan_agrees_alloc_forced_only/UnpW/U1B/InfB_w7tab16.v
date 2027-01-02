(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Arr Bytes ZBridge Tac InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.U2A Require Import U2AShadow U2AArr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.U1B Require Import InfBBase InfBTables InfB_w7tab.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InfB_w7tab16 () := KReplay.lz_vm "##N0I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem7mem_invC:!t5x4UnpW5BothW4BImg5bsegsI!v|=Z00!v225Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wy>Z01!s`>t!s`@2!v8~W3U1B:InfBTables:lenfix_nth!u{82eq00C!s@+5Lists7ListDef3nth!u\<6to_nat!uBz5zspec6zmodel<InflateState8!uH&l!tH~!tH+6ZIface7arr_ge!uc~!ucBa!~4<4list00C4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_bytesC!#4t?7Z_to_bv!y$<3add!#4QF!|H=3mulK!u`;3nat!#5Z-!sE71K!#5TB1!#5T~Mem3le2!uV<4landC!}>76eq_i!sB:8!sB%_r!#3>~3U1B<InfB_w7tab16>code!y3%lo16!#4b~!#4b12zw!t<~!t<3<!|q&!{h%!tF~!tF26zw_nthK!~7A1I4!yb&9micromega:ZM!s1';!yw%!tx$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#4}<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#5<<!v>%!t8J5!#5dC2!wn<8B!up&C!z?@CZ!sT$Checker_soundK!#?O:1!xe=bool!#GJ-!sF81!tZA=!tZ0C!{U<4find!#@f<of_natC!vY<length!ytF3!#9ay2IK5IDefs3rdcK!#?y~!#?y67codeptr02C;!#:,~!#:,17CANSEC16d!s5$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Lemma code_read_lo16 : forall segs m A ws (i c : Z),
  bytes_at segs m A (u32s ws) -> nth_error ws (Z.to_nat i) = Some (Z_to_bv 64 c) -> 0 <= i -> 0 <= c < 4294967296 ->
  ov_read_bytes segs m (Z_to_bv 64 (A + 4 * i)) 2 = Some (le2 (Z_to_bv 64 (Z.land c 65535))).
Proof.
  intros segs m A ws i c Hb Hn Hi Hc. pose proof (u32s_read_sub segs m A ws i _ 0 2 Hb Hn Hi ltac:(lia)) as R.
  change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r in R. rewrite R, le4_bytes. cbn [firstn skipn]. rewrite unsigned_lit by lia.
  unfold le2. assert (V : 0 <= Z.land c 65535 < 65536).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  rewrite unsigned_lit by lia. cbn [Z_to_le_bytes].
  f_equal. f_equal; [| f_equal]; apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 8) with 256;
    change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; rewrite ?Z.shiftr_div_pow2 by lia; change (2^8) with 256; change (2^16) with 65536;
    Z.div_mod_to_equations; lia.
Qed.

(* [comment removed for export] *)
Lemma code_word_join : forall c, 0 <= c < 4294967296 -> Z.lor (Z.shiftl (code_val c) 16) (Z.land c 65535) = c.
Proof.
  intros c Hc. unfold code_val. change 65535 with (Z.ones 16). apply Z.bits_inj'. intros k Hk.
  rewrite Z.lor_spec. rewrite Z.shiftl_spec by exact Hk. rewrite !Z.land_spec.
  destruct (Z.ltb_spec k 16) as [LT|GE].
  - rewrite !(Z.testbit_neg_r _ (k - 16)) by lia. rewrite (Z.ones_spec_low 16 k) by lia. cbn [andb orb]. apply andb_true_r.
  - rewrite Z.shiftr_spec by lia. replace (k - 16 + 16) with k by lia. rewrite (Z.ones_spec_high 16 k) by lia.
    rewrite andb_false_r, orb_false_r.
    destruct (Z.ltb_spec (k - 16) 16) as [LT2|GE2].
    + rewrite (Z.ones_spec_low 16 (k - 16)) by lia. apply andb_true_r.
    + rewrite (Z.ones_spec_high 16 (k - 16)) by lia. rewrite andb_false_r. symmetry.
      destruct (Z.eq_dec c 0) as [->|NZ]; [apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 32; [| lia]. apply Z.log2_lt_pow2; [lia|]. change (2 ^ 32) with 4294967296. lia.
Qed.
Lemma code_word_op : forall c, Z.land c 255 = code_op c.
Proof. reflexivity. Qed.
Lemma code_word_bits : forall c, Z.land (Z.shiftr c 8) 255 = code_bits c.
Proof. reflexivity. Qed.
Lemma code_word_val : forall c, 0 <= c < 4294967296 -> Z.shiftr c 16 = code_val c.
Proof.
  intros c Hc. unfold code_val. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536. rewrite Z.mod_small by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

Section CANSEC1. Context {rc : runConstT}.
Definition dtab16 (m : amem) (TA nd : Z) (rd : Z -> Z) : Prop :=
  forall i, 0 <= i < nd -> ov_read_bytes bsegs m (Z_to_bv 64 (TA + 4 * i)) 2 = Some (le2 (Z_to_bv 64 (Z.land (rd i) 65535))).

Lemma dtab16_dyn : forall m S cf o nd,
  f32arr bsegs m (S + 1384) 1444 cf -> (forall i, 0 <= i < N_CODES -> 0 <= cf i < 4294967296) ->
  0 <= o -> 0 <= nd -> o + nd <= 1444 ->
  dtab16 m (S + 1384 + 4 * o) nd (rdc cf (CDyn o)).
Proof.
  intros m S cf o nd [HB _] RN Ho Hn Hon i Hi. unfold rdc. unfold N_CODES in RN.
  assert (R : 0 <= cf (o + i) < 4294967296) by (apply RN; lia).
  replace (S + 1384 + 4 * o + 4 * i) with (S + 1384 + 4 * (o + i)) by lia.
  apply (code_read_lo16 bsegs m (S + 1384) (fws cf 1444) (o + i)); [exact HB| apply f32arr_nth; cbn; lia| lia| exact R].
Qed.
Lemma dtab16_lenfix : forall m, mem_inv bsegs m -> dtab16 m 149600 512 (rdc (fun _ => 0) CLenfix).
Proof.
  ltac2:(KReplay.run1z (kr_t_InfB_w7tab16 ()) [] "##ACp%1p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;S18Q10Q11Q!sG%S19O1pB1000g002]g004DS1:f0O2g0061S1;g006OS1<g006jS1=g007FS1>f0O2S1?g007dS1@f0g008@S1A!th-6!tT'BO1S1CO2O2S1Dg008^f1f0O2Q!s~$:TS1EQ!t9$:nS1F!s1%;JS1Gf1!u1$;jS1HQ1>O4g00=dS1I!sJ%?WS1Jf1O3S1KO3Q1<Q1=Q1>Q1KO2Q1@Q1KQ!t_0!s%_B!uC%!s$MS1LO2O2!u\$Q!uW$Q!uR$Q1Gf2O1Q!uH&Q!uC$Q1Jf2O3S1M!u>0M!u>&MQ!ss%!sn$8g00AQS1NQ19O1S1OO1S1Pg00B1S1QQ1:f5g00C6S1RQ17g00C\S1S!v$5g00D9S1TQ1T!s@1T!s/-4!u]EUg00D^S1V!t1$!z>$Wf3!ur%g00E;S1XQ1Xg00EZ!sX%Y!x7$F9S1ZQ1Og00F[S1[Q!t~'H>S1\!v6,3O3!t$$T!s%O3!u-E]!tq$1O2O3f0!wh34!wh74O3!we0!s>'5O3S1^!wr&^!wr&g00H\!sz06!sz,S1_!s;$EQ1PQ!w{%9!uv%Q1SQ1UQ1VQ1Wf7!yX'YO4Q!vK$Q!vF'Q1\f0Q!u;/i201zpB0120g00I8!t/$!tq'6O3S1`!s3$<Q1?Q1@f0!tw&!sY%f0Q1_f1O6!uV-_!uI&_!uI,IV!tz&Ug00KRQ1HO1f7!uZ,7!uZ,g00M@f9f8!s_$O8Q1Hf7!}o%PjS1ag00QJS1bO1Q1NQ1b!~I$R6Q1;f1O2S1cg00RTS1dQ1;!sB$S2S1eg00SVS1f!s;'TAS1gg00T`S1hQ1hg00U@S1ig00U`S1jQ!sQ&Q1gQ!sG$Q!sB$VDS1k!sB;hS1l!tw%WSS1m!uQ$>!u<$X6g00X]!s8$3O2S1n!u^$Y@S1oO7S1pQ!s|9Q!sw$Q1ng00Y`Q!sz&CO2O4Q1oO7O7S1qg00ZGS1rQ1hO1Q1qO8g00Zi!sv,iO2S1sg00[Kf0f2g00\=g00\WS1tg00]7S1u!#3'%!s6$Wf0f!yU$uO3dg00^C!uA%f1O3O4S1vi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!yH$4!sr$D!yE+!w{%wQ1@f1!uQ%2!#9R$pB1124f0f8f7O2i257__arith!s{$5!sg,7!z,$f7g00^bg00_B!t1$H!{G&2eO3p-0!s:$aQ!yN/Q1cQ!y=&Q1e!wF9!xw8Q1pg00_b!sB7f3O6O7Q!wU+pO8Q1sQ1v!vK%!v?%!v6%!v-%i264__p!v<%6!tx'<Q1?f1O2Q1w!v,/!s+$6f0Q1@f8!vM$!v=$3!v2%f0O:i271R!s5$7Q1`f1O6!t#$7i281E!s1$8!#<4$n201100001012!s/$00i291a!sc$9!#3k/3!#3k51!#3k?g00`FS1x!yP%pB0!#>l$ajS1yf1O3!#41/ei2:2Hi!tl$:i2;1!s1%;g00cef1!tB$CQ!ss1Q1yO2O4ei2<2MI!sV$<i2=1m!s1$=o").
Qed.
Lemma dtab16_distfix : forall m, mem_inv bsegs m -> dtab16 m 152160 32 (rdc (fun _ => 0) CDistfix).
Proof.
  intros m MI i Hi. unfold rdc. destruct (distfix_nth i Hi) as [E R]. rewrite <- E in *.
  apply (code_read_lo16 bsegs m 152160 (zw distfix_l) i); [exact (distfix_bytes m MI)| apply zw_nth; cbn; lia| lia| exact R].
Qed.
End CANSEC1.
