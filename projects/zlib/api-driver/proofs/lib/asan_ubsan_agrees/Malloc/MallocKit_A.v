(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_MallocKit_A () := KReplay.lz_vm "##G,I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3C!ul78eq_ind_r!v282eq!vL49Datatypes4list00I45stdpp9bitvector;definitions2bv00!uY>N02C4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_bytesK!tl;3nat!v8/!sE71K!uRA2C!uR@7!tX$bv!xM<6modulo!xm=div!tQB!yn=6shiftr!t'=addC99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib3Mem<!uY&8_modK!y:;!ts=7mod_modI4!sG&9micromega:ZM!s1';!s\%!to$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula07!sh6=Ring!t]+7!sQ'0C!su;5eKind!|%=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!{~?!uO$1!v6<8B!t\&C!x_@CZ!sT$Checker_sou!vk?bool!#3K-!sF81!t@A=!t@0C!y[<4f!xF5!{O%5False00!#6F+7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#7Z$!t8?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!ugE<eq_R!sU=!t4,?eq!u_&!t`EN!sx+_partial_app!wM,!#4[:?!#6P$_div_pow2!|;I3!},E3!tA<=!tA&!#7r%!#9e?;bv_unsigne!#8#`6MState<!ss'_lit!#6s?2!#4WE8!sJF5!vIE!w;J!spF7!#37;6option02!#;ec3le4!sk\6Malloc9!s,%Rep2wz!ssnb8".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section CANSEC1. Context {rc : runConstT}.
Lemma ticks_ok_upd_meta st g f : ticks_ok st -> ticks_ok (upd_meta g f st).
Proof. intros T; exact T. Qed.
(* [comment removed for export] *)
Lemma ticks_ok_wr16 st p v : ticks_ok st -> ticks_ok (wr16 p v st).
Proof. intros T. unfold wr16. apply ticks_ok_wr8, ticks_ok_wr8, T. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma s_regions_wr8 st p v : s_regions (wr8 p v st) = s_regions st.
Proof. reflexivity. Qed.
Lemma s_groups_wr8 st p v : s_groups (wr8 p v st) = s_groups st.
Proof. reflexivity. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma conc_havoc st p n q : conc (havoc p n st) q = conc st q.
Proof. unfold havoc. destruct (n <=? 0); reflexivity. Qed.
Lemma conc_set_size p e n b st q : conc (set_size p e n b st) q = conc st q.
Proof. unfold set_size. destruct (5 <=? _); destruct (negb _); reflexivity. Qed.
Lemma conc_enframe_at st g k n off q : conc (fst (enframe_at st g k n off)) q = conc st q.
Proof. unfold enframe_at. destruct (negb (off =? 0)); cbn [fst]; rewrite conc_set_size; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma le4_bytes : forall v, 0 <= v < 2^32 ->
  le4 (wz v) = [b8 (v mod 256); b8 ((v / 256) mod 256); b8 ((v / 65536) mod 256); b8 (v / 16777216)].
Proof.
  ltac2:(KReplay.run1z (kr_t_MallocKit_A ()) [] "##SWp%1p%2p'2g0000S10g000NS11g000iS12g001ES13f0O!s2$cS14f0g002?S15g002\S16g003:S17g003_S18O1O1S19Q16Q17!s%1!sB$O1S1:!s,%;O1O2O2O2S1<g004DS1=Q10f1Q!t[$4bS1>g005<S1?g005\g006?S1@Q1:O1S1AO1S1BO1S1Cg006]S1Dg007ZS1EQ!s%'g0089!tF%O1S1F!uC&8XS1GQ1Bg0098S1HQ1Ag009^S1If2!u21;O1S1J!se%KO1S1L!u%%MQ!sh$Q!sc$Q1Ig00:>S1Nf2Q1LO2S1OQ!sQ'P!sQ2Q!sL%!v@5!s%+K!u%'!u1,QO1S1RO2S1S!t#+T!t#1!s|CQ!s|3O1S1UO2!v1$:[S1VQ!vn%WO3!s$%S1XO3i201zpB0120Q!wh$g00;;S1Yf1g00;[S1Z!tE$!w[$[Q1[O2S1\O2S1]Q10Q1>Q1C!tw/f!u2$^!u21Yf2!s`$O2S1_!sT00O2S1`!sT30!sT&Q!t{,Q1XO3!tv/Q1Yf1Q1ZQ1\!td&aO2S1b!td4!tZ+_!tc6\!tc%c!sA'`!tA$S1d!tD<Nf1Q15Q19!tD&eO2!tA=!uP+c!tJ6a!uY+S1f!t>G!w=$g!t>?!yA-e!uP%h!tY-!t3H!td&!t0;h!t96g!sY%!vR70g00<8f0Q1If0!|J&i!tD'i!t5'!sE$1!sE&jf0!sf'g00=FS1k!sT%O2!|m$i!sN$g00=`!sy$Q1Vg00>AS1lO1Q1?Q1lO1g00>mS1mQ10!s3$?KS1n!s3+ig00@MS1o!s8'A8S1pg00AWS1qQ1qg00B7S1rg00BWS1sQ!sQ&Q1pQ!sG$Q!sB$C;S1t!u[%CfS1u!tv$!tk%DIQ!s6&3O2S1vO4g00E0S1wO7O6g00EP!s{,rO2S1xg00F2f0f2Q1kg00FdS1yg00GDS1zO2!vG$!s6$df0f!w7$zO3dg00HP!t6%f1O3O4S1{i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!wI'LQ13O3g00HopB1000f0i247__arith!sR$4O3O6O3i251x!wi$5!x1'!yx%!y'%iO2O3pB1!sE$>!yV'M!t&$ILS1|!yo$>Q1CO1S1}g00JF!s3&~!~|03O2S20!z033!y?%21O2S22!sD6RO2S2!sb$4!sD6U!},,25O3S26O3S27O3!sR1I!t6&O2S28Q27O3S29g00K6S2:!sN$CQ1Ci261l!ua$6S2;i271a!s4$7S2<g00KcS2=Q1BQ2;!v$%O1S2>Q2=!sd%Q1}Q1}O4S2?O4S2@g00LJS2AQ2<Q!s4$M@S2B!sf&2?Q2B!s^+g00N7!vS$O4O4S2CO3S2D!u9%O1S2EQ20Q28f0Q27Q27g00NfS2FQ1CQ27O2O:!ud&28!um2Q21!un+G!sB4!v2,HQ!v\%IO3S2JO3S2KQ2KQ!t1&KO2S2LO9i285lemma!yD$8!zx$1!y''!s|%OO2Q1PO3Q!y-&}Q1~Q29!tn32GQ!wp%MO3S2Ng00ORS2O!v;'>!v>$EQ!wb%2;!{$%S2PQ2@Q2AQ!s/&CO3Q2EO4S2QQ28!t|$BQ28O2S2R!vH$MQ2:!wE%Q2D!sw$2Q2Gf0Q26!s%$!uU%6O2O:O;Q!uj&LO9!uV'Q1O!uW3SO2Q1T!uW3N!s`$!u65!tf%R!tX$J!sG:G!u/'GO2!td$I!u+44Q2Hf0Q25!s%$!u+%5!u+%!u-:SO1Q1k!tp$XO2!s$%i291E!~X$9Q1bg00PMS2Sf1Q1aQ1VQ!#6p-Q!#6k%Q!#6f%Q!#648Q1tQ10Q1vg00Q6S2Tg00Q]S2UQ10Q!s+%!#66%[O2S2VQ2VO3S2W!s-$O4Q1wO7Q1xQ1{!#54$!#5$$!#4w&2Q13Q1aO2f0!#4^+Q1]Q!u'%\!u'cQ2TQ2W!tUJ\!tU3Yf1!uM&X!t_&[!t_hV!t_J[!t_,S2Y!tb&Q1]!s@$g00R@S2Z!vF&[Q2YO4!sH%2X!sH$Q!sC%[!sC/!#>b$DQ1Ff1O!#721j!s73I!#?O%LO!#Gm%2[!sI;R!sI+\!sI3!sF$UO2S2]O!#DP-O3eg00RgQ1@Q1JO1S2^Q1HQ2^f1!#G+%SQf1!vU$!w:1g00TbQ10!u8%!#>d'U@!#>49UdS2_!w\9!wsDg00VH!s4$8O2S2`!x$&S2a!scA2`g00VkS2bg00WRS2c!|8-9O2S2d!un$;O1!|5+O7g00X5Q1qO1Q!u$:!tFEQ2bQ!t<%2dQ2^!t+-O8!z/;i2:4__x1pB012:!tr$<Q11!zF%!w,%4!#EH+6!wu$!#3w$!#7]$pB112:f0f2f1O!sz%4O2!z-'g00XWg00Y\f1O1O1!y5%g00ZiS2eQ1j!s9'Q2eQ2[!s40\!s40]O1!yW1i2;2Hv!u,$;i2<1!s1%<o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lowbit_facts : forall v, 0 < v < 2^32 -> exists k, 0 <= k < 32 /\ lowbit v = 2 ^ k.
Proof.
  intros v Hv. destruct (lowbit_pow2 v ltac:(lia)) as (k & Hk & E & Hle). exists k.
  split; [|unfold lowbit; exact E]. split; [exact Hk|].
  destruct (Z.lt_ge_cases k 32) as [?|GE]; [assumption|].
  assert (2 ^ 32 <= 2 ^ k) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma b8_of_byte : forall x : byte, b8 (bv_unsigned x) = x.
Proof. intros x. unfold b8. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma byte_range : forall x : byte, 0 <= bv_unsigned x < 256.
Proof. intros x. pose proof (bv_unsigned_in_range 8 x) as H. unfold bv_modulus in H. cbn in H. lia. Qed.


End CANSEC1.
