(*              (Part D,           ): deflateInit2_ LAYER C, helpers for the assembly (ZdInit2U).
   - [di_rest] / [di_log_cons]: the log as the state's event, then the rest.
   - [pv_heap]: a range inside a heap block lies outside the image (so apart from hook_X) and below ATOP.
   - [keep_lib]:          's statics, errno, the auxv and the heap survive writes that are each above ATOP (and below
     the auxv base) or inside a heap block.
   - [zs_msg0_msg]: strm->msg after deflateInit2_'s `strm->msg = Z_NULL`. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require ZiCopyWalkULem ZiEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require Import RDriver_iface.   (* D17b.DU.RDriver_iface.PRELRO_LO / D17b.DU.RDriver_iface.PRELRO_HI *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require U_zmisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitHookU ZdInitModelU ZdInitRawU ZdInitRepU ZdFrameU ZdEndWalkU ZdRepU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdInitLibU () := KReplay.lz_vm "##ucI99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4Spec6PState!s,&00I47Corelib4Init9Datatypes4list00C!t6U6Malloc<!s,%Blocks5blockI45stdpp9bitvector;definitions2bv00K!t^+7Numbers7BinNums1N02!sD=8positive!sKI3!un<6option00!w$V7Dsl!w'$D!w'%ds!w'%!vc]8ProgDeps4bptrI8!taXZlib2zt00!sf^4zobj!yE/!we4Z!u^X3Lib5Frame3ivlC:!{<UD17b2DU=R!vP%_iface5RHEAPC!x1]5VmRep9aef_cells!th^5DUImg5pseg!sme:PAEF_BLOCK!srd8!sr$EXT!w~Z4Step8rw!v@d:!x&&Rep6RERRNOK!#4E@2I!z$ZCells4cell00K!sje2!tvB1!v3^;!v3&Tree8rauxv_ok!|p`5munch!siawmono!~d,5Lists7ListDef6Forall!#9L>prod00C<!v5\2Zd:ZdInitLibU1L6lib!v7]8RunConst7ATOP_loC56Stdlib6ZArith6BinInt1Z2le!#::=Z!#9mH1!tuc4ATOPC4!tr&!wD%4List;!wA%_impl!wD25Logic3and00C!w_;3snd!s^82or!s]?fstK!x[A1!s}9ex00!u?72In!#?Zi8blk_addr!xB<3add!t;osizeK!wC<1I!ue'9micromega:ZM!s1';!tk%!tQ$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'!xP,!su35eKi!z04!yQ-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op203K!uOA1!sF<!#EU&2!vX<8B!t~&C!ye@CZ!sT$Checker_sound!zZ82eq!}Z4!t~-bool!#He-!sF8!~B;q!xp8!tt-=!tt0C!zY<4fi!u5/!#6~51K!#4l:!wz7!}-;!xNE5Psatz06!sOK!#>a<3nat!sEC1!u2N!z}F!#?v^>!#H//PGRHEAP_block_range_proof!#I9k<r!t&-!#=,=t!sB<6modulo!#HBdRAUXV_CELL!#Dbe1!#9h\9!#GM'2wz!#?1Y3Mem8bytes_at!sj[Arr4u64s!#F]i:!#F]$list!uL^3le8!#B>b6SECRET!#>p<mul!z-=of_nat!#Ac;6length!t'=pow!#5Y59SatDivModCZ_mod_nonneg!s,&!#;IE6!~wE3!#:vH5!t<F5!{F]:!y%,D!#FN%disjoint_from!#L%_=!sq0!~#f4C!#]e?7Z_to_bv!#W']!#\6%9d_sched32!srh!#6b$!#H4V!#ax%relim7z!{4&!~aU6Common3Dsl8DslBytes4byte!sre!uZ%!vL$_ext!vNe5d_cfgI!#=;?!#M523Nat3sub!yzf5!#N8<app!sC,!#T603map!|:`B!#Zs&_transpor!#7?Z!uC%:!ss%!#M6;2ex01C!s@78eq_ind_!#O'+5Arith8PeanoNa!w3%add!sF?7add_0_r!#:Mi>!#Z+&_frame!#7Y5;ZifyClasses7rew_iff!#9J=ax!sC=sub!t/B5mkrel!v\87iff_sym!t,34Znat5Nat2Z7inj!tm$!t3A6mkapp2!wL@sub!t7>;inj_sub_!ue6!sM-9is!#:x%!v2<8max_spec!#FLlA!#FL$!x>$!#FFq@rclient_write_ok!#Ko;1!#dqh5RLIBC!sri4RCTX!sqi:RSSP_GUARD!swi8RGOT_SSP".
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the log after the state's event *)
Definition di_rest (bit : Z -> bool) (n ws hs lbs : Z) : list zev :=
  [ZdInitHookU.zev_of (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n) ws 2;
   ZdInitHookU.zev_of (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n) ws 2;
   ZdInitHookU.zev_of (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n) hs 2;
   ZdInitHookU.zev_of (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n) lbs 4]
  ++ (if ZdInitModelU.anyd bit n
      then ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n)) ++ [ZF (Z.to_N n)]
      else []).

Lemma di_log_cons : forall bit n ws hs lbs,
  ZdInitModelU.di_log bit n ws hs lbs
  = ZdInitHookU.zev_of (bit n) n 1 5968 :: (if bit n then [] else di_rest bit n ws hs lbs).
Proof. intros bit n ws hs lbs. unfold ZdInitModelU.di_log, di_rest. destruct (bit n); reflexivity. Qed.

Lemma hook_X_img' : forall a, HookU.hook_X a -> AddrU.img_lo <= a < AddrU.img_hi.
Proof. intros a [H|H]; unfold PAEF_BLOCK in H; lia. Qed.

Section L.
  Context {rc : runConstT}.

  (** a range inside a heap block: outside the image, below ATOP *)
  Lemma pv_heap : forall st LB (m : mem) A n,
    RHEAP st LB m -> (exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) -> 0 <= n ->
    (forall a, A <= a < A + n -> ~ HookU.hook_X a) /\ A + n <= ATOP /\ (A + n <= AddrU.img_lo \/ AddrU.img_hi <= A).
  Proof.
    intros st LB m A n HP (b & Hb & B1 & B2) N0.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    split; [|split; lia].
    intros a Ha HX. apply hook_X_img' in HX. lia.
  Qed.

  (** r9 (ZdStmtDU r9,             's ZC placement ruling): a range in a heap block OR in the caller's frame
      [SP, ab) with ATOP <= SP: apart from hook_X, below ATOP or at SP and above, and outside the image *)
  Lemma pv_place : forall st LB (m : mem) A n SP ab,
    RHEAP st LB m -> ATOP <= SP -> SP <= ab -> 0 <= n ->
    ((exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) \/ (SP <= A /\ A + n <= ab)) ->
    (forall a, A <= a < A + n -> ~ HookU.hook_X a) /\ (A + n <= ATOP \/ SP <= A)
    /\ (A + n <= AddrU.img_lo \/ AddrU.img_hi <= A) /\ A + n <= ab.
  Proof.
    intros st LB m A n SP ab HP AS SB N0 [H|(F1 & F2)].
    - destruct (pv_heap st LB m A n HP H N0) as (X & Y & Z). split; [exact X|]. split; [left; exact Y|].
      split; [exact Z| lia].
    - pose proof (@ATOP_lo rc) as AL. split; [|split; [right; exact F1| split; [right; lia| exact F2]]].
      intros a Ha HX. apply hook_X_img' in HX. lia.
  Qed.

  (** what a write that is above ATOP (below the auxv base) or inside a heap block leaves of the library's state *)
  Definition lib_ok (LB : list block) (ab : Z) (iv : Z * Z) : Prop :=
    (ATOP <= fst iv /\ snd iv <= ab) \/ (exists b, In b LB /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b).

  Lemma keep_lib : forall st LB (m m' : mem) (d : DS) errv ab W,
    RHEAP st LB m -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch W m m' -> wmono psegs m m' -> Forall (lib_ok LB ab) W ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ RHEAP st LB m'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZdInitLibU ()) [] "#+aYp%1p%2p%3p%4p%5p'2g0000g0018S1!s-$XS11O1g002eS12g003HS13g003fS14Q!s%1g004KS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;g0050Q12Q13Q!sJ%<O1S1=O1pB1000S1>Q1>g005Rg006]S1?g007eS1@g008eS1AO3Q!sn$9gS1BQ!t|$:E!ty$;FS1Cp,2rcf7f6f5O4g00<US1DQ1@Q1Ag00=`S1Eg00>gS1Fg00@3S1Gf6f4O7g00A=S1HQ1Ef7g00BBS1Ig00COS1Jg00CoS1Kg00E3S1Lf4!t@$F7S1MQ1KO1O3!t<$FWS1N!tQ%8f4O3g00Ggf4f9f8!s3$HjQ1Ef:f9!s4$ImS1Og00JNS1PQ1BQ1BO2S1Qg00JnS1Rf<f7O2f6!sS$L@!s~$!tF$MHS1Sg00MdS1TQ!wV4!s%Vg00NBS1UQ!s%94Q!sA<!s%5!xv&VO1!s${S1Wg00NgS1X!v3&O2g00OlS1YQ1QQ1Rf>f9O2Q!vj$PLS1ZQ!vO$PgS1[!w0%f0O3S1\f:!sa$QDS1]Q1SQ1\Q!vqE9!t[1^!s3/_O2!sn$!w^VVO1S1`O1!s$AS1ag00Q^S1b!u@/cO2O2S1dO2i202ivpB0120S1e!v/$!yu&Q1Rf@f;f0O3Q!v2$Q!v,+1O3S1ff<O2Q!v$&fQ!uC+aQ!t;+!sN$gO2O2O2!}k%f0!t',Cf>g00R;S1h!sV'f0O4S1iO3!s~$!tC%!w}'!s}+Q!sV+2f1O4S1jO3S1kO2S1l!tu/Q!s?%mf?O2!x#$R[S1nQ11!s%$Zg00S5S1oQ11f0fE!u\'g00SLS1pf0!tA83f2O4S1qO3S1r!uh&!t>+!s<$sg00T\S1tQ!sk%g00U9S1uf0O1O2S1v!wC%wO2i211b!wB$1O2!ue'sf@O2S1x!vx's!vx0r!vk%f0!v<5rO2S1yQ1x!sr,!vY>4f3O4S1zO3S1{O2S1|!uA1!s?$}fA!ss,[!si35f4O4S1~O3S20fB!x{+20!x{7Q!sO%1!ut$2!s'$3f0!tuC6f5O4S24O3S25O2S26!tZ97f6O4S27O3S28fD!x]$VIS29Q1Sf7fE!tk'f7!tj$S2:!tm%f8O2S2;O2!sw'Mg00VdS2<O1Q10Q2<!x/$WPS2=Q1Bg00WnS2>!z;$O2f1g00XLS2?Q1BO1O4S2@g00XjS2A!s8$g00YHS2Bg00YlS2C!s;'ZWS2Dg00[6S2EQ2Eg00[VS2Fg00\6S2GQ!sQ&Q2DQ!sG$Q!sB%ZS2H!tU%]ES2I!u$$!v5$Jg00]hS2KQ!s<&4!#6Z$2S2LO4g00^OS2MO7S2Ng00^oS2OQ2EO1Q2NO8g00_Q!tA,FO2S2Pg00`3f0f2g00`eS2Qg00a?S2Rg00a_S2S!w&$b?S2TQ!s;$bYf0f2O2Q2SO3dg00cE!ty%cdS2Uf1O3O4S2Vi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|5$5i264__x2!s4$6S2W!w}'Sf0f!|S$Sf1f!ys$X!#3w$pB1125!s+$6S2Yf0fFf8f1O3i277__arith!t8$7g00dBS2ZQ2:Q2;!t#'JQ2<g00d\S2[g00eHS2\!uM%f1S2]!s1&ZS2^Q2^g00g9S2_O1O1S2`O2S2aQ!sV$Q!sQ$Q2^Q!sD$2S2b!s9'!zM$cO3S2dO3g00gXS2eO2Q1M!z<$O3!zF'Q2@Q!yn&Q2B!y97Q!yP9Q!yK$Q2LQ2KQ2JO4Q2MO7Q!xq+!srUg00hDS2f!vA$WO2S2g!t&$L!t&4!t_@!sf%aO2S2h!tj0O8O8Q2PQ2V!y=%!y1%!y$%!xx%!xp%!xm,1f0!#3y%W!zC$!~<%!xx$i!xx+!x~2f0!#4&+f9f2f=O4!xz%O3O4!#5N;8f7O4S2jO3S2k!#3a+Q2k!#5N7!sO%l!#7_$ei282H!z~%8i292H!{@%9!u7%n200100001012!s/$00i2:1H!sK$:!#:2$!#:a+Q!#:\&F!#=:+!#:W%{!tW&}Q!#9g%2mO2!#9b+!sj6G!sj3!sP%!#7v$!sj&n!sj'Q!#7c$!sg0I!tS4!uy+7O3!sr&8!sr+o!#9Q%!sd$1fJ!sd/1O1Q2l!sY&kQ!#<:$1O1Q1uf1O1!vj%S2p!wj<9f8O4S2qO3S2rfF!wj,r!wj9!sO$s!#<K+!tc$3fL!tc/4!#:@7;f:O4S2t!uX'!tZ+2tO3!u0&!s`$uf4!u0,u!s},5!s}8<f;O4S2vO3O2S2w!t$1v!t$+!sc$uf5!t$%S2x!v0<=f<O4S2yO3S2zfJ!v0,z!v09yO3!v,,!tw$7!tw8>f=O4!tt%{!tH9?f>O4!u$+8!u$%8!u$'|g00hg!#Lv$SfRfQf9fKf5O7g00jI!s>$Q1pf9!s]%9!#5g$Zg00k_S2}Q2UQ1pf:O!#Ax%2T!#4L$l;S2~!s@&Q1TQ18O1S30O2Q2U!xB+2UQ1u!sb,1S!tq&!sZ$!s?&S31!#3'+!vS+31!vS0!tO&!s$'!ss%fAfO!sW'fA!sV-fB!vw+!u7+<!u70Q!u2%=O1Q!u&9=!u&4=!u&%!s?$S32!u&72!u&2=!u&3!tJ/>!tJ<>!tJ4>!tJ%!s?$S33!tJ73!tJ2>!tJ,!vL&EfS!vL+E!vL/F!vL,!tn-@!tn<A!tn4A!tn%!s?$S34!tn74!tn2A!tn3!t'&B!t'4B!t'%!s?$S35!t'75!t'2B!t''!uq&IfW!uq+I!uq/JO!}8-!tO%D!tO4E!tO%E!tO%6!tO76!tO2E!tO1!so&F!so%F!so%7!so77!so2!sR$!u>+Mf[!u>+M!u>/N!u>/!t;%H!t;%H!t+%!t84!sK%I!sK%I!s?%!tH0!s:$O2fYQ!#Y;&bf^O3Q1n!#4,&nQ10!#?`$!s-+nQ2RQ2R!sK-ZQ!#Zd$gg00l[S38Q1JQ1Kg00mgS39g00nkS3:f3O1O1Q!#Z_'S3;O4Q1Zg0102S3<!si$f3g0116S3=g0126S3>f2f1f0O3S3?O1S3@!#?;$!sU&Q1tf0Q1T!#]s$3AO2S3Bg013HQ3:g014G!v3'1O1S3C!#?x+!#@B'c!wA+cf3!x<-!tX$5NS3DQ3Ag015kS3Eg016KS3FQ1;Q3?O2!xU%GO2g016k!#W'&5!u_%T!#W_$2S3HO2S3I!t5'Q3B!t6/0!}:%3H!s;+2Uf!}L$}f0!s=$O2O2S3!{/&!s$'i2;3rndpB012;O2i2<1r!s3$<O2i2=2vs!s4$=O2i2>2a!#WF$>!tR&Rf`!y|+R!y|/S!y|,!xmSiQ38Q!xB&!wf&if3Q!wx1iQ3BQ!wN8e!wN+e!wN'!vQ+e!vQ%!uy3!ur'!um'!ug'!u/RjQ!zq'Q39Q3:f4!zg1!u6/jf4!uH2j!uH<f!uH+ff4!x`/4Q3G!x`0ff!uWO!sZ&Vfd!x2+V!x2/W!x2,!usEl!us36!us=lf6!us2l!us<h!uR+hf6!us/6!us4h!usI!u<?m!u<37!u<=mf7Q3=Q3>f3!#3`&KO1!sH0!uL<i!u'+if7!uL/7Q3DQ3AQ3EQ!~|&K!~|%!ua1i!uaG!sR&Z!vb%!xN$Z!xN/[!xN+!v&8o!v&39!v&=of9!v&&5!v&'L!v&1o!v&<k!uL+k!#fz$!v&'9!v&4L!v&7k!v&A!uP6p!uP3:!uP=pf:!uP&6f2!uP%M!uP1p!uP<l!tr+lf:!uP/:!uP4M!uP7l!uP?!sJ&^!t4%!xL$^!xL/_!xL+!uq/r!uq3<!uq=rf<!uq&8f4!uq%N!uq1r!uq<n!u;+n!#hi$!uq'<!uq4N!uq7n!uq9!u?,s!u?3=!u?=sf=!u?&9f5f1O3S3O!u?1sQ1tf1Q!#>7$P!uI9!#S&&Sfof=!uI/=!uI4O!uI7oQ3P!s]/1!#=F61!#=F$1!#=F'!ut4Sfbfp!xa+b!xa/cO!xa+!vB$u!vB3?!vB=vf@!vB&<!#uY$S3Q!vB1v!#9i%!vB$R!vB9r!ts+rf@!uc/@!vB4Q!vB7rQ3R!s]/4!vB74!vB%4!vB<!t~%wfA!uH&=f9f5O3S3S!uH1wQ1tf5!uH&T!uH9s!tj+s!#kG-tfA!uH4S!uH7sQ3T!s]/5!uH75!uH%5!uH6!sm&fft!xb+!#r>-f!#r0%f0!uJ&yfC!ul&?f;f7O3!ui1zQ1tf8!ui&U!ui9v!tD+vfD!u2/D!ui4>f@f<f8O3!uq7vQ3U!se/8!uq78!uq%8!uq:!u+%{!#8]%!u+$V!u+9w!tF+w!#a>$!tE'E!u+6Af=f9!u+9wQ3V!se/9!u+79!u+%9!u+4!sk&jfx!wu+j!wu/kO!wu1}Q1tf;!uP$!uM9z!sz+zfH!tf/H!uM6Df@f<!uM9!xg$<!t7$!sl/<!uT7<!uT%<!uT:!tl-{!t-+{fI!s~/I!tl6EfAf=!tl9!xO$=!tl4=!tl7=!tl%=!tl2!sp&nf|!w@+n!w@/oO!w@'!u80}!s`+~fL!tJ/L!u86HfDf@!u89~Q!#5<$!u82@!u87@!u8%@!u82g017HQ1pfk!#YF&!#Vh%!s8$!s5+!s@-!#Yu$m!sU&!#}n&!s+%!#A'&!s%/JQ2<Q2[!#om3!s%/`O1S3WO1S3XO1S3YO1S3ZO1S3[O2S3\!sb03XO2S3]Q2bO3O3Q!#p9$!t31!sX3ZO2!s71WO2S3^Q2dO3!skLY!sk+3^Q2cO3S3_!sc?3_!sB+!#r#&!t<&!#r,'=!t,$!s+%>Q1Bf4O2S3`f2!s5&6O2O4f1!sI05O2f3Q!#yg'O4!#rq`!#x{$6O2S3a!#qx9!s}8g0189S3b!#s@U18]S3c!tL-U!#Vw+O2S3d!#za,!$2@'3eO2O3S3f!ts$!#s>$_O2S3g!t~+!u^@hQ2KQ3d!#se&!#uS_Q!tT%3a!#vGe!uB&2U!}A$9@!tr,!s|aJ!tp$f!srg3dQ!$#=+!wW&2S3h!tvhg!vh8g019gS3i!s`9NQ!z6V!v1'!yF'S3j!yIH!u]'S3kO7!#z7$!s$,!#zAFi2?4__x3!s4$?i2@4__x!sH%@i2A4__x!sP%Ai2B4__x6!s4$!#6G4BQ1Sf3f!#dR-f5!#WF$!#9h+5!#8Y$!sC$6f7O2!#Cn%Q2U!#UK$Sf4Q1tf8f9!sP&f9!s?&Q1W!#Rj+f7f8!t7%!$/P'!sW$!#8>0!s+D!#|Y'!s+$?!s+$@!s+$A!s+$Bf0Q1ufmO1!#9K&!#;l+tp+01Bfsf3fSfTf`fdfefxO=!#}8$i2C6__sat6!s6$Ci2D3_H!vh%Di2E2AB!s2$E!#|G'1!#|G2!sF$:i2F3_H!wW%F!sSEG3_H!x:%G!sSEH3_!#~&%H!sSEI3_!#~K%I!sS%i2J1x!sX112J!sX-K3_H!s3%K!t,7!sS1L2_!$#+$L!sRC!s+$>!sL?2!sx$M2R!w6%Mi2N2R!va%N!u_EO2R!v`%O!sREP2R!v_%P!sREQ2R!v^%Q!sR?212:!#Ab&!#zI3@f?O4S3lO3S3mfM!|y+3m!#n=/!#{K&!sO%n!|#%ei2R2B!t|%Ri2S2B!t\%S!$'a<!u0'T2H!$=^$T!sRC!s+$1!sL7!x0/f0O1!sD-2!u}$!s'$!t@'U2hi!s2$Ui2V2lo!s2$V!z6'W1pi2X1z!sj$12W!t0'X12Xi2Y1a!sU$Yf8f1O6Q1OQ1QQ1ef8O3!#4X'Q1_f1O2S3o!#4<%2!#4h$aO2S3pg01:K!s\$!wO%\f?O2Q1d!#\W%0f=f3f2f4!su'!sO-A!sO0Q1iO1!sC'm!sC%!#5s$!wx1kO2O2S3q!#69+7f6O2!#kt$Sf2f7!#Hw,}fCO2Q22!#6{0!#Ch1]!#D<,!#Ea=!sM'2aQ2c!sM-!#DB+!#D>7!#D4$!#Cl&f1!#D+%3O2O4S3r!#C{B!#;gV!#D/$!#B/+3k!#>wb!#Ck$JQ2LO3S3sQ2KQ2!#>ug3g!$:$8!umXs!#=~/!vBG!$9]+7!#>FL!s+$?!s+$@!yo1]Q1Sf!$%W%2i!#=U'1!$9~$a!s7&_!s5%!z}'3f4!#=s%1Sf6!y/$2!#<qLf0f6f7f:f;f1f8f9O7!#<D$!#3k,!#8u20!#49+i2Z2!#9o%Z!#3K$!#3E$O6i2[2Hk!s4$[i2\2H!#30$\i2]1!s=%]!#3A$!ur&3oQ!~k$;e!~P%O3!u44]!s+$Y!~B$HQ1Ef?Q1F!#}<&1=0g01>4S3tQ1<Q1T!#Eu%!#bP-S3u!#X2%!se't!sh$TQ16O1S3vO2S3w!#c:%1LQ3tQ1:g01>ZS3xQ1?!$Zo$f=O4!s~%!sN3?fS3y!sN6!#cx'3!tM730O2S3z!#dY,!su&A2S3{g01B9S3|g01CES3}g01DVS3~!t51!$'K$!#e31!#y5$=O1S40Q40Q1ZQ2Tg01E^S41Q3FQ1=f0O2S42g01F=S43!#T=3!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%73[O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$0S44Q3FQ3|Q3}Q!%`R->O4O1S45O2O2O3!%aW%@Q1G!%ce'FTS46Q44g01GXS47Q1=g01H5S48Q1BQ1=Q3tQ1<O1S49Q45O4f0!&sN$!%aH+O2i2^4restpB012^O!&9p+!'?R%Q1EQ1FQ1Gf?f>O7!%c2/I!%cv'!&m8$!&HU0!&di&?f<O3Q!'@_&BfAf?O4!t7%f8!ss&AQ1FQ!%ea0BQ!%eN3Q!%eI-@!%eI7Q!%eD-@!%eD@BQ!%e93Q3{!wQ6@!%d}<!%du,Q41Q42Q43Q!xA;A!xA%:!xA0C!xA+Q!x<$Q!x7$Q!x2+49Q4:!x&9!wz4!sw&!vWAA!vWEA!vWAC!vW<!uR&!vEaB!vE%;!vE0D!vEF;!vEC!{?9CfB!{?/C!{?0A!{?=Cf@!{?-FfEfC!{?+!&Qh&E!wSBC!wSEC!wSAF!{+KD!{+jE!we%<!we0G!weF<!weH!su&!yx<<!u9fF!u9%=!u90H!u9F=!u9A!yv9GfF!yv/G!yv0E!yv=GfD!yv-JfIfG!yv4I!xlKG!xljI!vY%>!vY0K!vYF>!vYC!tWRJ!tW%?!tW0L!tWF?!tW?!x09KfJ!x0/K!x00I!x0=KfH!x0-NfMfK!x0-!ubML!ub%@!ub0N!ubF@!ub9!tF,!%xA$1O!tM@M!tM%A!tM0O!tMFAO4f1!tM3!w%9OfN!w%/O!w%0M!w%=O!'5]$!w%&RfQfO!w%-!u[/3!u[AO!|/+!uX'R!uXE!sj2P!sj$4f4!uj429!uj6RfQO7S4!&iD,R!um0P!um/S4CO4S4D!us/RfOO3S4E!uv+UfTfRO4S4FO2S4GO2!tG$!t%'!'TxC!'Xr46!#Ez$H!#F32I!#FF4J!#CG1RQ1tQ4JQ3vO2S4K!#;L>Q!#;LDQ!#;L4S4LO4S4M!tA60O2S4N!#5oGQ!{C%O!#5r2S4PO4S4Q!#4GSR!sw%R!yb%S4S!tk&S!wGL!wJ$!w:3!w75T!}5CR!~\5S4U!#5C+S4VO2S4WO2S4XO2g01HQS4YQ1EfNfSfR!vi$ufAfIfHfD!s4$Eg01IaS4ZQ3u!tT%[Q!&9e%!&9a+!&9P$!&9=+!&6lEfQ1BQ4JO2S4\!&6''!&5N8!&4_$!sS&]f!&BT$7Q4]e!tXbc!tR$\!&UX&!&2M'3!&9R1!te>!z<$!s`+Q1aO2!to+!sF+4[!sA&eO4O:Q29Q4MQ4XQ!w@0KQ4Lf=!w@'KQ3EQ4ZQ4L!w;%^!w;g!ug2!}^%_O3S4`!wIJKO2S4a!wI,a!wIi`!t`'AO2S4b!wGRK!&hK$!wB7KQ4^!wB4QQ4W!wB1NQ4Pf9!wB'N!wB'P!wB%c!wBw0!#32$d!w?JNO2S4e!w?,e!w?idQ!w4TN!w4=NQ4c!w4/g01JiS4fQ40Q4Vf5Q29!#=7/5!#=71!#7:%!#<}+!#5HDOO4f5!#5H2gO4f1!xP1TQ4gf0!xP'T!xP'g!xP%h!#5%mTO2S4i!xEJT!vc,g01KCQ41!u_$1!vq'TQ3E!'f%$!vu$i2_1npB012_!xnhi!#5R,^O1S4j!#5USTQ4j!x~2g01KaQ44Q2_O2g01LAQ44O1O6!sZ-h!y?/O4!s$'!#=q/!#[h2RQ3wQ4L!s92zQ4P!#LF1!#<q-GQ!#;H-!#DW$O2eQ4Be!~l$DQ4G!yB01IQ4CfK!yB&1I!yB'C!yB%k!yBm!#>]+U!#>Q/!#BK6lO2S4m!ymJ!sS$n!#34+ne!s@&1IO2!#3@hmQ4_!y@RlQ3v!#3@9lQ4k!y#'!s:&1I!s:-!#7b'EQ4Fg01Le!#F}$SfRfOfNfJfIfHQ!'vA%!&U5,PO2S4o!&U8/!sD$4o!&Lj&\Q38O!&M;%Q3!'#>%4pQ!'tD$!s]0!'t8'!t+'QO!&V;$!s8'ffRO!&Mk'f!t#+4pQ!'s}:!&\#1iO3S4qfT!sl+4q!&[p71iO!'X]%!si'mfUO2S4rQ3q!s9'sfVO2S4s!t_'s!t_0!'qq,SQ1}fWO2S4tQ2!#J_$Sf5fY!tT'f5!s`-f6O2O2S4uf1g01N;S4v!#7z/?O2S4w!#GU>[!#N6$S4xO2S4yO3!'SP%3EQ4wO1S4zg01NbS4{Q2Ug01O?S4|Q4j!sG$xO1S4}!#H8&~g01O\S50Q41Q1B!tW%O1Q3E!sz%O1Q41Q41g01PA!t5+f!sI%f0O1!tK%4!&^A$3g01P^!&Q_$O3i2`1y!xl$`!s+$JS51Q4wQ4zQ2Q!{i$zO2Q4y!wY&!t|$Q4|!se&2i2a1m!s_$!&Qk$_S52Q4jQ4}O2g01QAS53!tk%!u2&!s%$g01QgS54Q3E!s%&52g01RGS55Q44Q4j!tK'jO2S56Q4xQ4}!s:'}O2OBO<f;O4Q!v:$RnS57!wL9\!wL&58O1Q!&},%EQ58O1O2Q!s[%1=fAO2S59!sH09O1S5:!u;$SSS5;!um%!wf&!t98^!t9'<O1S5=O2S5>!yr&Z!'\b%!s7$!wf%!vg%5>O2S5?Q5>O!'PY+5>Q2U!sO+5?Q2U!{n%!wD+!tU?_!#UF%!'%/$!w8'!#5c4@!&^MY!&raH!&{Y'!&\Wa!&t/$!#9>2!#U%14!#U50!#P~,3eO1S5@O1!s$AS5!xp$B!&]eHc!w]$B!#E&+!ub,!'pOP]Q1Sf!'}N-f!w{&!s?$1Q5A!#7Y'5AQ3AO2f!#6],!'pc0f<f;f6O!t<%7i2b2z!s2%bi2c2H!s2%ci2d5cstr!#:6$di2e4cstr!s4$ei2f3RL!sA%fQ4ue!#?h%!'i{-4O3S5C!#63+Q5C!#6n-2!#w}$2e!u_$8!s+$9!&^R<!sF$!&^x$!&^L%!&kk,!&ja1!sF$YfNfEO6O9g01T5!#[b+SfRfNfM!#;e-RfTfO!}v$UQS5D!sR%TO2!+0<2VfQf0O3Q!sI'Wf1!&_7&!#:_+RfYfTQ!+/J-lQ4rO!'r28[O3Q1w!#<B%1O2!t%+[Q1qO3f!++u$yQ4!'?Y&|Q4t!sK+]!+':$5Ef0Q!+&W$28fZ!u?$Vk!wS$!&x;&Q2lO2S5F!ta'!+4BQ!{}CS5G!'rm%!'4}$k!&e,%Z!xh&2kg01WES5H!zd'g01XQ!tS7UQ!+5L32S5I!t,$!sy4Y\S5J!{_,J!#@:$5K!sT+!sQ,ZmS5L!sQ,L!sQ&M!sQ&!s$'!wl8aO!'vx2!wU$!'t\$vO!#AL+!}J%!#>>'59!#>4>]!#8S&NO2S5O!#>4'5:!#7c25NO1S5P!t7$3S5QQ!#=u>5!tF$5:!#;I%5:O2Q5OQ!#<Z$5PO2Q!#<U6Q!#<P0Q!#<K'56Q5NQ5P!su'P!#<@%=O4Q5QQ57Q5<!#;T'5=!#;q-CO2S5R!#;q/R!#<;$!#;iE`!#::+S5!'n8&!#;c'S!#;c2SO2S5TQ5S!#;c-S!#;c/T!#;cPa!#;c22WQ2Yf0f>!'%z,7!#6D&!#6>$!#68$!#6/$!#6#$!#5x%5Fe!#3>,`Q2jO3!#5O80!#5O8!+#@;\O3Q!'~yC]O3Q!'~Z,5Ef!'~Z2_O3Q!'~02`O3Q2p!u++aQ2!#4A%!'|k%bO3Q!'{o$2wQ2x!sO+eQ2y!sO$2{Q2|Q2Z!#4903n!x<+1SQ5G!s7&!s4$3m!#3@13mQ!#3;&5I!sP$!sD3!~^&5K!sD+!sA+!~N&5M!sA&!s$'S5U!vE8iO!+%W:!'$O'Af@O4S5V!y}%!#;5,5VO3!~k2S5WO2S5XO2Q2ZQ5UQ5XQ4fQ11Q5Wf9Q29!tG&9fhO3S5Y!tJ,9O1!'S1$S!&o6%!'|N/2S5ZO2O2f5Q!#K11IO2S5[!#3{>e!#3{&\O2S5]!#K1-5[O1S5^!#4'3\O1S5_!#4'&`!#4'C[Q5^!#34&^O2Q5]!#4'&_!#4'V\Q5_!su'_!#4'%EO4Q5`Q!#I@:f!u['a!#4'/a!#I@0KO2S5b!sH0b!#4MKh!#4M-c!#4M2c!#4M2cO2S5dQ5c!#4M-c!#4M/d!#4MPi!#I29!#I87!'$_D!#FE@h!#f-+2JQ3a!#wv$MO7S5e!'#OCN!#IL+!'>o;5e!+8bL!s+$!&~#7Sf2Q1tf0!&}D$Q2X!w0%f!',]'4!'/O$!#EP%!&}_HQ1uf?O1fEfFQ1p!s1$6f7O6!#8FF!#G<$!~82!#5F%!#4Q$!~#$!#Zm$3!#8p,hQ3l!#8p&R!s+$S!#8pB!s+$T!sLH1!sL7!'4N;0!'4N4!s+$!#HU80!#HU5GO6!#cX&i2g3EXT!sA$gi2h2RL!s2$h!sm'1!#Ip>^!#J>6!'<50i2E!sx%i!#JjBi2j2NC!s2$j!tLCi2k2A!wO%k!''>>l1D!xh$li2m3OUT!s3$mi2n2AL!s2$ni2o2FW!sp$oi2p2WM!s2$pi2q2M!vq%qi2r3AU!v^%ri2s3ER!tJ%si2t3AEF!s3$ti2u2HP!s2$ui2v1!s|%vi2w2a!':M$wi2x4err!'}7$xi2y1!'}k$yi2z2m'!s2$z!s+$ai2{2L!'Br${i2|2!$FN%|o").
Qed.
End L.

Lemma nodup_prefix_pick : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l2 -> List.NoDup (l1 ++ [x]).
Proof.
  induction l1 as [|a l1 IH]; intros l2 x ND Hx; cbn [app] in *.
  - constructor; [intros []| constructor].
  - apply List.NoDup_cons_iff in ND as [NI ND]. constructor.
    + intros H. apply in_app_or in H as [H|[<-|[]]]; apply NI; apply in_or_app; [left; exact H| right; exact Hx].
    + exact (IH l2 x ND Hx).
Qed.

Lemma nodup_app_disj : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  intros A l1. induction l1 as [|y l1 IH]; intros l2 x ND Hx Hx2; [destruct Hx|].
  cbn [app] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct Hx as [<-|Hx]; [apply NI; apply in_or_app; right; exact Hx2| exact (IH _ _ ND Hx Hx2)].
Qed.

Section F.
  Context {rc : runConstT}.

  (** writes into the stack below SP or into fresh blocks keep every client byte of the old heap outside X *)
  Lemma rpres_fresh : forall st L' LB (m1 m2 : mem) SP lo (X : Z -> Prop) W,
    RHEAP st (L' ++ LB) m1 -> munch W m1 m2 -> wmono psegs m1 m2 -> ATOP <= lo -> lo <= SP ->
    Forall (fun iv : Z * Z => (forall a, fst iv <= a < snd iv -> X a) \/ (lo <= fst iv /\ snd iv <= SP)
                              \/ (exists b, In b L' /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b)) W ->
    rpres LB SP X m1 m2.
  Proof.
    intros st L' LB m1 m2 SP lo X W HP MU WM AL LS FW.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    apply (ZiCopyWalkULem.rpres_of_munch' LB SP X W m1 m2); [exact MU| exact WM|]. clear MU WM.
    intros a Ha HC NX. induction FW as [|[lo' hi'] W HI FW IH]; cbn [outside]; [exact I|]. split; [|exact IH].
    destruct HI as [H|[(H1 & H2)|(b & Hb & B1 & B2)]]; cbn [fst snd] in *.
    - intros Ha'. exact (NX (H a Ha')).
    - intros Ha'. destruct HC as [HC|[[HC1 HC2]|(b' & Hb' & Hr)]]; [lia| pose proof (@ATOP_lo rc); lia|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b' HP ltac:(apply in_or_app; right; exact Hb'))
        as (R1 & R2 & R3 & R4 & R5).
      lia.
    - intros Ha'.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP ltac:(apply in_or_app; left; exact Hb))
        as (R1 & R2 & R3 & R4 & R5).
      destruct HC as [HC|[[HC1 HC2]|(b' & Hb' & Hr)]]; [lia| pose proof (@ATOP_lo rc); lia|].
      assert (NE : blk_id b <> blk_id b').
      { intros E. apply (nodup_app_disj _ _ (blk_id b) ND (in_map _ _ _ Hb)). rewrite E. apply in_map. exact Hb'. }
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)
                  ltac:(apply in_or_app; right; exact Hb') NE) as [D|D]; lia.
  Qed.
End F.

(** an 8-byte relro datum, untouched since the image (urelro_cells0) *)
Lemma ro_C8_pristine : forall (m : mem) a v, ArmStmtP.prelro_cells0 m -> image_bytes psegs a 8 = Some (le8 v) ->
  D17b.DU.RDriver_iface.PRELRO_LO <= a -> a + 8 <= D17b.DU.RDriver_iface.PRELRO_HI -> ro_cells psegs m a [C8 v].
Proof.
  intros m a v U I L H. pose proof (U_zmisc.ro_CB_pristine m a 8 (le8 v) U I L H) as (_ & B).
  split; [cbn; tauto|]. cbn [cells_bytes cbytes] in B |- *. exact B.
Qed.

(** the same from the image's bytes as computed (their well-formedness proofs differ from le8's, their values not) *)
Lemma bytes_eq_unsigned : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in E; try discriminate E; [reflexivity|].
  injection E as E1 E2. f_equal; [apply bv_eq; exact E1| exact (IH _ E2)].
Qed.

Lemma ro_C8_pristine' : forall (m : mem) a v, ArmStmtP.prelro_cells0 m ->
  option_map (map bv_unsigned) (image_bytes psegs a 8) = Some (map bv_unsigned (le8 v)) ->
  D17b.DU.RDriver_iface.PRELRO_LO <= a -> a + 8 <= D17b.DU.RDriver_iface.PRELRO_HI -> ro_cells psegs m a [C8 v].
Proof.
  intros m a v U I L H. destruct (image_bytes psegs a 8) as [bs|] eqn:E; cbn in I; [|discriminate I].
  injection I as I. apply ro_C8_pristine; [exact U| rewrite E; f_equal; apply bytes_eq_unsigned; exact I| exact L| exact H].
Qed.

(** strm->msg after `strm->msg = Z_NULL` *)
Lemma zs_msg0_msg : forall (m : mem) pv, rw_cells psegs m pv ZdInitRawU.zs_msg0 -> 0 <= pv ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)].
Proof.
  intros m pv H P0. apply ZdInitRepU.cell_rw8.
  - eapply ZdInitRepU.st_C8; [exact H | reflexivity | lia | reflexivity].
  - pose proof H as (_ & W). change (Z.of_nat (cells_size ZdInitRawU.zs_msg0)) with 112 in W.
    eapply ZdFrameU.wr_at_sub; [exact W | lia | lia | lia].
Qed.

(** an array zalloc's outcome: denied, or the heap block (q, A) and the grant's bytes *)
Definition isnone {A} (o : option A) : bool := match o with None => true | Some _ => false end.
Definition oval (o : option (bptr * Z * list byte)) : Z := match o with None => 0 | Some (_, A, _) => A + HOOK_HDR end.
Definition oblkI (o : option (bptr * Z * list byte)) (req : Z) : list block :=
  match o with None => [] | Some (q, A, _) => [(q, A, req)] end.
Definition obody (m : mem) (o : option (bptr * Z * list byte)) (k : nat) : Prop :=
  match o with None => True | Some (_, A, b) => rw_cells psegs m (A + HOOK_HDR) [CB k b] /\ length b = k end.
(** an outcome's bytes across a write set that misses them *)
Lemma obody_tr : forall (m m' : mem) o k W, obody m o k -> munch W m m' -> wmono psegs m m' ->
  (forall q A b, o = Some (q, A, b) -> disjoint_from W (A + HOOK_HDR) (Z.of_nat k)) -> obody m' o k.
Proof.
  intros m m' [[[q A] b]|] k W H MU WM D; cbn [obody] in *; [|exact I].
  destruct H as [H L]. split; [|exact L].
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
  exact (D q A b eq_refl).
Qed.

Section O.
  Context {rc : runConstT}.

  (** an outcome's bytes across a hook call (its block is a heap block of the call's list) *)
  Lemma obody_rp : forall st LB (m m' : mem) SP o k req, RHEAP st LB m -> rpres LB SP HookU.hook_X m m' -> obody m o k ->
    (forall q A b, o = Some (q, A, b) -> In (q, A, req) LB /\ HOOK_HDR + Z.of_nat k <= req) -> obody m' o k.
  Proof.
    intros st LB m m' SP [[[q A] b]|] k req HP RP H HB; cbn [obody] in *; [|exact I].
    destruct H as [H L]. split; [|exact L]. destruct (HB q A b eq_refl) as (IN & SZ).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP IN) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *. unfold HOOK_HDR in *.
    eapply rpres_rw_cells; [exact RP| exact H| |].
    - right; right. exists (q, A, req). cbn [blk_addr blk_size fst snd cells_size csize]. rewrite Nat.add_0_r.
      split; [exact IN| lia].
    - cbn [cells_size csize]. rewrite Nat.add_0_r. intros a Ha HX. apply hook_X_img' in HX. lia.
  Qed.
  (** read-only cells of client addresses across an rpres *)
  Lemma rpres_ro_cells : forall LB SP (X : Z -> Prop) (m m' : mem) A cs,
    rpres LB SP X m m' -> ro_cells psegs m A cs -> rclient_range LB SP A (Z.of_nat (cells_size cs)) ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ X a) -> ro_cells psegs m' A cs.
  Proof.
    intros LB SP X m m' A cs HP [Hwf HB] HR NX. split; [exact Hwf|].
    eapply rpres_bytes_at; [exact HP| exact HB| rewrite cells_bytes_length by assumption; exact HR|].
    rewrite cells_bytes_length by assumption. exact NX.
  Qed.

  (** an outcome's bytes across writes inside another block of the heap (the outcome's block in the list's prefix) *)
  Lemma obody_tr_pre : forall st P b rest (m m' : mem) o k req W,
    RHEAP st (P ++ b :: rest) m -> obody m o k -> munch W m m' -> wmono psegs m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ HOOK_HDR + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) W ->
    obody m' o k.
  Proof.
    intros st P b rest m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. left. reflexivity. }
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; left; reflexivity) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D;
      (eapply MallocTree.Forall_disjoint_from; [exact FW|]); intros lo hi (H1 & H2); cbn [fst snd] in H1, H2;
      unfold HOOK_HDR in *; lia.
  Qed.

  (** an outcome's bytes across writes each inside some block of the list's other part *)
  Lemma obody_tr_split : forall st P R (m m' : mem) o k req W,
    RHEAP st (P ++ R) m -> obody m o k -> munch W m m' -> wmono psegs m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ HOOK_HDR + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => exists b, In b R /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) W ->
    obody m' o k.
  Proof.
    intros st P R m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi (b & Hb & H1 & H2). cbn [fst snd] in H1, H2.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; unfold HOOK_HDR in *; lia.
  Qed.

  (** r9: the same when a write may also lie at or above ATOP (the z_stream in the caller's frame) *)
  Lemma obody_tr_split' : forall st P R (m m' : mem) o k req W,
    RHEAP st (P ++ R) m -> obody m o k -> munch W m m' -> wmono psegs m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ HOOK_HDR + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => (exists b, In b R /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b)
                              \/ ATOP <= fst iv) W ->
    obody m' o k.
  Proof.
    intros st P R m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP ltac:(apply in_or_app; left; exact IN))
      as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in R1, R2, R3, R4, R5.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi [(b & Hb & H1 & H2)|HA]; cbn [fst snd] in *; [|unfold HOOK_HDR in *; lia].
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; unfold HOOK_HDR in *; lia.
  Qed.

  (** ranges inside distinct heap blocks are pairwise apart (ZdRepU.all_apart) *)
  Lemma apart_head : forall st L (m : mem) a k b xs bs,
    RHEAP st L m -> In b L -> blk_addr b <= a -> a + k <= blk_addr b + blk_size b ->
    (forall b', In b' bs -> In b' L) -> ~ In (blk_id b) (map blk_id bs) ->
    Forall2 (fun (x : Z * Z) (b0 : block) => blk_addr b0 <= fst x /\ fst x + snd x <= blk_addr b0 + blk_size b0) xs bs ->
    Forall (fun bk : Z * Z => a + k <= fst bk \/ fst bk + snd bk <= a) xs.
  Proof.
    intros st L m a k b xs bs HP IB H1 H2 IN NI F2. revert IN NI.
    induction F2 as [|[a' k'] b' xs bs Hy F2 IH]; intros IN NI; constructor.
    - cbn [fst snd] in Hy |- *.
      assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; left; reflexivity).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP IB (IN b' (or_introl eq_refl)) NE) as [D|D]; lia.
    - apply IH; [intros b'' Hb''; apply IN; right; exact Hb''| intros H; apply NI; right; exact H].
  Qed.

  Lemma all_apart_blocks : forall st L (m : mem) (xs : list (Z * Z)) (bs : list block),
    RHEAP st L m -> (forall b, In b bs -> In b L) -> List.NoDup (map blk_id bs) ->
    Forall2 (fun (x : Z * Z) (b0 : block) => blk_addr b0 <= fst x /\ fst x + snd x <= blk_addr b0 + blk_size b0) xs bs ->
    ZdRepU.all_apart xs.
  Proof.
    intros st L m xs bs HP IN ND F2. revert IN ND.
    induction F2 as [|[a k] b xs bs Hx F2 IH]; intros IN ND; cbn [ZdRepU.all_apart]; [exact I|].
    cbn [map] in ND. apply List.NoDup_cons_iff in ND as [NI ND]. cbn [fst snd] in Hx.
    split.
    - eapply apart_head; [exact HP| apply IN; left; reflexivity| exact (proj1 Hx)| exact (proj2 Hx)| | exact NI| exact F2].
      intros b' Hb'. apply IN. right. exact Hb'.
    - apply IH; [intros b' Hb'; apply IN; right; exact Hb'| exact ND].
  Qed.

  (** an outcome is denied (pointer 0) or a heap block of the list (pointer 32 past its base, below ATOP) *)
  Lemma oval_cases : forall st L (m : mem) o req, RHEAP st L m -> (forall q A b, o = Some (q, A, b) -> In (q, A, req) L) ->
    (isnone o = true /\ oval o = 0) \/ (isnone o = false /\ HOOK_HDR < oval o /\ oval o - HOOK_HDR + req <= ATOP).
  Proof.
    intros st L m [[[q A] b]|] req HP HI; [right| left; split; reflexivity].
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HI q A b eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd isnone oval] in *. split; [reflexivity| lia].
  Qed.
End O.

(** one 8- / 4-byte cell of a cell list, as its own cell list *)
Lemma sub_C8 : forall (m : mem) A sz cs o x, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = sz ->
  cell_at cs (Z.to_nat o) = Some (C8 (Z_to_bv 64 x)) -> 0 <= A -> 0 <= o -> o + 8 <= sz ->
  rw_cells psegs m (A + o) [C8 (Z_to_bv 64 x)].
Proof.
  intros m A sz cs o x H SZ C A0 O0 OS. apply ZdInitRepU.cell_rw8.
  - eapply ZdInitRepU.st_C8; [exact H| exact C| exact O0| reflexivity].
  - pose proof H as (_ & W). rewrite SZ in W. eapply ZdFrameU.wr_at_sub; [exact W| lia| lia| lia].
Qed.

Lemma sub_C4 : forall (m : mem) A sz cs o x, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = sz ->
  cell_at cs (Z.to_nat o) = Some (C4 (Z_to_bv 64 x)) -> 0 <= A -> 0 <= o -> o + 4 <= sz ->
  rw_cells psegs m (A + o) [C4 (Z_to_bv 64 x)].
Proof.
  intros m A sz cs o x H SZ C A0 O0 OS. apply ZdInitRepU.cell_rw4.
  - eapply ZdInitRepU.st_C4; [exact H| exact C| exact O0| reflexivity].
  - pose proof H as (_ & W). rewrite SZ in W. eapply ZdFrameU.wr_at_sub; [exact W| lia| lia| lia].
Qed.

Lemma di_s5_size : forall b pv st wr wb9 ml W P H B,
  Z.of_nat (cells_size (ZdInitRawU.di_s5 b pv st wr wb9 ml W P H B)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.

(** the z_stream after the failure tail's msg store: strm->msg, and the four cells deflateEnd reads *)
Lemma zs_fail_parts : forall (m : mem) pv S, rw_cells psegs m pv (ZdInitRawU.zs_fail S) ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 AddrU.d_lit_zerr_insufficient_memory)]
  /\ rw_cells psegs m (pv + 56) (ZiEndWalkU.zs4_cells S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook 0).
Proof.
  intros m pv S H. unfold ZdInitRawU.zs_fail in H. rewrite !ZiCopyWalkULem.rw_cells_cons2 in H.
  cbn [csize] in H. change (Z.of_nat 48) with 48 in H. change (Z.of_nat 8) with 8 in H.
  destruct H as (_ & H48 & H56 & H64 & H72 & H80 & _).
  replace (pv + 48 + 8 + 8) with (pv + 64) in H64 by lia. replace (pv + 48 + 8 + 8 + 8) with (pv + 72) in H72 by lia.
  replace (pv + 48 + 8 + 8 + 8 + 8) with (pv + 80) in H80 by lia.
  replace (pv + 48 + 8) with (pv + 56) in H56 by lia.
  split; [exact H48|]. unfold ZiEndWalkU.zs4_cells. rewrite !ZiCopyWalkULem.rw_cells_cons2.
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (pv + 56 + 8) with (pv + 64) by lia. replace (pv + 64 + 8) with (pv + 72) by lia.
  replace (pv + 72 + 8) with (pv + 80) by lia.
  split; [exact H56|]. split; [exact H64|]. split; [exact H72| exact H80].
Qed.

(** the replay's table after the outcome at tick i *)
Definition dgo (d : DS) (i : Z) (o : option (bptr * Z * list byte)) (req : Z) : DS :=
  match o with None => d | Some (q, _, _) => ZdInitHookU.d_grant d i q req end.
